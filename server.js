'use strict';
const http = require('http');
const net = require('net');
const dgram = require('dgram');
const crypto = require('crypto');
const dns = require('dns').promises;

const PORT = Number(process.env.PORT || 8080);
const UUID = (process.env.UUID || '').trim().toLowerCase();
if (!/^[0-9a-f]{8}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{12}$/.test(UUID)) {
  console.error('UUID environment variable must be set to a valid UUID');
  process.exit(1);
}
const uuidBytes = Buffer.from(UUID.replace(/-/g, ''), 'hex');

function nodeLink(host, port, name) {
  const tls = String(process.env.NODE_TLS || '1') !== '0';
  const q = new URLSearchParams({
    encryption: 'none',
    security: tls ? 'tls' : 'none',
    type: 'ws',
    path: '/ws',
  });
  if (tls) { q.set('host', host); q.set('sni', host); }
  const authority = host.includes(':') && !host.startsWith('[') ? `[${host}]` : host;
  return `vless://${UUID}@${authority}:${port}?${q.toString()}#${encodeURIComponent(name)}`;
}

function subscription(req) {
  const links = [];
  if (process.env.US_HOST) links.push(nodeLink(process.env.US_HOST, process.env.US_PORT || 443, '美国加利福尼亚机房'));
  if (process.env.SG_HOST) links.push(nodeLink(process.env.SG_HOST, process.env.SG_PORT || 443, '新加坡机房'));
  if (!links.length) {
    const host = (req.headers.host || 'localhost').split(':')[0];
    links.push(nodeLink(host, process.env.NODE_PORT || 443, process.env.NODE_NAME || '节点'));
  }
  return Buffer.from(links.join('\n'), 'utf8').toString('base64');
}

const server = http.createServer((req, res) => {
  const url = new URL(req.url, 'http://localhost');
  if (url.pathname === '/') {
    res.writeHead(200, { 'content-type': 'text/plain; charset=utf-8' });
    res.end('ok');
  } else if (url.pathname === '/sub') {
    res.writeHead(200, { 'content-type': 'text/plain; charset=utf-8', 'cache-control': 'no-store' });
    res.end(subscription(req));
  } else {
    res.writeHead(404, { 'content-type': 'text/plain; charset=utf-8' });
    res.end('not found');
  }
});

// --- Minimal RFC 6455 WebSocket server (binary messages, fragmentation) ---
function encodeFrame(opcode, payload) {
  const len = payload.length;
  let header;
  if (len < 126) { header = Buffer.alloc(2); header[1] = len; }
  else if (len < 65536) { header = Buffer.alloc(4); header[1] = 126; header.writeUInt16BE(len, 2); }
  else { header = Buffer.alloc(10); header[1] = 127; header.writeBigUInt64BE(BigInt(len), 2); }
  header[0] = 0x80 | opcode;
  return Buffer.concat([header, payload]);
}

class WsConnection {
  constructor(socket) {
    this.socket = socket;
    this.buffer = Buffer.alloc(0);
    this.fragments = [];
    this.fragmentOpcode = null;
    this.onmessage = null;
    this.onclose = null;
    socket.on('data', (chunk) => this.feed(chunk));
    socket.on('close', () => this.emitClose());
    socket.on('error', () => this.emitClose());
  }
  emitClose() { if (this.onclose) { const f = this.onclose; this.onclose = null; f(); } }
  send(payload) { if (!this.socket.destroyed) this.socket.write(encodeFrame(2, payload)); }
  close() { try { this.socket.end(encodeFrame(8, Buffer.alloc(0))); } catch {} }
  feed(chunk) {
    this.buffer = Buffer.concat([this.buffer, chunk]);
    for (;;) {
      const buf = this.buffer;
      if (buf.length < 2) return;
      const fin = (buf[0] & 0x80) !== 0;
      const opcode = buf[0] & 0x0f;
      const masked = (buf[1] & 0x80) !== 0;
      let len = buf[1] & 0x7f;
      let offset = 2;
      if (len === 126) { if (buf.length < offset + 2) return; len = buf.readUInt16BE(offset); offset += 2; }
      else if (len === 127) {
        if (buf.length < offset + 8) return;
        const big = buf.readBigUInt64BE(offset); offset += 8;
        if (big > 16n * 1024n * 1024n) return this.close();
        len = Number(big);
      }
      let mask = null;
      if (masked) { if (buf.length < offset + 4) return; mask = buf.subarray(offset, offset + 4); offset += 4; }
      if (buf.length < offset + len) return;
      let payload = Buffer.from(buf.subarray(offset, offset + len));
      if (mask) for (let i = 0; i < payload.length; i++) payload[i] ^= mask[i & 3];
      this.buffer = buf.subarray(offset + len);

      if (opcode === 8) { this.close(); this.emitClose(); return; }
      if (opcode === 9) { if (!this.socket.destroyed) this.socket.write(encodeFrame(10, payload)); continue; }
      if (opcode === 10) continue;
      if (opcode === 1 || opcode === 2) { this.fragmentOpcode = opcode; this.fragments = [payload]; }
      else if (opcode === 0) { this.fragments.push(payload); }
      else return this.close();
      if (fin) {
        const message = Buffer.concat(this.fragments);
        this.fragments = []; this.fragmentOpcode = null;
        if (this.onmessage) this.onmessage(message);
      }
    }
  }
}

// --- VLESS ---
function parseVlessHeader(buf) {
  // version(1) uuid(16) addonsLen(1) addons command(1) port(2) addrType(1) addr
  if (buf.length < 18) return null;
  if (buf[0] !== 0) throw new Error('bad version');
  if (!crypto.timingSafeEqual(buf.subarray(1, 17), uuidBytes)) throw new Error('bad uuid');
  const addonsLen = buf[17];
  let offset = 18 + addonsLen;
  if (buf.length < offset + 4) return null;
  const command = buf[offset]; offset += 1;
  const port = buf.readUInt16BE(offset); offset += 2;
  const addrType = buf[offset]; offset += 1;
  let host;
  if (addrType === 1) {
    if (buf.length < offset + 4) return null;
    host = [...buf.subarray(offset, offset + 4)].join('.'); offset += 4;
  } else if (addrType === 2) {
    if (buf.length < offset + 1) return null;
    const len = buf[offset]; offset += 1;
    if (buf.length < offset + len) return null;
    host = buf.subarray(offset, offset + len).toString('utf8'); offset += len;
  } else if (addrType === 3) {
    if (buf.length < offset + 16) return null;
    const parts = [];
    for (let i = 0; i < 16; i += 2) parts.push(buf.readUInt16BE(offset + i).toString(16));
    host = parts.join(':'); offset += 16;
  } else throw new Error('bad address type');
  return { command, port, host, headerLength: offset };
}

server.on('upgrade', (req, socket) => {
  const url = new URL(req.url, 'http://localhost');
  const key = req.headers['sec-websocket-key'];
  if (url.pathname !== '/ws' || !key) { socket.destroy(); return; }
  const accept = crypto.createHash('sha1')
    .update(key + '258EAFA5-E914-47DA-95CA-C5AB0DC85B11').digest('base64');
  socket.write(
    'HTTP/1.1 101 Switching Protocols\r\n' +
    'Upgrade: websocket\r\nConnection: Upgrade\r\n' +
    `Sec-WebSocket-Accept: ${accept}\r\n\r\n`);
  socket.setNoDelay(true);

  const ws = new WsConnection(socket);
  let pending = Buffer.alloc(0);
  let established = false;
  let tcp = null;
  let udp = null;
  let udpTarget = null;
  let udpPending = Buffer.alloc(0);
  let responseHeaderSent = false;
  const sendData = (data) => {
    if (!responseHeaderSent) {
      responseHeaderSent = true;
      ws.send(Buffer.concat([Buffer.from([0, 0]), data]));
    } else ws.send(data);
  };

  ws.onclose = () => { if (tcp) tcp.destroy(); if (udp) udp.close(); };

  ws.onmessage = async (message) => {
    try {
      if (established) {
        if (tcp) { tcp.write(message); return; }
        if (udp) {
          udpPending = Buffer.concat([udpPending, message]);
          for (;;) {
            if (udpPending.length < 2) break;
            const len = udpPending.readUInt16BE(0);
            if (udpPending.length < 2 + len) break;
            const packet = udpPending.subarray(2, 2 + len);
            udpPending = udpPending.subarray(2 + len);
            udp.send(packet, udpTarget.port, udpTarget.host);
          }
          return;
        }
        return;
      }
      pending = Buffer.concat([pending, message]);
      const header = parseVlessHeader(pending);
      if (!header) return;
      const rest = pending.subarray(header.headerLength);
      pending = Buffer.alloc(0);
      established = true;

      if (header.command === 1) { // TCP
        tcp = net.connect(header.port, header.host, () => { if (rest.length) tcp.write(rest); });
        tcp.setNoDelay(true);
        tcp.on('data', sendData);
        tcp.on('close', () => ws.close());
        tcp.on('error', () => ws.close());
      } else if (header.command === 2) { // UDP
        const resolved = net.isIP(header.host) ? header.host : (await dns.lookup(header.host)).address;
        udpTarget = { host: resolved, port: header.port };
        udp = dgram.createSocket(net.isIPv6(resolved) ? 'udp6' : 'udp4');
        udp.on('message', (msg) => {
          const framed = Buffer.alloc(2 + msg.length);
          framed.writeUInt16BE(msg.length, 0); msg.copy(framed, 2);
          sendData(framed);
        });
        udp.on('error', () => ws.close());
        if (rest.length) ws.onmessage(rest);
        else sendData(Buffer.alloc(0));
      } else ws.close();
    } catch { ws.close(); }
  };
});

server.listen(PORT, '0.0.0.0', () => console.log(`listening on ${PORT}`));
