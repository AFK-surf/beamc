// Peers for the ws and tcp cases, run by the harnesses in Node: a TCP echo server, a TLS echo
// server (with ALPN), a STARTTLS echo server, a minimal RFC 6455 WebSocket server and a stats
// endpoint that counts open connections. The TLS certificate, for localhost and 127.0.0.1, is
// signed by a CA made with openssl for each run; nothing secret is kept.
import { execFileSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from 'node:fs';
import { createServer as httpServer } from 'node:http';
import { createServer as tcpServer } from 'node:net';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { createServer as tlsServer, TLSSocket } from 'node:tls';

function certificate() {
  const dir = mkdtempSync(join(tmpdir(), 'beamc-wasm-cert-'));
  const file = name => join(dir, name);
  const ec = ['-newkey', 'ec', '-pkeyopt', 'ec_paramgen_curve:prime256v1', '-nodes'];
  const run = args => execFileSync('openssl', args, { stdio: 'ignore' });
  try {
    // A CA, and a server certificate it signs: strict verifiers (rustls in workerd) refuse a
    // CA certificate as a server's, and want the serverAuth key usage.
    run(['req', '-x509', ...ec, '-days', '2', '-subj', '/CN=beamc-wasm test CA',
      '-addext', 'basicConstraints=critical,CA:TRUE', '-addext', 'keyUsage=critical,keyCertSign',
      '-keyout', file('ca.key'), '-out', file('ca.pem')]);
    run(['req', '-new', ...ec, '-subj', '/CN=localhost', '-keyout', file('key.pem'), '-out', file('server.csr')]);
    writeFileSync(file('server.ext'), 'subjectAltName=DNS:localhost,IP:127.0.0.1\nextendedKeyUsage=serverAuth\n'
      + 'basicConstraints=CA:FALSE\n');
    run(['x509', '-req', '-in', file('server.csr'), '-CA', file('ca.pem'), '-CAkey', file('ca.key'), '-CAcreateserial',
      '-days', '2', '-extfile', file('server.ext'), '-out', file('cert.pem')]);
    const read = name => readFileSync(file(name), 'utf8');
    return { key: read('key.pem'), cert: read('cert.pem'), ca: read('ca.pem') };
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
}

const listen = server => new Promise(resolve => server.listen(0, '127.0.0.1', () => resolve(server.address().port)));

/** Echoes, and after the client's end sends "bye" and ends: the half-close case. */
function echo(socket, open) {
  open.add(socket);
  socket.on('close', () => open.delete(socket));
  socket.on('error', () => undefined);
  socket.on('data', data => socket.write(data));
  socket.on('end', () => socket.end('bye'));
}

// ---- a minimal WebSocket server --------------------------------------------------------

function frame(opcode, payload) {
  const length = payload.length;
  const head = length < 126 ? Buffer.from([0x80 | opcode, length])
    : length < 65536 ? Buffer.from([0x80 | opcode, 126, length >> 8, length & 255])
      : Buffer.concat([Buffer.from([0x80 | opcode, 127]), (() => { const b = Buffer.alloc(8); b.writeBigUInt64BE(BigInt(length)); return b; })()]);
  return Buffer.concat([head, payload]);
}

function websocket(request, socket, open) {
  const key = request.headers['sec-websocket-key'];
  const offered = (request.headers['sec-websocket-protocol'] ?? '').split(',').map(s => s.trim()).filter(Boolean);
  const accept = createHash('sha1').update(`${key}258EAFA5-E914-47DA-95CA-C5AB0DC85B11`).digest('base64');
  socket.write(['HTTP/1.1 101 Switching Protocols', 'Upgrade: websocket', 'Connection: Upgrade',
    `Sec-WebSocket-Accept: ${accept}`, ...(offered.length ? [`Sec-WebSocket-Protocol: ${offered[0]}`] : []), '', ''].join('\r\n'));
  open.add(socket);
  socket.on('close', () => open.delete(socket));
  socket.on('error', () => undefined);
  const url = new URL(request.url, 'http://x');
  const send = (opcode, payload) => socket.writable && socket.write(frame(opcode, payload));
  if (request.headers['x-test']) send(1, Buffer.from(`header ${request.headers['x-test']}`));
  if (url.pathname === '/flood') {
    const n = Number(url.searchParams.get('n'));
    const size = Number(url.searchParams.get('size'));
    for (let i = 0; i < n; ++i) send(2, Buffer.alloc(size, i & 255));
  }
  let buffer = Buffer.alloc(0);
  let message = [];
  socket.on('data', data => {
    buffer = Buffer.concat([buffer, data]);
    for (;;) {
      if (buffer.length < 2) return;
      const fin = buffer[0] & 0x80;
      const opcode = buffer[0] & 0x0f;
      let length = buffer[1] & 0x7f;
      let at = 2;
      if (length === 126) { if (buffer.length < 4) return; length = buffer.readUInt16BE(2); at = 4; }
      else if (length === 127) { if (buffer.length < 10) return; length = Number(buffer.readBigUInt64BE(2)); at = 10; }
      if (buffer.length < at + 4 + length) return;
      const mask = buffer.subarray(at, at + 4);
      const payload = Buffer.from(buffer.subarray(at + 4, at + 4 + length));
      for (let i = 0; i < payload.length; ++i) payload[i] ^= mask[i & 3];
      buffer = buffer.subarray(at + 4 + length);
      if (opcode === 8) {
        // The client closed: answer with the same code and end. Counted as closed now; a
        // client may keep the TCP connection a while after the closing handshake.
        open.delete(socket);
        send(8, payload.subarray(0, 2));
        socket.end();
        return;
      }
      if (opcode === 9) { send(10, payload); continue; }
      if (opcode === 0 || opcode === 1 || opcode === 2) {
        if (opcode !== 0) message = [opcode];
        message.push(payload);
        if (!fin) continue;
        const [type, ...parts] = message;
        const whole = Buffer.concat(parts);
        if (url.pathname === '/close') {
          const close = Buffer.concat([Buffer.from([0x0f, 0xa1]), Buffer.from('bye')]);
          send(8, close);
          socket.end();
          return;
        }
        send(type, whole);
      }
    }
  });
}

/**
 * Starts the peers; returns their ports, the CA certificate and stop(). With { tls: false }
 * (the browsers, which have no TCP) only the WebSocket and stats server, and no openssl.
 */
export async function startServers({ tls: withTls = true } = {}) {
  if (!withTls) return startWebSocketOnly();
  const { key, cert, ca } = certificate();
  const open = { tcp: new Set(), ws: new Set() };
  const tcp = tcpServer({ allowHalfOpen: true }, socket => echo(socket, open.tcp));
  const tls = tlsServer({ key, cert, allowHalfOpen: true, ALPNProtocols: ['beamc-test', 'http/1.1'] }, socket => echo(socket, open.tcp));
  const starttls = tcpServer({ allowHalfOpen: true }, socket => {
    open.tcp.add(socket);
    socket.on('close', () => open.tcp.delete(socket));
    socket.on('error', () => undefined);
    let text = '';
    const onData = data => {
      text += data;
      if (!text.includes('STARTTLS\r\n')) return;
      socket.removeListener('data', onData);
      socket.write('GO\r\n', () => {
        const secure = new TLSSocket(socket, { isServer: true, key, cert });
        echo(secure, open.tcp);
      });
    };
    socket.on('data', onData);
  });
  // Answers STARTTLS with GO and then never starts TLS: an upgrade to it stays pending.
  const stall = tcpServer(socket => {
    open.tcp.add(socket);
    socket.on('close', () => open.tcp.delete(socket));
    socket.on('error', () => undefined);
    socket.once('data', () => socket.write('GO\r\n'));
  });
  const http = httpServer((request, response) => {
    response.setHeader('access-control-allow-origin', '*');
    response.end(JSON.stringify({ tcp: open.tcp.size, ws: open.ws.size }));
  });
  http.on('upgrade', (request, socket) => websocket(request, socket, open.ws));
  const ports = {
    tcp: await listen(tcp), tls: await listen(tls), starttls: await listen(starttls), http: await listen(http),
    stall: await listen(stall),
  };
  return {
    ...ports,
    // Refuses connections. Not a free port that was bound and released: a server started later,
    // here or in a suite that runs at the same time, can be given that one. No server that asks
    // for any free port is given port 1, and nothing listens on it.
    closed: 1,
    ca,
    async stop() {
      for (const set of Object.values(open)) for (const socket of set) socket.destroy();
      await Promise.all([tcp, tls, starttls, http, stall].map(server => new Promise(resolve => server.close(resolve))));
    },
  };
}

async function startWebSocketOnly() {
  const open = { tcp: new Set(), ws: new Set() };
  const http = httpServer((request, response) => {
    response.setHeader('access-control-allow-origin', '*');
    response.end(JSON.stringify({ tcp: 0, ws: open.ws.size }));
  });
  http.on('upgrade', (request, socket) => websocket(request, socket, open.ws));
  return {
    http: await listen(http),
    async stop() {
      for (const socket of open.ws) socket.destroy();
      await new Promise(resolve => http.close(resolve));
    },
  };
}
