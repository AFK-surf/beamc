// The TCP transport on node:net and node:tls, shared by the node and bun entries.

import { lookup as dnsLookup } from 'node:dns';
import { connect as netConnect, isIP, type Socket } from 'node:net';
import { connect as tlsConnect, type ConnectionOptions, type TLSSocket } from 'node:tls';
import type { TcpConnectOptions, TcpSocket, TcpTransport } from '../net/tcp.js';

export interface NodeTcpOptions {
  /** Extra TLS options, such as `ca` for a private CA. Names and ALPN come from the guest. */
  tls?: Omit<ConnectionOptions, 'host' | 'port' | 'servername' | 'ALPNProtocols' | 'socket'>;
}

// Read this many bytes ahead of the guest at most: the stream pauses the socket beyond it.
const READ_AHEAD = 65536;

/** Node's socket as Web streams, with byte-counted backpressure both ways. */
function wrap(socket: Socket | TLSSocket, alpn: string): { socket: TcpSocket; detach(): number } {
  let stopped = false;
  let queue: ReadableStreamDefaultController<Uint8Array> | undefined;
  const readable = new ReadableStream<Uint8Array>({
    start(controller) {
      queue = controller;
      socket.pause();
      socket.on('data', (chunk: Uint8Array) => {
        if (stopped) return;
        controller.enqueue(new Uint8Array(chunk.buffer, chunk.byteOffset, chunk.byteLength));
        if ((controller.desiredSize ?? 0) <= 0) socket.pause();
      });
      socket.on('end', () => {
        if (!stopped) controller.close();
      });
      socket.on('error', (error: Error) => {
        if (!stopped) controller.error(error);
      });
    },
    pull() {
      if (!stopped) socket.resume();
    },
    cancel() {
      stopped = true;
      socket.destroy();
    },
  }, { highWaterMark: READ_AHEAD, size: chunk => chunk.byteLength });
  const writable = new WritableStream<Uint8Array>({
    write(chunk) {
      return new Promise<void>((resolve, reject) => {
        const done = (error?: Error | null) => (error ? reject(error) : undefined);
        if (socket.write(chunk, done)) resolve();
        else socket.once('drain', resolve);
      });
    },
    close() {
      return new Promise<void>(resolve => {
        socket.end(resolve);
      });
    },
    abort() {
      socket.destroy();
    },
  });
  return {
    socket: {
      readable,
      writable,
      remote: `${socket.remoteAddress ?? ''}:${socket.remotePort ?? ''}`,
      alpn,
      close: async () => {
        stopped = true;
        socket.destroy();
      },
    },
    // Hands the socket over to an upgrade: the plaintext stream stops consuming it. Returns the
    // plaintext bytes read ahead and not taken (in the stream or the socket's buffer).
    detach() {
      stopped = true;
      socket.removeAllListeners('data');
      socket.removeAllListeners('end');
      socket.removeAllListeners('error');
      // Kept: an error of the raw socket after the upgrade must not become an uncaught one.
      socket.on('error', () => undefined);
      socket.pause();
      return READ_AHEAD - (queue?.desiredSize ?? READ_AHEAD) + (socket.readableLength ?? 0);
    },
  };
}

function waitFor(socket: Socket | TLSSocket, event: 'connect' | 'secureConnect', signal: AbortSignal): Promise<void> {
  return new Promise((resolve, reject) => {
    const onAbort = () => {
      socket.destroy();
      reject(signal.reason);
    };
    if (signal.aborted) return onAbort();
    signal.addEventListener('abort', onAbort, { once: true });
    socket.once(event, () => {
      signal.removeEventListener('abort', onAbort);
      resolve();
    });
    socket.once('error', error => {
      signal.removeEventListener('abort', onAbort);
      socket.destroy();
      reject(error);
    });
  });
}

/**
 * A lookup that refuses names resolving to an address the policy refuses, before any
 * connection is made: the address checked is the one connected to, which closes the DNS
 * rebinding window.
 */
type LookupCallback = (error: Error | null, address: string | { address: string; family: number }[], family?: number) => void;

function checkedLookup(allow: ((address: string) => boolean) | undefined) {
  return (hostname: string, options: object, callback: LookupCallback) => {
    dnsLookup(hostname, options, (error: Error | null, address: string | { address: string; family: number }[], family?: number) => {
      if (error) return callback(error, address, family);
      const all = Array.isArray(address) ? address.map(entry => entry.address) : [address];
      if (allow && !all.every(allow)) {
        return callback(Object.assign(new Error(`the host policy refused an address of ${hostname}`), { reason: 'eacces' }), address, family);
      }
      callback(null, address, family);
    });
  };
}

export function nodeTcp(options: NodeTcpOptions = {}): TcpTransport {
  return {
    async connect(o: TcpConnectOptions): Promise<TcpSocket> {
      if (isIP(o.host) && o.allowAddress && !o.allowAddress(o.host)) {
        throw Object.assign(new Error(`the host policy refused ${o.host}`), { reason: 'eacces' });
      }
      const lookup = checkedLookup(o.allowAddress);
      const servername = o.serverName ?? (isIP(o.host) ? undefined : o.host);
      const alpn = o.alpn?.length ? [...o.alpn] : undefined;
      if (o.tls === 'on') {
        const secure = tlsConnect({
          ...options.tls, host: o.host, port: o.port, servername, lookup, ALPNProtocols: alpn, allowHalfOpen: true,
        });
        await waitFor(secure, 'secureConnect', o.signal);
        return wrap(secure, typeof secure.alpnProtocol === 'string' ? secure.alpnProtocol : '').socket;
      }
      const raw = netConnect({ host: o.host, port: o.port, lookup, allowHalfOpen: true });
      await waitFor(raw, 'connect', o.signal);
      const plain = wrap(raw, '');
      if (o.tls !== 'starttls') return plain.socket;
      return {
        ...plain.socket,
        async startTls(serverName?: string): Promise<TcpSocket> {
          // Plaintext the peer sent after its answer to STARTTLS would be lost, or pass for data
          // from inside TLS: the upgrade fails instead.
          if (plain.detach() > 0) {
            raw.destroy();
            throw new Error('plaintext arrived before the TLS upgrade');
          }
          const secure = tlsConnect({
            ...options.tls, socket: raw, servername: serverName ?? servername, ALPNProtocols: alpn, allowHalfOpen: true,
          });
          await waitFor(secure, 'secureConnect', o.signal);
          return wrap(secure, typeof secure.alpnProtocol === 'string' ? secure.alpnProtocol : '').socket;
        },
      };
    },
  };
}
