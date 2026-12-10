// beamc:tcp/1, one TCP (or TLS) connection per port. The guest side is beamc_wasm_tcp.
//
// guest -> host  01 CONNECT <<1, Tls:8, RecvWin:32, Port:16, Host:str, ServerName:str, Alpn:strs>>
//                  Tls 0 plain, 1 TLS, 2 plain until STARTTLS
//                02 DATA <<2, Data/binary>> within the host's credit . 03 SHUTDOWN <<3>> (no
//                more data from the guest) . 04 STARTTLS <<4>> . 05 READ <<5>> (before
//                STARTTLS only: read the socket once) . 0F CREDIT <<16#0F, Bytes:32>>
// host -> guest  81 CONNECTED <<16#81, Remote:str, Alpn:str>>
//                82 DATA <<16#82, Data/binary>> within the guest's credit . 83 EOF (the peer
//                sends no more; not terminal) . 84 TLS_READY . 85 CLOSED (terminal, both
//                directions ended) . 86 READ_DONE (what a READ read is delivered) . 8F CREDIT
//                . FF ERROR (terminal)
//
// Credit counts data bytes in both directions. The host reads the socket only while the
// guest has credit, and grants the guest the bytes it sent once they are written. After
// SHUTDOWN the host still delivers the peer's data; after EOF the guest may still send.
// Between STARTTLS and TLS_READY the guest sends no data; credit carries over the upgrade.
// On a tls=starttls connection the host reads the socket before the upgrade only for a
// READ, once each, and says READ_DONE when that read is delivered: no read is outstanding
// when the guest upgrades (Workers' startTls() needs the plaintext reader released), and no
// plaintext read ahead of the upgrade can pass for data from inside TLS.

import type { HostDriver, PortHandle } from '../reactor.js';
import { limitsOf } from '../internal.js';
import {
  FrameReader, FrameWriter, HostCredit, OP_CREDIT_TO_HOST, dataFrame, failPort, finishPort, frameCost,
} from '../protocol.js';
import { bindToPort, messageOf, reasonOf, type NetPolicy } from './common.js';
import { canonicalHost, isAlpn, isPort } from './validate.js';

export const TCP_CONNECT = 0x01;
export const TCP_DATA = 0x02;
export const TCP_SHUTDOWN = 0x03;
export const TCP_STARTTLS = 0x04;
export const TCP_READ = 0x05;
export const TCP_CONNECTED = 0x81;
export const TCP_DATA_IN = 0x82;
export const TCP_EOF = 0x83;
export const TCP_TLS_READY = 0x84;
export const TCP_CLOSED = 0x85;
export const TCP_READ_DONE = 0x86;

export type TlsMode = 'off' | 'on' | 'starttls';

export interface TcpConnectOptions {
  host: string;
  port: number;
  tls: TlsMode;
  serverName?: string;
  alpn?: readonly string[];
  signal: AbortSignal;
  /**
   * Called with every address a host name resolves to, before connecting, where the
   * transport resolves names itself (Node, Bun). False refuses the connection with eacces.
   */
  allowAddress?(address: string): boolean;
}

export interface TcpSocket {
  readonly readable: ReadableStream<Uint8Array>;
  readonly writable: WritableStream<Uint8Array>;
  /** The peer's address, as the transport reports it. */
  readonly remote: string;
  /** The ALPN protocol TLS negotiated, or ''. */
  readonly alpn?: string;
  /** Upgrades a connection opened with tls 'starttls'. The old streams must be unlocked. */
  startTls?(serverName?: string): Promise<TcpSocket>;
  close(): Promise<void>;
}

export interface TcpTransport {
  connect(o: TcpConnectOptions): Promise<TcpSocket>;
}

export interface TcpDriverOptions {
  /** Port names. Default ['beamc:tcp/1']. */
  names?: readonly string[];
  /** Checked for the host and port, for every resolved address the transport reports, and for the STARTTLS server name. */
  policy?: NetPolicy;
}

const MAX_ALPN = 16;
const TLS_MODES: TlsMode[] = ['off', 'on', 'starttls'];

interface Connection {
  started: boolean;
  socket: TcpSocket | undefined;
  reader: ReadableStreamDefaultReader<Uint8Array> | undefined;
  writer: WritableStreamDefaultWriter<Uint8Array> | undefined;
  tls: TlsMode;
  serverName: string;
  host: string;
  port: number;
  /** Bytes the guest may still receive. */
  credit: HostCredit;
  wake: (() => void) | undefined;
  /** Received bytes not delivered yet for lack of credit. */
  pending: Uint8Array;
  readDone: boolean;
  writeDone: boolean;
  /** Reading is paused for a STARTTLS upgrade. */
  upgrading: boolean;
  /** Before a STARTTLS upgrade: the socket is read only for a READ (header above). */
  pull: boolean;
  /** A READ whose read is not delivered yet. */
  readRequested: boolean;
  /** Guest writes in order. */
  writes: Promise<void>;
  /** A STARTTLS upgrade in progress, or a settled promise. */
  upgrade: Promise<unknown>;
}


/**
 * The tcp driver. Without a transport (browsers) every open is refused with enotsup during
 * open_port.
 */
export function tcpDriver(transport?: TcpTransport, options: TcpDriverOptions = {}): HostDriver<any> {
  const connections = new WeakMap<PortHandle<any>, Connection>();
  const policy = options.policy;

  function finishIfDone(port: PortHandle<any>, c: Connection) {
    if (c.readDone && c.writeDone && port.isOpen) {
      finishPort(port, Uint8Array.of(TCP_CLOSED));
      c.socket?.close().catch(() => undefined);
    }
  }

  async function readLoop(port: PortHandle<any>, c: Connection) {
    const maxChunk = limitsOf(port).maxFrameBytes - 1;
    for (;;) {
      if (!port.isOpen || c.readDone) return;
      // fit(0) is 0 while there is credit: then reading is allowed, as one frame would fit.
      const n = c.upgrading ? undefined : c.credit.fit(c.pending.length, maxChunk);
      if (n === undefined || (c.pending.length === 0 && c.pull && !c.readRequested)) {
        await wait(c);
        continue;
      }
      if (c.pending.length > 0) {
        if (!port.deliver(dataFrame(TCP_DATA_IN, c.pending.subarray(0, n)))) return;
        c.credit.spend(n);
        c.pending = c.pending.subarray(n);
        if (c.pending.length === 0 && c.pull) readDelivered(port, c);
        continue;
      }
      const reader = c.reader!;
      const next = await reader.read();
      if (!port.isOpen) return;
      if (next.done) {
        c.readDone = true;
        c.readRequested = false;
        if (port.deliver(Uint8Array.of(TCP_EOF))) finishIfDone(port, c);
        return;
      }
      c.pending = next.value;
      if (c.pending.length === 0 && c.pull) readDelivered(port, c);
    }
  }

  /** The read a READ asked for is delivered: one read per READ. */
  function readDelivered(port: PortHandle<any>, c: Connection) {
    c.readRequested = false;
    port.deliver(Uint8Array.of(TCP_READ_DONE));
  }

  function wait(c: Connection): Promise<void> {
    return new Promise<void>(resolve => {
      c.wake = resolve;
    });
  }

  function resume(c: Connection) {
    const wake = c.wake;
    c.wake = undefined;
    wake?.();
  }

  function check(req: { host: string; port: number }): true | string {
    return policy?.({ kind: 'tcp', host: req.host, port: req.port }) ?? true;
  }

  async function connect(port: PortHandle<any>, c: Connection, frame: FrameReader) {
    const tls = TLS_MODES[frame.u8()];
    c.credit.add(frame.u32());
    const target = frame.u16();
    // Policies see, and the transport connects to, the canonical forms (validate.ts).
    const host = canonicalHost(frame.str());
    const nameText = frame.str();
    const serverName = nameText === '' ? '' : canonicalHost(nameText);
    const alpn = frame.strs();
    if (!tls || !isPort(target) || host === undefined || serverName === undefined || serverName.includes(':')
      || alpn.length > MAX_ALPN || !alpn.every(isAlpn)) {
      return failPort(port, 'badarg', 'invalid tcp connect parameters');
    }
    const verdict = check({ host, port: target });
    if (verdict !== true) return failPort(port, verdict, `the host policy refused ${host}:${target}`);
    if (tls === 'on' && serverName !== '') {
      const named = check({ host: serverName, port: target });
      if (named !== true) return failPort(port, named, `the host policy refused ${serverName}`);
    }
    Object.assign(c, { tls, serverName, host, port: target, pull: tls === 'starttls' });
    // The port keeps its place in maxOpenPorts until the socket is really closed.
    const release = port.hold();
    let socket: TcpSocket;
    try {
      socket = await transport!.connect({
        host, port: target, tls, serverName: serverName || undefined, alpn, signal: port.signal,
        allowAddress: address => check({ host: canonicalHost(address) ?? address, port: target }) === true,
      });
    } catch (error) {
      release();
      throw error;
    }
    attach(c, socket);
    // Closes at once if the port closed while connecting. An upgrade in progress has its own
    // socket: the place is released once both settled (on workerd, a socket in the middle of
    // its TLS handshake does not, until the request ends).
    const bound = bindToPort(port, () => {
      resume(c);
      const closing = c.socket!.close();
      Promise.allSettled([closing, c.upgrade]).then(release);
    });
    if (!bound) return;
    if (!port.deliver(new FrameWriter().u8(TCP_CONNECTED).str(socket.remote).str(socket.alpn ?? '').finish())) return;
    port.credit.grant(limitsOf(port).window);
    readLoop(port, c).catch(error => {
      if (port.isOpen) failPort(port, reasonOf(error) === 'eio' ? 'econnreset' : reasonOf(error), messageOf(error));
    });
  }

  function attach(c: Connection, socket: TcpSocket) {
    c.socket = socket;
    c.reader = socket.readable.getReader();
    c.writer = socket.writable.getWriter();
  }

  async function startTls(port: PortHandle<any>, c: Connection) {
    // Plaintext still undelivered, or a read the guest asked for: upgrading now would leave
    // a read outstanding, or let plaintext pass for data from inside TLS.
    if (c.readRequested || c.pending.length > 0) {
      return failPort(port, 'badarg', 'plaintext is unread at STARTTLS');
    }
    const name = c.serverName || c.host;
    const verdict = check({ host: name, port: c.port });
    if (verdict !== true) return failPort(port, verdict, `the host policy refused ${name}`);
    c.upgrading = true;
    c.tls = 'on';
    // Release the plaintext streams: no read is outstanding (READ, above).
    await c.writes;
    if (!port.isOpen) return;
    c.reader!.releaseLock();
    c.writer!.releaseLock();
    let upgraded: TcpSocket;
    try {
      upgraded = await c.socket!.startTls!(c.serverName || undefined);
    } catch (error) {
      if (port.isOpen) failPort(port, reasonOf(error), messageOf(error));
      return;
    }
    // The port closed during the upgrade: its abort already closed the plaintext socket, and
    // nothing else holds this one.
    if (!port.isOpen) {
      await upgraded.close().catch(() => undefined);
      return;
    }
    attach(c, upgraded);
    c.upgrading = false;
    c.pull = false;
    if (!port.deliver(Uint8Array.of(TCP_TLS_READY))) return;
    resume(c);
  }

  return {
    names: options.names ?? ['beamc:tcp/1'],
    dataOps: [TCP_DATA],
    admit() {
      return transport ? true : 'enotsup';
    },
    open(port) {
      connections.set(port, {
        started: false, socket: undefined, reader: undefined, writer: undefined, tls: 'off', serverName: '', host: '',
        port: 0, credit: new HostCredit(), wake: undefined, pending: new Uint8Array(), readDone: false, writeDone: false,
        upgrading: false, pull: false, readRequested: false, writes: Promise.resolve(), upgrade: Promise.resolve(),
      });
    },
    command(port, payload) {
      const c = connections.get(port)!;
      const frame = new FrameReader(payload);
      const op = frame.u8();
      const fail = (error: unknown) => {
        if (port.isOpen) failPort(port, reasonOf(error), messageOf(error));
      };
      // A frame the state does not allow is the guest breaking the protocol: badarg.
      const refuse = (what: string) => {
        failPort(port, 'badarg', `${what} on this tcp connection`);
      };
      if (op === OP_CREDIT_TO_HOST) {
        c.credit.add(frame.u32());
        resume(c);
      } else if (op === TCP_READ) {
        if (!c.pull || c.readRequested || c.upgrading || !c.socket) return refuse('READ');
        c.readRequested = true;
        resume(c);
      } else if (op === TCP_CONNECT && !c.started) {
        c.started = true;
        connect(port, c, frame).catch(fail);
      } else if (op === TCP_DATA && c.writer && !c.writeDone && !c.upgrading) {
        const data = frame.rest();
        const writer = c.writer;
        c.writes = c.writes.then(() => writer.write(data)).then(() => {
          if (port.isOpen) port.credit.grant(frameCost(data.length));
        });
        c.writes.catch(fail);
      } else if (op === TCP_SHUTDOWN && c.writer && !c.writeDone && !c.upgrading) {
        c.writeDone = true;
        const writer = c.writer;
        c.writes = c.writes.then(() => writer.close()).then(() => finishIfDone(port, c));
        c.writes.catch(fail);
      } else if (op === TCP_STARTTLS && c.socket?.startTls && c.tls === 'starttls' && !c.upgrading && !c.writeDone) {
        c.upgrade = startTls(port, c).catch(fail);
      } else {
        refuse(`frame ${op}`);
      }
    },
  };
}
