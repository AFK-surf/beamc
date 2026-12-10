// beamc:ws/1, one WebSocket connection per port. The guest side is beamc_wasm_ws.
//
// guest -> host  01 CONNECT <<1, Flags:8, RecvWin:32, Url:str, Protocols:strs, Headers:kv>>
//                02 TEXT <<2, Data/binary>> . 03 BINARY <<3, Data/binary>> (the last or only
//                piece of a message) . 04 FRAGMENT <<4, Data/binary>> (a piece before it)
//                05 CLOSE <<5, Code:16, Reason/binary>> . 0F CREDIT <<16#0F, Bytes:32>>
// host -> guest  81 OPEN <<16#81, Protocol:str, Extensions:str>>
//                82 TEXT . 83 BINARY . 84 FRAGMENT, as above
//                85 CLOSED <<16#85, Code:16, Clean:8, Reason/binary>> (terminal)
//                8F CREDIT <<16#8F, Bytes:32>> . FF ERROR (terminal)
//
// Receiving has no backpressure on any platform: the host delivers within the guest's credit
// and buffers the rest up to maxBuffered, past which it closes with 1009 and sends ERROR
// enomem. Sending is granted credit as the socket drains. After CLOSE the guest sends no
// data; messages the peer sent before its close still arrive, then CLOSED.

import type { HostDriver, PortHandle } from '../reactor.js';
import { limitsOf } from '../internal.js';
import {
  FrameReader, FrameWriter, HostCredit, OP_CREDIT_TO_HOST, dataFrame, failPort, finishPort, frameCost,
} from '../protocol.js';
import { bindToPort, messageOf, reasonOf, serverRuntime, type NetPolicy } from './common.js';
import { checkWsHeaders, isToken, wsUrl } from './validate.js';

export const WS_CONNECT = 0x01;
export const WS_TEXT = 0x02;
export const WS_BINARY = 0x03;
export const WS_FRAGMENT = 0x04;
export const WS_CLOSE = 0x05;
export const WS_OPEN = 0x81;
export const WS_CLOSED = 0x85;
const TO_GUEST = 0x80;

export interface WsDriverOptions {
  /** Port names. Default ['beamc:ws/1']. */
  names?: readonly string[];
  /** Checked for every URL before connecting; a refusal ends the port with that reason. */
  policy?: NetPolicy;
  /** Received bytes buffered beyond the guest's credit before a 1009 close. Default 4 MiB. */
  maxBuffered?: number;
  /** Largest message the guest may send, in bytes. Default 16 MiB. */
  maxMessageBytes?: number;
}

/** What the driver needs of a connected socket. */
export interface WsConnection {
  readonly protocol: string;
  readonly extensions: string;
  send(data: string | Uint8Array): void;
  close(code: number, reason: string): void;
  /** Bytes queued for sending, or 0 where the platform does not say. */
  bufferedAmount(): number;
}

export interface WsEvents {
  message(data: string | ArrayBuffer): void;
  close(code: number, reason: string, clean: boolean): void;
}

export interface WsConnectOptions {
  /** Checked: wsUrl's canonical form, as the policy saw it. */
  url: URL;
  protocols: string[];
  /** Checked by checkWsHeaders. */
  headers: [string, string][];
  events: WsEvents;
  /** Aborts when the port closes: the transport gives up a handshake still running. */
  signal: AbortSignal;
}

/** A platform's way to open WebSocket connections. Reject with { reason } to pick the port's. */
export interface WsTransport {
  connect(o: WsConnectOptions): Promise<WsConnection>;
}

const utf8 = new TextEncoder();
const strictUtf8 = new TextDecoder('utf-8', { fatal: true });
const DEFAULT_MAX_BUFFERED = 4 * 1024 * 1024;
const DEFAULT_MAX_MESSAGE = 16 * 1024 * 1024;
// While sending is ahead of the socket, look again this often.
const DRAIN_POLL_MS = 10;

/**
 * The WebSocket constructor's transport (Web, Node, Bun). Handshake headers go as the
 * `headers` option where the constructor takes one (Node and Bun); browsers cannot send any,
 * so there a connection with headers is enotsup.
 */
export function standardWs(Ctor: typeof WebSocket = globalThis.WebSocket): WsTransport {
  const headersAllowed = serverRuntime();
  return {
    connect({ url, protocols, headers, events, signal }) {
      if (headers.length && !headersAllowed) {
        return Promise.reject(Object.assign(new Error('browsers cannot send WebSocket handshake headers'), { reason: 'enotsup' }));
      }
      return new Promise((resolve, reject) => {
        if (signal.aborted) {
          reject(signal.reason);
          return;
        }
        const socket = headers.length
          ? new (Ctor as unknown as new (u: string, o: object) => WebSocket)(url.href, { protocols, headers: Object.fromEntries(headers) })
          : new Ctor(url.href, protocols);
        socket.binaryType = 'arraybuffer';
        let opened = false;
        // The port closing during the handshake gives it up (README, WebSocket).
        const onAbort = () => {
          socket.close();
          reject(signal.reason);
        };
        signal.addEventListener('abort', onAbort, { once: true });
        socket.onopen = () => {
          opened = true;
          signal.removeEventListener('abort', onAbort);
          resolve({
            protocol: socket.protocol,
            extensions: socket.extensions,
            send: data => socket.send(data as string | ArrayBuffer),
            close: (code, reason) => socket.close(code, reason),
            bufferedAmount: () => socket.bufferedAmount,
          });
        };
        socket.onmessage = event => events.message(event.data as string | ArrayBuffer);
        socket.onclose = event => {
          if (opened) {
            events.close(event.code, event.reason, event.wasClean);
            return;
          }
          signal.removeEventListener('abort', onAbort);
          reject(Object.assign(new Error(`the WebSocket handshake failed (${event.code})`), { reason: 'econnrefused' }));
        };
      });
    },
  };
}

interface Session {
  started: boolean;
  conn: WsConnection | undefined;
  /** Received data awaiting the guest's credit: [op, bytes] pieces. */
  queue: Array<[number, Uint8Array]>;
  queued: number;
  credit: HostCredit;
  /** The peer's close, delivered once the queue drains. */
  closed: [number, string, boolean] | undefined;
  /** The guest sent CLOSE: no more data from it. */
  closing: boolean;
  /** Pieces of the message the guest is sending. */
  assembling: Uint8Array[];
  assembled: number;
  /** Guest bytes received since the last grant. */
  owed: number;
  drainTimer: ReturnType<typeof setTimeout> | undefined;
}

/**
 * Closes without throwing. Browsers and Node let a client send only 1000 and 3000-4999, so
 * an overflow's 1009 goes as 4009 there (the reason says why); Workers send 1009 itself.
 */
function safeClose(conn: WsConnection | undefined, code: number, reason: string) {
  try {
    conn?.close(code, reason);
  } catch {
    try {
      conn?.close(code === 1009 ? 4009 : 1000, reason);
    } catch {
      // Already closing.
    }
  }
}

function validCloseCode(code: number): boolean {
  return code === 1000 || (code >= 3000 && code <= 4999);
}

/**
 * The ws driver, over the platform's transport (platformWs from @beamc/wasm/platform:
 * standardWs() on the Web, Node and Bun, workersWs() on Workers). Without one, every open is
 * refused with enotsup.
 */
export function wsDriver(transport?: WsTransport, options: WsDriverOptions = {}): HostDriver<any> {
  const maxBuffered = options.maxBuffered ?? DEFAULT_MAX_BUFFERED;
  const maxMessage = options.maxMessageBytes ?? DEFAULT_MAX_MESSAGE;
  const sessions = new WeakMap<PortHandle<any>, Session>();

  /** Moves received data to the guest as far as its credit goes; then the peer's close. */
  function flush(port: PortHandle<any>, session: Session) {
    const maxChunk = limitsOf(port).maxFrameBytes - 1;
    while (session.queue.length && port.isOpen) {
      const piece = session.queue[0]!;
      const [op, bytes] = piece;
      const n = session.credit.fit(bytes.length, maxChunk);
      if (n === undefined) break;
      const last = n === bytes.length;
      // A piece that is not the end of its message goes as FRAGMENT.
      if (!port.deliver(dataFrame(last ? op : TO_GUEST | WS_FRAGMENT, bytes.subarray(0, n)))) return;
      // Each frame costs frameCost: an empty message too, so the peer cannot pass any number
      // of them to the guest, or queue them here, for free.
      session.credit.spend(n);
      session.queued -= frameCost(n);
      if (last) session.queue.shift();
      else piece[1] = bytes.subarray(n);
    }
    if (!session.queue.length && session.closed && port.isOpen) {
      const [code, reason, clean] = session.closed;
      finishPort(port, new FrameWriter().u8(WS_CLOSED).u16(code).u8(clean ? 1 : 0).rest(utf8.encode(reason)).finish());
    }
  }

  function received(port: PortHandle<any>, session: Session, data: string | ArrayBuffer) {
    if (!port.isOpen) return;
    const text = typeof data === 'string';
    const bytes = text ? utf8.encode(data) : new Uint8Array(data);
    session.queue.push([TO_GUEST | (text ? WS_TEXT : WS_BINARY), bytes]);
    session.queued += frameCost(bytes.length);
    if (session.queued - session.credit.left > maxBuffered) {
      safeClose(session.conn, 1009, 'the guest reads too slowly');
      failPort(port, 'enomem', `more than ${maxBuffered} received bytes beyond the guest's credit`);
      return;
    }
    flush(port, session);
  }

  /** Grants the guest what it sent, once the socket's queue is below the window. */
  function regrant(port: PortHandle<any>, session: Session) {
    if (session.drainTimer !== undefined || !port.isOpen || !session.owed) return;
    const window = limitsOf(port).window;
    if ((session.conn?.bufferedAmount() ?? 0) <= window) {
      const owed = session.owed;
      session.owed = 0;
      port.credit.grant(owed);
      return;
    }
    session.drainTimer = setTimeout(() => {
      session.drainTimer = undefined;
      regrant(port, session);
    }, DRAIN_POLL_MS);
  }

  async function connect(port: PortHandle<any>, session: Session, frame: FrameReader, window: number) {
    const url = wsUrl(frame.str());
    const protocols = frame.strs();
    const headers = checkWsHeaders(frame.kv());
    if (!url) return failPort(port, 'badarg', 'not a ws:// or wss:// URL the host accepts');
    if (!headers || !protocols.every(isToken)) return failPort(port, 'badarg', 'invalid subprotocol or header');
    const verdict = options.policy?.({ kind: 'ws', url: url.href }) ?? true;
    if (verdict !== true) return failPort(port, verdict, `the host policy refused ${url.href}`);
    // The port keeps its place in maxOpenPorts until the connection has closed, or the
    // handshake failed or was given up.
    const release = port.hold();
    const events: WsEvents = {
      message: data => received(port, session, data),
      close: (code, reason, clean) => {
        release();
        session.closed = [code, reason, clean];
        flush(port, session);
      },
    };
    let conn: WsConnection;
    try {
      conn = await transport!.connect({ url, protocols, headers, events, signal: port.signal });
    } catch (error) {
      release();
      throw error;
    }
    const bound = bindToPort(port, () => {
      clearTimeout(session.drainTimer);
      session.drainTimer = undefined;
      safeClose(conn, 1000, 'the guest went away');
    });
    if (!bound) return;
    session.conn = conn;
    if (!port.deliver(new FrameWriter().u8(WS_OPEN).str(conn.protocol).str(conn.extensions).finish())) return;
    port.credit.grant(limitsOf(port).window);
    session.credit.add(window);
    flush(port, session);
  }

  function send(port: PortHandle<any>, session: Session, op: number, data: Uint8Array) {
    const conn = session.conn;
    if (!conn || session.closing) return failPort(port, 'badarg', 'data on a WebSocket that is not open');
    session.owed += frameCost(data.length);
    session.assembled += data.length;
    if (session.assembled > maxMessage) {
      safeClose(conn, 1009, 'message too large');
      failPort(port, 'enomem', `a message over ${maxMessage} bytes`);
      return;
    }
    session.assembling.push(data);
    if (op === WS_FRAGMENT) {
      // Grant the piece back: a message larger than the window would wait for credit
      // forever. Memory stays bounded by maxMessageBytes.
      regrant(port, session);
      return;
    }
    const whole = new Uint8Array(session.assembled);
    let at = 0;
    for (const piece of session.assembling) {
      whole.set(piece, at);
      at += piece.length;
    }
    session.assembling = [];
    session.assembled = 0;
    if (op === WS_TEXT) {
      let text: string;
      try {
        text = strictUtf8.decode(whole);
      } catch {
        safeClose(conn, 1007, 'invalid UTF-8');
        failPort(port, 'badarg', 'a text message that is not UTF-8');
        return;
      }
      conn.send(text);
    } else {
      conn.send(whole);
    }
    regrant(port, session);
  }

  return {
    names: options.names ?? ['beamc:ws/1'],
    dataOps: [WS_TEXT, WS_BINARY, WS_FRAGMENT],
    admit() {
      return transport ? true : 'enotsup';
    },
    open(port) {
      sessions.set(port, {
        started: false, conn: undefined, queue: [], queued: 0, credit: new HostCredit(), closed: undefined, closing: false,
        assembling: [], assembled: 0, owed: 0, drainTimer: undefined,
      });
    },
    command(port, payload) {
      const session = sessions.get(port)!;
      const frame = new FrameReader(payload);
      const op = frame.u8();
      if (op === OP_CREDIT_TO_HOST) {
        session.credit.add(frame.u32());
        flush(port, session);
      } else if (op === WS_CONNECT && !session.started) {
        session.started = true;
        frame.u8();
        const window = frame.u32();
        connect(port, session, frame, window).catch(error => {
          if (port.isOpen) failPort(port, reasonOf(error), messageOf(error));
        });
      } else if (op === WS_TEXT || op === WS_BINARY || op === WS_FRAGMENT) {
        send(port, session, op, frame.rest());
      } else if (op === WS_CLOSE && session.started && !session.conn && !session.closing) {
        // Closed before OPEN: the handshake is abandoned (the port's end aborts it) and the
        // port ends as closed, not as an error.
        session.closing = true;
        const code = frame.u16();
        finishPort(port, new FrameWriter().u8(WS_CLOSED).u16(code).u8(0).finish());
      } else if (op === WS_CLOSE && session.conn && !session.closing) {
        const code = frame.u16();
        const reason = frame.rest();
        let text: string;
        try {
          text = strictUtf8.decode(reason);
        } catch {
          text = '';
        }
        if (!validCloseCode(code) || reason.length > 123 || (reason.length && !text)) {
          failPort(port, 'badarg', 'invalid WebSocket close code or reason');
          return;
        }
        session.closing = true;
        safeClose(session.conn, code, text);
      } else {
        failPort(port, 'badarg', `frame ${op} on this WebSocket`);
      }
    },
  };
}
