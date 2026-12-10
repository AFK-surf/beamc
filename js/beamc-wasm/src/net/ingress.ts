// beamc:ingress/1, inbound requests. A guest acceptor opens a port and sends ACCEPT: the port
// is a slot. handle() gives the next request to a free slot of its listener, waiting for one
// if none is free. The port term is the request's id: one port, one exchange. The guest side
// is beamc_wasm_ingress.
//
// guest -> host  01 ACCEPT <<1, RecvWin:32, Listener:str>>
//                02 RESPONSE <<2, Flags:8, Status:16, Headers:kv, Body/binary>>
//                  Flags bit 0 STREAM: the body follows as 03 BODY frames within the host's
//                  credit, then 05 END.
//                03 BODY <<3, Data/binary>> . 05 END <<5>> . 0F CREDIT <<16#0F, Bytes:32>>
// host -> guest  81 REQUEST <<16#81, Flags:8, Method:str, Url:str, Headers:kv, Body/binary>>
//                  Flags bit 0 STREAM: the body follows as 82 BODY frames within the guest's
//                  credit, then 83 END.
//                8F CREDIT <<16#8F, Bytes:32>> as the client reads a streamed response
//
// The host ends the port normally after the response. When the client disconnects or
// cancels the response body, the host ends it with econnreset, which ends a handler that
// owns the port and does not trap exits. No frame is sent for that.

import type { HostDriver, PortHandle } from '../reactor.js';
import {
  dataFrame, FrameReader, FrameWriter, HostCredit, OP_CREDIT_TO_HOST, failPort, pumpToGuest,
  streamFromGuest,
} from '../protocol.js';
import { portEndOf } from '../abi.js';
import { limitsOf } from '../internal.js';
import { headerPairs, headersFrom, messageOf, nullBodyStatus } from './common.js';

export const INGRESS_ACCEPT = 0x01;
export const INGRESS_RESPONSE = 0x02;
export const INGRESS_BODY = 0x03;
export const INGRESS_END = 0x05;
export const INGRESS_REQUEST = 0x81;
export const INGRESS_REQUEST_BODY = 0x82;
export const INGRESS_REQUEST_END = 0x83;
export const INGRESS_STREAM = 1;

export interface IngressOptions {
  /** Port names. Default ['beamc:ingress/1']. */
  names?: readonly string[];
  /** Requests waiting for a free slot, across listeners; beyond it handle() answers 503. Default 1024. */
  maxPending?: number;
  /** How long a request waits for a slot before a 503. Default 30,000 ms. */
  acceptTimeoutMs?: number;
}

export interface IngressDriver extends HostDriver<any> {
  /** Passes the request to a guest acceptor of `listener` (default 'default'). */
  handle(request: Request, listener?: string): Promise<Response>;
  /**
   * The VM ended: answers every waiting request and every later one with 503 (and
   * retry-after) at once. Call it from `reactor.exited.finally(...)`; handleRequest and
   * BeamDurableObject do. A request whose handler had not answered yet when the VM ended gets
   * the same 503; one whose response had started can only be cut off.
   */
  close(reason?: string): void;
}

interface Slot {
  port: PortHandle<any>;
  listener: string;
}

interface Exchange {
  respond: ((response: Response) => void) | undefined;
  /** What the guest granted for the request body; the pump spends it. */
  credit: HostCredit;
  download: ReturnType<typeof streamFromGuest> | undefined;
}

interface Waiter {
  request: Request;
  respond: (response: Response) => void;
  timer: ReturnType<typeof setTimeout>;
}

const plain = (status: number, text: string) =>
  new Response(text, { status, headers: { 'content-type': 'text/plain; charset=utf-8' } });

export function ingressDriver(options: IngressOptions = {}): IngressDriver {
  const maxPending = options.maxPending ?? 1024;
  const acceptTimeoutMs = options.acceptTimeoutMs ?? 30000;
  const free = new Map<string, Slot[]>();
  const waiting = new Map<string, Waiter[]>();
  const exchanges = new WeakMap<PortHandle<any>, Exchange>();
  let pending = 0;
  let closed: string | undefined;
  // Unavailable for now: the guest has no acceptor, or its VM ended and a new one may serve.
  const unavailable = (text: string) => new Response(text, {
    status: 503, headers: { 'content-type': 'text/plain; charset=utf-8', 'retry-after': '1' },
  });

  function dispatch(slot: Slot, request: Request, respond: (response: Response) => void) {
    const { port } = slot;
    const stream = request.body !== null;
    const head = new FrameWriter().u8(INGRESS_REQUEST).u8(stream ? INGRESS_STREAM : 0)
      .str(request.method).str(request.url).kv(headerPairs(request.headers)).finish();
    if (head.length > limitsOf(port).maxFrameBytes) {
      respond(plain(431, 'the request head does not fit one frame'));
      // The slot stays free for the next request.
      offer(slot);
      return;
    }
    const exchange = exchanges.get(port)!;
    let settled = false;
    exchange.respond = response => {
      if (settled) return;
      settled = true;
      exchange.respond = undefined;
      respond(response);
    };
    // The port ended before a response: why decides the status. The VM ended (exit, trap or
    // disposal): unavailable for now (503). The guest closed it, the handler crashed, or the
    // host ended it (a client that went away reads nothing): the handler's failure (502).
    port.signal.addEventListener('abort', () => {
      if (!exchange.respond) return;
      exchange.respond(portEndOf(port.signal.reason)?.by === 'vm'
        ? unavailable('the guest VM ended before answering')
        : plain(502, 'the guest handler ended without a response'));
    }, { once: true });
    // A client that goes away ends the exchange at once.
    request.signal?.addEventListener('abort', () => port.exit('econnreset'), { once: true });
    if (!port.deliver(head)) return;
    if (!request.body) return;
    const pump = pumpToGuest(
      port,
      request.body,
      chunk => dataFrame(INGRESS_REQUEST_BODY, chunk),
      () => Uint8Array.of(INGRESS_REQUEST_END),
      exchange.credit,
    );
    // An upload that fails is a client that went away.
    pump.done.catch(() => port.exit('econnreset'));
  }

  /** A free slot serves the longest-waiting request of its listener, or waits for one. */
  function offer(slot: Slot) {
    if (closed !== undefined || !slot.port.isOpen) return;
    const waiter = waiting.get(slot.listener)?.shift();
    if (waiter) {
      --pending;
      clearTimeout(waiter.timer);
      dispatch(slot, waiter.request, waiter.respond);
      return;
    }
    let slots = free.get(slot.listener);
    if (!slots) free.set(slot.listener, (slots = []));
    slots.push(slot);
  }

  function takeSlot(listener: string): Slot | undefined {
    const slots = free.get(listener);
    while (slots?.length) {
      const slot = slots.shift()!;
      if (slot.port.isOpen) return slot;
    }
    return undefined;
  }

  function respondFromGuest(port: PortHandle<any>, exchange: Exchange, frame: FrameReader) {
    const flags = frame.u8();
    const status = frame.u16();
    const headers = headersFrom(frame.kv());
    const body = frame.rest();
    if (!exchange.respond) throw new Error('a response without a request');
    if (flags & INGRESS_STREAM && !nullBodyStatus(status)) {
      const download = streamFromGuest(port, {
        onCancel: () => port.exit('econnreset'),
      });
      exchange.download = download;
      exchange.respond(new Response(download.readable, { status, headers }));
      return;
    }
    exchange.respond(new Response(nullBodyStatus(status) ? null : body.slice(), { status, headers }));
    port.exit('normal');
  }

  return {
    names: options.names ?? ['beamc:ingress/1'],
    dataOps: [INGRESS_BODY],
    open(port) {
      exchanges.set(port, { respond: undefined, credit: new HostCredit(), download: undefined });
    },
    command(port, payload) {
      const exchange = exchanges.get(port)!;
      const frame = new FrameReader(payload);
      const op = frame.u8();
      if (op === INGRESS_ACCEPT && !exchange.respond) {
        // The guest's window for the request body.
        exchange.credit.add(frame.u32());
        const listener = frame.str();
        offer({ port, listener });
      } else if (op === OP_CREDIT_TO_HOST) {
        exchange.credit.add(frame.u32());
      } else if (op === INGRESS_RESPONSE) {
        respondFromGuest(port, exchange, frame);
      } else if (op === INGRESS_BODY && exchange.download) {
        exchange.download.push(frame.rest());
      } else if (op === INGRESS_END && exchange.download) {
        exchange.download.end();
        port.exit('normal');
      } else {
        failPort(port, 'badarg', `unexpected ingress frame ${op}`);
      }
    },
    closed(port) {
      // An acceptor that ended leaves no free slot behind.
      for (const slots of free.values()) {
        const at = slots.findIndex(slot => slot.port === port);
        if (at !== -1) slots.splice(at, 1);
      }
    },
    close(reason = 'the guest VM ended') {
      closed = reason;
      for (const queue of waiting.values()) {
        for (const waiter of queue.splice(0)) {
          clearTimeout(waiter.timer);
          waiter.respond(unavailable(reason));
        }
      }
      pending = 0;
      free.clear();
    },
    handle(request, listener = 'default') {
      return new Promise<Response>(respond => {
        if (closed !== undefined) {
          respond(unavailable(closed));
          return;
        }
        const slot = takeSlot(listener);
        if (slot) {
          dispatch(slot, request, respond);
          return;
        }
        if (pending >= maxPending) {
          respond(unavailable('no guest acceptor is free'));
          return;
        }
        ++pending;
        let queue = waiting.get(listener);
        if (!queue) waiting.set(listener, (queue = []));
        const waiter: Waiter = {
          request,
          respond,
          timer: setTimeout(() => {
            const at = queue!.indexOf(waiter);
            if (at === -1) return;
            queue!.splice(at, 1);
            --pending;
            respond(unavailable('no guest acceptor became free in time'));
          }, acceptTimeoutMs),
        };
        queue.push(waiter);
        request.signal?.addEventListener('abort', () => {
          const at = queue!.indexOf(waiter);
          if (at === -1) return;
          queue!.splice(at, 1);
          --pending;
          clearTimeout(waiter.timer);
          respond(plain(499, 'the client went away'));
        }, { once: true });
      }).catch(error => plain(500, messageOf(error)));
    },
  };
}
