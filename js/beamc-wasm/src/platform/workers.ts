// Cloudflare Workers and Durable Objects. Workers cannot compile Wasm from bytes at run
// time, so only an imported WebAssembly.Module is accepted. The clock is frozen while
// JavaScript runs, so slices use a fixed reduction budget, and yields use setTimeout(0).
//
// Never create a reactor in global scope: Workers forbid random values and timers there.
// In a stateless Worker, create one reactor per request; its timers end with the request.
// Keep a long-lived reactor in a Durable Object.

// This entry is the only one that imports cloudflare:*, for BeamDurableObject.
import { connect as socketConnect } from 'cloudflare:sockets';
import { DurableObject } from 'cloudflare:workers';
import {
  WORKERS_SLICE, standardAdapter, timeoutYield,
  type AdapterOptions, type RuntimeAdapter, type WasmSource,
} from '../adapter.js';
import { httpDriver, type HttpDriverOptions } from '../net/http.js';
import { ingressDriver, type IngressDriver, type IngressOptions } from '../net/ingress.js';
import type { TcpConnectOptions, TcpSocket, TcpTransport } from '../net/tcp.js';
import { isIpLiteral } from '../net/validate.js';
import type { WsConnection, WsTransport } from '../net/ws.js';
import { createReactor, GuestOutOfMemory, RuntimeInternalError, type HostDriver, type Reactor, type ReactorOptions } from '../reactor.js';

function requireModule(source: WasmSource): Promise<WebAssembly.Module> {
  if (!(source instanceof WebAssembly.Module)) {
    return Promise.reject(new TypeError(
      'Workers cannot compile Wasm at run time: import the .wasm file as a WebAssembly.Module'));
  }
  try {
    // Throws in global scope, where the reactor could neither draw random bytes nor set timers.
    crypto.getRandomValues(new Uint8Array(1));
  } catch (error) {
    return Promise.reject(new Error(
      'create the beamc reactor inside a request, alarm or Durable Object handler, not in global scope',
      { cause: error }));
  }
  return Promise.resolve(source);
}

/** A fixed budget of 256,000 reductions per step unless `slice` is given. */
export function workersAdapter(options: AdapterOptions = {}): RuntimeAdapter {
  return standardAdapter({
    name: 'workers',
    slice: options.slice ?? WORKERS_SLICE,
    yieldTask: timeoutYield,
    compile: requireModule,
  });
}

export const platformAdapter = workersAdapter;

// ---- request-level VMs and the Durable Object singleton ------------------------------------


/** What a Worker's fetch handler gets as its third argument. */
export interface WaitUntil {
  waitUntil(promise: Promise<unknown>): void;
}

export interface BeamWorkerOptions<Env> extends Omit<ReactorOptions<Env>, 'env'> {
  /** The ingress listener requests go to. Default 'default'. */
  listener?: string;
  ingress?: IngressOptions;
  /** Options for the beamc:http/1 driver, or false to leave outbound HTTP out. */
  http?: HttpDriverOptions | false;
}

function driversFor<Env>(ingress: IngressDriver, options: BeamWorkerOptions<Env>): HostDriver<Env>[] {
  const drivers: HostDriver<Env>[] = [ingress];
  if (options.http !== false) drivers.push(httpDriver(options.http ?? {}));
  return [...drivers, ...(options.drivers ?? [])];
}

/**
 * Serves one request from a reactor of its own, for a stateless Worker: the VM lives as long
 * as the request and its response body. Guest code serves it through beamc_wasm_ingress.
 */
export async function handleRequest<Env>(
  module: WebAssembly.Module,
  request: Request,
  env: Env,
  ctx: WaitUntil,
  options: BeamWorkerOptions<Env> = {},
): Promise<Response> {
  const ingress = ingressDriver(options.ingress);
  const reactor = await createReactor<Env>(module, {
    adapter: workersAdapter(),
    ...options,
    env,
    drivers: driversFor(ingress, options),
  });
  // A VM that ends before it answers (its main returned, it halted or trapped) answers 503
  // at once instead of after acceptTimeoutMs.
  reactor.exited.then(code => ingress.close(`the guest VM exited (${code})`), () => ingress.close('the guest VM failed'));
  const response = await ingress.handle(request, options.listener);
  if (!response.body) {
    reactor.dispose();
    return response;
  }
  // Keep the VM until the body is done or cancelled, then release it.
  const { readable, writable } = new TransformStream<Uint8Array, Uint8Array>();
  const done = response.body.pipeTo(writable).catch(() => undefined).finally(() => reactor.dispose());
  ctx.waitUntil(done);
  return new Response(readable, response);
}

/**
 * The reason a failed VM gives ctx.abort(): `beamc: enomem: <requested> <memory>` when the
 * guest ran out of memory, `beamc: internal: <requested> <memory>` when the runtime failed an
 * internal check or panicked (a runtime defect: not worth retrying), `beamc: trap: <message>` for any
 * other failure, a failed start included.
 */
export function abortReason(error: unknown): string {
  if (error instanceof GuestOutOfMemory) return `beamc: enomem: ${error.requested} ${error.memory}`;
  if (error instanceof RuntimeInternalError) return `beamc: internal: ${error.requested} ${error.memory}`;
  return `beamc: trap: ${error instanceof Error ? error.message : String(error)}`;
}

interface Instance<Env> {
  reactor: Promise<Reactor<Env>>;
  ingress: IngressDriver;
  /** The resolved reactor, to check its state without waiting. */
  current: Reactor<Env> | undefined;
}

/**
 * A Durable Object running one reactor: fetch() passes requests to guest acceptors through
 * beamc_wasm_ingress, and alarm() wakes the reactor. Define `wasm` in the subclass; override
 * `beamOptions()` to add drivers, limits or stdio. The reactor starts on the first request,
 * never in the constructor. If it fails (a trap), the object aborts itself, as the design
 * has it, and the next request gets a fresh object and VM. If the guest exits normally, the
 * next request starts a new VM in the same object. Requests waiting for the old one answer
 * 503 at once. Guest code must keep its acceptors' supervisor alive: main must not return.
 */
export abstract class BeamDurableObject<Env = unknown> extends DurableObject<Env> {
  protected abstract readonly wasm: WebAssembly.Module;
  #instance: Instance<Env> | undefined;

  protected beamOptions(): BeamWorkerOptions<Env> {
    return {};
  }

  #start(): Instance<Env> {
    const options = this.beamOptions();
    const ingress = ingressDriver(options.ingress);
    const instance: Instance<Env> = { ingress, current: undefined, reactor: undefined! };
    // One exit for a VM that failed, whether it failed to start or later: fail-stop, and the
    // platform starts a fresh object. Callers see this reason in the error stub.fetch()
    // rejects with (README, Durable Object): match its prefix. The user's onFatal cannot
    // keep it from happening.
    const fail = (error: unknown) => {
      try {
        options.onFatal?.(error);
      } finally {
        this.ctx.abort(abortReason(error));
      }
    };
    instance.reactor = createReactor<Env>(this.wasm, {
      adapter: workersAdapter(),
      ...options,
      env: this.env,
      drivers: driversFor(ingress, options),
      onFatal: fail,
    }).then(reactor => {
      instance.current = reactor;
      reactor.exited.then(
        code => ingress.close(`the guest VM exited (${code})`),
        () => ingress.close('the guest VM failed'),
      );
      return reactor;
    });
    // A start that failed fails the same way (ctx.abort may throw: nothing waits on this).
    instance.reactor.catch(fail).catch(() => undefined);
    return instance;
  }

  #live(): Instance<Env> {
    const state = this.#instance?.current?.state;
    if (state === 'exited' || state === 'failed' || state === 'disposed') {
      console.warn(`beamc: the Durable Object's VM has ${state}; starting a new one`);
      this.#instance = undefined;
    }
    return (this.#instance ??= this.#start());
  }

  /** The reactor, created on first use and again after the guest exited. */
  protected reactor(): Promise<Reactor<Env>> {
    return this.#live().reactor;
  }

  override async fetch(request: Request): Promise<Response> {
    const instance = this.#live();
    await instance.reactor;
    return instance.ingress.handle(request, this.beamOptions().listener);
  }

  /**
   * Wakes the reactor. The base class sets no alarm: guest timers run on setTimeout, which a
   * Durable Object keeps running. Set alarms yourself (ctx.storage.setAlarm) only to come
   * back after an eviction, which starts a new VM whose state comes from storage.
   */
  override async alarm(): Promise<void> {
    (await this.reactor()).wake();
  }
}

// ---- TCP through cloudflare:sockets -------------------------------------------------------

interface CloudflareSocket {
  readonly readable: ReadableStream<Uint8Array>;
  readonly writable: WritableStream<Uint8Array>;
  readonly opened: Promise<{ remoteAddress?: string }>;
  close(): Promise<void>;
  startTls(): CloudflareSocket;
}

async function adopt(socket: CloudflareSocket, o: TcpConnectOptions): Promise<TcpSocket> {
  const onAbort = () => {
    socket.close().catch(() => undefined);
  };
  // The port may have closed already (during a STARTTLS upgrade): a listener added now would
  // never run.
  if (o.signal.aborted) {
    onAbort();
    throw Object.assign(new Error('the port closed'), { reason: 'econnreset' });
  }
  o.signal.addEventListener('abort', onAbort, { once: true });
  let info: { remoteAddress?: string };
  try {
    info = await socket.opened;
  } catch (error) {
    throw Object.assign(new Error(`connecting to ${o.host}:${o.port} failed: ${(error as Error).message}`), { reason: 'econnrefused' });
  }
  const remote = info.remoteAddress ?? '';
  // Workers resolve names themselves: an address is known only after connecting, and only
  // when the runtime reports one (workerd reports the name connected to). Close a connection
  // the policy refuses at once; it was made, though (README, "Policies").
  const address = remote.replace(/:\d+$/, '').replace(/^\[|\]$/g, '');
  if (isIpLiteral(address) && o.allowAddress && !o.allowAddress(address)) {
    await socket.close().catch(() => undefined);
    throw Object.assign(new Error(`the host policy refused the address ${address}`), { reason: 'eacces' });
  }
  return {
    readable: socket.readable,
    writable: socket.writable,
    remote,
    alpn: '',
    close: () => socket.close(),
    // The upgraded connection checks the certificate against the host connected to. The
    // driver has released the plaintext streams, with no read outstanding (tcp.ts, pull).
    startTls: o.tls === 'starttls' ? () => adopt(socket.startTls(), { ...o, tls: 'on' }) : undefined,
  };
}

/**
 * The TCP transport of Workers and Durable Objects. ALPN, and a TLS server name other than the
 * host, are not supported: enotsup.
 */
export function workersTcp(): TcpTransport {
  return {
    async connect(o: TcpConnectOptions): Promise<TcpSocket> {
      if (o.alpn?.length) throw Object.assign(new Error('Workers sockets do not negotiate ALPN'), { reason: 'enotsup' });
      // TLS names the host connected to (SNI and the certificate check); no other name can be set.
      if (o.serverName && o.serverName !== o.host) {
        throw Object.assign(new Error('Workers sockets take the TLS server name from the host'), { reason: 'enotsup' });
      }
      const socket = socketConnect({ hostname: o.host, port: o.port }, {
        secureTransport: o.tls, allowHalfOpen: true,
      }) as unknown as CloudflareSocket;
      return adopt(socket, o);
    },
  };
}

// ---- WebSocket through fetch ---------------------------------------------------------------

/**
 * The WebSocket transport of Workers and Durable Objects: an Upgrade request through fetch,
 * then accept() on the socket it answers with. Pass it to wsDriver({ transport }). Sending is
 * held back by the socket's bufferedAmount where the runtime has it (workerd since
 * 2026-11-15); on an older runtime there is none, and the guest's credit comes back as each
 * send returns.
 */
export function workersWs(doFetch: typeof fetch = fetch): WsTransport {
  return {
    async connect({ url, protocols, headers, events, signal }): Promise<WsConnection> {
      const http = new URL(url.href);
      http.protocol = url.protocol === 'wss:' ? 'https:' : 'http:';
      const request = new Headers(headers);
      request.set('upgrade', 'websocket');
      if (protocols.length) request.set('sec-websocket-protocol', protocols.join(', '));
      // A redirect is not followed: the policy saw only this URL. The port closing aborts the
      // handshake, but not the upgraded connection: aborting the fetch after the 101 would
      // drop it without a close frame (1006) and leave the TCP connection open; the driver's
      // close() ends it instead.
      const handshake = new AbortController();
      const abort = () => handshake.abort(signal.reason);
      signal.addEventListener('abort', abort, { once: true });
      let response: Response;
      try {
        response = await doFetch(http.href, { headers: request, redirect: 'manual', signal: handshake.signal });
      } finally {
        signal.removeEventListener('abort', abort);
      }
      const socket = (response as Response & { webSocket?: WebSocket & { accept(): void } }).webSocket;
      if (response.status !== 101 || !socket) {
        await response.body?.cancel().catch(() => undefined);
        throw Object.assign(new Error(`the WebSocket handshake answered ${response.status}`), { reason: 'econnrefused' });
      }
      socket.accept();
      socket.binaryType = 'arraybuffer';
      socket.addEventListener('message', event => events.message((event as MessageEvent).data as string | ArrayBuffer));
      socket.addEventListener('close', event => {
        const close = event as CloseEvent;
        events.close(close.code, close.reason, close.wasClean);
      });
      return {
        protocol: response.headers.get('sec-websocket-protocol') ?? '',
        extensions: response.headers.get('sec-websocket-extensions') ?? '',
        send: data => socket.send(data as string | ArrayBuffer),
        close: (code, reason) => socket.close(code, reason),
        bufferedAmount: () => (socket as { bufferedAmount?: number }).bufferedAmount ?? 0,
      };
    },
  };
}

/** This platform's WebSocket transport for wsDriver. */
export const platformWs: WsTransport = workersWs();
