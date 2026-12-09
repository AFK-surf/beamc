// Cloudflare Workers and Durable Objects. Workers cannot compile Wasm from bytes at run
// time, so only an imported WebAssembly.Module is accepted. The clock is frozen while
// JavaScript runs, so slices use a fixed reduction budget, and yields use setTimeout(0).
//
// Never create a reactor in global scope: Workers forbid random values and timers there.
// In a stateless Worker, create one reactor per request; its timers end with the request.
// Keep a long-lived reactor in a Durable Object.

// This entry is the only one that imports cloudflare:*, for BeamDurableObject.
import { DurableObject } from 'cloudflare:workers';
import {
  WORKERS_SLICE, standardAdapter, timeoutYield,
  type AdapterOptions, type RuntimeAdapter, type WasmSource,
} from '../adapter.js';
import { httpDriver, type HttpDriverOptions } from '../net/http.js';
import { ingressDriver, type IngressDriver, type IngressOptions } from '../net/ingress.js';
import { createReactor, type HostDriver, type Reactor, type ReactorOptions } from '../reactor.js';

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
    instance.reactor = createReactor<Env>(this.wasm, {
      adapter: workersAdapter(),
      ...options,
      env: this.env,
      drivers: driversFor(ingress, options),
      onFatal: error => {
        options.onFatal?.(error);
        this.ctx.abort(error instanceof Error ? error.message : String(error));
      },
    }).then(reactor => {
      instance.current = reactor;
      reactor.exited.then(
        code => ingress.close(`the guest VM exited (${code})`),
        () => ingress.close('the guest VM failed'),
      );
      return reactor;
    });
    instance.reactor.catch(() => {
      if (this.#instance === instance) this.#instance = undefined;
    });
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
