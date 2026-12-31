// Runtime adapters: clocks, macrotask yields, timers, randomness and Wasm compilation.
// This module uses only Web-standard globals, so every platform entry can build on it.

export type WasmSource = WebAssembly.Module | BufferSource | Response | PromiseLike<Response>;

/**
 * How long one `beamrt_wasm_step` may run. `time` adapts the reduction budget to a target
 * slice duration (AIMD) and needs a clock that advances during synchronous execution.
 * `reds` is a fixed budget for platforms whose clock is frozen while JavaScript runs.
 */
export type Slice = { kind: 'time'; targetMs: number } | { kind: 'reds'; reds: number };

export interface RuntimeAdapter {
  readonly name: string;
  monotonicNow(): number;
  wallNow(): number;
  /** Resolves in a new macrotask, never a microtask. */
  yieldTask(): Promise<void>;
  /** Schedules `fire` once after `ms` milliseconds and returns its cancel function. */
  setTimer(ms: number, fire: () => void): () => void;
  /** Fills the view with cryptographically secure bytes; called with at most 65,536 bytes. */
  randomFill(view: Uint8Array): void;
  readonly slice: Slice;
  compile(source: WasmSource): Promise<WebAssembly.Module>;
}

/** The fields of a RuntimeAdapter that a platform entry overrides. */
export interface AdapterOptions {
  slice?: Slice;
}

// Default slices, from the measurements in js/beamc-wasm/README.md ("Slice defaults"). With
// a time slice, guest throughput is flat from 1 to 20 ms on every platform while the round
// trip of host input grows with the slice, so 4 ms is the default everywhere. Workers yield
// with setTimeout(0), which costs enough that throughput needs about 256,000 reductions.
export const TIME_SLICE: Slice = Object.freeze({ kind: 'time', targetMs: 4 });
export const WORKERS_SLICE: Slice = Object.freeze({ kind: 'reds', reds: 256000 });

// setTimeout delays above 2^31 - 1 ms fire immediately on every platform.
const MAX_TIMER_MS = 0x7fffffff;

function isResponse(source: unknown): source is Response {
  return typeof Response !== 'undefined' && source instanceof Response;
}

function isThenable(source: unknown): source is PromiseLike<Response> {
  return typeof (source as PromiseLike<unknown> | null)?.then === 'function';
}

async function compileResponse(response: Response): Promise<WebAssembly.Module> {
  if (!response.ok) throw new Error(`fetching the Wasm module failed with HTTP ${response.status}`);
  const type = response.headers.get('content-type')?.split(';', 1)[0]?.trim();
  if (type === 'application/wasm' && typeof WebAssembly.compileStreaming === 'function') {
    return WebAssembly.compileStreaming(response);
  }
  return WebAssembly.compile(await response.arrayBuffer());
}

/** Compiles any accepted source. Workers use `requireModule` instead. */
export async function compileWasm(source: WasmSource): Promise<WebAssembly.Module> {
  if (source instanceof WebAssembly.Module) return source;
  if (isResponse(source)) return compileResponse(source);
  if (isThenable(source)) return compileResponse(await source);
  return WebAssembly.compile(source as BufferSource);
}

export function timeoutYield(): Promise<void> {
  return new Promise(resolve => setTimeout(resolve, 0));
}

interface HostGlobals {
  setImmediate?: (callback: () => void) => unknown;
  scheduler?: { postTask?: (callback: () => void, options?: { priority?: string }) => Promise<unknown> };
  navigator?: { userAgent?: string };
  Bun?: unknown;
  process?: { versions?: { node?: string } };
}

export const host = globalThis as unknown as HostGlobals;

export function immediateYield(): Promise<void> {
  return new Promise(resolve => {
    host.setImmediate!(resolve);
  });
}

let channel: MessageChannel | undefined;
const channelWaiters: Array<() => void> = [];

/** A macrotask through a MessageChannel: unlike setTimeout(0) it is not clamped to 4 ms. */
export function messageChannelYield(): Promise<void> {
  if (!channel) {
    channel = new MessageChannel();
    channel.port1.onmessage = () => channelWaiters.shift()?.();
  }
  return new Promise(resolve => {
    channelWaiters.push(resolve);
    channel!.port2.postMessage(null);
  });
}

export function postTaskYield(): Promise<void> {
  return host.scheduler!.postTask!(() => undefined, { priority: 'user-visible' }).then(() => undefined);
}

// A browser may run message and posted tasks ahead of due timers for as long as they keep
// coming: WebKit's Linux Worker never fired a setTimeout while a busy guest yielded through
// MessageChannel. So at least every TIMER_TURN_MS one yield goes through setTimeout(0),
// which runs after every timer already due.
const TIMER_TURN_MS = 16;

/** Yields through `fast`, but through setTimeout(0) when no timer turn came for 16 ms. */
export function fairYield(fast: () => Promise<void>): () => Promise<void> {
  let lastTimerTurn = performance.now();
  return () => {
    const now = performance.now();
    if (now - lastTimerTurn < TIMER_TURN_MS) return fast();
    lastTimerTurn = now;
    return timeoutYield();
  };
}

export function webYield(): () => Promise<void> {
  if (typeof host.scheduler?.postTask === 'function') return fairYield(postTaskYield);
  if (typeof MessageChannel === 'function') return fairYield(messageChannelYield);
  return timeoutYield;
}

export function isWorkerd(): boolean {
  return host.navigator?.userAgent === 'Cloudflare-Workers';
}

/** Builds an adapter from Web-standard clocks, timers and `crypto.getRandomValues`. */
export function standardAdapter(spec: {
  name: string;
  slice: Slice;
  yieldTask: () => Promise<void>;
  compile?: (source: WasmSource) => Promise<WebAssembly.Module>;
}): RuntimeAdapter {
  const slice = Object.freeze({ ...spec.slice }) as Slice;
  if (slice.kind === 'time' ? !(slice.targetMs > 0) : !(Number.isSafeInteger(slice.reds) && slice.reds > 0)) {
    throw new RangeError('a slice needs a positive targetMs or a positive integer reds');
  }
  return Object.freeze({
    name: spec.name,
    slice,
    monotonicNow: () => performance.now(),
    wallNow: () => Date.now(),
    yieldTask: spec.yieldTask,
    setTimer(ms: number, fire: () => void) {
      const handle = setTimeout(fire, Math.min(Math.max(0, ms), MAX_TIMER_MS));
      return () => clearTimeout(handle);
    },
    randomFill(view: Uint8Array) {
      crypto.getRandomValues(view as Uint8Array<ArrayBuffer>);
    },
    compile: spec.compile ?? compileWasm,
  });
}

/**
 * The adapter `createReactor` uses when none is given. It detects the platform from
 * globals only, so the core never imports a platform module.
 */
export function defaultAdapter(): RuntimeAdapter {
  if (isWorkerd()) {
    return standardAdapter({ name: 'workers', slice: WORKERS_SLICE, yieldTask: timeoutYield });
  }
  if (typeof host.setImmediate === 'function') {
    return standardAdapter({
      name: host.Bun ? 'bun' : host.process?.versions?.node ? 'node' : 'generic',
      slice: TIME_SLICE,
      yieldTask: immediateYield,
    });
  }
  return standardAdapter({
    name: 'web',
    slice: TIME_SLICE,
    yieldTask: webYield(),
  });
}
