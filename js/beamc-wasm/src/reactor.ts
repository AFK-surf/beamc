// The core reactor: one BEAM VM per Wasm instance, driven in bounded slices between
// macrotasks. It knows host ports only through the HostDriver interface.

import {
  EXITED, HOST_ABI_VERSION, HOST_OK, HOST_REASONS, IDLE, MORE_WORK, RANDOM_CHUNK, STEP_ERROR,
  WAIT_TIMER, isPortReason, type PortReason, type Term,
} from './abi.js';
import { defaultAdapter, type RuntimeAdapter, type WasmSource } from './adapter.js';
import { registerLimits, type Limits } from './internal.js';
import { DriverRegistry } from './registry.js';

export interface ReactorOptions<Env = unknown> {
  adapter?: RuntimeAdapter;
  drivers?: readonly HostDriver<Env>[];
  /**
   * Passed to drivers as PortHandle.env. Its own string-valued properties are injected
   * with beamrt_wasm_setenv before beamrt_wasm_init (Workers vars and secrets).
   */
  env?: Env;
  /** Which string properties of `env` the guest sees with os:getenv. Default true. */
  injectEnv?: boolean | ((key: string) => boolean);
  argv?: readonly string[];
  /** Guest stdout (1) and stderr (2), decoded as UTF-8 and split into lines. */
  stdio?(fd: 1 | 2, line: string): void;
  onError?(error: unknown, port?: PortHandle<Env>): void;
  onFatal?(error: unknown): void;
  limits?: {
    maxOpenPorts?: number;
    /** Largest packet in either direction, including its op byte. Default 64 KiB. */
    maxFrameBytes?: number;
    /** Initial credit window the protocol helpers grant. Default 256 KiB. */
    window?: number;
  };
}

export type ReactorState = 'running' | 'waiting' | 'idle' | 'exited' | 'failed' | 'disposed';

export interface Reactor<Env = unknown> {
  readonly state: ReactorState;
  readonly exitCode: number | undefined;
  /** Resolves with the exit status. Rejects when the instance fails or is disposed first. */
  readonly exited: Promise<number>;
  wake(): void;
  /** Sends a binary to a pid, registered name or port of this instance. Queued during a step. */
  deliver(dest: Term, bytes: Uint8Array): boolean;
  /** Sets, or unsets for null, a variable for os:getenv. Queued during a step. */
  setenv(key: string, value: string | null): void;
  use(driver: HostDriver<Env>): { dispose(): void };
  dispose(reason?: unknown): void;
}

export interface HostDriver<Env = unknown> {
  /** Exact port names. A trailing `*` matches a prefix. Duplicates throw. */
  readonly names: readonly string[];
  /** Synchronous admission inside the step. Must not have side effects. */
  admit?(name: string, env: Env): true | Exclude<PortReason, 'normal'>;
  /** Called after the step, in guest event order. Commands wait until it settles. */
  open(port: PortHandle<Env>): void | Promise<void>;
  /** Called in order for each guest packet. The reactor does not await it. */
  command(port: PortHandle<Env>, payload: Uint8Array): void | Promise<void>;
  /** The guest closed the port, or the VM exited, failed or was disposed. */
  closed?(port: PortHandle<Env>, cause: 'guest' | 'vm'): void;
}

export interface PortHandle<Env = unknown> {
  /** The port term, never reused within an instance. */
  readonly id: Term;
  readonly name: string;
  readonly env: Env;
  /** Aborts when the port closes for any reason. */
  readonly signal: AbortSignal;
  readonly isOpen: boolean;
  /**
   * Copies one packet to the owner. Never throws. Queued during a step. False means it
   * will not arrive: then the port has failed with eio (or was already closed), so the
   * owner learns of the loss. Never treat a false for a terminal frame as a normal end.
   */
  deliver(bytes: Uint8Array): boolean;
  /** Ends the port with beamrt_wasm_port_exit. Idempotent. */
  exit(reason?: PortReason): void;
  /** exit('eio') and report the error through onError. */
  fail(error: unknown): void;
}

interface WasmExports {
  memory: WebAssembly.Memory;
  beamc_program_desc: WebAssembly.Global;
  beamrt_wasm_abi_version?: () => number;
  beamrt_wasm_init(desc: number): number;
  beamrt_wasm_init_argv(desc: number, argc: number, argv: number): number;
  beamrt_wasm_step(now: bigint, budget: bigint): bigint;
  beamrt_wasm_exit_code(): number;
  beamrt_wasm_alloc(len: number): number;
  beamrt_wasm_free(ptr: number, len: number): number;
  beamrt_wasm_deliver(dest: bigint, ptr: number, len: number): number;
  beamrt_wasm_port_exit(port: bigint, reason: number): number;
  beamrt_wasm_setenv(ptr: number, keyLen: number, valueLen: number): number;
}

type GuestEvent =
  | { kind: 'open'; port: PortRecord<any> }
  | { kind: 'command'; port: PortRecord<any>; payload: Uint8Array }
  | { kind: 'closed'; port: PortRecord<any> };

interface PortRecord<Env> {
  handle: PortHandle<Env>;
  driver: HostDriver<Env>;
  controller: AbortController;
  open: boolean;
  /**
   * The guest closed the port in the last step and its closed event is still on its way to
   * the driver: deliveries are dropped, as nobody in the guest can receive them.
   */
  guestClosed: boolean;
  /** Commands that arrived while an asynchronous open was pending. */
  backlog: Uint8Array[] | undefined;
}

export const DEFAULT_MAX_FRAME_BYTES = 64 * 1024;
export const DEFAULT_WINDOW = 256 * 1024;

// Time slices use AIMD in the time domain: a step that used its whole budget and finished
// early adds the reductions of a tenth of the target at the measured rate (at most
// doubling), and a step that overran halves the budget. A fixed additive step in
// reductions cannot work: one millisecond is 10^4 to 10^6 reductions depending on load.
const QUANTUM = 4000;
const INITIAL_TIME_BUDGET = 8 * QUANTUM;
const MIN_BUDGET = QUANTUM;
const MAX_BUDGET = 0x7fffffff;
// One step may queue at most this many frames of guest packets for the host.
const OUTBOX_FRAMES = 64;
const MIN_SCRATCH = 4096;

const utf8 = new TextEncoder();
const names = new TextDecoder('utf-8', { fatal: true });

function abortError(message: string): Error {
  return typeof DOMException === 'function'
    ? new DOMException(message, 'AbortError')
    : Object.assign(new Error(message), { name: 'AbortError' });
}

function validEnvKey(key: string): boolean {
  return key.length > 0 && !key.includes('=') && !key.includes('\0');
}

function noop(): void {}

/** Instantiates a beamc reactor module, injects env and starts its first step. */
export async function createReactor<Env = unknown>(
  source: WasmSource,
  options: ReactorOptions<Env> = {},
): Promise<Reactor<Env>> {
  const adapter = options.adapter ?? defaultAdapter();
  const module = await adapter.compile(source);
  const reactor = new ReactorCore<Env>(adapter, options);
  const instance = await WebAssembly.instantiate(module, { beamrt_host: reactor.imports() });
  reactor.start(instance.exports as unknown as WasmExports);
  return reactor;
}

class ReactorCore<Env> implements Reactor<Env> {
  readonly #adapter: RuntimeAdapter;
  readonly #options: ReactorOptions<Env>;
  readonly #env: Env;
  readonly #limits: Limits;
  readonly #maxOpenPorts: number;
  readonly #registry = new DriverRegistry<HostDriver<Env>>();
  readonly #ports = new Map<bigint, PortRecord<Env>>();
  readonly #exited: Promise<number>;
  #resolveExit!: (code: number) => void;
  #rejectExit!: (error: unknown) => void;

  #wasm: WasmExports | undefined;
  #state: ReactorState = 'running';
  #exitCode: number | undefined;
  #inWasm = false;
  #importFailure: { error: unknown } | undefined;
  #deferred: Array<() => void> = [];
  #outbox: GuestEvent[] = [];
  #outboxBytes = 0;
  #writes: Array<[1 | 2, Uint8Array]> = [];
  readonly #decoders = new Map<number, { decoder: TextDecoder; partial: string }>();

  #loop: Promise<void> | undefined;
  #requested = false;
  #cancelTimer: (() => void) | undefined;
  #timerDeadline: bigint | undefined;
  #clock = 0n;
  #wall = 0n;
  #budget: number;
  #scratchPtr = 0;
  #scratchCap = 0;

  constructor(adapter: RuntimeAdapter, options: ReactorOptions<Env>) {
    this.#adapter = adapter;
    this.#options = options;
    this.#env = options.env as Env;
    const limits = options.limits ?? {};
    this.#limits = Object.freeze({
      maxFrameBytes: limits.maxFrameBytes ?? DEFAULT_MAX_FRAME_BYTES,
      window: limits.window ?? DEFAULT_WINDOW,
    });
    if (!(this.#limits.maxFrameBytes >= 16) || !(this.#limits.window >= 1)) {
      throw new RangeError('limits.maxFrameBytes must be at least 16 and limits.window at least 1');
    }
    this.#maxOpenPorts = limits.maxOpenPorts ?? Infinity;
    this.#budget = adapter.slice.kind === 'reds' ? adapter.slice.reds : INITIAL_TIME_BUDGET;
    this.#exited = new Promise<number>((resolve, reject) => {
      this.#resolveExit = resolve;
      this.#rejectExit = reject;
    });
    // Callers that never await `exited` must not see an unhandled rejection.
    this.#exited.catch(noop);
    for (const driver of options.drivers ?? []) this.#registry.add(driver);
  }

  // ---- imports -------------------------------------------------------------------------

  imports(): WebAssembly.ModuleImports {
    // An import must never throw through Wasm: the runtime's reentrancy guard would stay
    // held. Record the failure and fail the instance once the step returns.
    const guard = <A extends unknown[], R>(fallback: R, body: (...args: A) => R) =>
      (...args: A): R => {
        try {
          return body(...args);
        } catch (error) {
          this.#importFailure ??= { error };
          return fallback;
        }
      };
    return {
      monotonic_ms: () => this.#clock,
      system_time_ms: () => this.#wall,
      write: guard(-1, (fd: number, ptr: number, len: number) => {
        this.#writes.push([fd === 2 ? 2 : 1, this.#view(ptr, len).slice()]);
        return len;
      }),
      port_open: guard(HOST_REASONS.eio, (port: bigint, ptr: number, len: number) =>
        this.#admit(port, names.decode(this.#view(ptr, len)))),
      port_command: guard(-1, (port: bigint, ptr: number, len: number) => {
        const record = this.#ports.get(port);
        if (!record?.open || len > this.#limits.maxFrameBytes) return -1;
        if (this.#outboxBytes + len > OUTBOX_FRAMES * this.#limits.maxFrameBytes) return -1;
        this.#outboxBytes += len;
        this.#outbox.push({ kind: 'command', port: record, payload: this.#view(ptr, len).slice() });
        return HOST_OK;
      }),
      port_closed: guard(undefined, (port: bigint) => {
        const record = this.#ports.get(port);
        if (record) {
          record.guestClosed = true;
          this.#outbox.push({ kind: 'closed', port: record });
        }
      }),
      random_bytes: (ptr: number, len: number) => {
        try {
          for (let offset = 0; offset < len; offset += RANDOM_CHUNK) {
            this.#adapter.randomFill(this.#view(ptr + offset, Math.min(RANDOM_CHUNK, len - offset)));
          }
          return HOST_OK;
        } catch {
          // The guest raises error:low_entropy, as OTP does.
          return 1;
        }
      },
    };
  }

  #admit(id: bigint, name: string): number {
    const driver = this.#registry.find(name);
    if (!driver) return HOST_REASONS.enotsup;
    if (this.#ports.size >= this.#maxOpenPorts) return HOST_REASONS.emfile;
    let verdict: true | string = true;
    if (driver.admit) {
      try {
        verdict = driver.admit(name, this.#env);
      } catch (error) {
        this.#report(error);
        return HOST_REASONS.eio;
      }
    }
    if (verdict !== true) {
      return isPortReason(verdict) && verdict !== 'normal' ? HOST_REASONS[verdict] : HOST_REASONS.eio;
    }
    const record = this.#newPort(id as Term, name, driver);
    this.#ports.set(id, record);
    this.#outbox.push({ kind: 'open', port: record });
    return HOST_OK;
  }

  #newPort(id: Term, name: string, driver: HostDriver<Env>): PortRecord<Env> {
    const controller = new AbortController();
    const core = this;
    const record: PortRecord<Env> = {
      driver, controller, open: true, guestClosed: false, backlog: undefined, handle: undefined!,
    };
    record.handle = Object.freeze({
      id,
      name,
      env: this.#env,
      signal: controller.signal,
      get isOpen() {
        return record.open;
      },
      deliver(bytes: Uint8Array): boolean {
        return core.#portDeliver(record, bytes);
      },
      exit(reason: PortReason = 'normal'): void {
        core.#portExit(record, reason);
      },
      fail(error: unknown): void {
        if (!record.open) return;
        core.#portExit(record, 'eio');
        core.#report(error, record.handle);
      },
    });
    registerLimits(record.handle, this.#limits);
    return record;
  }

  // ---- lifecycle -----------------------------------------------------------------------

  start(exports: WasmExports): void {
    this.#wasm = exports;
    if (typeof exports.beamrt_wasm_abi_version !== 'function') {
      throw new Error(`this beamc runtime predates host ABI ${HOST_ABI_VERSION}; relink it with a newer beamc`);
    }
    const version = exports.beamrt_wasm_abi_version();
    if (version !== HOST_ABI_VERSION) {
      throw new Error(`the beamc runtime speaks host ABI ${version}, but @beamc/wasm needs ${HOST_ABI_VERSION}`);
    }
    // The guest's first step can read these.
    const env = this.#env as Record<string, unknown> | undefined;
    const inject = this.#options.injectEnv ?? true;
    if (env && inject !== false) {
      for (const [key, value] of Object.entries(env)) {
        if (typeof value !== 'string' || !validEnvKey(key) || value.includes('\0')) continue;
        if (typeof inject === 'function' && !inject(key)) continue;
        this.#applySetenv(key, value);
      }
    }
    this.#inWasm = true;
    let status: number;
    try {
      status = this.#init(exports);
    } finally {
      this.#inWasm = false;
      this.#flushStdio(false);
    }
    if (this.#importFailure) throw this.#importFailure.error;
    if (status !== HOST_OK) throw new Error(`beamc reactor initialization failed (${status})`);
    // Guest code starts in a new macrotask, after createReactor's caller has the reactor.
    this.#kick(this.#adapter.yieldTask());
  }

  #init(wasm: WasmExports): number {
    const desc = wasm.beamc_program_desc.value as number;
    const argv = this.#options.argv;
    if (!argv) return wasm.beamrt_wasm_init(desc);
    const strings = argv.map(arg => utf8.encode(`${arg}\0`));
    const table = 4 * strings.length;
    const size = Math.max(1, table + strings.reduce((sum, s) => sum + s.length, 0));
    const ptr = wasm.beamrt_wasm_alloc(size);
    if (!ptr) throw new Error('could not allocate argv');
    try {
      const pointers = new DataView(wasm.memory.buffer, ptr, table);
      let at = ptr + table;
      strings.forEach((bytes, index) => {
        pointers.setUint32(4 * index, at, true);
        new Uint8Array(wasm.memory.buffer, at, bytes.length).set(bytes);
        at += bytes.length;
      });
      return wasm.beamrt_wasm_init_argv(desc, strings.length, ptr);
    } finally {
      wasm.beamrt_wasm_free(ptr, size);
    }
  }

  get state(): ReactorState {
    return this.#state;
  }

  get exitCode(): number | undefined {
    return this.#exitCode;
  }

  get exited(): Promise<number> {
    return this.#exited;
  }

  get #live(): boolean {
    return this.#state === 'running' || this.#state === 'waiting' || this.#state === 'idle';
  }

  wake(): void {
    this.#kick(Promise.resolve());
  }

  /** Starts the step loop after `begin` unless it is running. Steps never run inside the caller. */
  #kick(begin: Promise<void>): void {
    if (!this.#live || !this.#wasm) return;
    this.#requested = true;
    if (this.#loop) return;
    this.#state = 'running';
    this.#loop = begin
      .then(() => this.#run())
      .catch(error => this.#fail(error))
      .finally(() => {
        this.#loop = undefined;
        if (this.#requested) this.wake();
      });
  }

  async #run(): Promise<void> {
    while (this.#requested && this.#live) {
      this.#requested = false;
      this.#state = 'running';
      const result = this.#slice();
      if (!this.#live) return;
      switch (Number(result & 255n)) {
        case MORE_WORK:
          // A new macrotask lets the platform run I/O and advance its clock.
          this.#requested = true;
          await this.#adapter.yieldTask();
          break;
        case WAIT_TIMER: {
          if (!this.#requested) this.#state = 'waiting';
          this.#arm(BigInt.asUintN(64, result) >> 8n);
          break;
        }
        case IDLE:
          if (!this.#requested) this.#state = 'idle';
          this.#disarm();
          break;
        case EXITED:
          this.#finish(Number(result >> 8n));
          return;
        default:
          throw new Error(`unknown beamc reactor status ${result}`);
      }
    }
  }

  #slice(): bigint {
    const wasm = this.#wasm!;
    const adapter = this.#adapter;
    // Both clocks hold one sample for the whole step, and monotonic never goes back.
    const started = adapter.monotonicNow();
    const now = BigInt(Math.floor(started));
    if (now > this.#clock) this.#clock = now;
    this.#wall = BigInt(Math.floor(adapter.wallNow()));
    const budget = this.#budget;
    let result: bigint;
    let elapsed = 0;
    this.#inWasm = true;
    try {
      result = wasm.beamrt_wasm_step(this.#clock, BigInt(budget));
      // Measure the step alone: the stdio callbacks below are the host's time.
      elapsed = adapter.monotonicNow() - started;
    } finally {
      this.#inWasm = false;
      this.#flushStdio(false);
    }
    if (this.#importFailure) throw this.#importFailure.error;
    if (result === STEP_ERROR) throw new Error('the beamc reactor rejected a step');
    if (adapter.slice.kind === 'time') {
      this.#adapt(Number(result & 255n) === MORE_WORK, elapsed, adapter.slice.targetMs);
    }
    const deferred = this.#deferred;
    this.#deferred = [];
    for (const run of deferred) run();
    this.#dispatch();
    return result;
  }

  #adapt(usedAll: boolean, elapsed: number, target: number): void {
    const budget = this.#budget;
    if (elapsed > target) {
      this.#budget = Math.max(MIN_BUDGET, Math.floor(budget / 2));
    } else if (usedAll && elapsed < 0.75 * target) {
      // Coarse clocks can report zero: then at most double.
      const perMs = elapsed > 0 ? budget / elapsed : Infinity;
      const step = Math.min(budget, Math.max(QUANTUM, Math.floor((perMs * target) / 10)));
      this.#budget = Math.min(MAX_BUDGET, budget + step);
    }
  }

  /** The current reduction budget per step (for diagnostics and tests). */
  get budget(): number {
    return this.#budget;
  }

  #arm(delay: bigint): void {
    const deadline = this.#clock + delay;
    if (this.#cancelTimer && this.#timerDeadline === deadline) return;
    this.#disarm();
    this.#timerDeadline = deadline;
    this.#cancelTimer = this.#adapter.setTimer(Number(delay < 0x7fffffffn ? delay : 0x7fffffffn), () => {
      this.#cancelTimer = undefined;
      this.#timerDeadline = undefined;
      this.wake();
    });
  }

  #disarm(): void {
    const cancel = this.#cancelTimer;
    this.#cancelTimer = undefined;
    this.#timerDeadline = undefined;
    cancel?.();
  }

  #dispatch(): void {
    const events = this.#outbox;
    this.#outbox = [];
    this.#outboxBytes = 0;
    for (const event of events) {
      const record = event.port;
      if (event.kind === 'closed') {
        this.#close(record, 'guest');
        continue;
      }
      if (!record.open) continue;
      if (event.kind === 'open') {
        this.#call(record, () => record.driver.open(record.handle), () => {
          const backlog = record.backlog ?? [];
          record.backlog = undefined;
          for (const payload of backlog) this.#command(record, payload);
        });
      } else if (record.backlog) {
        record.backlog.push(event.payload);
      } else {
        this.#command(record, event.payload);
      }
    }
  }

  #command(record: PortRecord<Env>, payload: Uint8Array): void {
    if (record.open) this.#call(record, () => record.driver.command(record.handle, payload));
  }

  /** Runs a driver callback. A throw or rejection fails the port. */
  #call(record: PortRecord<Env>, body: () => void | Promise<void>, settled?: () => void): void {
    let result: void | Promise<void>;
    try {
      result = body();
    } catch (error) {
      record.handle.fail(error);
      return;
    }
    if (result && typeof (result as Promise<void>).then === 'function') {
      if (settled) record.backlog = [];
      (result as Promise<void>).then(settled, error => {
        record.backlog = undefined;
        record.handle.fail(error);
      });
    } else {
      settled?.();
    }
  }

  /** The port is gone in the guest: guest close, VM exit, failure or disposal. */
  #close(record: PortRecord<Env>, cause: 'guest' | 'vm'): void {
    if (!record.open) return;
    record.open = false;
    record.backlog = undefined;
    this.#ports.delete(record.handle.id);
    record.controller.abort(abortError(`beamc port closed (${cause})`));
    try {
      record.driver.closed?.(record.handle, cause);
    } catch (error) {
      this.#report(error, record.handle);
    }
  }

  /**
   * A packet that cannot reach the guest through an open port, too large or refused by the
   * runtime, would leave a gap in its stream: the port fails with eio instead, so the owner
   * sees an exit signal or a DOWN and never waits for a frame that will not come.
   */
  #portDeliver(record: PortRecord<Env>, bytes: Uint8Array): boolean {
    if (!record.open || record.guestClosed) return false;
    if (bytes.length > this.#limits.maxFrameBytes) {
      record.handle.fail(new RangeError(`a ${bytes.length}-byte packet exceeds maxFrameBytes`));
      return false;
    }
    return this.#deliver(record.handle.id, bytes, record);
  }

  #portExit(record: PortRecord<Env>, reason: PortReason): void {
    if (!record.open) return;
    const code = isPortReason(reason) ? HOST_REASONS[reason] : HOST_REASONS.eio;
    record.open = false;
    record.backlog = undefined;
    this.#ports.delete(record.handle.id);
    record.controller.abort(abortError(`beamc port exited by the host (${reason})`));
    const id = record.handle.id;
    this.#outside(() => {
      if (this.#live && this.#wasm!.beamrt_wasm_port_exit(id, code) === HOST_OK) this.wake();
    });
  }

  // ---- host input ------------------------------------------------------------------

  /** Runs now between steps, or after the current step returns. */
  #outside(run: () => void): void {
    if (this.#inWasm) this.#deferred.push(run);
    else run();
  }

  deliver(dest: Term, bytes: Uint8Array): boolean {
    if (!this.#live) return false;
    if (!(bytes instanceof Uint8Array) || bytes.length > this.#limits.maxFrameBytes) return false;
    return this.#deliver(dest, bytes);
  }

  /** Delivers now, or after the step for a call made during one. */
  #deliver(dest: bigint, bytes: Uint8Array, port?: PortRecord<Env>): boolean {
    if (this.#inWasm) {
      // The caller was told true: a later failure is reported, and fails the port. The port
      // was open when this was queued; do not check again when it runs. finishPort during a
      // step queues its terminal frame, then exit() marks the port closed and queues the
      // port_exit: the frame must still go. Invariant: #deferred runs in queue order, so a
      // port's frames reach the guest before its port_exit. A port the guest closed in the
      // meantime makes beamrt_wasm_deliver fail, and fail() on a closed port does nothing.
      const copy = bytes.slice();
      this.#deferred.push(() => {
        if (!this.#deliverNow(dest, copy) && this.#live) this.#undelivered(dest, copy.length, port);
      });
      return true;
    }
    if (this.#deliverNow(dest, bytes)) return true;
    // A caller of Reactor.deliver sees the false; a port's stream must not go on with a gap.
    if (port && this.#live) this.#undelivered(dest, bytes.length, port);
    return false;
  }

  #undelivered(dest: bigint, length: number, port: PortRecord<Env> | undefined): void {
    // A port that is already closed lost nothing anyone waits for: no report.
    if (port && (!port.open || port.guestClosed)) return;
    const error = new Error(`the runtime refused a ${length}-byte packet for ${dest}`);
    if (port) port.handle.fail(error);
    else this.#report(error);
  }

  #deliverNow(dest: bigint, bytes: Uint8Array): boolean {
    if (!this.#live) return false;
    const wasm = this.#wasm!;
    let status: number;
    if (bytes.length === 0) {
      status = wasm.beamrt_wasm_deliver(dest, 0, 0);
    } else {
      const ptr = this.#stage(bytes);
      if (!ptr) return false;
      status = wasm.beamrt_wasm_deliver(dest, ptr, bytes.length);
    }
    if (status !== HOST_OK) return false;
    this.wake();
    return true;
  }

  /** Copies bytes into a reused guest buffer that grows by powers of two. */
  #stage(bytes: Uint8Array): number {
    const wasm = this.#wasm!;
    if (bytes.length > this.#scratchCap) {
      if (this.#scratchPtr) wasm.beamrt_wasm_free(this.#scratchPtr, this.#scratchCap);
      this.#scratchPtr = 0;
      this.#scratchCap = 0;
      let cap = MIN_SCRATCH;
      while (cap < bytes.length) cap *= 2;
      const ptr = wasm.beamrt_wasm_alloc(cap);
      if (!ptr) return 0;
      this.#scratchPtr = ptr;
      this.#scratchCap = cap;
    }
    // Rebuild the view: alloc may have grown memory.
    this.#view(this.#scratchPtr, bytes.length).set(bytes);
    return this.#scratchPtr;
  }

  setenv(key: string, value: string | null): void {
    if (this.#state === 'failed' || this.#state === 'disposed') {
      throw new Error(`the reactor has ${this.#state}`);
    }
    if (typeof key !== 'string' || !validEnvKey(key)) throw new RangeError(`invalid environment variable name ${key}`);
    if (value !== null && (typeof value !== 'string' || value.includes('\0'))) {
      throw new RangeError(`invalid value for environment variable ${key}`);
    }
    this.#outside(() => {
      if (this.#wasm && this.#state !== 'failed' && this.#state !== 'disposed') this.#applySetenv(key, value);
    });
  }

  #applySetenv(key: string, value: string | null): void {
    const k = utf8.encode(key);
    const v = value === null ? new Uint8Array() : utf8.encode(value);
    const both = new Uint8Array(k.length + v.length);
    both.set(k);
    both.set(v, k.length);
    const ptr = this.#stage(both.length ? both : Uint8Array.of(0));
    if (!ptr || this.#wasm!.beamrt_wasm_setenv(ptr, k.length, value === null ? -1 : v.length) !== HOST_OK) {
      throw new RangeError(`the runtime rejected environment variable ${key}`);
    }
  }

  use(driver: HostDriver<Env>): { dispose(): void } {
    return this.#registry.add(driver);
  }

  // ---- termination ----------------------------------------------------------------

  #finish(code: number): void {
    this.#exitCode = code;
    this.#state = 'exited';
    this.#teardown();
    this.#resolveExit(code);
  }

  #fail(error: unknown): void {
    if (!this.#live) return;
    this.#state = 'failed';
    this.#teardown();
    this.#rejectExit(error);
    if (this.#options.onFatal) {
      try {
        this.#options.onFatal(error);
      } catch (fatal) {
        this.#report(fatal);
      }
    }
  }

  dispose(reason?: unknown): void {
    if (this.#state === 'disposed') return;
    const live = this.#live;
    this.#state = 'disposed';
    if (live) {
      this.#teardown();
      this.#rejectExit(reason ?? abortError('the reactor was disposed'));
    }
    this.#wasm = undefined;
    this.#scratchPtr = 0;
    this.#scratchCap = 0;
  }

  #teardown(): void {
    this.#disarm();
    this.#requested = false;
    this.#deferred = [];
    this.#outbox = [];
    this.#outboxBytes = 0;
    this.#flushStdio(true);
    for (const record of [...this.#ports.values()]) this.#close(record, 'vm');
  }

  // ---- helpers ---------------------------------------------------------------------

  #view(ptr: number, len: number): Uint8Array {
    // Views are rebuilt on every use: memory.grow detaches the previous buffer.
    return new Uint8Array(this.#wasm!.memory.buffer, ptr >>> 0, len >>> 0);
  }

  #flushStdio(final: boolean): void {
    const writes = this.#writes;
    this.#writes = [];
    for (const [fd, bytes] of writes) {
      let state = this.#decoders.get(fd);
      if (!state) this.#decoders.set(fd, (state = { decoder: new TextDecoder(), partial: '' }));
      const text = state.partial + state.decoder.decode(bytes, { stream: true });
      const lines = text.split('\n');
      state.partial = lines.pop()!;
      for (const line of lines) this.#emit(fd, line);
    }
    if (final) {
      for (const [fd, state] of this.#decoders) {
        const rest = state.partial + state.decoder.decode();
        state.partial = '';
        if (rest) this.#emit(fd as 1 | 2, rest);
      }
    }
  }

  #emit(fd: 1 | 2, line: string): void {
    try {
      if (this.#options.stdio) this.#options.stdio(fd, line);
      else (fd === 2 ? console.error : console.log)(line);
    } catch (error) {
      this.#report(error);
    }
  }

  #report(error: unknown, port?: PortHandle<Env>): void {
    try {
      if (this.#options.onError) this.#options.onError(error, port);
      else console.error(port ? `beamc port ${port.name}:` : 'beamc reactor:', error);
    } catch {
      // A failing error handler has nowhere left to report.
    }
  }
}
