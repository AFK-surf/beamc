// The core reactor: one BEAM VM per Wasm instance, driven in bounded slices between
// macrotasks. It knows host ports only through the HostDriver interface.

import {
  EPROTONOSUPPORT, EXITED, FATAL_BLOCK_BYTES, FATAL_FIELDS, FATAL_INTERNAL_ERROR, FATAL_OUT_OF_MEMORY, FATAL_MAGIC, HOST_ABI_VERSION, HOST_BUSY, HOST_OK, HOST_REASONS, HOST_SOCKETS, IDLE,
  MORE_WORK, RANDOM_CHUNK, STEP_ERROR,
  WAIT_TIMER, isPortReason, type PortEnd, type PortReason, type Term,
} from './abi.js';
import { defaultAdapter, type RuntimeAdapter, type WasmSource } from './adapter.js';
import { registerLimits, type Limits } from './internal.js';
import { OP_CREDIT_TO_GUEST, creditFrame, failPort, frameCost } from './protocol.js';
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
  /**
   * Guest stdout (1) and stderr (2), as text decoded from UTF-8 incrementally per fd, in the
   * chunks the guest wrote: not split into lines. When the VM ends, each fd that wrote gets one
   * last call with `end` true (and what the decoder still held, perhaps ''). `stdioLines`
   * turns this into lines. Default: `stdioLines` to console.log and console.error.
   */
  stdio?(fd: 1 | 2, text: string, end: boolean): void;
  onError?(error: unknown, port?: PortHandle<Env>): void;
  onFatal?(error: unknown): void;
  limits?: {
    /**
     * Ports open, or closed with a platform resource not yet released (PortHandle.hold), at
     * most. Default 1024.
     */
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
  /**
   * The guest-to-host ops (0x00-0x7F, the first byte of a frame of protocol v1) whose frames
   * carry data the host may hold. The reactor charges each such frame frameCost(its length
   * - 1) of the port's credit as the guest sends it, before copying it; a frame past the
   * credit is not copied and ends the port with badarg. The invariant: a port holds at most
   * the credit granted plus one head frame (at most maxFrameBytes), and an instance at most
   * the sum of credit plus maxOpenPorts x maxFrameBytes. A head frame (CONNECT, REQUEST,
   * CALL, ingress's RESPONSE) arrives before any credit for its data, so it is not a data op;
   * every other frame whose data the driver keeps beyond `command` (buffers, queues, writes
   * out asynchronously) must be one. `[]` for none.
   */
  readonly dataOps: readonly number[];
  /** Synchronous admission inside the step. Must not have side effects. */
  admit?(name: string, env: Env): true | Exclude<PortReason, 'normal'>;
  /**
   * Called after the step, in guest event order, and synchronous: a driver that sets up
   * something asynchronously says when it is ready in its own protocol. A returned promise is
   * a driver error and fails the port.
   */
  open(port: PortHandle<Env>): void;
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
  /**
   * What the guest may still send in frames of the driver's `dataOps`. grant() delivers a
   * CREDIT frame (0x8F) and counts it; false if it could not be delivered (nothing counted).
   * The reactor spends it: a driver only grants, when the data it holds is consumed.
   */
  readonly credit: { grant(bytes: number): boolean; readonly left: number };
  /**
   * Holds this port's place in `limits.maxOpenPorts` while the driver holds a platform
   * resource for it (a socket, a fetch): call when acquiring it and call the returned
   * function once the resource is really released. A closed port whose resources are not all
   * released still counts. Calling the release function again does nothing.
   */
  hold(): () => void;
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
  /** After a trap: where the runtime wrote why (FATAL_* in abi.ts). Optional. */
  beamrt_wasm_fatal?: () => number;
}

/**
 * The guest ran out of memory: its runtime said so before it trapped (`beamrt_wasm_fatal`).
 * What `exited` rejects with and `onFatal` receives then; other traps keep their
 * WebAssembly.RuntimeError.
 */
/**
 * The runtime ended the instance on an internal error (FATAL_INTERNAL_ERROR): one of its own
 * checks failed, or the runtime panicked (then `requested` is 0). A defect of the runtime,
 * not of the guest or the load: not something to retry as a matter of course.
 */
export class RuntimeInternalError extends Error {
  readonly reason = 'internal' as const;

  constructor(
    /** Bytes the failed check needed (saturated at 2^32 - 1). */
    readonly requested: number,
    /** The linear memory's size then, in bytes. */
    readonly memory: number,
    options?: { cause?: unknown },
  ) {
    super(`the beamc runtime ended on an internal error (a failed check or a panic): ${requested} bytes needed, ${memory} bytes of linear memory`, options);
    this.name = 'RuntimeInternalError';
  }
}

export class GuestOutOfMemory extends Error {
  readonly reason = 'enomem' as const;

  constructor(
    /** Bytes the failed allocation asked for (saturated at 2^32 - 1). */
    readonly requested: number,
    /** The linear memory's size then, in bytes. */
    readonly memory: number,
    options?: { cause?: unknown },
  ) {
    super(`the guest ran out of memory: ${requested} bytes requested, ${memory} bytes of linear memory`, options);
    this.name = 'GuestOutOfMemory';
  }
}

type GuestEvent =
  | { kind: 'open'; port: PortRecord<any> }
  | { kind: 'command'; port: PortRecord<any>; payload: Uint8Array }
  | { kind: 'closed'; port: PortRecord<any> }
  | { kind: 'overrun'; port: PortRecord<any> };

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
  /** The port's credit for frames of the driver's dataOps. */
  credit: number;
  /** Unreleased hold() calls; a closed port with any counts in #lingering. */
  holds: number;
  lingering: boolean;
  /** The guest sent data past its credit: its later commands are dropped, and the port ends. */
  overrun: boolean;
}

export const DEFAULT_MAX_FRAME_BYTES = 64 * 1024;
export const DEFAULT_WINDOW = 256 * 1024;
/** The default of limits.maxOpenPorts: Linux's usual soft RLIMIT_NOFILE, as each socket is a descriptor on Node and Bun. */
export const DEFAULT_MAX_OPEN_PORTS = 1024;

// Time slices use AIMD in the time domain: a step that used its whole budget and finished
// early adds the reductions of a tenth of the target at the measured rate (at most
// doubling), and a step that overran halves the budget. A fixed additive step in
// reductions cannot work: one millisecond is 10^4 to 10^6 reductions depending on load.
const QUANTUM = 4000;
const INITIAL_TIME_BUDGET = 8 * QUANTUM;
const MIN_BUDGET = QUANTUM;
const MAX_BUDGET = 0x7fffffff;
// Frames outside every driver's dataOps are not charged to credit: one step may queue at
// most this many maxFrameBytes of them, across all ports (at frameCost each). Past it
// port_command answers HOST_BUSY: the runtime keeps the frame, its sender waits, and the
// next step goes on. Data frames are bounded by the credit granted.
const OUTBOX_FRAMES = 64;
const MIN_SCRATCH = 4096;

const utf8 = new TextEncoder();
const names = new TextDecoder('utf-8', { fatal: true });

function abortError(message: string): Error {
  return typeof DOMException === 'function'
    ? new DOMException(message, 'AbortError')
    : Object.assign(new Error(message), { name: 'AbortError' });
}

function portAbort(message: string, end: PortEnd): Error {
  return Object.assign(abortError(message), { portEnd: end });
}

function validEnvKey(key: string): boolean {
  return key.length > 0 && !key.includes('=') && !key.includes('\0');
}

function noop(): void {}

/**
 * Turns `ReactorOptions.stdio` chunks into lines for `onLine`, per fd, without the '\n'. A
 * line longer than `maxLine` (UTF-16 code units, default 8,192) comes in pieces of at most
 * `maxLine`, each passed on as a line of its own and never splitting a surrogate pair, so
 * at most `maxLine` is held per fd. What is left when the VM ends is passed on as a last line.
 */
export function stdioLines(
  onLine: (fd: 1 | 2, line: string) => void,
  options: { maxLine?: number } = {},
): (fd: 1 | 2, text: string, end: boolean) => void {
  const maxLine = options.maxLine ?? 8192;
  if (!Number.isInteger(maxLine) || maxLine < 2) throw new RangeError('maxLine must be an integer of at least 2');
  const held = new Map<1 | 2, string>();
  return (fd, text, end) => {
    let line = held.get(fd) ?? '';
    let from = 0;
    for (;;) {
      const newline = text.indexOf('\n', from);
      const piece = line + text.slice(from, newline === -1 ? text.length : newline);
      // Pass on whole maxLine pieces; `line` keeps at most maxLine.
      let at = 0;
      while (piece.length - at > maxLine) {
        let cut = at + maxLine;
        const unit = piece.charCodeAt(cut - 1);
        if (unit >= 0xd800 && unit <= 0xdbff) cut -= 1;
        onLine(fd, piece.slice(at, cut));
        at = cut;
      }
      line = piece.slice(at);
      if (newline === -1) break;
      onLine(fd, line);
      line = '';
      from = newline + 1;
    }
    if (end) {
      if (line) onLine(fd, line);
      held.delete(fd);
    } else {
      held.set(fd, line);
    }
  };
}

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
  /** Closed ports whose drivers still hold a platform resource (PortHandle.hold). */
  #lingering = 0;
  /** frameCost of the uncharged frames queued in this step, across ports. */
  #uncharged = 0;
  readonly #dataOps = new WeakMap<HostDriver<Env>, Uint8Array>();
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
  #writes: Array<[1 | 2, Uint8Array]> = [];
  readonly #decoders = new Map<1 | 2, TextDecoder>();
  readonly #stdio: (fd: 1 | 2, text: string, end: boolean) => void;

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
    this.#stdio = options.stdio ?? stdioLines((fd, line) => (fd === 2 ? console.error : console.log)(line));
    this.#env = options.env as Env;
    const limits = options.limits ?? {};
    this.#limits = Object.freeze({
      maxFrameBytes: limits.maxFrameBytes ?? DEFAULT_MAX_FRAME_BYTES,
      window: limits.window ?? DEFAULT_WINDOW,
    });
    if (!(this.#limits.maxFrameBytes >= 16) || !(this.#limits.window >= 1)) {
      throw new RangeError('limits.maxFrameBytes must be at least 16 and limits.window at least 1');
    }
    this.#maxOpenPorts = limits.maxOpenPorts ?? DEFAULT_MAX_OPEN_PORTS;
    this.#budget = adapter.slice.kind === 'reds' ? adapter.slice.reds : INITIAL_TIME_BUDGET;
    this.#exited = new Promise<number>((resolve, reject) => {
      this.#resolveExit = resolve;
      this.#rejectExit = reject;
    });
    // Callers that never await `exited` must not see an unhandled rejection.
    this.#exited.catch(noop);
    for (const driver of options.drivers ?? []) this.use(driver);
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
      ...Object.fromEntries(HOST_SOCKETS.map((name) => [name, () => -EPROTONOSUPPORT])),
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
        if (record.overrun) return HOST_OK;
        // Paid before the host copies it. A data frame comes from the port's credit: past it
        // is the guest breaking the protocol, so the frame is not copied and the port ends
        // with badarg after the commands queued before (never HOST_BUSY). Any other frame
        // comes from the step's budget: past it the frame is not copied, and the answer is
        // HOST_BUSY, as no protocol was broken; the runtime offers it again next step.
        const data = len > 0 && this.#dataOps.get(record.driver)![this.#view(ptr, 1)[0]!] === 1;
        const cost = frameCost(data ? len - 1 : len);
        if (data) {
          if (cost > record.credit) {
            record.overrun = true;
            this.#outbox.push({ kind: 'overrun', port: record });
            return HOST_OK;
          }
          record.credit -= cost;
        } else {
          // Progress, as agreed with the runtime: a step's first frame is always taken (a frame
          // is at most maxFrameBytes, the budget 64 of them), or a busy sender could wait
          // forever. `#uncharged > 0` keeps that true whatever the limits.
          if (this.#uncharged > 0 && this.#uncharged + cost > OUTBOX_FRAMES * this.#limits.maxFrameBytes) {
            return HOST_BUSY;
          }
          this.#uncharged += cost;
        }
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
    if (this.#ports.size + this.#lingering >= this.#maxOpenPorts) return HOST_REASONS.emfile;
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
      driver, controller, open: true, guestClosed: false, overrun: false,
      credit: 0, holds: 0, lingering: false, handle: undefined!,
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
      credit: Object.freeze({
        grant(bytes: number): boolean {
          if (!(Number.isSafeInteger(bytes) && bytes > 0)) return true;
          if (!core.#portDeliver(record, creditFrame(OP_CREDIT_TO_GUEST, bytes))) return false;
          record.credit += bytes;
          return true;
        },
        get left() {
          return record.credit;
        },
      }),
      hold(): () => void {
        record.holds += 1;
        if (!record.open && !record.lingering) {
          record.lingering = true;
          core.#lingering += 1;
        }
        let held = true;
        return () => {
          if (!held) return;
          held = false;
          record.holds -= 1;
          if (record.holds === 0 && record.lingering) {
            record.lingering = false;
            core.#lingering -= 1;
          }
        };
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
    try {
      this.#initialize(exports);
    } catch (error) {
      // A trap, or memory the instance does not have, says why in the runtime's FatalBlock.
      throw this.#fatalCause(error);
    }
    // Guest code starts in a new macrotask, after createReactor's caller has the reactor.
    this.#kick(this.#adapter.yieldTask());
  }

  #initialize(exports: WasmExports): void {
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
  }

  #init(wasm: WasmExports): number {
    const desc = wasm.beamc_program_desc.value as number;
    const argv = this.#options.argv;
    if (!argv) return wasm.beamrt_wasm_init(desc);
    const strings = argv.map(arg => utf8.encode(`${arg}\0`));
    const table = 4 * strings.length;
    const size = Math.max(1, table + strings.reduce((sum, s) => sum + s.length, 0));
    const ptr = wasm.beamrt_wasm_alloc(size);
    if (!ptr) throw new GuestOutOfMemory(size, wasm.memory.buffer.byteLength);
    try {
      const pointers = new DataView(wasm.memory.buffer, ptr, table);
      let at = ptr + table;
      strings.forEach((bytes, index) => {
        pointers.setUint32(4 * index, at, true);
        new Uint8Array(wasm.memory.buffer, at, bytes.length).set(bytes);
        at += bytes.length;
      });
    } catch (error) {
      wasm.beamrt_wasm_free(ptr, size);
      throw error;
    }
    // If this throws, the instance is done: no export but beamrt_wasm_fatal may be called
    // afterwards, so the buffer is not freed (the instance is dropped anyway).
    const status = wasm.beamrt_wasm_init_argv(desc, strings.length, ptr);
    wasm.beamrt_wasm_free(ptr, size);
    return status;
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
    this.#uncharged = 0;
    for (const event of events) {
      const record = event.port;
      if (event.kind === 'closed') {
        this.#close(record, 'guest');
        continue;
      }
      if (!record.open) continue;
      if (event.kind === 'overrun') {
        failPort(record.handle, 'badarg', 'the guest sent more data than it was granted');
      } else if (event.kind === 'open') {
        this.#call(record, () => {
          const result: unknown = record.driver.open(record.handle);
          if (typeof (result as PromiseLike<void> | undefined)?.then === 'function') {
            // Its outcome no longer matters, but a rejection must not go unhandled.
            (result as PromiseLike<void>).then(undefined, error => this.#report(error, record.handle));
            throw new TypeError(`the driver of ${record.handle.name} returned a promise from open(): open is synchronous`);
          }
        });
      } else {
        this.#command(record, event.payload);
      }
    }
  }

  #command(record: PortRecord<Env>, payload: Uint8Array): void {
    if (record.open) this.#call(record, () => record.driver.command(record.handle, payload));
  }

  /** Runs a driver callback. A throw or rejection fails the port. */
  #call(record: PortRecord<Env>, body: () => void | Promise<void>): void {
    let result: void | Promise<void>;
    try {
      result = body();
    } catch (error) {
      record.handle.fail(error);
      return;
    }
    if (result && typeof (result as Promise<void>).then === 'function') {
      (result as Promise<void>).then(undefined, error => record.handle.fail(error));
    }
  }

  /** The port is gone in the guest: guest close, VM exit, failure or disposal. */
  #close(record: PortRecord<Env>, cause: 'guest' | 'vm'): void {
    if (!record.open) return;
    this.#closed(record);
    this.#ports.delete(record.handle.id);
    record.controller.abort(portAbort(`beamc port closed (${cause})`, { by: cause }));
    try {
      record.driver.closed?.(record.handle, cause);
    } catch (error) {
      this.#report(error, record.handle);
    }
  }

  /** Marks the port closed; with resources still held, its place in maxOpenPorts stays taken. */
  #closed(record: PortRecord<Env>): void {
    record.open = false;
    if (record.holds > 0 && !record.lingering) {
      record.lingering = true;
      this.#lingering += 1;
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
    this.#closed(record);
    this.#ports.delete(record.handle.id);
    record.controller.abort(portAbort(`beamc port exited by the host (${reason})`, { by: 'host', reason }));
    const id = record.handle.id;
    this.#outside(() => {
      if (!this.#live) return;
      let status: number;
      try {
        status = this.#wasm!.beamrt_wasm_port_exit(id, code);
      } catch (error) {
        this.#fail(error);
        return;
      }
      if (status === HOST_OK) this.wake();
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
    try {
      status = bytes.length === 0
        ? wasm.beamrt_wasm_deliver(dest, 0, 0)
        : wasm.beamrt_wasm_deliver(dest, this.#stage(bytes), bytes.length);
    } catch (error) {
      // A trap, or bytes the instance has no memory for: the instance ends.
      this.#fail(error);
      return false;
    }
    if (status !== HOST_OK) return false;
    this.wake();
    return true;
  }

  /**
   * Copies bytes into a reused guest buffer that grows by powers of two. When the doubled
   * size does not fit, the exact size is tried; when that does not either, the instance's
   * memory cannot take what the host must hand over: GuestOutOfMemory, and the instance ends.
   */
  #stage(bytes: Uint8Array): number {
    const wasm = this.#wasm!;
    if (bytes.length > this.#scratchCap) {
      if (this.#scratchPtr) wasm.beamrt_wasm_free(this.#scratchPtr, this.#scratchCap);
      this.#scratchPtr = 0;
      this.#scratchCap = 0;
      let cap = MIN_SCRATCH;
      while (cap < bytes.length) cap *= 2;
      let ptr = wasm.beamrt_wasm_alloc(cap);
      if (!ptr && cap > bytes.length) ptr = wasm.beamrt_wasm_alloc((cap = bytes.length));
      if (!ptr) throw new GuestOutOfMemory(bytes.length, wasm.memory.buffer.byteLength);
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
      if (!this.#wasm || this.#state === 'failed' || this.#state === 'disposed') return;
      try {
        this.#applySetenv(key, value);
      } catch (error) {
        // The variable was checked above, when setenv was called, by the runtime's own rules
        // (a nonempty name without '=' or NUL, a value without NUL; TextEncoder only makes
        // valid UTF-8), so the runtime refuses nothing here for its content. What can fail
        // is the host or the runtime: a trap or memory the instance does not have ends the
        // instance, and a refusal (a defect) is a RangeError, thrown to the caller when this
        // runs at once and, when deferred during a step, failing the instance from the run
        // loop.
        if (error instanceof RangeError) throw error;
        this.#fail(error);
      }
    });
  }

  #applySetenv(key: string, value: string | null): void {
    const k = utf8.encode(key);
    const v = value === null ? new Uint8Array() : utf8.encode(value);
    const both = new Uint8Array(k.length + v.length);
    both.set(k);
    both.set(v, k.length);
    const ptr = this.#stage(both.length ? both : Uint8Array.of(0));
    if (this.#wasm!.beamrt_wasm_setenv(ptr, k.length, value === null ? -1 : v.length) !== HOST_OK) {
      throw new RangeError(`the runtime rejected environment variable ${key}`);
    }
  }

  use(driver: HostDriver<Env>): { dispose(): void } {
    const ops = (driver as { dataOps?: unknown }).dataOps;
    if (!Array.isArray(ops) || !ops.every(op => Number.isInteger(op) && op >= 0 && op <= 0x7f)) {
      throw new TypeError('a host driver needs a dataOps array of guest-to-host ops (0x00-0x7F)');
    }
    const mask = new Uint8Array(0x80);
    for (const op of ops) mask[op] = 1;
    this.#dataOps.set(driver, mask);
    return this.#registry.add(driver);
  }

  // ---- termination ----------------------------------------------------------------

  /**
   * Why an export threw (any of them: init, step, deliver, port_exit, setenv, alloc), as the
   * runtime recorded it (beamrt_wasm_fatal, read once, the only export called afterwards):
   * out of memory becomes GuestOutOfMemory. Anything else stays as it was.
   */
  #fatalCause(error: unknown): unknown {
    const fatal = this.#wasm?.beamrt_wasm_fatal;
    if (error instanceof GuestOutOfMemory || typeof fatal !== 'function') return error;
    try {
      const at = fatal() >>> 0;
      const view = new DataView(this.#wasm!.memory.buffer);
      if (at === 0 || at + FATAL_BLOCK_BYTES > view.byteLength) return error;
      const field = (offset: number) => view.getUint32(at + offset, true);
      if (field(FATAL_FIELDS.magic) !== FATAL_MAGIC) return error;
      const requested = field(FATAL_FIELDS.requested);
      const memory = field(FATAL_FIELDS.memory);
      switch (field(FATAL_FIELDS.kind)) {
        case FATAL_OUT_OF_MEMORY: return new GuestOutOfMemory(requested, memory, { cause: error });
        case FATAL_INTERNAL_ERROR: return new RuntimeInternalError(requested, memory, { cause: error });
        default: return error;
      }
    } catch {
      return error;
    }
  }

  #finish(code: number): void {
    this.#exitCode = code;
    this.#state = 'exited';
    this.#teardown();
    this.#resolveExit(code);
  }

  #fail(error: unknown): void {
    if (!this.#live) return;
    error = this.#fatalCause(error);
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
    this.#uncharged = 0;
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
    // Each write is decoded once, as it comes: nothing already passed on is scanned again.
    for (const [fd, bytes] of writes) {
      let decoder = this.#decoders.get(fd);
      if (!decoder) this.#decoders.set(fd, (decoder = new TextDecoder()));
      const text = decoder.decode(bytes, { stream: true });
      if (text) this.#emit(fd, text, false);
    }
    if (final) {
      for (const [fd, decoder] of this.#decoders) this.#emit(fd, decoder.decode(), true);
      this.#decoders.clear();
    }
  }

  #emit(fd: 1 | 2, text: string, end: boolean): void {
    try {
      this.#stdio(fd, text, end);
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
