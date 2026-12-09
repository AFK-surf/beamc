const OK = 0;
const ABI_VERSION = 2;
const MORE_WORK = 0;
const WAIT_TIMER = 1;
const IDLE = 2;
const EXITED = 3;
const QUANTUM = 4000n;
const PACKET_LIMIT = 64 * 1024;
const QUEUE_LIMIT = 64;
const RANDOM_CHUNK = 65536;
// Host reason codes shared with beamc_wasm_abi::HostReason.
export const REASONS = Object.freeze({
  normal: 0, eio: 1, enoent: 2, eacces: 3, enotsup: 4, enomem: 5,
  emfile: 6, econnrefused: 7, econnreset: 8, etimedout: 9, epipe: 10,
});
const nextTask = () => new Promise(resolve => setTimeout(resolve, 0));
const utf8 = new TextEncoder();
const names = new TextDecoder();

export class Reactor {
  #wasm;
  #running;
  #failure;
  #requested = false;
  #exitCode;
  #clock = 0n;
  #wall = 0n;
  #inStep = false;
  #outbox = [];

  constructor(module, {
    setAlarm, deleteAlarm, onOpen, onPacket, onClosed, write, env = {},
    admit = () => REASONS.normal, now = Date.now, yieldTask = nextTask,
  }) {
    this.setAlarm = setAlarm;
    this.deleteAlarm = deleteAlarm;
    this.onOpen = onOpen;
    this.onPacket = onPacket;
    this.onClosed = onClosed;
    this.now = now;
    this.yieldTask = yieldTask;
    // Imports must not throw through Wasm: a failure ends the instance after the step.
    const guard = (fallback, body) => (...args) => {
      try {
        return body(...args);
      } catch (error) {
        this.#failure ??= error;
        return fallback;
      }
    };
    const { exports } = new WebAssembly.Instance(module, {
      beamrt_host: {
        // Both clocks hold one sample for the whole step.
        monotonic_ms: () => this.#clock,
        system_time_ms: () => this.#wall,
        write: guard(-1, (fd, ptr, len) => {
          write?.(fd, this.#view(ptr, len).slice());
          return len;
        }),
        port_open: guard(REASONS.eio, (port, ptr, len) => {
          const reason = admit(names.decode(this.#view(ptr, len)));
          if (reason === REASONS.normal) this.#outbox.push({ kind: "open", port });
          return reason;
        }),
        port_command: guard(-1, (port, ptr, len) => {
          if (len > PACKET_LIMIT || this.#outbox.length >= QUEUE_LIMIT) return -1;
          this.#outbox.push({ kind: "command", port, payload: this.#view(ptr, len).slice() });
          return OK;
        }),
        port_closed: guard(undefined, port => {
          this.#outbox.push({ kind: "closed", port });
        }),
        random_bytes: guard(1, (ptr, len) => {
          for (let offset = 0; offset < len; offset += RANDOM_CHUNK) {
            crypto.getRandomValues(this.#view(ptr + offset, Math.min(RANDOM_CHUNK, len - offset)));
          }
          return OK;
        }),
      },
    });
    this.#wasm = exports;
    if (exports.beamrt_wasm_abi_version?.() !== ABI_VERSION) {
      throw new Error(`the guest needs beamrt host ABI ${ABI_VERSION}`);
    }
    // The guest can read these from its first step.
    for (const [key, value] of Object.entries(env)) this.setenv(key, value);
    if (exports.beamrt_wasm_init(exports.beamc_program_desc.value) !== OK) {
      throw new Error("beamc reactor initialization failed");
    }
  }

  #view(ptr, len) {
    return new Uint8Array(this.#wasm.memory.buffer, ptr >>> 0, len >>> 0);
  }

  #withBuffer(bytes, use) {
    const wasm = this.#wasm;
    const size = Math.max(bytes.length, 1);
    const ptr = wasm.beamrt_wasm_alloc(size);
    if (!ptr) throw new Error("reactor allocation failed");
    try {
      this.#view(ptr, bytes.length).set(bytes);
      return use(ptr);
    } finally {
      wasm.beamrt_wasm_free(ptr, size);
    }
  }

  #outsideStep() {
    if (this.#failure) throw this.#failure;
    if (this.#inStep) throw new Error("call the reactor after its step returns");
  }

  deliver(dest, bytes) {
    this.#outsideStep();
    if (this.#exitCode !== undefined) throw new Error(`reactor has exited (${this.#exitCode})`);
    if (bytes.length > PACKET_LIMIT) throw new RangeError("packet exceeds 64 KiB");
    const status = bytes.length === 0
      ? this.#wasm.beamrt_wasm_deliver(dest, 0, 0)
      : this.#withBuffer(bytes, ptr => this.#wasm.beamrt_wasm_deliver(dest, ptr, bytes.length));
    if (status !== OK) throw new Error("reactor delivery failed");
    this.#requested = true;
  }

  /** Ends a host port: `normal` like a driver exit, another reason like a driver failure. */
  portExit(port, reason = "normal") {
    this.#outsideStep();
    const code = REASONS[reason];
    if (code === undefined) throw new RangeError(`unknown port reason ${reason}`);
    const status = this.#wasm.beamrt_wasm_port_exit(port, code);
    this.#requested = true;
    return status === OK;
  }

  /** Sets or, for null, unsets a variable the guest reads with os:getenv. */
  setenv(key, value) {
    this.#outsideStep();
    const k = utf8.encode(key);
    const v = value === null ? new Uint8Array() : utf8.encode(value);
    const both = new Uint8Array(k.length + v.length);
    both.set(k);
    both.set(v, k.length);
    const status = this.#withBuffer(
      both, ptr => this.#wasm.beamrt_wasm_setenv(ptr, k.length, value === null ? -1 : v.length));
    if (status !== OK) throw new RangeError(`invalid environment variable ${key}`);
  }

  wake() {
    if (this.#failure) return Promise.reject(this.#failure);
    this.#requested = true;
    this.#running ??= Promise.resolve().then(() => this.#pump()).catch(error => {
      this.#failure = error;
      throw error;
    }).finally(() => {
      this.#running = undefined;
      if (this.#requested && this.#exitCode === undefined && !this.#failure) {
        return this.wake();
      }
    });
    return this.#running;
  }

  async #pump() {
    while (this.#requested && this.#exitCode === undefined) {
      this.#requested = false;
      const now = BigInt(this.now());
      if (now > this.#clock) this.#clock = now;
      this.#wall = now;
      this.#inStep = true;
      let result;
      try {
        result = this.#wasm.beamrt_wasm_step(this.#clock, QUANTUM);
      } finally {
        this.#inStep = false;
      }
      if (this.#failure) throw this.#failure;
      if (result === -1n) throw new Error("beamc reactor rejected step");
      const events = this.#outbox;
      this.#outbox = [];
      for (const { kind, port, payload } of events) {
        // Imports have returned, so a handler may now call deliver or portExit.
        if (kind === "open") this.onOpen?.(port, this);
        else if (kind === "command") this.onPacket?.(port, payload, this);
        else this.onClosed?.(port, this);
      }
      switch (Number(result & 255n)) {
        case MORE_WORK:
          this.#requested = true;
          await this.yieldTask();
          break;
        case WAIT_TIMER: {
          const delay = BigInt.asUintN(64, result) >> 8n;
          const deadline = this.#clock + delay;
          const safe = BigInt(Number.MAX_SAFE_INTEGER);
          await this.setAlarm(Number(deadline < safe ? deadline : safe));
          break;
        }
        case IDLE:
          await this.deleteAlarm();
          break;
        case EXITED:
          this.#exitCode = Number(result >> 8n);
          if (this.#wasm.beamrt_wasm_exit_code() !== this.#exitCode) {
            throw new Error("inconsistent reactor exit status");
          }
          await this.deleteAlarm();
          break;
        default:
          throw new Error(`unknown beamc reactor status ${result}`);
      }
    }
  }

  get exitCode() {
    return this.#exitCode;
  }
}
