const OK = 0;
const MORE_WORK = 0;
const WAIT_TIMER = 1;
const IDLE = 2;
const EXITED = 3;
const QUANTUM = 4000n;
const PACKET_LIMIT = 64 * 1024;
const QUEUE_LIMIT = 64;
const nextTask = () => new Promise(resolve => setTimeout(resolve, 0));

export class Reactor {
  #wasm;
  #running;
  #failure;
  #requested = false;
  #exitCode;
  #clock = 0n;
  #outbox = [];

  constructor(module, { setAlarm, deleteAlarm, onPacket, write, now = Date.now, yieldTask = nextTask }) {
    this.setAlarm = setAlarm;
    this.deleteAlarm = deleteAlarm;
    this.onPacket = onPacket;
    this.now = now;
    this.yieldTask = yieldTask;
    const { exports } = new WebAssembly.Instance(module, {
      beamrt_host: {
        monotonic_ms: () => this.#clock,
        system_time_ms: () => BigInt(now()),
        write: (fd, ptr, len) => {
          write?.(fd, this.#view(ptr, len).slice());
          return len;
        },
        port_command: (port, ptr, len) => {
          if (len > PACKET_LIMIT || this.#outbox.length >= QUEUE_LIMIT) return -1;
          this.#outbox.push({ port, payload: this.#view(ptr, len).slice() });
          return OK;
        },
      },
    });
    this.#wasm = exports;
    if (exports.beamrt_wasm_init(exports.beamc_program_desc.value) !== OK) {
      throw new Error("beamc reactor initialization failed");
    }
  }

  #view(ptr, len) {
    return new Uint8Array(this.#wasm.memory.buffer, ptr >>> 0, len >>> 0);
  }

  deliver(dest, bytes) {
    if (this.#failure) throw this.#failure;
    if (this.#exitCode !== undefined) throw new Error(`reactor has exited (${this.#exitCode})`);
    if (bytes.length > PACKET_LIMIT) throw new RangeError("packet exceeds 64 KiB");
    const wasm = this.#wasm;
    const ptr = bytes.length === 0 ? 0 : wasm.beamrt_wasm_alloc(bytes.length);
    if (bytes.length !== 0 && !ptr) throw new Error("reactor allocation failed");
    try {
      if (ptr) this.#view(ptr, bytes.length).set(bytes);
      if (wasm.beamrt_wasm_deliver(dest, ptr, bytes.length) !== OK) {
        throw new Error("reactor delivery failed");
      }
    } finally {
      if (ptr) wasm.beamrt_wasm_free(ptr, bytes.length);
    }
    this.#requested = true;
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
      const result = this.#wasm.beamrt_wasm_step(this.#clock, QUANTUM);
      if (result === -1n) throw new Error("beamc reactor rejected step");
      const packets = this.#outbox;
      this.#outbox = [];
      for (const { port, payload } of packets) {
        // Imports have returned, so a handler may now call deliver.
        this.onPacket?.(port, payload, this);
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
