// Frame protocol v1: one port packet is one frame. Byte 0 is the op: 0x00-0x7F flow from
// guest to host and 0x80-0xFF from host to guest. Integers are unsigned big-endian.
// str = <<Len:32, Bytes:Len/binary>>, strs = <<N:16, str * N>>, kv = <<N:32, (str, str) * N>>.
// The Erlang side is erlang/src/beamc_wasm_frame.erl; test/vectors.json pins both.
//
// The reactor knows exactly two ops of this protocol, and no more: it sends CREDIT to the
// guest (0x8F) for PortHandle.credit, and ERROR (0xFF, reason badarg) when a guest breaks
// the protocol (a data frame past its credit, a step's backstop). It also reads the first
// byte of each guest frame to see whether it is one of the driver's dataOps. Every other op,
// including CREDIT to the host (0x0F), belongs to the driver.

import type { PortHandle } from './reactor.js';
import { limitsOf } from './internal.js';

/** Grants the host more bytes of guest data: <<16#0F, Bytes:32>>. */
export const OP_CREDIT_TO_HOST = 0x0f;
/** Grants the guest more bytes of host data: <<16#8F, Bytes:32>>. */
export const OP_CREDIT_TO_GUEST = 0x8f;
/** Terminal host error: <<255, Reason:str, Message:str>>. */
export const OP_ERROR = 0xff;

const encoder = new TextEncoder();
const decoder = new TextDecoder('utf-8', { fatal: true });

function checkUint(value: number, bits: 8 | 16 | 32): number {
  if (!Number.isInteger(value) || value < 0 || value >= 2 ** bits) {
    throw new RangeError(`${value} is not an unsigned ${bits}-bit integer`);
  }
  return value;
}

export class FrameWriter {
  #bytes = new Uint8Array(64);
  #length = 0;

  #reserve(extra: number): number {
    const at = this.#length;
    const need = at + extra;
    if (need > this.#bytes.length) {
      let size = this.#bytes.length * 2;
      while (size < need) size *= 2;
      const next = new Uint8Array(size);
      next.set(this.#bytes.subarray(0, at));
      this.#bytes = next;
    }
    this.#length = need;
    return at;
  }

  u8(v: number): this {
    checkUint(v, 8);
    const at = this.#reserve(1);
    this.#bytes[at] = v;
    return this;
  }

  u16(v: number): this {
    checkUint(v, 16);
    const at = this.#reserve(2);
    this.#bytes[at] = v >>> 8;
    this.#bytes[at + 1] = v & 0xff;
    return this;
  }

  u32(v: number): this {
    checkUint(v, 32);
    const at = this.#reserve(4);
    new DataView(this.#bytes.buffer, this.#bytes.byteOffset).setUint32(at, v);
    return this;
  }

  str(s: string | Uint8Array): this {
    const bytes = typeof s === 'string' ? encoder.encode(s) : s;
    this.u32(bytes.length);
    const at = this.#reserve(bytes.length);
    this.#bytes.set(bytes, at);
    return this;
  }

  strs(v: readonly string[]): this {
    this.u16(v.length);
    for (const s of v) this.str(s);
    return this;
  }

  kv(v: Iterable<readonly [string, string]>): this {
    const pairs = Array.from(v);
    this.u32(pairs.length);
    for (const [key, value] of pairs) this.str(key).str(value);
    return this;
  }

  rest(b: Uint8Array): this {
    // Reserve first: it may replace the buffer.
    const at = this.#reserve(b.length);
    this.#bytes.set(b, at);
    return this;
  }

  finish(): Uint8Array {
    return this.#bytes.slice(0, this.#length);
  }
}

export class FrameReader {
  readonly #bytes: Uint8Array;
  readonly #view: DataView;
  #at = 0;

  constructor(b: Uint8Array) {
    this.#bytes = b;
    this.#view = new DataView(b.buffer, b.byteOffset, b.byteLength);
  }

  #take(n: number): number {
    const at = this.#at;
    if (at + n > this.#bytes.length) throw new RangeError('truncated frame');
    this.#at = at + n;
    return at;
  }

  u8(): number {
    return this.#view.getUint8(this.#take(1));
  }

  u16(): number {
    return this.#view.getUint16(this.#take(2));
  }

  u32(): number {
    return this.#view.getUint32(this.#take(4));
  }

  /** A str field as raw bytes, without copying. */
  bytes(): Uint8Array {
    const length = this.u32();
    const at = this.#take(length);
    return this.#bytes.subarray(at, at + length);
  }

  /** A str field decoded as UTF-8. Invalid UTF-8 throws. */
  str(): string {
    return decoder.decode(this.bytes());
  }

  strs(): string[] {
    const out: string[] = [];
    for (let n = this.u16(); n > 0; --n) out.push(this.str());
    return out;
  }

  kv(): [string, string][] {
    const out: [string, string][] = [];
    for (let n = this.u32(); n > 0; --n) out.push([this.str(), this.str()]);
    return out;
  }

  /** The remaining bytes, without copying. */
  rest(): Uint8Array {
    const at = this.#at;
    this.#at = this.#bytes.length;
    return this.#bytes.subarray(at);
  }
}

/** <<Op, Data/binary>> in one allocation: the data frames of the streaming helpers. */
export function dataFrame(op: number, data: Uint8Array): Uint8Array {
  const frame = new Uint8Array(1 + data.length);
  frame[0] = op;
  frame.set(data, 1);
  return frame;
}

/** <<Op, Bytes:32>> */
export function creditFrame(op: typeof OP_CREDIT_TO_HOST | typeof OP_CREDIT_TO_GUEST, bytes: number): Uint8Array {
  return new FrameWriter().u8(op).u32(bytes).finish();
}

/** The longest prefix of `s` whose UTF-8 encoding fits `max` bytes, without splitting a character. */
function utf8Prefix(s: string, max: number): Uint8Array {
  const bytes = encoder.encode(s);
  if (bytes.length <= max) return bytes;
  let end = Math.max(0, max);
  while (end > 0 && (bytes[end]! & 0xc0) === 0x80) --end;
  return bytes.subarray(0, end);
}

/**
 * <<255, Reason:str, Message:str>>, at most `maxFrameBytes` long (64 KiB by default): the
 * reason is cut to 255 bytes and the message to the space left, on character boundaries.
 * An error frame that does not fit is never delivered.
 */
export function errorFrame(reason: string, message: string, maxFrameBytes = 64 * 1024): Uint8Array {
  const why = utf8Prefix(reason, 255);
  const text = utf8Prefix(message, maxFrameBytes - 9 - why.length);
  return new FrameWriter().u8(OP_ERROR).str(why).str(text).finish();
}

/**
 * Ends a port after its terminal frame (END, CLOSED, a reply): delivers `frame`, then
 * `port.exit('normal')`. If the frame cannot be delivered, the reactor has already failed
 * the port with eio, so the guest sees an error and never waits for an end that will not
 * come. Returns whether the frame was delivered.
 */
export function finishPort(port: PortHandle<any>, frame: Uint8Array): boolean {
  if (!port.deliver(frame)) return false;
  port.exit('normal');
  return true;
}

/** finishPort with an ERROR frame sized to the port's maxFrameBytes. */
export function failPort(port: PortHandle<any>, reason: string, message: string): boolean {
  return finishPort(port, errorFrame(reason, message, limitsOf(port).maxFrameBytes));
}

function noop(): void {}

/**
 * Pull mode: reads `source` only while the guest has granted credit (`credit`, which the
 * caller creates when the port opens and adds each CREDIT frame to; add() wakes the pump)
 * and delivers each
 * piece as `frame(chunk)`, at most maxFrameBytes - 1 data bytes per frame. Each frame costs
 * frameCost of its data bytes (frame headers are free). When the source ends it delivers `end()`.
 *
 * `done` resolves with 'ended' once the end frame is delivered, or with 'closed' when the
 * port closed first: by the guest, by the host, or because a frame could not be delivered,
 * which fails the port with eio. Then the pump has cancelled the source, and the caller
 * sends nothing more. 'closed' is never a normal end. `done` rejects with the source's
 * error: the caller decides what follows, such as failPort(). After 'ended' the caller
 * may continue, or finish with port.exit().
 */
export function pumpToGuest(
  port: PortHandle<any>,
  source: ReadableStream<Uint8Array>,
  frame: (chunk: Uint8Array) => Uint8Array,
  end: () => Uint8Array,
  credit: HostCredit,
): { readonly done: Promise<'ended' | 'closed'> } {
  const maxChunk = limitsOf(port).maxFrameBytes - 1;
  const reader = source.getReader();
  const onAbort = () => {
    reader.cancel(port.signal.reason).catch(noop);
    credit.wake();
  };
  port.signal.addEventListener('abort', onAbort, { once: true });
  const done = (async (): Promise<'ended' | 'closed'> => {
    try {
      let pending: Uint8Array = new Uint8Array();
      for (;;) {
        if (port.signal.aborted) return 'closed';
        // fit(0) is 0 while there is credit: then reading is allowed, as one frame would fit.
        const n = credit.fit(pending.length, maxChunk);
        if (n === undefined) {
          await credit.wait();
          continue;
        }
        if (pending.length === 0) {
          const next = await reader.read();
          if (port.signal.aborted) return 'closed';
          if (next.done) {
            return port.deliver(end()) ? 'ended' : 'closed';
          }
          if (!(next.value instanceof Uint8Array)) throw new TypeError('the source must yield Uint8Array chunks');
          pending = next.value;
          continue;
        }
        if (!port.deliver(frame(pending.subarray(0, n)))) {
          reader.cancel(port.signal.reason).catch(noop);
          return 'closed';
        }
        credit.spend(n);
        pending = pending.subarray(n);
      }
    } finally {
      port.signal.removeEventListener('abort', onAbort);
    }
  })();
  done.catch(noop);
  return {
    done,
  };
}

/**
 * What a data frame of `bytes` costs in credit: its size, and at least 1, so that a guest
 * cannot send empty frames without bound. Grants given back for sent frames use the same
 * cost. On the guest side beamc_wasm_port:frame_cost/1 is the same rule.
 */
export function frameCost(bytes: number): number {
  return Math.max(1, bytes);
}

/**
 * The credit the guest granted the host for delivering data, on one port: the twin of
 * PortHandle.credit, which the reactor keeps for the other direction. add() counts each CREDIT frame from the guest; spend() is called for every
 * data frame delivered, at frameCost. pumpToGuest, wsDriver and tcpDriver keep their
 * accounts here.
 */
export class HostCredit {
  #left = 0;
  #waiter: (() => void) | undefined;

  /**
   * Counts a grant from the guest, and wakes a wait(); anything but a positive safe integer
   * is ignored.
   */
  add(bytes: number): void {
    if (!(Number.isSafeInteger(bytes) && bytes > 0)) return;
    this.#left += bytes;
    this.wake();
  }

  /** Resolves at the next add() or wake(). One waiter at a time: a new wait() replaces it. */
  wait(): Promise<void> {
    return new Promise(resolve => {
      this.#waiter = resolve;
    });
  }

  /** Wakes a wait() without credit, when the waiter must look again (its port closed). */
  wake(): void {
    const resolve = this.#waiter;
    this.#waiter = undefined;
    resolve?.();
  }

  /**
   * The size of the next data frame for `pending` bytes: as many as fit the credit and
   * `maxChunk`, or undefined when no frame fits now. An empty frame needs 1.
   */
  fit(pending: number, maxChunk: number): number | undefined {
    if (this.#left <= 0) return undefined;
    return Math.min(pending, maxChunk, this.#left);
  }

  /** Spends the cost of a delivered data frame of `bytes`: frameCost(bytes). */
  spend(bytes: number): void {
    this.#left -= frameCost(bytes);
  }

  get left(): number {
    return this.#left;
  }
}

/**
 * Pull mode: a ReadableStream of guest data. Each pull() grants the guest the bytes the
 * stream's queue wants (up to the reactor's window), counted at
 * frameCost per chunk, with port.credit. Its data frames must be in the driver's dataOps:
 * the reactor then charges them and ends a port that sends past its credit, so push() only
 * sees what was granted. Feed the data of guest frames to push() (which keeps the chunk
 * without copying it: do not change it afterwards), and call end() or error() for the
 * guest's end or error. The stream errors if the port closes first. `opts.onCancel` runs
 * when the consumer cancels; what that means for the port is the caller's choice.
 */
export function streamFromGuest(
  port: PortHandle<any>,
  opts?: {
    onCancel?: (reason: unknown) => void;
  },
): {
  readable: ReadableStream<Uint8Array>;
  push(chunk: Uint8Array): void;
  end(): void;
  error(reason: unknown): void;
} {
  let controller!: ReadableStreamDefaultController<Uint8Array>;
  const credit = port.credit;
  let closed = false;
  const finish = () => {
    closed = true;
    port.signal.removeEventListener('abort', onAbort);
  };
  const onAbort = () => {
    if (closed) return;
    finish();
    controller.error(port.signal.reason);
  };
  port.signal.addEventListener('abort', onAbort, { once: true });
  const readable = new ReadableStream<Uint8Array>(
    {
      start(c) {
        controller = c;
      },
      pull(c) {
        const want = (c.desiredSize ?? 0) - credit.left;
        if (want > 0 && !closed) credit.grant(want);
      },
      cancel(reason) {
        if (closed) return;
        finish();
        opts?.onCancel?.(reason);
      },
    },
    // Queued chunks count at their credit cost: empty ones fill the queue as well.
    { highWaterMark: limitsOf(port).window, size: chunk => frameCost(chunk.byteLength) },
  );
  return {
    readable,
    push(chunk) {
      if (closed) return;
      // Already paid: the reactor charged the frame before the driver saw it.
      // Taken as is, not copied: the caller hands over a chunk it no longer changes.
      controller.enqueue(chunk);
    },
    end() {
      if (closed) return;
      finish();
      controller.close();
    },
    error(reason) {
      if (closed) return;
      finish();
      controller.error(reason);
    },
  };
}
