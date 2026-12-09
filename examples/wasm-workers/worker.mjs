import module from "./guest.wasm";
import { Reactor } from "./reactor.mjs";

const text = new TextDecoder();
const PACKET_LIMIT = 64 * 1024 - 1;

async function readPacket(request) {
  const packet = new Uint8Array(PACKET_LIMIT + 1);
  packet[0] = 1;
  let size = 1;
  if (request.body) {
    const reader = request.body.getReader();
    try {
      for (;;) {
        const { value, done } = await reader.read();
        if (done) break;
        if (size + value.length > packet.length) {
          await reader.cancel();
          throw new RangeError("packet too large");
        }
        packet.set(value, size);
        size += value.length;
      }
    } finally {
      reader.releaseLock();
    }
  }
  return packet.subarray(0, size);
}

export class BeamObject {
  #port;
  #reactor;

  constructor(ctx) {
    this.#reactor = new Reactor(module, {
      setAlarm: at => ctx.storage.setAlarm(at),
      deleteAlarm: () => ctx.storage.deleteAlarm(),
      write: (fd, bytes) => (fd === 2 ? console.error : console.log)(text.decode(bytes)),
      onPacket: (port, bytes, vm) => {
        if (bytes[0] === 0) {
          this.#port = port;
        } else if (bytes[0] === 2) {
          console.log("guest accepted", text.decode(bytes.subarray(1)));
          vm.deliver(port, Uint8Array.of(3));
        }
      },
    });
  }

  async fetch(request) {
    if (request.method !== "POST") return new Response(null, { status: 405 });
    await this.#reactor.wake();
    let payload;
    try {
      payload = await readPacket(request);
    } catch (error) {
      if (error instanceof RangeError) return new Response("packet too large", { status: 413 });
      throw error;
    }
    this.#reactor.deliver(this.#port, payload);
    await this.#reactor.wake();
    return new Response(null, { status: 202 });
  }

  async alarm() {
    await this.#reactor.wake();
  }
}

export default {
  fetch(request, env) {
    const name = new URL(request.url).pathname;
    return env.BEAM.get(env.BEAM.idFromName(name)).fetch(request);
  },
};
