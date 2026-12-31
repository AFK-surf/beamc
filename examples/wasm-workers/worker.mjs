import module from './guest.wasm';
import { createReactor } from '@beamc/wasm';
import { workersAdapter } from '@beamc/wasm/workers';
import { exampleDriver } from './beam.mjs';

const text = new TextDecoder();
const PAYLOAD_LIMIT = 64 * 1024 - 1;

// One Durable Object runs one reactor. Its timers run on setTimeout, which keeps running
// after a request ends in a Durable Object. Create the reactor in a handler, never in
// global scope.
export class BeamObject {
  #ctx;
  #env;
  #started;

  constructor(ctx, env) {
    this.#ctx = ctx;
    this.#env = env;
  }

  #start() {
    this.#started ??= (async () => {
      const driver = exampleDriver();
      const opened = driver.next(0);
      const reactor = await createReactor(module, {
        adapter: workersAdapter(),
        drivers: [driver],
        // String vars and secrets become os:getenv/1 variables before the guest starts.
        env: { GREETING: 'hi', ...this.#env },
        // A trap leaves the instance unusable: reset the object.
        onFatal: () => this.#ctx.abort(),
      });
      await opened;
      return { reactor, driver };
    })();
    return this.#started;
  }

  async fetch(request) {
    if (request.method !== 'POST') return new Response(null, { status: 405 });
    const payload = new Uint8Array(await request.arrayBuffer());
    if (payload.length > PAYLOAD_LIMIT) return new Response('payload too large', { status: 413 });
    const { driver } = await this.#start();
    const accepted = driver.next(2);
    const packet = new Uint8Array(payload.length + 1);
    packet[0] = 1;
    packet.set(payload, 1);
    if (!driver.port.deliver(packet)) return new Response('the guest port is closed', { status: 503 });
    console.log('guest accepted', text.decode((await accepted).subarray(1)));
    return new Response(null, { status: 202 });
  }
}

export default {
  fetch(request, env) {
    const name = new URL(request.url).pathname;
    return env.BEAM.get(env.BEAM.idFromName(name)).fetch(request);
  },
};
