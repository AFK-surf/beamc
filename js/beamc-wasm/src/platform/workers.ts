// Cloudflare Workers and Durable Objects. Workers cannot compile Wasm from bytes at run
// time, so only an imported WebAssembly.Module is accepted. The clock is frozen while
// JavaScript runs, so slices use a fixed reduction budget, and yields use setTimeout(0).
//
// Never create a reactor in global scope: Workers forbid random values and timers there.
// In a stateless Worker, create one reactor per request; its timers end with the request.
// Keep a long-lived reactor in a Durable Object.

import {
  WORKERS_SLICE, standardAdapter, timeoutYield,
  type AdapterOptions, type RuntimeAdapter, type WasmSource,
} from '../adapter.js';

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
