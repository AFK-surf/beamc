// Bun: setImmediate yields and module loading with Bun.file.

import {
  TIME_SLICE, compileWasm, immediateYield, standardAdapter,
  type AdapterOptions, type RuntimeAdapter,
} from '../adapter.js';

declare const Bun: { file(path: string | URL): { arrayBuffer(): Promise<ArrayBuffer> } };

/** A 4 ms slice unless `slice` is given. */
export function bunAdapter(options: AdapterOptions = {}): RuntimeAdapter {
  return standardAdapter({
    name: 'bun',
    slice: options.slice ?? TIME_SLICE,
    yieldTask: immediateYield,
    compile: compileWasm,
  });
}

/** Reads and compiles a module from a path or file URL. */
export async function loadWasm(path: string | URL): Promise<WebAssembly.Module> {
  return WebAssembly.compile(await Bun.file(path).arrayBuffer());
}

export const platformAdapter = bunAdapter;
