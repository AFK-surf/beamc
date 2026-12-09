// Node 22 and later: setImmediate yields and module loading from the file system.

import { readFile } from 'node:fs/promises';
import {
  TIME_SLICE, compileWasm, immediateYield, standardAdapter,
  type AdapterOptions, type RuntimeAdapter,
} from '../adapter.js';

/** A 4 ms slice unless `slice` is given. */
export function nodeAdapter(options: AdapterOptions = {}): RuntimeAdapter {
  return standardAdapter({
    name: 'node',
    slice: options.slice ?? TIME_SLICE,
    yieldTask: immediateYield,
    compile: compileWasm,
  });
}

/** Reads and compiles a module from a path or file URL. */
export async function loadWasm(path: string | URL): Promise<WebAssembly.Module> {
  return WebAssembly.compile(await readFile(path));
}

export const platformAdapter = nodeAdapter;
