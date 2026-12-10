// Browsers, on the main thread or in a Worker: postTask or MessageChannel yields and
// streaming compilation of fetched modules.

import {
  TIME_SLICE, compileWasm, standardAdapter, webYield, type AdapterOptions, type RuntimeAdapter,
} from '../adapter.js';
import { standardWs, type WsTransport } from '../net/ws.js';

/** A 4 ms slice, on a page's main thread and in a Worker, unless `slice` is given. */
export function webAdapter(options: AdapterOptions = {}): RuntimeAdapter {
  return standardAdapter({
    name: 'web',
    slice: options.slice ?? TIME_SLICE,
    yieldTask: webYield(),
    compile: compileWasm,
  });
}

export const platformAdapter = webAdapter;

/** This platform's WebSocket transport for wsDriver: the global WebSocket, where there is one. */
export const platformWs: WsTransport | undefined = typeof globalThis.WebSocket === 'function' ? standardWs() : undefined;
