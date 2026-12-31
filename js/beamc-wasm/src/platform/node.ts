// Node 22 and later: setImmediate yields and module loading from the file system.

import { readFile } from 'node:fs/promises';
import {
  TIME_SLICE, compileWasm, immediateYield, standardAdapter,
  type AdapterOptions, type RuntimeAdapter,
} from '../adapter.js';
import { standardWs, type WsTransport } from '../net/ws.js';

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

// ---- serving ingress requests from node:http --------------------------------------------

/** The parts of node:http's IncomingMessage and ServerResponse the listener uses. */
interface NodeRequest {
  method?: string;
  url?: string;
  rawHeaders: string[];
  headers: { host?: string };
  on(event: 'data', listener: (chunk: Uint8Array) => void): unknown;
  on(event: 'end', listener: () => void): unknown;
  on(event: 'error', listener: (error: Error) => void): unknown;
  pause(): unknown;
  resume(): unknown;
  destroy(error?: Error): unknown;
}

/**
 * The request body as a byte stream that reads the socket only while its 64 KiB queue has
 * room. (Readable.toWeb counts chunks, not bytes, and would buffer a large upload.)
 */
function bodyOf(req: NodeRequest): ReadableStream<Uint8Array> {
  let cancelled = false;
  return new ReadableStream<Uint8Array>({
    start(controller) {
      req.pause();
      req.on('data', chunk => {
        if (cancelled) return;
        controller.enqueue(new Uint8Array(chunk.buffer, chunk.byteOffset, chunk.byteLength));
        if ((controller.desiredSize ?? 0) <= 0) req.pause();
      });
      req.on('end', () => {
        if (!cancelled) controller.close();
      });
      req.on('error', error => {
        if (!cancelled) controller.error(error);
      });
    },
    pull() {
      req.resume();
    },
    cancel() {
      // The handler answered without reading everything (a 413, say): discard the rest so
      // the response still reaches the client, instead of resetting the connection.
      cancelled = true;
      req.resume();
    },
  }, { highWaterMark: 65536, size: chunk => chunk.byteLength });
}

// A host name or IP literal and an optional port: nothing that could add a path, query or
// fragment to the URL the guest sees.
const HOST = /^([A-Za-z0-9._-]+|\[[0-9A-Fa-f:.]+\])(:\d{1,5})?$/;
const ABSOLUTE_FORM = /^https?:\/\//i;
// Visible ASCII except `\` and `#`.
const TARGET_CHARS = /^[\x21-\x22\x24-\x5B\x5D-\x7E]*$/;

/**
 * The URL a guest sees for a request target and Host header, or undefined (answered with
 * 400) when either is not acceptable:
 *
 * 1. The Host header is a host name or IP literal with an optional port.
 * 2. The target is origin-form (it starts with `/`) or absolute-form (`http://` or
 *    `https://`, without userinfo), whose raw path and query are used. Anything else,
 *    including `*` (`OPTIONS *`), authority-form and an empty target, is refused.
 * 3. The path and query hold only visible ASCII, without `\` or `#`.
 * 4. No path segment is `.` or `..`, with `%2e` counted as `.`.
 * 5. The URL is built from the Host header, and the path and query are set with the URL
 *    setters, never resolved against it; the host must come out unchanged. The setters may
 *    percent-encode characters such as `'` or `{`, which changes no meaning.
 * 6. The host is normalized the WHATWG way: `0x7f.1` becomes `127.0.0.1`, upper case lower.
 */
export function requestUrl(target: string, host: string): URL | undefined {
  if (!HOST.test(host)) return undefined;
  let pathAndQuery: string;
  if (target.startsWith('/')) {
    pathAndQuery = target;
  } else if (ABSOLUTE_FORM.test(target)) {
    const rest = target.slice(target.indexOf('//') + 2);
    const authorityEnd = rest.search(/[/?#]/);
    const authority = authorityEnd === -1 ? rest : rest.slice(0, authorityEnd);
    if (authority.includes('@') || authority.includes('\\')) return undefined;
    pathAndQuery = authorityEnd === -1 ? '/' : rest.slice(authorityEnd);
    if (pathAndQuery.startsWith('?')) pathAndQuery = `/${pathAndQuery}`;
  } else {
    return undefined;
  }
  if (!TARGET_CHARS.test(pathAndQuery)) return undefined;
  const query = pathAndQuery.indexOf('?');
  const path = query === -1 ? pathAndQuery : pathAndQuery.slice(0, query);
  if (path.split('/').some(segment => {
    const dots = segment.replace(/%2e/gi, '.');
    return dots === '.' || dots === '..';
  })) return undefined;
  let url: URL;
  let origin: string;
  try {
    url = new URL(`http://${host}`);
    origin = url.host;
  } catch {
    return undefined;
  }
  url.pathname = path;
  // The search setter drops one leading `?`: give it one, so a query that starts with `?`
  // (`/x??`) keeps it. An empty query is no query.
  const search = query === -1 ? '' : pathAndQuery.slice(query + 1);
  url.search = search === '' ? '' : `?${search}`;
  return url.host === origin ? url : undefined;
}

// Methods a Fetch Request cannot carry.
const FORBIDDEN_METHODS = new Set(['CONNECT', 'TRACE', 'TRACK']);
interface NodeResponse {
  writableFinished: boolean;
  writeHead(status: number, headers: Record<string, string | string[]>): unknown;
  write(chunk: Uint8Array): boolean;
  end(): unknown;
  destroy(error?: Error): unknown;
  on(event: 'drain' | 'close', listener: () => void): unknown;
  off(event: 'drain' | 'close', listener: () => void): unknown;
}

/**
 * Adapts a Fetch handler, such as an ingress driver's handle(), to a node:http request
 * listener: `http.createServer(toNodeListener(req => ingress.handle(req)))`. Request bodies
 * stream as the guest grants credit, response bodies as the socket drains, and a client that
 * goes away aborts the request and cancels the response body.
 */
export function toNodeListener(handle: (request: Request) => Promise<Response>) {
  return async (req: NodeRequest, res: NodeResponse): Promise<void> => {
    const controller = new AbortController();
    res.on('close', () => {
      if (!res.writableFinished) controller.abort(new Error('the client went away'));
    });
    const headers = new Headers();
    for (let i = 0; i + 1 < req.rawHeaders.length; i += 2) headers.append(req.rawHeaders[i]!, req.rawHeaders[i + 1]!);
    const method = req.method ?? 'GET';
    if (FORBIDDEN_METHODS.has(method.toUpperCase())) {
      res.writeHead(405, { 'content-type': 'text/plain' });
      res.end();
      return;
    }
    const url = requestUrl(req.url ?? '', req.headers.host ?? 'localhost');
    if (!url) {
      res.writeHead(400, { 'content-type': 'text/plain' });
      res.end();
      return;
    }
    const hasBody = method !== 'GET' && method !== 'HEAD';
    let response: Response;
    try {
      const request = new Request(url, {
        method,
        headers,
        body: hasBody ? bodyOf(req) : null,
        duplex: 'half',
        signal: controller.signal,
      } as RequestInit);
      response = await handle(request);
    } catch {
      res.writeHead(500, { 'content-type': 'text/plain' });
      res.end();
      return;
    }
    const out: Record<string, string | string[]> = {};
    for (const [name, value] of response.headers) if (name !== 'set-cookie') out[name] = value;
    const cookies = response.headers.getSetCookie();
    if (cookies.length) out['set-cookie'] = cookies;
    res.writeHead(response.status, out);
    if (!response.body) {
      res.end();
      return;
    }
    const reader = response.body.getReader();
    controller.signal.addEventListener('abort', () => {
      reader.cancel(controller.signal.reason).catch(() => undefined);
    }, { once: true });
    try {
      for (;;) {
        const { value, done } = await reader.read();
        if (done) break;
        if (!res.write(value)) {
          await new Promise<void>(resolve => {
            const done = () => {
              res.off('drain', done);
              res.off('close', done);
              resolve();
            };
            res.on('drain', done);
            res.on('close', done);
          });
        }
      }
      res.end();
    } catch (error) {
      res.destroy(error instanceof Error ? error : new Error(String(error)));
    }
  };
}

export { nodeTcp, type NodeTcpOptions } from './node-tcp.js';

/** This platform's WebSocket transport for wsDriver: the global WebSocket, where there is one. */
export const platformWs: WsTransport | undefined = typeof globalThis.WebSocket === 'function' ? standardWs() : undefined;
