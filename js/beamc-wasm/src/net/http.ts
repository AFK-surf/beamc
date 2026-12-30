// beamc:http/1, one outbound HTTP exchange per port. The guest side is beamc_wasm_http.
//
// guest -> host  01 REQUEST <<1, Flags:8, RecvWin:32, Method:str, Url:str, Headers:kv, Body/binary>>
//                  Flags bit 0 STREAM_BODY: the body follows as 02 BODY frames within the
//                  host's credit, then 03 END. Bit 1 REDIRECT_MANUAL.
//                02 BODY <<2, Data/binary>> . 03 END <<3>> . 0F CREDIT <<16#0F, Bytes:32>>
// host -> guest  81 RESPONSE <<16#81, Status:16, Url:str, Headers:kv>>
//                82 BODY <<16#82, Data/binary>> within the guest's credit, then 83 END (terminal)
//                8F CREDIT <<16#8F, Bytes:32>> for the upload . FF ERROR (terminal)
//
// After END or ERROR the host ends the port normally. A guest close aborts the fetch.

import type { HostDriver, PortHandle } from '../reactor.js';
import { limitsOf } from '../internal.js';
import {
  dataFrame, FrameReader, FrameWriter, HostCredit, OP_CREDIT_TO_HOST, failPort,
  finishPort, pumpToGuest, streamFromGuest,
} from '../protocol.js';
import {
  headerPairs, headersFrom, messageOf, reasonFor, serverRuntime, supportsStreamingUploads, type NetPolicy,
} from './common.js';
import { httpUrl } from './validate.js';

export const HTTP_REQUEST = 0x01;
export const HTTP_BODY = 0x02;
export const HTTP_END = 0x03;
export const HTTP_RESPONSE = 0x81;
export const HTTP_RESPONSE_BODY = 0x82;
export const HTTP_RESPONSE_END = 0x83;
export const HTTP_STREAM_BODY = 1;
export const HTTP_REDIRECT_MANUAL = 2;

export interface HttpDriverOptions {
  /** Port names. Default ['beamc:http/1']. */
  names?: readonly string[];
  /** Checked for every request URL; a refusal ends the exchange with that reason. */
  policy?: NetPolicy;
  fetch?: typeof fetch;
  /**
   * Where fetch cannot stream a request body, a streamed upload is buffered up to this
   * many bytes (default 16 MiB); a larger one ends with enotsup.
   */
  maxBufferedBody?: number;
  /** Override streaming-upload detection, mainly for tests. */
  streamingUploads?: boolean;
  /**
   * Who follows redirects when a policy is set: 'driver' (manual mode, each Location checked
   * by the policy before it is requested; the default outside browsers) or 'fetch' (browsers,
   * whose manual mode hides the Location: the final URL is checked after the fact).
   */
  redirects?: 'driver' | 'fetch';
}

interface Exchange {
  started: boolean;
  upload: ReturnType<typeof streamFromGuest> | undefined;
  /** What the guest granted for the response body; the pump spends it. */
  credit: HostCredit;
}

const DEFAULT_MAX_BUFFERED_BODY = 16 * 1024 * 1024;
const MAX_REDIRECTS = 20;
const REDIRECTS = new Set([301, 302, 303, 307, 308]);
const CREDENTIAL_HEADERS = ['authorization', 'cookie', 'proxy-authorization'];
const BODY_HEADERS = ['content-type', 'content-length', 'content-encoding', 'content-language', 'content-location'];

async function buffer(body: ReadableStream<Uint8Array>, limit: number): Promise<Uint8Array> {
  const reader = body.getReader();
  const chunks: Uint8Array[] = [];
  let size = 0;
  for (;;) {
    const { value, done } = await reader.read();
    if (done) break;
    size += value.length;
    if (size > limit) {
      await reader.cancel();
      throw Object.assign(new Error(`a request body over ${limit} bytes needs streaming uploads`), { reason: 'enotsup' });
    }
    chunks.push(value);
  }
  const out = new Uint8Array(size);
  let at = 0;
  for (const chunk of chunks) {
    out.set(chunk, at);
    at += chunk.length;
  }
  return out;
}

export function httpDriver(options: HttpDriverOptions = {}): HostDriver<any> {
  const doFetch = options.fetch ?? ((input: RequestInfo | URL, init?: RequestInit) => fetch(input, init));
  const maxBuffered = options.maxBufferedBody ?? DEFAULT_MAX_BUFFERED_BODY;
  const exchanges = new WeakMap<PortHandle<any>, Exchange>();

  /**
   * Fetches, following redirects itself when a policy is set: fetch would follow them out of
   * the policy's sight. Every Location passes the policy first. Returns undefined after
   * ending the port with the policy's refusal.
   */
  async function fetchWithPolicy(
    port: PortHandle<any>, url: string, init: RequestInit & { duplex?: 'half' }, mode: 'follow' | 'manual',
  ): Promise<Response | undefined> {
    const policy = options.policy;
    if (!policy || mode === 'manual') return doFetch(url, { ...init, redirect: mode });
    if ((options.redirects ?? (serverRuntime() ? 'driver' : 'fetch')) === 'fetch') {
      // Browsers hide redirects from manual mode (an opaqueredirect response), so fetch
      // follows them; the final URL is checked before anything reaches the guest. The
      // redirected request has been sent by then: its side effects cannot be prevented.
      const response = await doFetch(url, { ...init, redirect: 'follow' });
      const verdict = response.redirected
        ? policy({ kind: 'http', url: httpUrl(response.url)?.href ?? response.url }) : true;
      if (verdict === true) return response;
      await response.body?.cancel().catch(() => undefined);
      failPort(port, verdict, `the host policy refused the redirect to ${response.url}`);
      return undefined;
    }
    let current = url;
    let request = { ...init, redirect: 'manual' as const };
    for (let hops = 0; ; ++hops) {
      const response = await doFetch(current, request);
      const location = REDIRECTS.has(response.status) ? response.headers.get('location') : null;
      if (location === null) return response;
      const replayable = request.body === undefined || request.body === null || request.body instanceof Uint8Array;
      const toGet = response.status === 303
        || ((response.status === 301 || response.status === 302) && request.method?.toUpperCase() === 'POST');
      // A streamed upload cannot be sent again: the guest gets the 307 or 308 itself.
      if (!toGet && !replayable) return response;
      if (hops === MAX_REDIRECTS) {
        await response.body?.cancel().catch(() => undefined);
        failPort(port, 'eio', `more than ${MAX_REDIRECTS} redirects from ${url}`);
        return undefined;
      }
      const resolved = URL.canParse(location, current) ? httpUrl(new URL(location, current).href) : undefined;
      if (!resolved) {
        await response.body?.cancel().catch(() => undefined);
        failPort(port, 'eio', `a redirect from ${current} to a location that is not http(s): ${location}`);
        return undefined;
      }
      const next = resolved.href;
      const verdict = policy({ kind: 'http', url: next });
      await response.body?.cancel().catch(() => undefined);
      if (verdict !== true) {
        failPort(port, verdict, `the host policy refused the redirect to ${next}`);
        return undefined;
      }
      const headers = new Headers(request.headers);
      // Credentials never follow a redirect to another origin (the Fetch standard's rule).
      if (new URL(next).origin !== new URL(current).origin) {
        for (const name of CREDENTIAL_HEADERS) headers.delete(name);
      }
      if (toGet) {
        for (const name of BODY_HEADERS) headers.delete(name);
        request = { ...request, method: request.method?.toUpperCase() === 'HEAD' ? 'HEAD' : 'GET', headers, body: undefined, duplex: undefined };
      } else {
        request = { ...request, headers };
      }
      current = next;
    }
  }

  async function run(port: PortHandle<any>, exchange: Exchange, frame: FrameReader, flags: number) {
    const method = frame.str();
    const text = frame.str();
    const headers = headersFrom(frame.kv());
    const inline = frame.rest();
    // The policy sees, and fetch requests, the same canonical URL.
    const parsed = httpUrl(text);
    if (!parsed) {
      failPort(port, 'badarg', 'not an http:// or https:// URL');
      return;
    }
    const url = parsed.href;
    const verdict = options.policy?.({ kind: 'http', url }) ?? true;
    if (verdict !== true) {
      failPort(port, verdict, `the host policy refused ${url}`);
      return;
    }
    const init: RequestInit & { duplex?: 'half' } = {
      method,
      headers,
      signal: port.signal,
    };
    if (flags & HTTP_STREAM_BODY) {
      const upload = streamFromGuest(port);
      exchange.upload = upload;
      if (options.streamingUploads ?? supportsStreamingUploads()) {
        init.body = upload.readable;
        init.duplex = 'half';
      } else {
        init.body = await buffer(upload.readable, maxBuffered) as BodyInit;
      }
    } else if (inline.length > 0) {
      init.body = inline.slice() as BodyInit;
    }
    const response = await fetchWithPolicy(port, url, init, flags & HTTP_REDIRECT_MANUAL ? 'manual' : 'follow');
    if (!response) return;
    if (!port.isOpen) {
      await response.body?.cancel().catch(() => undefined);
      return;
    }
    const head = new FrameWriter().u8(HTTP_RESPONSE).u16(response.status).str(response.url || url)
      .kv(headerPairs(response.headers)).finish();
    if (!port.deliver(head)) return;
    if (!response.body) {
      finishPort(port, Uint8Array.of(HTTP_RESPONSE_END));
      return;
    }
    const pump = pumpToGuest(
      port,
      response.body,
      chunk => dataFrame(HTTP_RESPONSE_BODY, chunk),
      () => Uint8Array.of(HTTP_RESPONSE_END),
      exchange.credit,
    );
    if ((await pump.done) === 'ended') port.exit('normal');
  }

  return {
    names: options.names ?? ['beamc:http/1'],
    dataOps: [HTTP_BODY],
    open(port) {
      exchanges.set(port, { started: false, upload: undefined, credit: new HostCredit() });
    },
    command(port, payload) {
      const exchange = exchanges.get(port)!;
      const frame = new FrameReader(payload);
      const op = frame.u8();
      if (op === OP_CREDIT_TO_HOST) {
        exchange.credit.add(frame.u32());
      } else if (op === HTTP_BODY && exchange.upload) {
        exchange.upload.push(frame.rest());
      } else if (op === HTTP_END && exchange.upload) {
        exchange.upload.end();
      } else if (op === HTTP_REQUEST && !exchange.started) {
        exchange.started = true;
        const flags = frame.u8();
        // The guest's window for the response body.
        exchange.credit.add(frame.u32());
        // The port keeps its place in maxOpenPorts until the exchange is over: the fetch
        // settled and its body was read or cancelled.
        const release = port.hold();
        run(port, exchange, frame, flags).catch(error => {
          exchange.upload?.error(error);
          if (port.isOpen) failPort(port, reasonFor(error), messageOf(error));
        }).finally(release);
      } else {
        failPort(port, 'badarg', `unexpected http frame ${op}`);
      }
    },
  };
}
