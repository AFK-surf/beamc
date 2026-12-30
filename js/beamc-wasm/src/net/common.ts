// Shared by the network drivers: header lists, policies, error reasons and connection ends.

import { isPortReason, type PortReason } from '../abi.js';
import { host, isWorkerd } from '../adapter.js';
import type { PortHandle } from '../reactor.js';

/** Decides whether a guest may reach a destination. Return a reason to refuse it. */
export type NetPolicy = (req: { kind: 'http' | 'ws' | 'tcp'; url?: string; host?: string; port?: number })
  => true | Exclude<PortReason, 'normal'>;

/**
 * Headers as an ordered list of pairs with lower-case names. Fetch combines repeated
 * fields into one value, except set-cookie, which getSetCookie() keeps apart: each cookie
 * stays a pair of its own.
 */
export function headerPairs(headers: Headers): [string, string][] {
  const pairs: [string, string][] = [];
  for (const [name, value] of headers) {
    if (name !== 'set-cookie') pairs.push([name, value]);
  }
  const cookies = typeof headers.getSetCookie === 'function' ? headers.getSetCookie() : [];
  for (const cookie of cookies) pairs.push(['set-cookie', cookie]);
  return pairs;
}

/** Headers from guest pairs, appending repeated names. Throws TypeError on invalid ones. */
export function headersFrom(pairs: [string, string][]): Headers {
  const headers = new Headers();
  for (const [name, value] of pairs) headers.append(name, value);
  return headers;
}

/** The reason an error frame carries for a failed host operation. */
export function reasonFor(error: unknown, fallback: Exclude<PortReason, 'normal'> = 'eio'): string {
  const reason = (error as { reason?: unknown } | null)?.reason;
  if (isPortReason(reason) && reason !== 'normal') return reason;
  return fallback;
}

export function messageOf(error: unknown): string {
  return error instanceof Error ? error.message : String(error);
}

/** Statuses whose responses have no body. */
export function nullBodyStatus(status: number): boolean {
  return status === 101 || status === 204 || status === 205 || status === 304;
}

let streamingUploads: boolean | undefined;

/** Node, Bun or Workers: a fetch without browser restrictions. */
export function serverRuntime(): boolean {
  return isWorkerd() || host.process?.versions?.node !== undefined || host.Bun !== undefined;
}

/**
 * Whether fetch accepts a ReadableStream request body: Node, Bun, Workers and Chromium.
 * Browsers that cannot stream either turn the stream into a string with a text/plain
 * content type (Firefox) or never read the `duplex` option (WebKit); a browser counts only
 * when it does both right, the check web.dev recommends. Elsewhere the body is buffered.
 */
export function supportsStreamingUploads(): boolean {
  if (streamingUploads === undefined) {
    try {
      let duplexRead = false;
      const request = new Request('http://localhost/', {
        method: 'POST',
        body: new ReadableStream(),
        get duplex() {
          duplexRead = true;
          return 'half';
        },
      } as RequestInit);
      streamingUploads = !request.headers.has('content-type') && (duplexRead || serverRuntime());
    } catch {
      streamingUploads = false;
    }
  }
  return streamingUploads;
}

/**
 * The PortReason for a transport error: its own `reason` if it carries one, else Node's
 * error code, else eio.
 */
export function reasonOf(error: unknown): Exclude<PortReason, 'normal'> {
  const own = (error as { reason?: unknown } | null)?.reason;
  if (isPortReason(own) && own !== 'normal') return own;
  switch ((error as { code?: unknown } | null)?.code) {
    case 'ECONNREFUSED': return 'econnrefused';
    case 'ECONNRESET': return 'econnreset';
    case 'ETIMEDOUT': return 'etimedout';
    case 'EPIPE': return 'epipe';
    case 'ENOTFOUND': case 'EAI_AGAIN': return 'enoent';
    case 'EACCES': return 'eacces';
    default: return 'eio';
  }
}

/**
 * Ties a connection made for a port to that port: if the port closed while connecting, closes
 * it now and returns false; else closes it when the port closes (guest close, VM exit,
 * failure or disposal) and returns true.
 */
export function bindToPort(port: PortHandle<any>, close: () => void): boolean {
  if (!port.isOpen) {
    close();
    return false;
  }
  port.signal.addEventListener('abort', close, { once: true });
  return true;
}
