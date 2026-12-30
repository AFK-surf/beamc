// Whitelists for untrusted guest input that reaches a parser, a socket or a header: every
// value is checked against a narrow grammar first, built with structured APIs, and checked
// again after construction. test/net-validate.mjs holds the accept and refuse tables.

// RFC 9110 token characters: header names and WebSocket subprotocols.
const TOKEN = /^[!#$%&'*+\-.^_`|~0-9A-Za-z]+$/;
// A header value: visible ASCII, space and tab, without CR, LF or NUL; no leading or
// trailing whitespace, which Headers would strip and so change.
const FIELD_VALUE = /^(?:[\x21-\x7E](?:[\x20\x09\x21-\x7E]*[\x21-\x7E])?)?$/;
// A DNS name: labels of letters, digits, `-` and `_` (internal names use it), 1-63 bytes,
// not starting or ending with `-`, at most 253 bytes in all; or a dotted IPv4 address.
const LABEL = /^(?!-)[A-Za-z0-9_-]{1,63}(?<!-)$/;
const IPV4 = /^(25[0-5]|2[0-4]\d|1\d\d|[1-9]?\d)(\.(25[0-5]|2[0-4]\d|1\d\d|[1-9]?\d)){3}$/;
// The characters of an IPv6 literal without brackets; the URL parser checks the grammar.
const IPV6_CHARS = /^[0-9A-Fa-f:.]{2,45}$/;
// ALPN protocol IDs as registered: visible ASCII, 1-255 bytes.
const ALPN = /^[\x21-\x7E]{1,255}$/;

export function isToken(value: string): boolean {
  return TOKEN.test(value);
}

export function isFieldValue(value: string): boolean {
  return FIELD_VALUE.test(value);
}

/** A host name or an IPv4 or IPv6 literal (IPv6 without brackets). */
export function isHost(host: string): boolean {
  if (IPV4.test(host)) return true;
  if (host.includes(':')) return IPV6_CHARS.test(host) && isIpv6(host);
  if (host.length > 253) return false;
  const name = host.endsWith('.') ? host.slice(0, -1) : host;
  const labels = name.split('.');
  // A last label that is a number (decimal or 0x hex) makes the URL parser read an IPv4
  // address (`0x7f.1` is 127.0.0.1): only the dotted form above is accepted.
  return name.length > 0 && labels.every(label => LABEL.test(label)) && !/^(0x[0-9a-f]*|\d+)$/i.test(labels.at(-1)!);
}

function isIpv6(host: string): boolean {
  // Let the URL parser decide, then require that it kept a literal of the same address.
  try {
    return new URL(`http://[${host}]/`).hostname.startsWith('[');
  } catch {
    return false;
  }
}

/**
 * The one form of a host that policies see and connections use, or undefined if it is not a
 * host (isHost): lower case without a trailing dot; IPv6 as the URL parser writes it
 * (compressed, lower case), and an IPv4-mapped IPv6 address as the IPv4 address it names.
 */
export function canonicalHost(host: string): string | undefined {
  if (!isHost(host)) return undefined;
  if (!host.includes(':')) return host.toLowerCase().replace(/\.$/, '');
  return canonicalIpv6(new URL(`http://[${host}]/`).hostname.slice(1, -1));
}

function canonicalIpv6(literal: string): string {
  const mapped = /^::ffff:([0-9a-f]{1,4}):([0-9a-f]{1,4})$/.exec(literal);
  if (!mapped) return literal;
  const high = parseInt(mapped[1]!, 16);
  const low = parseInt(mapped[2]!, 16);
  return `${high >> 8}.${high & 255}.${low >> 8}.${low & 255}`;
}

/** An IPv4 or IPv6 literal (IPv6 without brackets), as opposed to a name. */
export function isIpLiteral(host: string): boolean {
  return IPV4.test(host) || (host.includes(':') && IPV6_CHARS.test(host) && isIpv6(host));
}

/**
 * Puts a parsed URL's host in canonicalHost's form, in place: no trailing dot, an
 * IPv4-mapped IPv6 address as IPv4. The URL parser has already lower-cased and compressed it.
 */
export function canonicalizeUrl(url: URL): URL {
  const hostname = url.hostname;
  if (hostname.startsWith('[')) {
    const literal = canonicalIpv6(hostname.slice(1, -1));
    if (!literal.includes(':')) url.hostname = literal;
  } else if (hostname.endsWith('.')) {
    url.hostname = hostname.slice(0, -1);
  }
  return url;
}

export function isPort(port: number): boolean {
  return Number.isInteger(port) && port >= 1 && port <= 65535;
}

export function isAlpn(id: string): boolean {
  return ALPN.test(id);
}

/** Guest headers as validated pairs, or undefined if any name or value is not acceptable. */
export function checkHeaders(pairs: [string, string][]): [string, string][] | undefined {
  return pairs.every(([name, value]) => isToken(name) && isFieldValue(value)) ? pairs : undefined;
}

// Handshake headers the WebSocket client owns: a guest value would change the handshake.
const WS_RESERVED = /^(?:host|connection|upgrade|sec-websocket-.*)$/i;

/** WebSocket handshake headers: checkHeaders, without the ones the client sets itself. */
export function checkWsHeaders(pairs: [string, string][]): [string, string][] | undefined {
  return checkHeaders(pairs) && !pairs.some(([name]) => WS_RESERVED.test(name)) ? pairs : undefined;
}

/**
 * A ws:// or wss:// URL from the guest, or undefined. The authority is checked as written
 * (host by isHost, IPv6 in brackets, an optional port, no userinfo) before the URL parser
 * sees it; the text may have no fragment, `\\`, whitespace or non-ASCII. After parsing, the
 * scheme and port must be as written and the host the same, up to case; the URL comes back
 * in canonical form (canonicalizeUrl).
 */
export function wsUrl(text: string): URL | undefined {
  const parts = /^(wss?):\/\/([^/?#]*)([/?][^#]*)?$/i.exec(text);
  if (!parts || /[\\\x00-\x20\x7F-\uFFFF]/.test(text)) return undefined;
  const [, scheme, authority, rest = ''] = parts as unknown as [string, string, string, string | undefined];
  const bracketed = /^\[([0-9A-Fa-f:.]+)\](?::(\d{1,5}))?$/.exec(authority);
  const plain = /^([^:[\]@]+)(?::(\d{1,5}))?$/.exec(authority);
  const host = bracketed?.[1] ?? plain?.[1];
  const port = bracketed?.[2] ?? plain?.[2] ?? '';
  if (host === undefined || !isHost(host) || (bracketed === null) !== !host.includes(':')) return undefined;
  if (port && !isPort(Number(port))) return undefined;
  let url: URL;
  try {
    url = new URL(`${scheme}://${authority}${rest}`);
  } catch {
    return undefined;
  }
  const expected = bracketed ? undefined : host.toLowerCase().replace(/\.$/, '');
  if (url.protocol !== `${scheme.toLowerCase()}:` || url.username || url.password || url.hash) return undefined;
  if (expected !== undefined && url.hostname.replace(/\.$/, '') !== expected) return undefined;
  if (bracketed && !url.hostname.startsWith('[')) return undefined;
  const defaultPort = scheme.toLowerCase() === 'wss' ? '443' : '80';
  if (url.port !== (port === defaultPort ? '' : port.replace(/^0+(?=\d)/, ''))) return undefined;
  return canonicalizeUrl(url);
}

/**
 * An http:// or https:// URL from the guest without userinfo, in canonical form
 * (canonicalizeUrl), or undefined. The policy sees, and fetch requests, this same URL.
 */
export function httpUrl(text: string): URL | undefined {
  let url: URL;
  try {
    url = new URL(text);
  } catch {
    return undefined;
  }
  if (url.protocol !== 'http:' && url.protocol !== 'https:') return undefined;
  if (url.username || url.password) return undefined;
  return canonicalizeUrl(url);
}
