// Table test of the whitelists guarding ws and tcp input (src/net/validate.ts): every row is
// accepted or refused, and an accepted ws URL keeps its scheme, host and port.
// node|bun test/net-validate.mjs
import { canonicalHost, checkHeaders, checkWsHeaders, httpUrl, isAlpn, isHost, isPort, isToken, wsUrl } from '@beamc/wasm/net';

const rows = [];
const expect = (name, value, ok) => rows.push([name, value, ok]);

// Hosts for tcp and ws: names (with _), IPv4, IPv6 without brackets.
for (const host of ['example.com', 'localhost', 'my_app', 'a-b.c', 'example.com.', '127.0.0.1', '0.0.0.0',
  '255.255.255.255', '::1', '2001:db8::1', '::ffff:127.0.0.1', 'x'.repeat(63) + '.com']) expect('isHost', host, true);
for (const host of ['', 'a b', 'a/b', 'a\\b', 'a#b', 'a?b', 'a@b', 'a:80', '[::1]', '-a.com', 'a-.com', 'a..b',
  '1.2.3', '256.1.1.1', '0x7f.1', '127.1', 'x'.repeat(64) + '.com', 'é.com', 'a\u0000b', ':::', '1::2::3',
  'g::1', `${'a.'.repeat(127)}com`, '2130706433', '0177.0.0.1', 'fe80::1%eth0']) expect('isHost', host, false);
for (const port of [1, 80, 65535]) expect('isPort', port, true);
for (const port of [0, -1, 65536, 1.5, NaN]) expect('isPort', port, false);
// Subprotocols and header names: RFC 9110 tokens.
for (const token of ['chat', 'v1.chat', 'x-test', "!#$%&'*+-.^_`|~"]) expect('isToken', token, true);
for (const token of ['', 'a b', 'a,b', 'a;b', 'a/b', 'a"b', 'a(b', 'é', 'a\tb', 'a\r\nb']) expect('isToken', token, false);
// ALPN IDs.
for (const id of ['h2', 'http/1.1', 'beamc-test', 'x'.repeat(255)]) expect('isAlpn', id, true);
for (const id of ['', 'a b', 'x'.repeat(256), 'é', 'a\u0000']) expect('isAlpn', id, false);
// Header pairs: token names, values without CR, LF, NUL or edge whitespace.
for (const pair of [['x-a', 'b'], ['x-a', ''], ['x-a', 'b c'], ['x-a', 'b\tc'], ['cookie', 'a=1; b=2']]) expect('checkHeaders', pair, true);
for (const pair of [['x a', 'b'], ['', 'b'], ['x-a', 'b\r\nc'], ['x-a', 'b\nc'], ['x-a', 'b\u0000'], ['x-a', ' b'],
  ['x-a', 'b '], ['x-a', 'é']]) expect('checkHeaders', pair, false);
// ws URLs: [text, accepted host, accepted port] or refused.
const urls = [
  ['ws://example.com/chat?x=1', 'example.com', ''],
  ['wss://example.com:8443/', 'example.com', '8443'],
  ['WS://Example.COM/', 'example.com', ''],
  ['ws://127.0.0.1:9000/x', '127.0.0.1', '9000'],
  ['ws://[::1]:9000/x', '[::1]', '9000'],
  ['ws://example.com:80/x', 'example.com', ''],
  ['ws://my_app:3000', 'my_app', '3000'],
];
const badUrls = ['http://example.com/', 'wss://user:pw@example.com/', 'ws://user@example.com/', 'ws://example.com/#x',
  'ws://example.com\\@evil/', 'ws://exa mple.com/', 'ws://example.com:0/', 'ws://example.com:70000/', 'ws://0x7f.1/',
  'ws:///path', 'ws://', 'ws://é.com/', 'ws://example.com:0080/', 'ws://[::1/', 'ws://::1/', 'ws://[example.com]/', 'ws://a\tb/', 'ws://example.com/a b', 'javascript:alert(1)'];

// Canonical hosts: what policies see and connections use. Spellings that would get around a
// policy on names or loopback come out the same.
const canonical = [
  ['DENIED.example', 'denied.example'], ['denied.example.', 'denied.example'], ['My_App', 'my_app'],
  ['127.0.0.1', '127.0.0.1'], ['::1', '::1'], ['0:0:0:0:0:0:0:1', '::1'], ['::FFFF:127.0.0.1', '127.0.0.1'],
  ['::ffff:7f00:1', '127.0.0.1'], ['2001:DB8::0:1', '2001:db8::1'], ['a b', undefined], ['0x7f.1', undefined],
];
// URLs: [text, canonical href] or refused.
const urlForms = [
  [wsUrl, 'ws://DENIED.example./x', 'ws://denied.example/x'],
  [wsUrl, 'ws://[::ffff:127.0.0.1]:9/', 'ws://127.0.0.1:9/'],
  [wsUrl, 'ws://[0:0:0:0:0:0:0:1]/', 'ws://[::1]/'],
  [httpUrl, 'http://DENIED.example./a?b', 'http://denied.example/a?b'],
  [httpUrl, 'https://[::ffff:7f00:1]/', 'https://127.0.0.1/'],
  [httpUrl, 'ftp://example.com/', undefined],
  [httpUrl, 'not a url', undefined],
  [httpUrl, 'http://user:pw@example.com/', undefined],
  [httpUrl, 'http://user@example.com/', undefined],
];
// WebSocket handshake headers the client owns are refused.
for (const pair of [['host', 'x'], ['Host', 'x'], ['connection', 'x'], ['upgrade', 'x'], ['sec-websocket-key', 'x'],
  ['Sec-WebSocket-Protocol', 'x']]) expect('checkWsHeaders', pair, false);
for (const pair of [['x-test', 'hi'], ['cookie', 'a=1'], ['authorization', 'Bearer t']]) expect('checkWsHeaders', pair, true);

let failures = 0;
const fail = message => {
  ++failures;
  console.error(`FAIL ${message}`);
};
for (const [name, value, ok] of rows) {
  let got;
  if (name === 'isHost') got = isHost(value);
  else if (name === 'isPort') got = isPort(value);
  else if (name === 'isToken') got = isToken(value);
  else if (name === 'isAlpn') got = isAlpn(value);
  else if (name === 'checkWsHeaders') got = checkWsHeaders([value]) !== undefined;
  else got = checkHeaders([value]) !== undefined;
  if (got !== ok) fail(`${name}(${JSON.stringify(value).slice(0, 60)}) is ${got}, expected ${ok}`);
}
for (const [text, host, port] of urls) {
  const url = wsUrl(text);
  if (!url || url.host !== (port ? `${host}:${port}` : host) || url.hostname !== host || url.port !== port) {
    fail(`wsUrl(${JSON.stringify(text)}) gave ${url?.href ?? 'refusal'}`);
  }
}
for (const text of badUrls) {
  const url = wsUrl(text);
  if (url) fail(`wsUrl(${JSON.stringify(text)}) accepted ${url.href}`);
}
for (const [host, want] of canonical) {
  const got = canonicalHost(host);
  if (got !== want) fail(`canonicalHost(${JSON.stringify(host)}) is ${got}, expected ${want}`);
}
for (const [parse, text, want] of urlForms) {
  const got = parse(text)?.href;
  if (got !== want) fail(`${parse.name}(${JSON.stringify(text)}) is ${got}, expected ${want}`);
}
const total = rows.length + urls.length + badUrls.length + canonical.length + urlForms.length;
if (failures) process.exitCode = 1;
else console.log(`ok ws and tcp input whitelists: ${total} accepted and refused values`);
