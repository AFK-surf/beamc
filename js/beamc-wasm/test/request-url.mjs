// Table test of requestUrl (toNodeListener). Accepted inputs must yield the Host header's
// origin (normalized the WHATWG way) with the target's path and query, at most
// percent-encoded by the URL setters; refused inputs must yield 400.
// node test/request-url.mjs
import { requestUrl } from '@beamc/wasm/node';

const H = 'h:1';
const long = `/${'a'.repeat(8000)}?${'b'.repeat(8000)}`;

// [target, host, expected href or the hrefs a URL parser may give]
const accepted = [
  // What clients send: fetch and axios leave [] and ' unencoded.
  ['/search?tags[]=a&tags[]=b', H, 'http://h:1/search?tags[]=a&tags[]=b'],
  ['/items?filter[name]=x', H, 'http://h:1/items?filter[name]=x'],
  ['/a|b', H, 'http://h:1/a|b'],
  // URL parsers differ on encoding ^ in a path (Node 24 does, Node 22 does not).
  ['/a^b', H, ['http://h:1/a%5Eb', 'http://h:1/a^b']],
  ['/x?', H, 'http://h:1/x'],
  ['/?', H, 'http://h:1/'],
  ["/x?a='b'", H, 'http://h:1/x?a=%27b%27'],
  ['/%zz', H, 'http://h:1/%zz'],
  ['/a;b=c', H, 'http://h:1/a;b=c'],
  ['/x??', H, 'http://h:1/x??'],
  ['/x?a=b+c', H, 'http://h:1/x?a=b+c'],
  ['/', H, 'http://h:1/'],
  ['/a/b?c=d&e', H, 'http://h:1/a/b?c=d&e'],
  ['/a?b?c', H, 'http://h:1/a?b?c'],
  ['//x', H, 'http://h:1//x'],
  ['//evil.example/admin', H, 'http://h:1//evil.example/admin'],
  ['/a%2fb%5cc?d=%2F', H, 'http://h:1/a%2fb%5cc?d=%2F'],
  ['/"{}<>`', H, 'http://h:1/%22%7B%7D%3C%3E%60'],
  ['/a/.../b', H, 'http://h:1/a/.../b'],
  ['/a%00b', H, 'http://h:1/a%00b'],
  [long, H, `http://h:1${long}`],
  // Absolute form: its raw path and query on the Host header's origin.
  ['http://other/x?y=1', H, 'http://h:1/x?y=1'],
  ['https://other:8443/x', H, 'http://h:1/x'],
  ['HTTP://other/x', H, 'http://h:1/x'],
  ['http://other', H, 'http://h:1/'],
  ['http://other?q', H, 'http://h:1/?q'],
  // Hosts, normalized.
  ['/x', 'example.com', 'http://example.com/x'],
  ['/x', 'EXAMPLE.com', 'http://example.com/x'],
  ['/x', 'my_app:3000', 'http://my_app:3000/x'],
  ['/x', '127.0.0.1:8080', 'http://127.0.0.1:8080/x'],
  ['/x', '0x7f.1:8', 'http://127.0.0.1:8/x'],
  ['/x', '1.2.3', 'http://1.2.0.3/x'],
  ['/x', '[::1]:8080', 'http://[::1]:8080/x'],
];

// [target, host]
const refused = [
  ['/\\x', H],
  ['/\\evil.example/admin', H],
  ['/\\/evil.example/admin', H],
  ['/a\\b', H],
  ['/a#b', H],
  ['/a?b#c', H],
  ['/a/../admin', H],
  ['/a/%2e%2e/admin', H],
  ['/a/%2E%2e/admin', H],
  ['/./a', H],
  ['/a/.', H],
  ['/a/.%2E/b', H],
  ['http://other#x', H],
  ['http://other\\evil/x', H],
  ['/a b', H],
  ['/a\tb', H],
  ['/a\u0000b', H],
  ['/a\u007fb', H],
  ['/é', H],
  ['', H],
  ['*', H],
  ['a/b', H],
  ['other:443', H],
  ['ftp://other/x', H],
  ['http://other/a/../admin', H],
  ['http://other/a/%2e%2e/admin', H],
  ['http://user:pw@other/x', H],
  ['http://user@other/x', H],
  ['http://other/a\tb', H],
  ['/x', 'h/admin#'],
  ['/x', 'h/admin?'],
  ['/x', 'h#'],
  ['/x', 'h?x'],
  ['/x', 'user@h'],
  ['/x', 'h:99999999'],
  ['/x', 'h h'],
  ['/x', ''],
  ['/x', 'h\\evil'],
  ['/x', '[::1'],
];

let failures = 0;
for (const [target, host, href] of accepted) {
  const url = requestUrl(target, host);
  if (!(Array.isArray(href) ? href : [href]).includes(url?.href)) {
    ++failures;
    console.error(`FAIL accept ${JSON.stringify(target.slice(0, 60))} Host ${JSON.stringify(host)}: got ${url?.href.slice(0, 80) ?? '400'}`);
  }
}
for (const [target, host] of refused) {
  const url = requestUrl(target, host);
  if (url !== undefined) {
    ++failures;
    console.error(`FAIL refuse ${JSON.stringify(target.slice(0, 60))} Host ${JSON.stringify(host)}: got ${url.href.slice(0, 80)}`);
  }
}
if (failures) {
  process.exitCode = 1;
} else {
  console.log(`ok requestUrl: ${accepted.length} accepted and ${refused.length} refused request targets and Host headers`);
}
