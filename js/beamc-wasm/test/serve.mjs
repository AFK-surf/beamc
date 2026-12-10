// The ingress app (js_host_suite.erl, SCENARIO=ingress) behind a real HTTP server: node:http
// through toNodeListener on Node, Bun.serve on Bun. Prints "listening PORT".
// GET /__memory answers the peak, since the last GET /__memory?reset, of the server's live
// memory, sampled every 10 ms: where request and response bodies would queue. Only the
// baseline is taken after a collection (?reset, below).
// - On Node, the V8 heap in use plus its external memory (ArrayBuffers, Buffers and the Wasm
//   linear memory, which memory.grow never gives back).
// - On Bun, the process RSS as Bun reports it: Bun has no allocated-bytes count that is up to
//   date at once. process.memoryUsage()'s heapUsed and external change only at a garbage
//   collection; bun:jsc memoryUsage().current is the RSS again; its currentCommit never goes
//   down, so it cannot show a buffer being released. /__hold reports currentCommit too.
//   This is the quantity run-e2e.mjs bounds as the RSS: on Bun the live measure is only a
//   comparison.
// ?reset first collects garbage (Node needs --expose-gc), so that the baseline is what is
// live. GET /__hold?mb=N holds N MiB more until /__hold?mb=0, to show that the measure sees a
// buffer.
// node|bun test/serve.mjs SUITE.wasm
import { createReactor } from '@beamc/wasm';
import { httpDriver, ingressDriver } from '@beamc/wasm/net';
import { loadWasm, platformAdapter } from '@beamc/wasm/platform';

const ingress = ingressDriver();
await createReactor(await loadWasm(process.argv[2]), {
  adapter: platformAdapter(),
  env: { SCENARIO: 'ingress' },
  drivers: [ingress, httpDriver()],
  onFatal: error => {
    console.error('reactor failed', error);
    process.exit(1);
  },
});
const live = typeof Bun !== 'undefined'
  ? () => process.memoryUsage().rss
  : () => {
    const usage = process.memoryUsage();
    return usage.heapUsed + usage.external;
  };
const commit = typeof Bun !== 'undefined' ? (await import('bun:jsc')).memoryUsage : undefined;
let held;
const collect = () => (typeof Bun !== 'undefined' ? Bun.gc(true) : globalThis.gc?.());
let peak = live();
setInterval(() => {
  peak = Math.max(peak, live());
}, 10).unref();
const handle = request => {
  const url = new URL(request.url);
  if (url.pathname === '/__hold') {
    const mb = Number(url.searchParams.get('mb'));
    held = mb > 0 ? new Uint8Array(mb * 2 ** 20).fill(1) : undefined;
    return Response.json({ live: live(), commit: commit?.().currentCommit });
  }
  if (url.pathname !== '/__memory') return ingress.handle(request);
  const reset = url.searchParams.has('reset');
  if (reset) collect();
  const now = live();
  peak = Math.max(peak, now);
  const answer = Response.json({ live: now, peak, rss: process.memoryUsage().rss });
  if (reset) peak = now;
  return answer;
};
if (typeof Bun !== 'undefined') {
  // Bun refuses request bodies over 128 MB by default; the guest reads them as they stream.
  const server = Bun.serve({
    port: 0, hostname: '127.0.0.1', fetch: handle, idleTimeout: 0, maxRequestBodySize: Number.MAX_SAFE_INTEGER,
  });
  console.log(`listening ${server.port}`);
} else {
  const { createServer } = await import('node:http');
  const { toNodeListener } = await import('@beamc/wasm/node');
  const server = createServer(toNodeListener(handle));
  server.listen(0, '127.0.0.1', () => console.log(`listening ${server.address().port}`));
}
