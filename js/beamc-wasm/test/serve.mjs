// The ingress app (js_host_suite.erl, SCENARIO=ingress) behind a real HTTP server: node:http
// through toNodeListener on Node, Bun.serve on Bun. Prints "listening PORT".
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
const handle = request => ingress.handle(request);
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
