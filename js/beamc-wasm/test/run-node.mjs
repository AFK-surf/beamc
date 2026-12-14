// Runs test/suite.mjs on Node or Bun with the adapter the package's `platform` export
// selects for the running runtime.
// node|bun test/run-node.mjs SUITE.wasm [--only NAME]... [--skip NAME]...
import { createServer } from 'node:net';
import { nodeTcp, platformAdapter, platformWs, loadWasm } from '@beamc/wasm/platform';
import { startServers } from './servers.mjs';
import vectors from './vectors.json' with { type: 'json' };
import { runSuite } from './suite.mjs';

const args = process.argv.slice(2);
const only = args.flatMap((arg, i) => (args[i - 1] === '--only' ? [arg] : []));
const skip = args.flatMap((arg, i) => (args[i - 1] === '--skip' ? [arg] : []));
const adapter = platformAdapter();
const runtime = typeof Bun !== 'undefined' ? `bun ${Bun.version}` : `node ${process.version}`;
const expected = typeof Bun !== 'undefined' ? 'bun' : 'node';
if (adapter.name !== expected) throw new Error(`@beamc/wasm/platform chose ${adapter.name} on ${runtime}`);

// A port nothing listens on, for the refused-connection case.
const closed = await new Promise(resolve => {
  const server = createServer().listen(0, '127.0.0.1', () => {
    const { port } = server.address();
    server.close(() => resolve(port));
  });
});
const peers = await startServers();
const socketHandles = () => process.getActiveResourcesInfo?.().filter(kind => /TCP|TLS|Pipe/.test(kind)).length;
const report = await runSuite({
  module: await loadWasm(args[0]),
  adapter,
  vectors: vectors.vectors,
  platform: {
    name: runtime,
    compilesAtRuntime: true,
    servers: { host: '127.0.0.1', ...peers, closed },
    tcp: nodeTcp({ tls: { ca: peers.ca } }),
    ws: platformWs,
    alpn: true,
    activeHandles: socketHandles() === undefined ? undefined : socketHandles,
  },
  only: only.length ? only : undefined,
  skip: skip.length ? skip : undefined,
  log: result => console.error(`${result.ok ? 'ok' : 'FAIL'} ${result.name} (${result.ms} ms)` +
    `${result.note ? ` [${result.note}]` : ''}${result.metrics ? ` ${JSON.stringify(result.metrics)}` : ''}` +
    `${result.error ? `\n${result.error}` : ''}`),
});
await peers.stop();
console.log(JSON.stringify(report));
process.exitCode = report.ok ? 0 : 1;
