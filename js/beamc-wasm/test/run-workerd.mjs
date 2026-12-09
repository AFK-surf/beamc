// Runs the suite on workerd, in a stateless Worker and in a Durable Object.
// node test/run-workerd.mjs SUITE.wasm [--workerd PATH] [--only NAME]... [--bench]
// PATH defaults to $WORKERD, then `workerd` on PATH.
import { copyFileSync, mkdtempSync, rmSync, writeFileSync } from 'node:fs';
import { createServer } from 'node:net';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { bundle, printReport, start } from './tools.mjs';

const args = process.argv.slice(2);
const option = name => args.flatMap((arg, i) => (args[i - 1] === `--${name}` ? [arg] : []));
const [wasmPath] = args;
const workerd = option('workerd')[0] ?? process.env.WORKERD ?? 'workerd';
const only = option('only');
const bench = args.includes('--bench');

const freePort = () => new Promise(resolve => {
  const server = createServer().listen(0, '127.0.0.1', () => {
    const { port } = server.address();
    server.close(() => resolve(port));
  });
});

const scratch = mkdtempSync(join(tmpdir(), 'beamc-wasm-workerd-'));
let child;
try {
  bundle(new URL('./workerd-entry.mjs', import.meta.url).pathname, join(scratch, 'entry.js'),
    { platform: 'browser', conditions: ['workerd', 'worker'], external: ['./suite.wasm', 'cloudflare:*'] });
  copyFileSync(wasmPath, join(scratch, 'suite.wasm'));
  const port = await freePort();
  writeFileSync(join(scratch, 'config.capnp'), `using Workerd = import "/workerd/workerd.capnp";
const config :Workerd.Config = (
  services = [ (name = "main", worker = .suite) ],
  sockets = [ (name = "http", address = "127.0.0.1:${port}", http = (), service = "main") ],
);
const suite :Workerd.Worker = (
  modules = [
    (name = "entry.js", esModule = embed "entry.js"),
    (name = "suite.wasm", wasm = embed "suite.wasm"),
  ],
  compatibilityDate = "2026-11-29",
  durableObjectNamespaces = [ (className = "SuiteObject", uniqueKey = "beamc-wasm-suite") ],
  durableObjectStorage = (inMemory = void),
  bindings = [ (name = "SUITE", durableObjectNamespace = "SuiteObject") ],
);
`);
  child = start(workerd, ['serve', join(scratch, 'config.capnp')]);
  let log = '';
  child.stdout.on('data', data => { log += data; });
  child.stderr.on('data', data => { log += data; });
  const version = (await new Promise(resolve => {
    const v = start(workerd, ['--version']);
    let out = '';
    v.stdout.on('data', data => { out += data; });
    v.exited.then(() => resolve(out.trim()));
  }));
  const query = [...only.map(name => `only=${encodeURIComponent(name)}`), ...(bench ? ['bench'] : [])].join('&');
  const get = async path => {
    for (let attempt = 0; ; ++attempt) {
      try {
        const response = await fetch(`http://127.0.0.1:${port}${path}${query ? `?${query}` : ''}`);
        if (!response.ok) throw new Error(`HTTP ${response.status}: ${await response.text()}`);
        return await response.json();
      } catch (error) {
        if (attempt > 50 || child.exitCode !== null) throw new Error(`${error}\n${log}`);
        await new Promise(resolve => setTimeout(resolve, 200));
      }
    }
  };
  const worker = await get('/');
  const durable = await get('/do');
  printReport(`${version} worker`, worker);
  printReport(`${version} durable object`, durable);
  if (bench) console.table([...worker.bench, ...durable.bench]);
  const scoped = /not in global scope/.test(worker.globalScope);
  console.error(`${scoped ? 'ok' : 'FAIL'} [${version} worker] createReactor in global scope is refused: ${worker.globalScope}`);
  const ok = worker.ok && durable.ok && scoped;
  console.log(JSON.stringify({ workerd: version, ok, worker, durable }));
  if (log.trim()) console.error(log.trim());
  process.exitCode = ok ? 0 : 1;
} finally {
  child?.kill();
  await child?.exited;
  rmSync(scratch, { recursive: true, force: true });
}
