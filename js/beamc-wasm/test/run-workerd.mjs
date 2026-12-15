// Runs the suite on workerd, in a stateless Worker and in a Durable Object.
// node test/run-workerd.mjs SUITE.wasm [--workerd PATH] [--only NAME]... [--skip NAME]... [--bench]
// PATH defaults to $WORKERD, then `workerd` on PATH.
import { copyFileSync, mkdtempSync, rmSync, writeFileSync } from 'node:fs';
import { createServer } from 'node:net';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { startServers } from './servers.mjs';
import { bundle, printReport, start } from './tools.mjs';

const args = process.argv.slice(2);
const option = name => args.flatMap((arg, i) => (args[i - 1] === `--${name}` ? [arg] : []));
const [wasmPath] = args;
const workerd = option('workerd')[0] ?? process.env.WORKERD ?? 'workerd';
const only = option('only');
const skip = option('skip');
const bench = args.includes('--bench');

const freePort = () => new Promise(resolve => {
  const server = createServer().listen(0, '127.0.0.1', () => {
    const { port } = server.address();
    server.close(() => resolve(port));
  });
});

const scratch = mkdtempSync(join(tmpdir(), 'beamc-wasm-workerd-'));
let child;
let peers;
try {
  bundle(new URL('./workerd-entry.mjs', import.meta.url).pathname, join(scratch, 'entry.js'),
    { platform: 'browser', conditions: ['workerd', 'worker'], external: ['./suite.wasm', 'cloudflare:*'] });
  copyFileSync(wasmPath, join(scratch, 'suite.wasm'));
  peers = await startServers();
  writeFileSync(join(scratch, 'ca.pem'), peers.ca);
  const closed = await freePort();
  const net = JSON.stringify({
    host: '127.0.0.1', tcp: peers.tcp, tls: peers.tls, starttls: peers.starttls, http: peers.http, closed,
    stall: peers.stall,
  });
  // workerd binds the port itself: another process (the harness runs runtimes side by side)
  // can take it between freePort() and the bind. Then workerd exits with the address in use,
  // and get() starts it again on a new port (at most BIND_RETRIES times).
  const BIND_RETRIES = 3;
  let port;
  let log = '';
  const serve = async () => {
    port = await freePort();
    writeFileSync(join(scratch, 'config.capnp'), `using Workerd = import "/workerd/workerd.capnp";
const config :Workerd.Config = (
  services = [
    (name = "main", worker = .suite),
    # The test peers listen on 127.0.0.1, and their certificate is this run's own.
    (name = "internet", network = (allow = ["public", "private", "local"],
      tlsOptions = (trustBrowserCas = true, trustedCertificates = [ embed "ca.pem" ]))),
  ],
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
  bindings = [
    (name = "SUITE", durableObjectNamespace = "SuiteObject"),
    (name = "NET", text = ${JSON.stringify(net)}),
  ],
  globalOutbound = "internet",
);
`);
    log = '';
    child = start(workerd, ['serve', join(scratch, 'config.capnp')]);
    child.stdout.on('data', data => { log += data; });
    child.stderr.on('data', data => { log += data; });
  };
  await serve();
  const version = (await new Promise(resolve => {
    const v = start(workerd, ['--version']);
    let out = '';
    v.stdout.on('data', data => { out += data; });
    v.exited.then(() => resolve(out.trim()));
  }));
  const query = [...only.map(name => `only=${encodeURIComponent(name)}`),
    ...skip.map(name => `skip=${encodeURIComponent(name)}`), ...(bench ? ['bench'] : [])].join('&');
  let rebinds = 0;
  const get = async path => {
    for (let attempt = 0; ; ++attempt) {
      try {
        const response = await fetch(`http://127.0.0.1:${port}${path}${query ? `?${query}` : ''}`);
        if (!response.ok) throw new Error(`HTTP ${response.status}: ${await response.text()}`);
        return await response.json();
      } catch (error) {
        if (child.exitCode !== null && rebinds < BIND_RETRIES && /address already in use|EADDRINUSE/i.test(log)) {
          ++rebinds;
          console.error(`workerd could not bind 127.0.0.1:${port} (in use); starting it again on another port`);
          await serve();
          attempt = -1;
          continue;
        }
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
  await peers?.stop();
  child?.kill();
  await child?.exited;
  rmSync(scratch, { recursive: true, force: true });
}
