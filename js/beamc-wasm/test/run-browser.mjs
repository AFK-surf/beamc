// Runs the suite in real browsers through Playwright, on the main thread and in a Worker.
// node test/run-browser.mjs SUITE.wasm --browser chromium|webkit|firefox [--playwright DIR]
//   [--executable PATH] [--only NAME]... [--skip NAME]... [--bench] [--timeout SECONDS]
// DIR is a playwright-core package directory; its matching browser builds must be
// installed already (this script never installs browsers).
import { createServer } from 'node:http';
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { pathToFileURL } from 'node:url';
import { startServers } from './servers.mjs';
import { bundle, printReport } from './tools.mjs';

const args = process.argv.slice(2);
const option = name => args.flatMap((arg, i) => (args[i - 1] === `--${name}` ? [arg] : []));
const [wasmPath] = args;
const browserNames = option('browser');
if (browserNames.length === 0) browserNames.push('chromium');
const playwrightDir = option('playwright')[0] ?? process.env.PLAYWRIGHT_CORE;
const executablePath = option('executable')[0];
const only = option('only');
const skip = option('skip');
const bench = args.includes('--bench');

const scratch = mkdtempSync(join(tmpdir(), 'beamc-wasm-browser-'));
let server;
let peers;
try {
  bundle(new URL('./browser-entry.mjs', import.meta.url).pathname, join(scratch, 'bundle.js'),
    { platform: 'browser', conditions: ['browser'] });
  writeFileSync(join(scratch, 'index.html'),
    '<!doctype html><meta charset="utf-8"><title>beamc wasm suite</title><script type="module" src="/bundle.js"></script>\n');
  const files = {
    '/': ['index.html', 'text/html; charset=utf-8'],
    '/bundle.js': ['bundle.js', 'text/javascript'],
  };
  const wasm = readFileSync(wasmPath);
  // The ws peers, started here so that the page reaches them where the browser runs.
  peers = await startServers({ tls: false });
  const net = JSON.stringify({ host: '127.0.0.1', http: peers.http });
  server = createServer((request, response) => {
    const path = new URL(request.url, 'http://localhost').pathname;
    if (path === '/net.json') {
      response.writeHead(200, { 'content-type': 'application/json' });
      response.end(net);
      return;
    }
    if (path === '/suite.wasm') {
      response.writeHead(200, { 'content-type': 'application/wasm' });
      response.end(wasm);
      return;
    }
    const file = files[path];
    if (!file) {
      response.writeHead(404).end();
      return;
    }
    response.writeHead(200, { 'content-type': file[1] });
    response.end(readFileSync(join(scratch, file[0])));
  });
  await new Promise(resolve => server.listen(0, '127.0.0.1', resolve));
  const origin = `http://127.0.0.1:${server.address().port}`;

  const core = playwrightDir
    ? await import(pathToFileURL(join(playwrightDir, 'index.mjs')))
    : await import('playwright-core');
  const query = [...only.map(name => `only=${encodeURIComponent(name)}`),
    ...skip.map(name => `skip=${encodeURIComponent(name)}`), ...(bench ? ['bench'] : [])].join('&');
  const limitMs = Number(option('timeout')[0] ?? 480) * 1000;
  let allOk = true;
  for (const browserName of browserNames) {
    const type = core[browserName] ?? core.default?.[browserName];
    let browser;
    try {
      browser = await type.launch({ headless: true, ...(executablePath ? { executablePath } : {}) });
      const page = await browser.newPage();
      page.on('pageerror', error => console.error(`[${browserName}] page error: ${error}`));
      page.on('console', message => {
        if (message.text().startsWith('[suite] ')) console.error(`[${browserName}] ${message.text().slice(8)}`);
      });
      await page.goto(`${origin}/${query ? `?${query}` : ''}`);
      await page.waitForFunction(() => globalThis.__suite !== undefined);
      // Fail with the progress so far rather than hang the caller.
      let timer;
      const { page: main, worker } = await Promise.race([
        page.evaluate(() => globalThis.__suite),
        new Promise((_resolve, reject) => {
          timer = setTimeout(() => reject(new Error(`${browserName}: the suite did not finish in ${limitMs / 1000} s`)), limitMs);
        }),
      ]).finally(() => clearTimeout(timer));
      const version = browser.version();
      printReport(`${browserName} ${version} page`, main);
      printReport(`${browserName} ${version} worker`, worker);
      if (bench) console.table([...main.bench ?? [], ...worker.bench ?? []]);
      const ok = main.ok && worker.ok;
      if (!ok) allOk = false;
      console.log(JSON.stringify({ browser: browserName, version, ok, page: main, worker }));
    } catch (error) {
      allOk = false;
      console.error(`[${browserName}] ${error}`);
      console.log(JSON.stringify({ browser: browserName, version: browser?.version() ?? null, ok: false, error: String(error) }));
    } finally {
      await browser?.close();
    }
  }
  process.exitCode = allOk ? 0 : 1;
} finally {
  server?.close();
  await peers?.stop();
  rmSync(scratch, { recursive: true, force: true });
}
