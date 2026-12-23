// Runs the suite in real browsers through Playwright, on the main thread and in a Worker.
// node test/run-browser.mjs SUITE.wasm --browser chromium|webkit|firefox [--playwright DIR]
//   [--executable PATH] [--only NAME]... [--skip NAME]... [--bench] [--parallel] [--timeout SECONDS]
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
const parallel = args.includes('--parallel') && browserNames.length > 1;

const scratch = mkdtempSync(join(tmpdir(), 'beamc-wasm-browser-'));
try {
  bundle(new URL('./browser-entry.mjs', import.meta.url).pathname, join(scratch, 'bundle.js'),
    { platform: 'browser', conditions: ['browser'] });
  const indexHtml = '<!doctype html><meta charset="utf-8"><title>beamc wasm suite</title><script type="module" src="/bundle.js"></script>\n';
  writeFileSync(join(scratch, 'index.html'), indexHtml);
  const bundleJs = readFileSync(join(scratch, 'bundle.js'));
  const files = {
    '/': [indexHtml, 'text/html; charset=utf-8'],
    '/bundle.js': [bundleJs, 'text/javascript'],
  };
  const wasm = readFileSync(wasmPath);

  const core = playwrightDir
    ? await import(pathToFileURL(join(playwrightDir, 'index.mjs')))
    : await import('playwright-core');
  const query = [...only.map(name => `only=${encodeURIComponent(name)}`),
    ...skip.map(name => `skip=${encodeURIComponent(name)}`), ...(bench ? ['bench'] : [])].join('&');
  const limitMs = Number(option('timeout')[0] ?? 480) * 1000;

  const emitResult = result => {
    for (const line of result.logs) console.error(line);
    if (result.error !== undefined) {
      console.error(`[${result.browser}] ${result.error}`);
      console.log(JSON.stringify({ browser: result.browser, version: result.version, ok: false, error: String(result.error) }));
      return;
    }
    printReport(`${result.browser} ${result.version} page`, result.page);
    printReport(`${result.browser} ${result.version} worker`, result.worker);
    if (bench) console.table([...result.page.bench ?? [], ...result.worker.bench ?? []]);
    console.log(JSON.stringify({
      browser: result.browser,
      version: result.version,
      ok: result.ok,
      page: result.page,
      worker: result.worker,
    }));
  };

  // Each browser gets its own WebSocket/stats peer and HTTP origin so concurrent runs never
  // share /net.json, connection counters, cookies, or browser storage.
  const runOneBrowser = async (browserName, emit) => {
    const type = core[browserName] ?? core.default?.[browserName];
    const logs = [];
    const logErr = line => (emit ? console.error(line) : logs.push(line));
    let peers;
    let server;
    let browser;
    try {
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
        response.end(file[0]);
      });
      await new Promise(resolve => server.listen(0, '127.0.0.1', resolve));
      const origin = `http://127.0.0.1:${server.address().port}`;
      browser = await type.launch({ headless: true, ...(executablePath ? { executablePath } : {}) });
      const page = await browser.newPage();
      page.on('pageerror', error => logErr(`[${browserName}] page error: ${error}`));
      page.on('console', message => {
        if (message.text().startsWith('[suite] ')) logErr(`[${browserName}] ${message.text().slice(8)}`);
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
      const result = { browser: browserName, version, ok: main.ok && worker.ok, page: main, worker, logs };
      if (emit) emitResult(result);
      return result;
    } catch (error) {
      const result = { browser: browserName, version: browser?.version() ?? null, ok: false, error, logs };
      if (emit) emitResult(result);
      return result;
    } finally {
      try { await browser?.close(); } catch {}
      if (server) {
        try {
          server.closeAllConnections?.();
          await new Promise(resolve => server.close(resolve));
        } catch {}
      }
      try { await peers?.stop(); } catch {}
    }
  };

  let allOk = true;
  if (parallel) {
    const results = await Promise.all(browserNames.map(name => runOneBrowser(name, false)));
    for (const result of results) {
      if (!result.ok) allOk = false;
      emitResult(result);
    }
  } else {
    for (const browserName of browserNames) {
      const result = await runOneBrowser(browserName, true);
      if (!result.ok) allOk = false;
    }
  }
  process.exitCode = allOk ? 0 : 1;
} finally {
  rmSync(scratch, { recursive: true, force: true });
}
