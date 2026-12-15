// Browser entry of the suite, bundled by run-browser.mjs. On a page it runs the suite on
// the main thread and again in a module Worker, so both default slices are exercised.
import { platformAdapter, platformWs } from '@beamc/wasm/platform';
import vectors from './vectors.json';
import { benchSlices, runSuite } from './suite.mjs';

// Progress reaches the harness through the page console, so a hang shows where it is.
const progress = typeof document === 'undefined'
  ? text => postMessage({ progress: text })
  : text => console.log(`[suite] ${text}`);

async function run(where) {
  const adapter = platformAdapter();
  // The Response path: compileStreaming when the server sends application/wasm.
  const module = await adapter.compile(fetch('/suite.wasm'));
  const params = new URL(location.href).searchParams;
  if (params.has('bench')) {
    const rows = await benchSlices({
      module, adapterFor: slice => platformAdapter({ slice }),
      slices: [1, 2, 4, 10, 20].map(targetMs => ({ kind: 'time', targetMs })),
    });
    return { ok: true, results: [], bench: rows.map(row => ({ where, ...row })) };
  }
  const only = params.getAll('only');
  const skip = params.getAll('skip');
  // The harness's ws peers (no TCP in browsers).
  const servers = await (await fetch('/net.json')).json();
  return runSuite({
    module, adapter, vectors: vectors.vectors, only: only.length ? only : undefined,
    skip: skip.length ? skip : undefined,
    onStart: name => progress(`${where}: start ${name}`),
    log: result => progress(`${where}: ${result.ok ? 'ok' : 'FAIL'} ${result.name} (${result.ms} ms)`),
    platform: { name: `${navigator.userAgent} (${where})`, compilesAtRuntime: true, browser: true, servers, ws: platformWs },
  });
}

const failed = error => ({ ok: false, error: String(error?.stack ?? error), results: [] });

if (typeof document === 'undefined') {
  run('worker').then(report => postMessage(report), error => postMessage(failed(error)));
} else {
  globalThis.__suite = (async () => {
    const page = await run('main thread').catch(failed);
    const worker = await new Promise(resolve => {
      const w = new Worker(new URL(`/bundle.js${location.search}`, location.href), { type: 'module' });
      w.onmessage = event => {
        if (event.data?.progress) progress(event.data.progress);
        else resolve(event.data);
      };
      w.onerror = event => resolve(failed(event.message));
    }).catch(failed);
    return { page, worker };
  })();
}
