// workerd entry of the suite, bundled by run-workerd.mjs. GET / runs it in a stateless
// Worker (one reactor per case, inside the request) and GET /do in a Durable Object.
import module from './suite.wasm';
import { createReactor } from '@beamc/wasm';
import { platformAdapter, platformWs, workersTcp } from '@beamc/wasm/platform';
import vectors from './vectors.json';
import { benchSlices, runSuite } from './suite.mjs';

// Global scope forbids random values and timers: the adapter must refuse here.
const globalScope = createReactor(module, { adapter: platformAdapter() })
  .then(reactor => {
    reactor.dispose();
    return 'created';
  }, error => error.message);

async function run(where, request, env) {
  const params = new URL(request.url).searchParams;
  if (params.has('bench')) {
    const rows = await benchSlices({
      module, adapterFor: slice => platformAdapter({ slice }),
      slices: [16000, 64000, 256000, 1000000, 4000000].map(reds => ({ kind: 'reds', reds })),
    });
    return { ok: true, results: [], bench: rows.map(row => ({ where, ...row })) };
  }
  const only = params.getAll('only');
  const skip = params.getAll('skip');
  return runSuite({
    module, adapter: platformAdapter(), vectors: vectors.vectors, only: only.length ? only : undefined,
    skip: skip.length ? skip : undefined,
    platform: {
      name: `workerd (${where})`, compilesAtRuntime: false, servers: JSON.parse(env.NET), tcp: workersTcp(), ws: platformWs, alpn: false, addressPolicy: false, closesDuringTls: false,
    },
  });
}

export class SuiteObject {
  constructor(ctx, env) {
    this.env = env;
  }

  async fetch(request) {
    return Response.json(await run('durable object', request, this.env));
  }
}

export default {
  async fetch(request, env) {
    const url = new URL(request.url);
    if (url.pathname === '/do') return env.SUITE.get(env.SUITE.idFromName('suite')).fetch(request);
    const report = await run('worker', request, env);
    report.globalScope = await globalScope;
    return Response.json(report);
  },
};
