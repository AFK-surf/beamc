// The ingress app on workerd: /stateless/* through handleRequest (one VM per request),
// everything else through a BeamDurableObject singleton. Bundled by run-e2e.mjs.
import module from './suite.wasm';
import { BeamDurableObject, handleRequest } from '@beamc/wasm/workers';

export class App extends BeamDurableObject {
  wasm = module;
}

export default {
  fetch(request, env, ctx) {
    const url = new URL(request.url);
    if (url.pathname.startsWith('/stateless/')) {
      url.pathname = url.pathname.slice('/stateless'.length);
      return handleRequest(module, new Request(url, request), env, ctx);
    }
    return env.APP.get(env.APP.idFromName('app')).fetch(request);
  },
};
