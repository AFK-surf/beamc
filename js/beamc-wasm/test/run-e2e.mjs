// End-to-end HTTP tests of the ingress app (js_host_suite.erl, SCENARIO=ingress) over real
// sockets: a Node server (toNodeListener), a Bun server (Bun.serve), or workerd with a
// BeamDurableObject and handleRequest. Samples the server process's RSS, and on Node and Bun
// its live memory, during 700 MB uploads and downloads.
// node test/run-e2e.mjs SUITE.wasm --server node|bun|workerd [--runtime PATH]
import { copyFileSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from 'node:fs';
import { execFileSync } from 'node:child_process';
import { connect, createServer } from 'node:net';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import * as zlib from 'node:zlib';
import { bundle, start } from './tools.mjs';

const args = process.argv.slice(2);
const option = name => args.flatMap((arg, i) => (args[i - 1] === `--${name}` ? [arg] : []))[0];
const [wasmPath] = args;
const kind = option('server') ?? 'node';
const runtime = option('runtime') ?? (kind === 'workerd' ? process.env.WORKERD ?? 'workerd' : kind);
const HUNDRED_MB = Number(process.env.E2E_BYTES ?? 100 * 1000 * 1000);

const nativeCrc32 = typeof zlib.crc32 === 'function' ? zlib.crc32 : null;
const CRC_TABLE = nativeCrc32 ? null : Array.from({ length: 256 }, (_, n) => {
  let c = n;
  for (let k = 0; k < 8; ++k) c = c & 1 ? 0xedb88320 ^ (c >>> 1) : c >>> 1;
  return c >>> 0;
});
function crc32(crc, bytes) {
  if (nativeCrc32) return nativeCrc32(bytes, crc) >>> 0;
  let c = ~crc >>> 0;
  for (let i = 0; i < bytes.length; ++i) c = CRC_TABLE[(c ^ bytes[i]) & 255] ^ (c >>> 8);
  return ~c >>> 0;
}
// 64 KiB + 256 of the pattern: any 64 KiB run of it starts at offset % 256.
const BLOCK = Uint8Array.from({ length: 65536 + 256 }, (_, i) => (i * 31 + 7) % 256);
const patternAt = (offset, n) => BLOCK.subarray(offset % 256, offset % 256 + n);

function check(condition, message) {
  if (!condition) throw new Error(message);
}

const freePort = () => new Promise(resolve => {
  const server = createServer().listen(0, '127.0.0.1', () => {
    const { port } = server.address();
    server.close(() => resolve(port));
  });
});

/** RSS in bytes of a process and its children, sampled until stopped. */
function rssSampler(pid) {
  const procStatus = process.platform === 'linux' ? `/proc/${pid}/status` : null;
  const rss = () => {
    try {
      if (procStatus) {
        const text = readFileSync(procStatus, 'utf8');
        const match = /^VmRSS:\s+(\d+)\s+kB$/m.exec(text);
        if (match) return Number(match[1]) * 1024;
      }
      const out = execFileSync('ps', ['-o', 'rss=', '-p', String(pid)], { encoding: 'utf8' });
      return Number(out.trim()) * 1024;
    } catch {
      return 0;
    }
  };
  let peak = 0;
  const timer = setInterval(() => {
    peak = Math.max(peak, rss());
  }, 50);
  return { now: rss, peak: () => peak, reset: () => { peak = rss(); }, stop: () => clearInterval(timer) };
}

async function startServer(scratch) {
  if (kind === 'workerd') {
    bundle(new URL('./workerd-app.mjs', import.meta.url).pathname, join(scratch, 'app.js'),
      { platform: 'browser', conditions: ['workerd', 'worker'], external: ['./suite.wasm', 'cloudflare:*'] });
    copyFileSync(wasmPath, join(scratch, 'suite.wasm'));
    const port = await freePort();
    writeFileSync(join(scratch, 'config.capnp'), `using Workerd = import "/workerd/workerd.capnp";
const config :Workerd.Config = (
  services = [ (name = "main", worker = .app) ],
  sockets = [ (name = "http", address = "127.0.0.1:${port}", http = (), service = "main") ],
);
const app :Workerd.Worker = (
  modules = [
    (name = "app.js", esModule = embed "app.js"),
    (name = "suite.wasm", wasm = embed "suite.wasm"),
  ],
  compatibilityDate = "2026-11-29",
  durableObjectNamespaces = [ (className = "App", uniqueKey = "beamc-wasm-e2e") ],
  durableObjectStorage = (inMemory = void),
  bindings = [
    (name = "APP", durableObjectNamespace = "App"),
    (name = "SCENARIO", text = "ingress"),
  ],
);
`);
    const child = start(runtime, ['serve', join(scratch, 'config.capnp')]);
    child.stderr.on('data', data => process.stderr.write(data));
    return { child, base: `http://127.0.0.1:${port}` };
  }
  // --expose-gc: the live-memory baseline is taken after a full collection (test/serve.mjs).
  const flags = kind === 'node' ? ['--expose-gc'] : [];
  const child = start(runtime, [...flags, new URL('./serve.mjs', import.meta.url).pathname, wasmPath]);
  child.stderr.on('data', data => process.stderr.write(data));
  const port = await new Promise((resolve, reject) => {
    let out = '';
    child.stdout.on('data', data => {
      out += data;
      const match = /listening (\d+)/.exec(out);
      if (match) resolve(Number(match[1]));
    });
    child.exited.then(status => reject(new Error(`the server exited: ${JSON.stringify(status)}`)));
  });
  return { child, base: `http://127.0.0.1:${port}` };
}

async function waitReady(base) {
  for (let attempt = 0; ; ++attempt) {
    try {
      const response = await fetch(`${base}/hello`);
      if (response.status === 200) return;
    } catch (error) {
      if (attempt > 100) throw error;
    }
    await new Promise(resolve => setTimeout(resolve, 100));
  }
}

const scratch = mkdtempSync(join(tmpdir(), 'beamc-wasm-e2e-'));
// The step running, named in the report when one fails.
let step = 'start';
let server;
let sampler;
const results = {};
try {
  step = 'start the server';
  server = await startServer(scratch);
  const { base } = server;
  await waitReady(base);
  const rss = (sampler = rssSampler(server.child.pid));

  step = 'hello and set-cookie';
  const hello = await fetch(`${base}/hello`);
  check(hello.status === 200 && (await hello.text()) === 'hello', 'hello');
  check(JSON.stringify(hello.headers.getSetCookie()) === '["a=1","b=2"]', `set-cookie ${hello.headers.getSetCookie()}`);
  results.set_cookie = hello.headers.getSetCookie();

  step = '100 concurrent requests';
  const pids = await Promise.all(Array.from({ length: 100 }, () => fetch(`${base}/pid`).then(r => r.text())));
  check(new Set(pids).size === 100, `${new Set(pids).size} distinct handler processes for 100 concurrent requests`);
  results.concurrent_distinct_processes = new Set(pids).size;

  // 100 MB upload, streamed, after a 20 MB one that warms the server up (JIT, linear memory
  // growth, socket buffers): the measured transfer must not add memory in proportion.
  const upload = async total => {
    let sent = 0;
    let crc = 0;
    const body = new ReadableStream({
      pull(controller) {
        if (sent >= total) return controller.close();
        const n = Math.min(65536, total - sent);
        const chunk = patternAt(sent, n).slice();
        crc = crc32(crc, chunk);
        controller.enqueue(chunk);
        sent += n;
      },
    }, { highWaterMark: 0 });
    const answer = await (await fetch(`${base}/upload`, { method: 'POST', body, duplex: 'half' })).text();
    check(answer === `${total}:${crc}`, `upload ${answer}`);
  };
  const download = async total => {
    const response = await fetch(`${base}/download?bytes=${total}`);
    let got = 0;
    let crc = 0;
    let expected = 0;
    for (const reader = response.body.getReader(); ;) {
      const { value, done } = await reader.read();
      if (done) break;
      crc = crc32(crc, value);
      for (let at = 0; at < value.length; at += 65536) {
        expected = crc32(expected, patternAt(got + at, Math.min(65536, value.length - at)));
      }
      got += value.length;
    }
    check(response.status === 200 && got === total && crc === expected, `download ${got} bytes`);
  };
  // Bounded memory: 700 MB through the server must not hold memory in proportion. The real
  // fault is one request holding its whole body: one 300 MB transfer adds 286 MiB.
  // - RSS, on every server: the peak over the 700 MB may exceed the baseline by at most
  //   160 MiB. The RSS counts what the allocator keeps after freeing, and when it grows varies
  //   (on Linux Node a step of some 70 MiB in any of the 300 MB transfers), so only this
  //   total is checked, not the growth between two transfers.
  // - Live memory, on Node and Bun (test/serve.mjs; workerd has nothing finer than the RSS):
  //   its peak, sampled every 10 ms, may exceed its baseline, taken after a collection, by at
  //   most 192 MiB. Buffering is a level that lasts until the transfer ends, so sampling
  //   cannot miss it. On Node, garbage awaiting collection is bounded by the collector's
  //   thresholds, not by the bytes moved; the measure includes the Wasm linear memory, which
  //   memory.grow never gives back: growth in the window stays. On Bun the live measure is
  //   the RSS, the same quantity as the RSS bound above (test/serve.mjs says why): there it is
  //   only a comparison, and the RSS bound does the constraining.
  //   A positive control first holds 64 MiB on the server: the measure must see 48 of them.
  // Both bounds are set for the default 100 MB (E2E_BYTES): with less, they catch less.
  const memory = async query => (kind === 'workerd' ? undefined : (await fetch(`${base}/__memory${query}`)).json());
  const mib = bytes => +(bytes / 2 ** 20).toFixed(1);
  step = 'live memory positive control';
  if (kind !== 'workerd') {
    const hold = async mb => (await fetch(`${base}/__hold?mb=${mb}`)).json();
    const before = await hold(0);
    const after = await hold(64);
    await hold(0);
    const seen = mib(after.live - before.live);
    results.live_control_64mib_seen_mib = seen;
    const commit = after.commit === undefined ? '' : ` (Bun's currentCommit saw ${mib(after.commit - before.commit)} MiB)`;
    console.error(`${kind} live memory saw ${seen} MiB of a 64 MiB buffer${commit}`);
    check(seen >= 48, `the live memory saw ${seen} MiB of a 64 MiB buffer`);
  }
  // The garbage collection first: memory it gives back must not count as growth.
  const measure = async () => {
    const live = await memory('?reset');
    rss.reset();
    return { rss: rss.now(), live: live?.live };
  };
  const bounded = async (name, record, baseline, transfer) => {
    await transfer();
    record.rss_peak_after_400mb_mib = mib(rss.peak());
    await transfer();
    record.rss_peak_after_700mb_mib = mib(rss.peak());
    const live = await memory('');
    if (live) {
      record.live_baseline_mib = mib(baseline.live);
      record.live_peak_mib = mib(live.peak);
    }
    console.error(`${kind} ${name} memory (MiB): RSS ${record.rss_baseline_mib} -> ${record.rss_peak_mib}/`
      + `${record.rss_peak_after_400mb_mib}/${record.rss_peak_after_700mb_mib} at 100/400/700 MB`
      + (live ? `; live ${record.live_baseline_mib} -> ${record.live_peak_mib} at most` : ''));
    const rise = record.rss_peak_after_700mb_mib - record.rss_baseline_mib;
    check(rise < 160, `700 MB raised the RSS peak by ${rise.toFixed(1)} MiB`);
    if (!live) return;
    const held = record.live_peak_mib - record.live_baseline_mib;
    check(held < 192, `700 MB raised the live memory peak by ${held.toFixed(1)} MiB`);
  };
  step = 'warm-up transfers';
  await upload(20e6);
  await download(20e6);
  step = '100 MB upload and bounded memory';
  const uploadBaseline = await measure();
  let started = performance.now();
  await upload(HUNDRED_MB);
  const uploadMs = performance.now() - started;
  results.upload = {
    bytes: HUNDRED_MB, ms: Math.round(uploadMs),
    rss_baseline_mib: mib(uploadBaseline.rss), rss_peak_mib: mib(rss.peak()),
  };
  await bounded('upload', results.upload, uploadBaseline, () => upload(3 * HUNDRED_MB));

  step = '100 MB download, Range and bounded memory';
  // 100 MB download, then a Range request into it.
  const downloadBaseline = await measure();
  started = performance.now();
  await download(HUNDRED_MB);
  const downloadMs = performance.now() - started;
  const range = await fetch(`${base}/download?bytes=${HUNDRED_MB}`, { headers: { range: 'bytes=50000000-50999999' } });
  const part = new Uint8Array(await range.arrayBuffer());
  let partCrc = 0;
  let wantCrc = 0;
  partCrc = crc32(partCrc, part);
  for (let at = 0; at < 1000000; at += 65536) wantCrc = crc32(wantCrc, patternAt(50000000 + at, Math.min(65536, 1000000 - at)));
  check(range.status === 206 && part.length === 1000000 && partCrc === wantCrc, `range ${range.status} ${part.length}`);
  results.download = {
    bytes: HUNDRED_MB, ms: Math.round(downloadMs), range_status: range.status,
    rss_baseline_mib: mib(downloadBaseline.rss), rss_peak_mib: mib(rss.peak()),
  };
  await bounded('download', results.download, downloadBaseline, () => download(3 * HUNDRED_MB));
  rss.stop();

  // Upload work per MiB does not grow with the body. On workerd the body reaches the guest in
  // 4 KiB pieces, one reactor step each, and every piece ends a receive with a 60 s timeout.
  // Two gates, on every server:
  // - The timers those waits leave behind (#937's cause, directly): after the uploads the
  //   runtime's timer wheel holds what it held before, and no receive timer was found dead
  //   in it (stale_recv_timers is exactly 0 on Wasm, which is single-threaded).
  // - The complexity class of the time per MiB: the best of two 90 MiB uploads against the
  //   best of three 8 MiB ones, compared within one process. Linear work keeps the ratio near
  //   1 (0.87-0.97 measured in CI); quadratic work makes it near 90 / 8 = 11.25. At most 4
  //   tells the two apart with room for load. This is the only check that sees per-step cost
  //   growing with accumulated state of any kind (a runtime structure walked step by step,
  //   buffers joined quadratically on the host, collection cost growing with the heap); the
  //   timer wheel is the direct check for one known cause.
  const timers = async () => {
    const [wheel, stale] = (await (await fetch(`${base}/timers`)).text()).split(':').map(Number);
    return { wheel, stale };
  };
  step = 'upload scaling and timers';
  const timersBefore = await timers();
  const timedUpload = async bytes => {
    const started = performance.now();
    await upload(bytes);
    return performance.now() - started;
  };
  const best = async (bytes, n) => {
    let ms = Infinity;
    for (let i = 0; i < n; ++i) ms = Math.min(ms, await timedUpload(bytes));
    return ms;
  };
  const small = await best(8 << 20, 3);
  const large = await best(90 << 20, 2);
  const timersAfter = await timers();
  const perMibRatio = +((large / 90) / (small / 8)).toFixed(2);
  results.upload_scaling = {
    ms_8mib: Math.round(small), ms_90mib: Math.round(large), per_mib_ratio: perMibRatio,
    timer_wheel_before: timersBefore.wheel, timer_wheel_after: timersAfter.wheel,
    stale_recv_timers: timersAfter.stale - timersBefore.stale,
  };
  console.error(`${kind} upload: 8 MiB in ${Math.round(small)} ms, 90 MiB in ${Math.round(large)} ms, `
    + `${perMibRatio} times the time per MiB; timer wheel ${timersBefore.wheel} -> ${timersAfter.wheel}, `
    + `${timersAfter.stale - timersBefore.stale} stale receive timers`);
  check(timersAfter.wheel === timersBefore.wheel,
    `the timer wheel held ${timersBefore.wheel} timers before 204 MiB of uploads and ${timersAfter.wheel} after`);
  check(timersAfter.stale === timersBefore.stale,
    `${timersAfter.stale - timersBefore.stale} dead receive timers were found during the uploads`);
  check(perMibRatio <= 4, `90 MiB took ${perMibRatio} times the time per MiB of 8 MiB: worse than linear`);

  step = 'early 413 before the body';
  // A handler that answers before reading the body: the client gets the answer. 1 MiB on Node
  // and Bun, whose listeners read and discard the rest after answering. workerd's HTTP server
  // (kj-http) discards at most canceledUploadGraceBytes (64 KiB) for at most
  // canceledUploadGracePeriod (1 s) after a response that left the body unread, then closes
  // the socket (README, Serving): a client still writing can fail with EPIPE or ECONNRESET
  // instead of reading the 413. There the body is 16 KiB, well inside that. It still takes the
  // streamed path and is never read: ingressDriver's dispatch streams any body, the acceptor
  // grants a window of 0 (beamc_wasm_ingress accept/3's ACCEPT frame), and only
  // beamc_wasm_ingress:read_chunk/2 grants one, which /reject never calls.
  const rejectBytes = kind === 'workerd' ? 16 << 10 : 1 << 20;
  const rejected = await fetch(`${base}/reject`, { method: 'POST', body: new Uint8Array(rejectBytes) });
  check(rejected.status === 413 && (await rejected.text()) === 'too large', `early 413: ${rejected.status}`);
  results.early_413 = 'ok';

  // SSE: the client reads the first event and goes away (fetch's abort closes the connection
  // with a FIN when nothing is unread); the handler ends with econnreset. How soon the host
  // learns of it depends on the server: Node and Bun take the FIN as the end of the
  // connection; workerd takes it as a half-close and learns of the disconnect only when a
  // write fails (README, Ingress).
  // At 20 ms between events this shows only that the handler ends; at 2 s it shows when:
  // within 500 ms on Node and Bun; on workerd by the next event, within 3 s. Only the bound
  // is asserted: how much sooner workerd notices is the platform's, and recorded.
  step = 'SSE disconnect';
  const sseExit = async every => {
    const before = await (await fetch(`${base}/sse-stats`)).text();
    const want = `econnreset:${Number(before.split(':')[1]) + 1}`;
    const abort = new AbortController();
    const sse = await fetch(`${base}/sse?every=${every}`, { signal: abort.signal });
    await sse.body.getReader().read();
    const gone = performance.now();
    abort.abort();
    const limit = kind === 'workerd' ? every + 1000 : 500;
    let stats = before;
    while (performance.now() - gone < limit + 1000) {
      stats = await (await fetch(`${base}/sse-stats`)).text();
      if (stats === want) break;
      await new Promise(resolve => setTimeout(resolve, 10));
    }
    const ms = Math.round(performance.now() - gone);
    check(stats === want, `after the disconnect the SSE handler stats are ${stats}`);
    check(ms < limit, `the SSE handler (an event every ${every} ms) ended ${ms} ms after the disconnect`);
    return ms;
  };
  results.sse_handler_exit = { reason: 'econnreset', observed_within_ms: await sseExit(20) };
  results.sse_handler_exit.every_2s_observed_within_ms = await sseExit(2000);
  console.error(`${kind} SSE handler ended ${results.sse_handler_exit.observed_within_ms} ms after the disconnect `
    + `with an event every 20 ms, ${results.sse_handler_exit.every_2s_observed_within_ms} ms with one every 2 s`);

  step = 'Node request targets';
  if (kind === 'node') {
    // toNodeListener: the guest's URL comes from the request target on the Host header's
    // origin, and a Host header that is not a plain host[:port] is refused.
    const { port } = new URL(base);
    const raw = (target, host) => new Promise((resolve, reject) => {
      const socket = connect(Number(port), '127.0.0.1', () => {
        socket.write(`GET ${target} HTTP/1.1\r\nHost: ${host}\r\nConnection: close\r\n\r\n`);
      });
      let answer = '';
      socket.on('data', data => { answer += data; });
      socket.on('end', () => resolve(answer));
      socket.on('error', reject);
    });
    const status = answer => Number(answer.split(' ')[1]);
    const body = answer => answer.slice(answer.indexOf('\r\n\r\n') + 4);
    const smuggled = await raw('/hello', 'h/admin#');
    check(status(smuggled) === 400, `Host h/admin#: ${status(smuggled)}`);
    for (const target of ['/\\evil.example/admin', '/\\/evil.example/admin']) {
      const answer = await raw(target, `127.0.0.1:${port}`);
      check(status(answer) === 400, `${target}: ${status(answer)}`);
    }
    const doubled = await raw('//url', `127.0.0.1:${port}`);
    check(status(doubled) === 200 && body(doubled).includes(`http://127.0.0.1:${port}//url`), `//url: ${body(doubled)}`);
    for (const [target, seen] of [
      ['/url?tags[]=a&tags[]=b', '/url?tags[]=a&tags[]=b'],
      ["/url?a='b'", '/url?a=%27b%27'],
    ]) {
      const answer = await raw(target, `127.0.0.1:${port}`);
      check(status(answer) === 200 && body(answer).includes(`http://127.0.0.1:${port}${seen}`), `${target}: ${body(answer)}`);
    }
    const absolute = await raw('http://elsewhere.example/url?x=1', `127.0.0.1:${port}`);
    check(status(absolute) === 200 && body(absolute).includes(`http://127.0.0.1:${port}/url?x=1`), `absolute form: ${body(absolute)}`);
    results.node_request_target = 'ok';
  }

  step = 'workerd handleRequest and VM restart';
  if (kind === 'workerd') {
    const stateless = await fetch(`${base}/stateless/hello`);
    check(stateless.status === 200 && (await stateless.text()) === 'hello', 'handleRequest');
    const statelessUpload = await (await fetch(`${base}/stateless/upload`, { method: 'POST', body: patternAt(0, 65536).slice() })).text();
    check(statelessUpload === `65536:${crc32(0, patternAt(0, 65536))}`, `stateless upload ${statelessUpload}`);
    results.handle_request = 'ok';
    // A Durable Object whose VM exited starts a new one for the next request.
    const halted = await fetch(`${base}/halt`);
    check(halted.status >= 500, `the halting request: ${halted.status}`);
    const again = await fetch(`${base}/hello`);
    check(again.status === 200 && (await again.text()) === 'hello', `after the VM exited: ${again.status}`);
    results.vm_restart_after_exit = 'ok';
  }

  console.log(JSON.stringify({ server: kind, ok: true, results }));
} catch (error) {
  // fetch failed and the like say why only in error.cause (ECONNRESET, EPIPE, UND_ERR_...).
  const cause = error?.cause;
  const why = cause ? [cause.code, cause.name, cause.message].filter(Boolean).join(' ') : undefined;
  const line = `not ok ${kind} end to end: ${step}: ${error?.message ?? error}${why ? ` (cause: ${why})` : ''}`;
  console.error(line);
  console.log(JSON.stringify({ server: kind, ok: false, step, error: String(error?.stack ?? error), cause: why, line, results }));
  process.exitCode = 1;
} finally {
  sampler?.stop();
  server?.child.kill();
  await server?.child.exited;
  rmSync(scratch, { recursive: true, force: true });
}
