// Hosts for scripts/test-beamc-wasm-crypto.py that the corpus runner cannot be.
// node crypto_host.mjs ABI.mjs low-entropy wasm32-unknown-unknown|wasm32-wasip1 FILE.wasm
//   Random bytes fail (random_bytes returns 1, random_get returns EIO) once the guest
//   writes its first stdout byte, so the runtime's own startup randomness still works.
// node crypto_host.mjs ABI.mjs soft-rt FILE.wasm NATIVE.out
//   Steps crypto_subset:main(["soft_rt"]) on the reactor with a 4000-reduction budget and
//   holds every crypto step under 50 ms.
import { strict as assert } from 'node:assert';
import { webcrypto } from 'node:crypto';
import { readFileSync, writeSync } from 'node:fs';
import { setImmediate } from 'node:timers/promises';
import { pathToFileURL } from 'node:url';
import { WASI } from 'node:wasi';

const [abiPath, mode, ...rest] = process.argv.slice(2);
const abi = await import(pathToFileURL(abiPath));
const EIO = 29;

function instantiateReactor(module, random, write) {
  let wasm;
  const clock = { now: 0n };
  ({ exports: wasm } = new WebAssembly.Instance(module, {
    beamrt_host: {
      ...abi.NO_SOCKETS,
      monotonic_ms: () => clock.now,
      system_time_ms: () => clock.now,
      write: (fd, ptr, len) => write(fd, new Uint8Array(wasm.memory.buffer, ptr, len)),
      port_open: () => abi.HOST_REASONS.enotsup,
      port_command: () => abi.HOST_ERROR,
      port_closed() {},
      random_bytes: (ptr, len) => random(new Uint8Array(wasm.memory.buffer, ptr, len)),
    },
  }));
  assert.equal(wasm.beamrt_wasm_abi_version(), abi.HOST_ABI_VERSION);
  const strings = ['crypto_subset', mode.replace('-', '_')].map(arg => Buffer.from(`${arg}\0`));
  const vectorSize = (strings.length + 1) * 4;
  const size = strings.reduce((n, arg) => n + arg.length, vectorSize);
  const argv = wasm.beamrt_wasm_alloc(size);
  assert.notEqual(argv, 0);
  const view = new DataView(wasm.memory.buffer);
  let address = argv + vectorSize;
  for (const [index, arg] of strings.entries()) {
    view.setUint32(argv + 4 * index, address, true);
    new Uint8Array(wasm.memory.buffer, address, arg.length).set(arg);
    address += arg.length;
  }
  assert.equal(wasm.beamrt_wasm_init_argv(wasm.beamc_program_desc.value, strings.length, argv), abi.HOST_OK);
  assert.equal(wasm.beamrt_wasm_free(argv, size), abi.HOST_OK);
  return { wasm, clock };
}

if (mode === 'low-entropy') {
  const [target, file] = rest;
  const module = new WebAssembly.Module(readFileSync(file));
  let armed = false;
  let failed = 0;
  if (target === 'wasm32-wasip1') {
    const wasi = new WASI({ version: 'preview1', args: ['crypto_subset', 'low_entropy'], returnOnExit: true });
    const imports = wasi.getImportObject();
    const preview1 = imports.wasi_snapshot_preview1;
    const { fd_write, random_get } = preview1;
    preview1.fd_write = (fd, ...args) => {
      armed ||= fd === 1;
      return fd_write(fd, ...args);
    };
    preview1.random_get = (...args) => (armed ? (++failed, EIO) : random_get(...args));
    process.exitCode = wasi.start(new WebAssembly.Instance(module, imports));
  } else {
    assert.equal(target, 'wasm32-unknown-unknown');
    const { wasm, clock } = instantiateReactor(module, bytes => {
      if (armed) return (++failed, 1);
      webcrypto.getRandomValues(bytes);
      return 0;
    }, (fd, bytes) => {
      armed ||= fd === 1;
      return writeSync(fd, bytes);
    });
    for (let steps = 0; ; ++steps) {
      assert(steps < 100000, 'the guest did not finish');
      clock.now += 1n;
      const result = wasm.beamrt_wasm_step(clock.now, 4000n);
      assert.notEqual(result, abi.STEP_ERROR);
      const tag = Number(result & 255n);
      if (tag === abi.EXITED) {
        process.exitCode = Number(result >> 8n);
        break;
      }
      assert(tag === abi.MORE_WORK || tag === abi.WAIT_TIMER, `unexpected step result ${result}`);
      if (tag === abi.WAIT_TIMER) clock.now += BigInt.asUintN(64, result) >> 8n;
    }
  }
  writeSync(2, `beamc_failed_random_calls=${failed}\n`);
} else {
  assert.equal(mode, 'soft-rt');
  const [file, baselinePath] = rest;
  const module = new WebAssembly.Module(readFileSync(file));
  const maxStepMs = 50;
  const maxTickerGap = 3;
  const decoder = new TextDecoder();
  const results = [];
  const stats = new Map();
  const steps = [];
  const setup = [];
  const walls = [];
  let pending = '';
  let active;
  let stepNumber = 0;
  const line = text => {
    if (text === 'tick') {
      if (active) stats.get(active).ticks.push(stepNumber);
      return;
    }
    const [, event, group] = /^(start|finish) ([a-z_]+)$/.exec(text) ?? [];
    if (event === 'start') {
      assert.equal(active, undefined, 'overlapping groups');
      assert(!stats.has(group), `duplicate group ${group}`);
      stats.set(group, { start: stepNumber, samples: [], ticks: [] });
      active = group;
    } else if (event === 'finish') {
      assert.equal(active, group);
      stats.get(group).end = stepNumber;
      active = undefined;
    } else {
      results.push(text);
    }
  };
  const { wasm, clock } = instantiateReactor(module, bytes => {
    for (let at = 0; at < bytes.length; at += 65536) webcrypto.getRandomValues(bytes.subarray(at, at + 65536));
    return 0;
  }, (fd, bytes) => {
    if (fd === 2) return writeSync(2, bytes);
    pending += decoder.decode(bytes, { stream: true });
    for (let newline; (newline = pending.indexOf('\n')) !== -1; pending = pending.slice(newline + 1)) {
      line(pending.slice(0, newline));
    }
    return bytes.length;
  });
  let peak = wasm.memory.buffer.byteLength;
  const initialBytes = peak;
  let exitCode;
  const started = performance.now();
  while (exitCode === undefined) {
    assert(++stepNumber <= 2_000_000, `the guest did not finish (group ${active})`);
    const group = active;
    const cpuBefore = process.cpuUsage();
    const before = performance.now();
    const result = wasm.beamrt_wasm_step(clock.now, 4000n);
    const wall = performance.now() - before;
    const { user, system } = process.cpuUsage(cpuBefore);
    // A step's cost is its wall time, unless the process ran for less than that: on a busy
    // machine the OS preempts a 2 ms step for 100 ms. CPU time also counts Node's
    // background threads, so the smaller of the two is the step's own work.
    const elapsed = Math.min(wall, (user + system) / 1000);
    walls.push(wall);
    // Steps outside the groups build their inputs or run the ticker alone.
    if (group || active) steps.push(elapsed); else setup.push(elapsed);
    for (const name of new Set([group, active])) if (name) stats.get(name).samples.push(elapsed);
    peak = Math.max(peak, wasm.memory.buffer.byteLength);
    assert.notEqual(result, abi.STEP_ERROR);
    switch (Number(result & 255n)) {
      case abi.MORE_WORK:
        clock.now += 1n;
        break;
      case abi.WAIT_TIMER:
        clock.now += BigInt.asUintN(64, result) >> 8n;
        break;
      case abi.EXITED:
        exitCode = Number(result >> 8n);
        break;
      default:
        throw new Error(`unexpected step result ${result} after step ${stepNumber}`);
    }
    if (stepNumber % 64 === 0) await setImmediate();
  }
  assert.equal(exitCode, 0);
  assert.equal(pending, '');
  const baseline = readFileSync(baselinePath, 'utf8').trim().split('\n')
    .filter(text => text !== 'tick' && !/^(?:start|finish) /.test(text));
  assert.equal(results.join('\n'), baseline.join('\n'), 'native and Wasm results differ');
  const quantiles = samples => {
    const sorted = [...samples].sort((a, b) => a - b);
    const at = q => sorted[Math.ceil(q * sorted.length) - 1];
    return { p50: at(0.5), p99: at(0.99), max: sorted.at(-1) };
  };
  const ms = value => `${value.toFixed(2)} ms`;
  assert.deepEqual([...stats.keys()], ['hash_binary', 'mac_binary', 'hash_iodata', 'mac_iodata', 'stream', 'random']);
  for (const [group, { start, end, samples, ticks }] of stats) {
    const { p50, p99, max } = quantiles(samples);
    assert(samples.length >= 20, `${group} ran in only ${samples.length} steps`);
    assert(max < maxStepMs, `${group} step took ${ms(max)}`);
    assert(ticks.length >= 2, `${group} ticker did not run`);
    const positions = [start, ...ticks, end];
    const gap = Math.max(...positions.slice(1).map((step, i) => step - positions[i]));
    assert(gap <= maxTickerGap, `${group} ticker gap of ${gap} steps exceeds ${maxTickerGap}`);
    console.log(`ok soft-rt ${group}: ${samples.length} steps, p50 ${ms(p50)}, p99 ${ms(p99)}, ` +
      `max ${ms(max)}, ${ticks.length} ticks, ticker gap <= ${gap} steps`);
  }
  const { p50, p99, max } = quantiles(steps);
  assert(max < maxStepMs, `a step took ${ms(max)}`);
  console.log(`ok soft-rt all ${steps.length} crypto steps < ${maxStepMs} ms (p50 ${ms(p50)}, p99 ${ms(p99)}, ` +
    `max ${ms(max)}; ${setup.length} other steps, max ${ms(Math.max(...setup))}; ` +
    `wall-clock p99 ${ms(quantiles(walls).p99)}, max ${ms(quantiles(walls).max)}) ` +
    `in ${((performance.now() - started) / 1000).toFixed(1)} s; results match OTP 29; ` +
    `linear memory ${(initialBytes / 2 ** 20).toFixed(1)} -> ${(peak / 2 ** 20).toFixed(1)} MiB`);
}
