import { strict as assert } from "node:assert";
import { readFileSync } from "node:fs";
import { setImmediate } from "node:timers/promises";
import { pathToFileURL } from "node:url";

// node run-wasm-soft-rt.mjs ABI.mjs REACTOR.wasm measure|frozen|recv_timers|live_timers|bulk|oom NATIVE.out [GROUP...]
// `bulk` runs the bulk byte BIF groups of soft_rt.erl (the named ones, or all), prints every
// group's step count, slowest step, ticker gap and linear memory, then holds each group's
// steps under 50 ms with the ticker running. `oom` runs the out-of-memory groups the same
// way without the step-time limit: they hold the runtime alive past failed allocations.
const [abiPath, reactorPath, mode, baselinePath, ...only] = process.argv.slice(2);
const abi = await import(pathToFileURL(abiPath));
const bytes = readFileSync(reactorPath);
assert(WebAssembly.validate(bytes));
const module = new WebAssembly.Module(bytes);
const budget = 4000n;
// Indivisible operations bill one expanded tree or one live heap, at
// eight words per reduction. Allow the final 64 KiB copy chunk at
// 1 KiB per reduction. Wall times below are diagnostic.
const fixedWork = 64;
const singleTraversal = {
  shared: Math.ceil((2 ** 15 - 1) * 3 / 8),
  miss: 0,
  signals: 0,
  gc: 32768 * 2 / 8,
};
let largestChargeMs = 0;
let slowestMs = 0;
let largestCharge = 0n;
let totalCharge = 0n;
const maxStepMs = 50;
const maxTickerGap = 3;
let clock = 0n;
let stepNumber = 0;
let pending = "";
let exitCode;
let peak = 0;
let active;
let inStep = false;
let frozenWaits = 0;
let more = 0;
const results = [];
const stats = new Map();
let groups = new Set();
const decoder = new TextDecoder();
const { exports: wasm } = new WebAssembly.Instance(module, {
  beamrt_host: {
    ...abi.NO_SOCKETS,
    monotonic_ms: () => clock,
    system_time_ms: () => clock,
    write(fd, ptr, len) {
      assert(inStep);
      const view = new Uint8Array(wasm.memory.buffer, ptr, len);
      if (fd === 2) {
        process.stderr.write(view);
        return len;
      }
      pending += decoder.decode(view, { stream: true });
      let newline;
      while ((newline = pending.indexOf("\n")) !== -1) {
        line(pending.slice(0, newline));
        pending = pending.slice(newline + 1);
      }
      return len;
    },
    // The latency fixture has no host ports or random source.
    port_open: () => abi.HOST_REASONS.enotsup,
    port_command: () => abi.HOST_ERROR,
    port_closed() {},
    random_bytes: () => 1,
  },
});
assert.equal(wasm.beamrt_wasm_abi_version(), abi.HOST_ABI_VERSION);

const args = ["rt", mode, ...only].map(arg => Buffer.from(`${arg}\0`));
const vectorBytes = 4 * (args.length + 1);
const argvBytes = args.reduce((n, arg) => n + arg.length, vectorBytes);
const argv = wasm.beamrt_wasm_alloc(argvBytes);
assert(argv !== 0);
let argAt = argv + vectorBytes;
for (const [index, arg] of args.entries()) {
  new DataView(wasm.memory.buffer).setUint32(argv + 4 * index, argAt, true);
  new Uint8Array(wasm.memory.buffer, argAt, arg.length).set(arg);
  argAt += arg.length;
}
assert.equal(wasm.beamrt_wasm_init_argv(wasm.beamc_program_desc.value, args.length, argv), abi.HOST_OK);
assert.equal(wasm.beamrt_wasm_free(argv, argvBytes), abi.HOST_OK);
peak = wasm.memory.buffer.byteLength;
const initialBytes = peak;

function line(text) {
  if (text === "tick") {
    if (active) stats.get(active).ticks.push(stepNumber);
    return;
  }
  const start = /^\{start,([a-z_0-9]+)\}$/.exec(text);
  if (start) {
    assert.equal(active, undefined, "overlapping phases");
    active = start[1];
    assert(!stats.has(active), `duplicate group ${active}`);
    stats.set(active, { start: stepNumber, samples: [], ticks: [], memory: wasm.memory.buffer.byteLength });
    groups.add(active);
    return;
  }
  const finish = /^\{finish,([a-z_0-9]+)\}$/.exec(text);
  if (finish) {
    assert.equal(active, finish[1]);
    stats.get(active).end = stepNumber;
    stats.get(active).peak = wasm.memory.buffer.byteLength;
    active = undefined;
    return;
  }
  results.push(text);
}

const maxSteps = 250000;
while (exitCode === undefined) {
  assert(++stepNumber <= maxSteps,
    `reactor did not finish. Clock ${clock}, active ${active}, output lines ${results.length}`);
  groups = new Set(active === undefined ? [] : [active]);
  inStep = true;
  const cpuBefore = process.cpuUsage();
  const before = performance.now();
  const result = wasm.beamrt_wasm_step(clock, budget);
  const wall = performance.now() - before;
  if (mode === "meter") {
    const spent = wasm.beamrt_wasm_last_step_reds();
    const limit = budget + BigInt(singleTraversal[only[0]] + fixedWork);
    // Pending: a receiver still takes its whole signal snapshot. Keep
    // measuring it here and enforce its separate scale test in scheduler.rs.
    if (only[0] !== "signals") assert(spent <= limit, `${only[0]} step ${stepNumber}: ${spent} > ${limit}`);
    if (spent > largestCharge) {
      largestCharge = spent;
      largestChargeMs = wall;
    }
    slowestMs = Math.max(slowestMs, wall);
    totalCharge += spent;
  }
  // In bulk mode a step's cost is its wall time unless the process ran for less than that
  // (a busy machine preempts a 2 ms step for 100 ms); CPU time also counts Node's
  // background threads, so the smaller of the two is the step's own work. Time the step
  // spends blocked (page faults served from disk, for one) is not counted.
  const { user, system } = process.cpuUsage(cpuBefore);
  const bulk = mode === "bulk" || mode === "oom";
  const elapsed = bulk ? Math.min(wall, (user + system) / 1000) : wall;
  inStep = false;
  for (const group of groups) stats.get(group).samples.push(elapsed);
  peak = Math.max(peak, wasm.memory.buffer.byteLength);
  assert.notEqual(result, abi.STEP_ERROR);
  switch (Number(result & 255n)) {
    case abi.MORE_WORK:
      more += 1;
      if (mode !== "frozen") clock += 1n;
      break;
    case abi.WAIT_TIMER: {
      const delay = BigInt.asUintN(64, result) >> 8n;
      if (mode === "frozen") {
        assert(!results.includes("frozen_done"), "timer fired while the clock was frozen");
        assert.equal(delay, 10n);
        if (++frozenWaits === 4) clock += delay;
      } else {
        clock += delay;
      }
      break;
    }
    case abi.IDLE:
      throw new Error(`unexpected IDLE after step ${stepNumber}`);
    case abi.EXITED:
      exitCode = Number(result >> 8n);
      assert.equal(wasm.beamrt_wasm_exit_code(), exitCode);
      break;
    default:
      throw new Error(`invalid step status ${result}`);
  }
  await setImmediate();
}
assert.equal(exitCode, 0, `active ${active}, output lines ${results.length}`);
assert.equal(pending, "");
const baseline = readFileSync(baselinePath, "utf8").trim().split("\n")
  .filter(text => text !== "tick" && !/^\{(?:start|finish),/.test(text));
assert.equal(results.join("\n"), baseline.join("\n"), "native and Wasm result bytes differ");

if (mode === "bulk" || mode === "oom") {
  const failures = [];
  for (const [group, { start, end, samples, ticks, memory, peak: groupPeak }] of stats) {
    const max = Math.max(...samples);
    const positions = [start, ...ticks, end];
    const gap = Math.max(...positions.slice(1).map((step, i) => step - positions[i]));
    console.log(JSON.stringify({ group, samples: samples.length, max: Number(max.toFixed(3)), gap,
      memoryMiB: [memory, groupPeak].map(bytes => Number((bytes / 2 ** 20).toFixed(1))) }));
    if (mode === "bulk" && max >= maxStepMs) failures.push(`${group} step took ${max.toFixed(3)} ms`);
    if (gap > maxTickerGap) failures.push(`${group} ticker gap ${gap} exceeds ${maxTickerGap}`);
  }
  assert.deepEqual(failures, []);
  assert.equal(stats.size, only.length || stats.size);
  assert(stats.size > 0);
  console.log(JSON.stringify({ mode, initialBytes, peak }));
} else if (mode === "recv_timers") {
  // Recorded only: that ended waits leave no timer behind is checked by the guest
  // (timer_wheel_len and stale_recv_timers), not by step times.
  const mean = group => {
    const { samples } = stats.get(group);
    assert(samples.length >= 50, `${group} ran in ${samples.length} steps`);
    return samples.reduce((a, b) => a + b, 0) / samples.length;
  };
  const [early, late] = [mean("recv_early"), mean("recv_late")];
  console.log(JSON.stringify({ mode, earlyStepMs: Number(early.toFixed(4)), lateStepMs: Number(late.toFixed(4)),
    steps: [stats.get("recv_early").samples.length, stats.get("recv_late").samples.length], initialBytes, peak }));
} else if (mode === "live_timers") {
  // Recorded only: that the next deadline costs the same with 10^3 and 10^5 live timers is
  // checked by a unit test of the wheel (scheduler.rs), not by step times.
  const mean = group => {
    const { samples } = stats.get(group);
    assert(samples.length >= 50, `${group} ran in ${samples.length} steps`);
    return samples.reduce((a, b) => a + b, 0) / samples.length;
  };
  const levels = ["live_1000", "live_10000", "live_100000"].map(mean);
  console.log(JSON.stringify({ mode, stepMs: levels.map(ms => Number(ms.toFixed(4))), initialBytes, peak }));
} else if (mode === "meter") {
  assert(results.includes("meter_done"));
  assert(totalCharge > budget, `unmetered case ${only[0]}: ${totalCharge}`);
  console.log(JSON.stringify({
    mode, only, bound: only[0] === "signals" ? "pending" : "checked", largest: Number(largestCharge), total: Number(totalCharge),
    largestChargeMs, slowestMs, steps: stepNumber,
  }));
} else if (mode === "frozen") {
  assert(more > 0);
  assert.equal(frozenWaits, 4);
  assert(results.includes("frozen_done"));
  console.log(JSON.stringify({ mode, more, frozenWaits, initialBytes, peak }));
} else {
  assert.equal(stats.size, 11);
  assert.equal(active, undefined);
  for (const [group, { start, end, samples, ticks }] of stats) {
    assert(samples.length >= 2, `${group} completed in a single step`);
    const sorted = samples.sort((a, b) => a - b);
    const quantile = q => sorted[Math.ceil(q * sorted.length) - 1];
    const max = sorted.at(-1);
    assert(max < maxStepMs, `${group} exceeded ${maxStepMs} ms: ${max.toFixed(3)} ms`);
    assert(ticks.length >= 2, `${group} ticker did not run twice`);
    const positions = [start, ...ticks, end];
    const gap = Math.max(...positions.slice(1).map((step, i) => step - positions[i]));
    assert(gap <= maxTickerGap, `${group} ticker gap ${gap} exceeds ${maxTickerGap}`);
    console.log(JSON.stringify({ group, samples: samples.length, p50: quantile(0.5), p99: quantile(0.99), max, gap }));
  }
  console.log(JSON.stringify({ mode, initialBytes, peak }));
}
