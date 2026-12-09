import { strict as assert } from "node:assert";
import { readFileSync } from "node:fs";
import { setImmediate } from "node:timers/promises";
import { pathToFileURL } from "node:url";

const [abiPath, reactorPath, mode, baselinePath] = process.argv.slice(2);
const abi = await import(pathToFileURL(abiPath));
const bytes = readFileSync(reactorPath);
assert(WebAssembly.validate(bytes));
const module = new WebAssembly.Module(bytes);
const budget = 4000n;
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

const arg = Buffer.from(`${mode}\0`);
const argv = wasm.beamrt_wasm_alloc(16 + arg.length);
assert(argv !== 0);
new DataView(wasm.memory.buffer).setUint32(argv, argv + 12, true);
new DataView(wasm.memory.buffer).setUint32(argv + 4, argv + 16, true);
new Uint8Array(wasm.memory.buffer, argv + 12, 4).set([114, 116, 0, 0]);
new Uint8Array(wasm.memory.buffer, argv + 16, arg.length).set(arg);
assert.equal(wasm.beamrt_wasm_init_argv(wasm.beamc_program_desc.value, 2, argv), abi.HOST_OK);
assert.equal(wasm.beamrt_wasm_free(argv, 16 + arg.length), abi.HOST_OK);
peak = wasm.memory.buffer.byteLength;
const initialBytes = peak;

function line(text) {
  if (text === "tick") {
    if (active) stats.get(active).ticks.push(stepNumber);
    return;
  }
  const start = /^\{start,([a-z]+)\}$/.exec(text);
  if (start) {
    assert.equal(active, undefined, "overlapping phases");
    active = start[1];
    assert(!stats.has(active), `duplicate group ${active}`);
    stats.set(active, { start: stepNumber, samples: [], ticks: [] });
    groups.add(active);
    return;
  }
  const finish = /^\{finish,([a-z]+)\}$/.exec(text);
  if (finish) {
    assert.equal(active, finish[1]);
    stats.get(active).end = stepNumber;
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
  const before = performance.now();
  const result = wasm.beamrt_wasm_step(clock, budget);
  const elapsed = performance.now() - before;
  inStep = false;
  for (const group of groups) stats.get(group).samples.push(elapsed);
  peak = Math.max(peak, wasm.memory.buffer.byteLength);
  assert.notEqual(result, abi.STEP_ERROR);
  switch (Number(result & 255n)) {
    case abi.MORE_WORK:
      more += 1;
      if (mode === "measure") clock += 1n;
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

if (mode === "frozen") {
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
