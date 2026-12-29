// Seeded schedules: each race of schedule_seed.erl appears for some seed and never without one,
// and a seed repeats its run. node schedule_seed.mjs ABI.mjs FILE.wasm
import { strict as assert } from 'node:assert';
import { createHash } from 'node:crypto';
import { readFileSync } from 'node:fs';
import { pathToFileURL } from 'node:url';

const [abiPath, file] = process.argv.slice(2);
const { MORE_WORK, WAIT_TIMER, EXITED, HOST_OK, HOST_REENTRANT, NO_SOCKETS } = await import(pathToFileURL(abiPath));
const module = new WebAssembly.Module(readFileSync(file));
const SEEDS = 60;

function run(name, seed) {
  let now = 1000n;
  let output = '';
  let reentrant;
  let wasm;
  const trace = createHash('sha256');
  const view = (ptr, len) => new Uint8Array(wasm.memory.buffer, ptr, len);
  ({ exports: wasm } = new WebAssembly.Instance(module, {
    beamrt_host: {
      ...NO_SOCKETS,
      monotonic_ms: () => now,
      system_time_ms: () => 1796804400000n + now,
      write(fd, ptr, len) {
        reentrant = wasm.beamrt_wasm_set_schedule_seed(1n);
        output += Buffer.from(view(ptr, len)).toString();
        return len;
      },
      port_open: () => 1,
      port_command: () => 1,
      port_closed() {},
      random_bytes(ptr, len) {
        view(ptr, len).fill(7);
        return 0;
      },
    },
  }));
  for (const [key, value] of [['CASE', name], ['ETS', 'ets']]) {
    const bytes = Buffer.from(key + value);
    const ptr = wasm.beamrt_wasm_alloc(bytes.length);
    view(ptr, bytes.length).set(bytes);
    assert.equal(wasm.beamrt_wasm_setenv(ptr, key.length, value.length), HOST_OK);
    assert.equal(wasm.beamrt_wasm_free(ptr, bytes.length), HOST_OK);
  }
  assert.equal(wasm.beamrt_wasm_set_schedule_seed(BigInt(seed)), HOST_OK);
  assert.equal(wasm.beamrt_wasm_init(wasm.beamc_program_desc.value), HOST_OK);
  for (let steps = 0; ; ++steps) {
    assert(steps < 100_000, `${name}, seed ${seed}: no end`);
    const result = BigInt.asUintN(64, wasm.beamrt_wasm_step(now, 100n));
    trace.update(`${now} ${result}\n`);
    const tag = Number(result & 255n);
    if (tag === WAIT_TIMER) now += result >> 8n;
    else if (tag === EXITED) break;
    else assert.equal(tag, MORE_WORK, `${name}, seed ${seed}`);
  }
  assert.equal(wasm.beamrt_wasm_exit_code(), 0, output);
  assert.equal(reentrant, HOST_REENTRANT);
  const [, value] = output.match(/^\{\w+,(\w+)\}\n$/) ?? assert.fail(`${name}, seed ${seed}: ${output}`);
  return { value, trace: trace.update(output).digest('hex') };
}

for (const [name, unraced] of [
  ['ets_direct', '200'], ['ets_apply', '200'], ['send', 'direct'], ['receive', 'nothing'],
]) {
  assert.equal(run(name, 0).value, unraced);
  let raced = 0;
  const traces = new Set();
  for (let seed = 1; seed <= SEEDS; ++seed) {
    const first = run(name, seed);
    assert.deepEqual(run(name, seed), first, `${name}, seed ${seed}: not repeatable`);
    if (first.value !== unraced) ++raced;
    traces.add(first.trace);
  }
  assert(raced > 0, `${name}: no seed of ${SEEDS} finds the race`);
  console.log(`ok ${name}: ${raced} of ${SEEDS} seeds find the race, ${traces.size} distinct runs`);
}
