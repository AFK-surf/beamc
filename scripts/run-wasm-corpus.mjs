import { strict as assert } from 'node:assert';
import { webcrypto } from 'node:crypto';
import { closeSync, openSync, readFileSync, writeSync } from 'node:fs';
import { basename } from 'node:path';
import { createInterface } from 'node:readline';
import { setImmediate, setTimeout } from 'node:timers/promises';
import { pathToFileURL } from 'node:url';
import { WASI } from 'node:wasi';

// Each invocation owns the entire guest, including WASI state and clocks.
async function run(params, stdin, stdout, stderr) {
  const [abiPath, target, mode, file, ...args] = params;
  const abi = await import(pathToFileURL(abiPath));
  const stress = mode === 'triple'
    ? abi.STRESS_GC | abi.STRESS_REDS | abi.STRESS_STACK
    : mode === 'normal' || mode === 'schedule' ? 0 : abi[`STRESS_${mode.toUpperCase()}`];
  assert(Number.isInteger(stress), `unknown stress mode ${mode}`);
  // A seeded schedule switches processes at calls and sends; correct output does not change.
  const seed = mode === 'schedule' ? BigInt(process.env.BEAMC_WASM_SCHEDULE_SEED ?? 1) : 0n;
  const bytes = readFileSync(file);
  assert(WebAssembly.validate(bytes), `${file}: WebAssembly.validate failed`);
  const module = new WebAssembly.Module(bytes);
  const argv = [basename(file), ...args];

  let status = 0;
  let memoryToReport;

  // After a trap, the reason the runtime recorded (beamc_wasm_abi::FatalBlock), if any:
  // printed as `beamc_wasm_fatal=<kind>,<requested>,<memory>` on stderr, exit status 3.
  function fatalOrThrow(exports, error) {
    if (!(error instanceof WebAssembly.RuntimeError) || typeof exports.beamrt_wasm_fatal !== 'function') {
      throw error;
    }
    const [magic, kind, requested, memory] = new Uint32Array(exports.memory.buffer, exports.beamrt_wasm_fatal(), 4);
    if (magic !== abi.FATAL_MAGIC) throw error;
    writeSync(stderr, `beamc_wasm_fatal=${kind},${requested},${memory}\n`);
    status = 3;
  }

  if (target === 'wasm32-wasip1') {
    assert(WebAssembly.Module.imports(module).every(({ module }) => module === 'wasi_snapshot_preview1'));
    const wasi = new WASI({ version: 'preview1', args: argv, returnOnExit: true, stdin, stdout, stderr });
    const instance = new WebAssembly.Instance(module, wasi.getImportObject());
    assert.equal(instance.exports.beamrt_wasm_set_stress(stress), abi.HOST_OK);
    if (seed) assert.equal(instance.exports.beamrt_wasm_set_schedule_seed(seed), abi.HOST_OK);
    memoryToReport = instance.exports.memory;
    try {
      status = wasi.start(instance);
    } catch (error) {
      fatalOrThrow(instance.exports, error);
    }
  } else {
    assert.equal(target, 'wasm32-unknown-unknown');
    assert(WebAssembly.Module.imports(module).every(({ module }) => module === 'beamrt_host'));
    let wasm;
    const start = process.hrtime.bigint();
    const monotonicMs = () => (process.hrtime.bigint() - start) / 1_000_000n;
    // Both clocks hold one sample for the whole step.
    let clock = 0n;
    let wall = 0n;
    ({ exports: wasm } = new WebAssembly.Instance(module, {
      beamrt_host: {
        ...abi.NO_SOCKETS,
        monotonic_ms: () => clock,
        system_time_ms: () => wall,
        write(fd, ptr, len) {
          assert(fd === 1 || fd === 2, `unexpected fd ${fd}`);
          return writeSync(fd === 1 ? stdout : stderr, new Uint8Array(wasm.memory.buffer, ptr, len));
        },
        // The corpus provides no host port drivers.
        port_open: () => abi.HOST_REASONS.enotsup,
        port_command: () => abi.HOST_ERROR,
        port_closed() {},
        random_bytes(ptr, len) {
          try {
            webcrypto.getRandomValues(new Uint8Array(wasm.memory.buffer, ptr, len));
            return 0;
          } catch {
            return 1;
          }
        },
      },
    }));
    memoryToReport = wasm.memory;
    assert.equal(wasm.beamrt_wasm_abi_version(), abi.HOST_ABI_VERSION);
    assert.equal(wasm.beamrt_wasm_set_stress(stress), abi.HOST_OK);
    if (seed) assert.equal(wasm.beamrt_wasm_set_schedule_seed(seed), abi.HOST_OK);
    const desc = wasm.beamc_program_desc.value;
    const strings = argv.map((arg) => Buffer.from(`${arg}\0`));
    const vectorSize = (strings.length + 1) * 4;
    const argSize = strings.reduce((n, arg) => n + arg.length, vectorSize);
    const argPtr = wasm.beamrt_wasm_alloc(argSize);
    assert.notEqual(argPtr, 0);
    const memory = new Uint8Array(wasm.memory.buffer);
    const view = new DataView(memory.buffer);
    let address = argPtr + vectorSize;
    for (const [index, arg] of strings.entries()) {
      view.setUint32(argPtr + 4 * index, address, true);
      memory.set(arg, address);
      address += arg.length;
    }
    assert.equal(wasm.beamrt_wasm_init_argv(desc, argv.length, argPtr), abi.HOST_OK);
    assert.equal(wasm.beamrt_wasm_free(argPtr, argSize), abi.HOST_OK);

    for (;;) {
      // STRESS_REDS limits every process slice to one reduction inside step.
      // A host call can run several slices before it yields back to Node.
      const now = monotonicMs();
      if (now > clock) clock = now;
      wall = BigInt(Date.now());
      let result;
      try {
        result = wasm.beamrt_wasm_step(clock, 4000n);
      } catch (error) {
        fatalOrThrow(wasm, error);
        break;
      }
      assert.notEqual(result, abi.STEP_ERROR);
      const tag = Number(result & 255n);
      switch (tag) {
        case abi.MORE_WORK:
          await setImmediate();
          continue;
        case abi.WAIT_TIMER: {
          const delay = Number(BigInt.asUintN(64, result) >> 8n);
          await setTimeout(Math.min(delay, 2 ** 31 - 1));
          continue;
        }
        case abi.IDLE:
          // These fixtures have no external input source. Match the command host's
          // exit on quiescence, including rt_probe's deliberately stuck child.
          status = 0;
          break;
        case abi.EXITED:
          status = Number(result >> 8n);
          assert.equal(wasm.beamrt_wasm_exit_code(), status);
          break;
        default:
          throw new Error(`invalid step result ${result}`);
      }
      break;
    }
  }

  if (process.env.BEAMC_WASM_REPORT_MEMORY === '1') {
    // Linear memory only grows, so the final buffer size is also the peak.
    writeSync(stderr, `\nbeamc_wasm_peak_bytes=${memoryToReport.buffer.byteLength}\n`);
  }
  return status;
}

if (process.argv[2] === '--worker') {
  // Keep binary guest output off the protocol stream. Unexpected exceptions
  // terminate this worker, never masquerading as an expected guest exit.
  for await (const line of createInterface({ input: process.stdin })) {
    const [id, dir, params] = JSON.parse(line);
    const input = openSync('/dev/null', 'r');
    const out = openSync(`${dir}/stdout`, 'wx');
    const err = openSync(`${dir}/stderr`, 'wx');
    let status;
    try {
      status = await run(params, input, out, err);
    } finally {
      closeSync(input);
      closeSync(out);
      closeSync(err);
    }
    writeSync(1, JSON.stringify([id, status]) + '\n');
  }
} else {
  process.exitCode = await run(process.argv.slice(2), 0, 1, 2);
}
