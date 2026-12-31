import { strict as assert } from 'node:assert';
import { spawnSync } from 'node:child_process';
import { readFileSync } from 'node:fs';
import { join } from 'node:path';
import { pathToFileURL, fileURLToPath } from 'node:url';
import { WASI } from 'node:wasi';

const [directory, mode, number, pressure] = process.argv.slice(2);
const abi = await import(pathToFileURL(join(directory, 'fixture_abi.mjs')));
const {
  MORE_WORK, WAIT_TIMER, IDLE, EXITED, HOST_OK, HOST_ERROR, HOST_REENTRANT,
  STEP_ERROR, STRESS_GC, STRESS_REDS, STRESS_STACK, HOST_ABI_VERSION,
} = abi;
const timer = (delay) => (BigInt(delay) << 8n) | BigInt(WAIT_TIMER);
const tag = (result) => Number(result & 255n);
const names = [
  'non-tail continuation, 100,000 tail calls, NIF varargs',
  'single-reduction resume, high priority, frozen clock and timer',
  'spawn, selective receive, external delivery and host port',
  'copying GC roots across chunks, trace symbols and tail resume',
  'deep non-tail calls, empty chunk replacement, hibernate and kill',
  'on_load before entry, UserIo and reentrant API rejection',
];

function load(target) {
  const bytes = readFileSync(join(directory, `${target}.wasm`));
  assert(WebAssembly.validate(bytes), `${target} failed validation`);
  return new WebAssembly.Module(bytes);
}

function runWasi(scenario) {
  const module = load('wasip1-command');
  assert(WebAssembly.Module.imports(module).every(({ module }) => module === 'wasi_snapshot_preview1'));
  const wasi = new WASI({
    version: 'preview1', args: ['beamrt-wasm-fixture', String(scenario)], returnOnExit: true,
  });
  const instance = new WebAssembly.Instance(module, wasi.getImportObject());
  try {
    assert.equal(wasi.start(instance), 0);
  } catch (error) {
    const line = instance.exports.fixture_failure_line();
    if (line) {
      throw new Error(`fixture.c:${line} (phase ${instance.exports.fixture_phase()})`, { cause: error });
    }
    throw error;
  }
}

function runReactor(scenario, stress) {
  const module = load('unknown-reactor');
  assert(WebAssembly.Module.imports(module).every(({ module }) => module === 'beamrt_host'));
  let wasm;
  let now = 1000n;
  const writes = [];
  const portCommands = [];
  const portEvents = [];
  let callsRejected = 0;
  let held;
  let descriptor;
  let numberOfSteps = 0;
  const bytes = (ptr, len) => Buffer.from(new Uint8Array(wasm.memory.buffer, ptr, len));
  // Every export rejects a call from inside an import and leaves its guard intact.
  function assertReentryRejected(len) {
    assert.equal(wasm.beamrt_wasm_init(descriptor), HOST_REENTRANT);
    assert.equal(wasm.beamrt_wasm_step(now, 1n), STEP_ERROR);
    assert.equal(wasm.beamrt_wasm_alloc(len), 0);
    assert.equal(wasm.beamrt_wasm_free(held, 1), HOST_REENTRANT);
    assert.equal(wasm.beamrt_wasm_deliver(wasm.fixture_owner(), held, 1), HOST_REENTRANT);
    assert.equal(wasm.beamrt_wasm_exit_code(), HOST_REENTRANT);
    assert.equal(wasm.beamrt_wasm_set_stress(0), HOST_REENTRANT);
    assert.equal(wasm.beamrt_wasm_abi_version(), HOST_REENTRANT);
    assert.equal(wasm.beamrt_wasm_port_exit(wasm.fixture_port(), 0), HOST_REENTRANT);
    assert.equal(wasm.beamrt_wasm_setenv(held, 1, 0), HOST_REENTRANT);
  }
  const imports = {
    beamrt_host: {
      ...abi.NO_SOCKETS,
      monotonic_ms: () => now,
      system_time_ms: () => 1796804400000n + now,
      write(fd, ptr, len) {
        const content = bytes(ptr, len);
        if (fd === 2) {
          process.stderr.write(content);
          return len;
        }
        assert.equal(fd, 1);
        writes.push(content);
        assertReentryRejected(len);
        ++callsRejected;
        return len;
      },
      port_open(port, ptr, len) {
        portEvents.push(['open', port, bytes(ptr, len).toString()]);
        assertReentryRejected(len);
        return HOST_OK;
      },
      port_command(port, ptr, len) {
        portCommands.push([port, bytes(ptr, len).toString()]);
        portEvents.push(['command', port]);
        assert.equal(wasm.beamrt_wasm_step(now, 1n), STEP_ERROR);
        return HOST_OK;
      },
      port_closed(port) {
        portEvents.push(['closed', port]);
        assertReentryRejected(1);
      },
      random_bytes() {
        throw new Error('the fixture does not use random bytes');
      },
    },
  };
  ({ exports: wasm } = new WebAssembly.Instance(module, imports));
  const phase = () => wasm.fixture_phase();
  function step(budget = 4000n) {
    ++numberOfSteps;
    assert(numberOfSteps <= 20000, 'fixture did not converge in 20,000 steps');
    try {
      return wasm.beamrt_wasm_step(now, budget);
    } catch (error) {
      const line = wasm.fixture_failure_line();
      if (line) {
        throw new Error(`fixture.c:${line} (phase ${phase()}, step ${numberOfSteps})`, { cause: error });
      }
      throw error;
    }
  }
  function untilIdleOrTimer(budget) {
    for (;;) {
      const result = step(budget);
      if (tag(result) !== MORE_WORK) return result;
    }
  }
  function deliver(destination, text) {
    const content = Buffer.from(text);
    const ptr = wasm.beamrt_wasm_alloc(content.length);
    assert.notEqual(ptr, 0);
    new Uint8Array(wasm.memory.buffer, ptr, content.length).set(content);
    assert.equal(wasm.beamrt_wasm_deliver(destination, ptr, content.length), HOST_OK);
    assert.equal(wasm.beamrt_wasm_free(ptr, content.length), HOST_OK);
  }

  descriptor = wasm.fixture_select(scenario);
  assert.equal(wasm.beamrt_wasm_abi_version(), HOST_ABI_VERSION);
  assert.equal(wasm.beamrt_wasm_port_exit(1n, 0), HOST_ERROR, 'no port before init');
  assert.equal(wasm.beamrt_wasm_set_stress(stress), HOST_OK);
  assert.equal(wasm.beamrt_wasm_init(descriptor), HOST_OK);
  assert.equal(phase(), 0);
  held = wasm.beamrt_wasm_alloc(1);
  assert.notEqual(held, 0);
  new Uint8Array(wasm.memory.buffer, held, 1)[0] = 43;

  let result;
  if (scenario === 2) {
    do {
      assert.equal(tag(step(1n)), MORE_WORK);
    } while (phase() === 0);
    assert.equal(phase(), 1);
    assert.equal(tag(step(1n)), MORE_WORK);
    assert.equal(phase(), 2, 'high priority process must run in the next slice');
    assert.equal(untilIdleOrTimer(1n), timer(50));
    assert.equal(phase(), 3);
    for (let i = 0; i < 8; ++i) assert.equal(step(1n), timer(50), 'frozen time');
    now += 49n;
    assert.equal(step(1n), timer(1));
    now += 1n;
    result = untilIdleOrTimer(1n);
  } else if (scenario === 3) {
    assert.equal(untilIdleOrTimer(), BigInt(IDLE));
    assert.equal(phase(), 4);
    assert.equal(step(), BigInt(IDLE), 'an idle process must not schedule a 500 ms GC timer');
    deliver(wasm.fixture_owner(), 'external');
    deliver(wasm.fixture_name(), 'named');
    assert.equal(untilIdleOrTimer(), BigInt(IDLE));
    assert.equal(phase(), 5);
    const port = wasm.fixture_port();
    assert.deepEqual(portCommands, [[port, 'host command']]);
    deliver(port, 'host reply');
    result = untilIdleOrTimer();
    // port_close/1 notifies the host once, after the command, and ends the port.
    assert.deepEqual(portEvents, [['open', port, 'fixture'], ['command', port], ['closed', port]]);
    assert.equal(wasm.beamrt_wasm_port_exit(port, 0), HOST_ERROR, 'closed port');
  } else {
    result = untilIdleOrTimer();
    if (scenario === 1) {
      assert.equal(wasm.fixture_tail_calls(), 100000);
    } else if (scenario === 5) {
      assert(wasm.fixture_deep_links() > ((stress & STRESS_STACK) ? 200 : 2));
    } else if (scenario === 6) {
      assert.equal(Buffer.concat(writes).toString(), 'wasm io\nwasm callback\n');
      assert(callsRejected >= 1);
    }
  }
  assert.equal(result, BigInt(EXITED));
  assert.equal(wasm.beamrt_wasm_exit_code(), 0);
  assert.equal(wasm.beamrt_wasm_abi_version(), HOST_ABI_VERSION, 'guard released');
  assert.equal(phase(), 100);
  assert.equal(new Uint8Array(wasm.memory.buffer, held, 1)[0], 43);
  assert.equal(wasm.beamrt_wasm_free(held, 1), HOST_OK);
}

if (mode === 'command') {
  runWasi(Number(number));
} else if (mode === 'reactor') {
  runReactor(Number(number), Number(pressure));
} else {
  // Each fixture gets fresh globals. The wall timeout also catches a frozen-clock
  // livelock inside a step, where this process cannot otherwise make assertions.
  const onlyScenario = mode === undefined ? undefined : Number(mode);
  assert(onlyScenario === undefined ||
    (Number.isInteger(onlyScenario) && onlyScenario >= 1 && onlyScenario <= names.length));
  for (let scenario = 1; scenario <= names.length; ++scenario) {
    if (onlyScenario !== undefined && scenario !== onlyScenario) continue;
    const combinations = ['reactor'];
    if (scenario !== 3) combinations.push('command');
    for (const combination of combinations) {
      const stress = {
        2: STRESS_REDS, 4: STRESS_GC | STRESS_REDS, 5: STRESS_STACK,
      }[scenario] ?? 0;
      const child = spawnSync(process.execPath, [
        '--no-warnings', fileURLToPath(import.meta.url),
        directory, combination, String(scenario), String(stress),
      ], { encoding: 'utf8', timeout: 20000 });
      if (child.error) throw child.error;
      assert.equal(child.status, 0, `${combination} scenario ${scenario}\n${child.stdout}${child.stderr}`);
      if (combination === 'command') {
        assert.equal(child.stdout, scenario === 6 ? 'wasm io\nwasm callback\n' : '');
      }
    }
    console.log(`ok ${scenario} ${names[scenario-1]} (${combinations.join(', ')})`);
  }
  for (const file of ['wasip1-command.wasm', 'unknown-reactor.wasm']) {
    const size = readFileSync(join(directory, file)).length;
    console.log(`${file} ${(size / 1000).toFixed(3)} KB (${size} bytes)`);
  }
}
