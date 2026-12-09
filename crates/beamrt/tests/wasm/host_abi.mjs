// Host side of the reactor host ABI v2 test: drives host_abi.erl between steps.
// node host_abi.mjs ABI.mjs reactor|wasi FILE.wasm
import { strict as assert } from 'node:assert';
import { readFileSync } from 'node:fs';
import { pathToFileURL } from 'node:url';
import { WASI } from 'node:wasi';

const [abiPath, kind, file] = process.argv.slice(2);
const {
  MORE_WORK, WAIT_TIMER, IDLE, EXITED, HOST_OK, HOST_ERROR, HOST_REENTRANT, STEP_ERROR,
  HOST_ABI_VERSION, HOST_REASONS,
} = await import(pathToFileURL(abiPath));
const module = new WebAssembly.Module(readFileSync(file));

if (kind === 'wasi') {
  const wasi = new WASI({ version: 'preview1', args: ['host_abi'], env: {}, returnOnExit: true });
  const instance = new WebAssembly.Instance(module, wasi.getImportObject());
  assert.equal(wasi.start(instance), 0);
  console.log('ok WASI crypto:strong_rand_bytes/1 through random_get and os environment');
  process.exit(0);
}
assert.equal(kind, 'reactor');
assert.deepEqual(
  WebAssembly.Module.imports(module).map(({ module, name }) => `${module}.${name}`).sort(),
  ['monotonic_ms', 'port_closed', 'port_command', 'port_open', 'random_bytes', 'system_time_ms', 'write']
    .map(name => `beamrt_host.${name}`),
);

const text = new TextDecoder('utf-8', { fatal: true });
const encode = value => (typeof value === 'string' ? new TextEncoder().encode(value) : value);
let wasm;
let inStep = false;
let clock = 1000n;
let failRandom = false;
let randomByte = 0;
let reentryChecks = 0;
const randomCalls = [];
const randomBytes = [];
const events = [];
const ports = new Map();
const many = [];
const view = (ptr, len) => new Uint8Array(wasm.memory.buffer, ptr >>> 0, len >>> 0);

function checkReentry() {
  assert(inStep);
  assert.equal(wasm.beamrt_wasm_abi_version(), HOST_REENTRANT);
  assert.equal(wasm.beamrt_wasm_port_exit(ports.get('ctl') ?? 1n, 0), HOST_REENTRANT);
  assert.equal(wasm.beamrt_wasm_setenv(0, 1, -1), HOST_REENTRANT);
  assert.equal(wasm.beamrt_wasm_deliver(ports.get('ctl') ?? 1n, 0, 0), HOST_REENTRANT);
  assert.equal(wasm.beamrt_wasm_alloc(1), 0);
  assert.equal(wasm.beamrt_wasm_free(0, 0), HOST_REENTRANT);
  assert.equal(wasm.beamrt_wasm_step(clock, 1n), STEP_ERROR);
  assert.equal(wasm.beamrt_wasm_exit_code(), HOST_REENTRANT);
  ++reentryChecks;
}

({ exports: wasm } = new WebAssembly.Instance(module, {
  beamrt_host: {
    // One frozen sample per step for both clocks.
    monotonic_ms: () => clock,
    system_time_ms: () => 1796804400000n + clock,
    write(fd, ptr, len) {
      (fd === 2 ? process.stderr : process.stdout).write(view(ptr, len));
      return len;
    },
    port_open(port, ptr, len) {
      const name = text.decode(view(ptr, len));
      const denied = /^deny:(-?\d+)$/.exec(name);
      events.push([denied ? 'denied' : 'open', port, name]);
      if (denied) return Number(denied[1]);
      checkReentry();
      if (name === 'many') many.push(port);
      else ports.set(name, port);
      return HOST_OK;
    },
    port_command(port, ptr, len) {
      events.push(['command', port, view(ptr, len).slice()]);
      checkReentry();
      return HOST_OK;
    },
    port_closed(port) {
      events.push(['closed', port]);
      checkReentry();
    },
    random_bytes(ptr, len) {
      randomCalls.push(len);
      if (failRandom) return 1;
      const out = view(ptr, len);
      for (let i = 0; i < len; ++i) out[i] = randomByte++ & 255;
      randomBytes.push(out.slice());
      return 0;
    },
  },
}));

function withBuffer(bytes, use) {
  const ptr = wasm.beamrt_wasm_alloc(Math.max(bytes.length, 1));
  assert.notEqual(ptr, 0);
  view(ptr, bytes.length).set(bytes);
  try {
    return use(ptr);
  } finally {
    assert.equal(wasm.beamrt_wasm_free(ptr, Math.max(bytes.length, 1)), HOST_OK);
  }
}

function setenv(key, value) {
  const k = encode(key);
  const v = value === null ? new Uint8Array() : encode(value);
  const buffer = new Uint8Array(k.length + v.length);
  buffer.set(k);
  buffer.set(v, k.length);
  return withBuffer(buffer, ptr => wasm.beamrt_wasm_setenv(ptr, k.length, value === null ? -1 : v.length));
}

function deliver(dest, payload) {
  const bytes = encode(payload);
  assert.equal(withBuffer(bytes, ptr => wasm.beamrt_wasm_deliver(dest, ptr, bytes.length)), HOST_OK);
}

// Before init: the version is available, no port exists and env changes apply.
assert.equal(wasm.beamrt_wasm_abi_version(), HOST_ABI_VERSION);
assert.equal(wasm.beamrt_wasm_port_exit(1n, 0), HOST_ERROR);
const initialBytes = wasm.memory.buffer.byteLength;
assert.equal(setenv('SEED', 'before'), HOST_OK);
assert.equal(setenv('UNI', 'ü✓'), HOST_OK);
assert.equal(setenv('GONE', 'x'), HOST_OK);
assert.equal(setenv('GONE', null), HOST_OK);
assert.equal(setenv('GONE', null), HOST_OK, 'unsetting a missing key succeeds');
for (const [key, value] of [
  ['', 'x'], ['A=B', 'x'], ['A\0', 'x'], [Uint8Array.of(0xff), 'x'], ['A', Uint8Array.of(0xc3)],
  ['A', 'x\0y'], ['', null], ['A=B', null],
]) {
  assert.equal(setenv(key, value), HOST_ERROR, `setenv(${JSON.stringify(String(key))})`);
}
withBuffer(encode('KEYVALUE'), ptr => {
  assert.equal(wasm.beamrt_wasm_setenv(ptr, 3, 6), HOST_ERROR, 'past the buffer');
  assert.equal(wasm.beamrt_wasm_setenv(ptr + 1, 3, 1), HOST_ERROR, 'not an allocation');
  assert.equal(wasm.beamrt_wasm_setenv(ptr, -1, 1), HOST_ERROR);
  assert.equal(wasm.beamrt_wasm_setenv(ptr, 3, -2), HOST_ERROR);
  assert.equal(wasm.beamrt_wasm_setenv(0, 3, 1), HOST_ERROR);
});
assert.equal(wasm.beamrt_wasm_init(wasm.beamc_program_desc.value), HOST_OK);
assert.equal(setenv('AFTER_INIT', 'yes'), HOST_OK);

const tag = result => Number(result & 255n);
let seen = 0;
let exitCode;
const commands = name => events.filter(([kind, port]) => kind === 'command' && port === ports.get(name));
const closes = name => events.filter(([kind, port]) => kind === 'closed' && port === ports.get(name));

function handle(request) {
  const ctl = ports.get('ctl');
  const raw = Buffer.from(request).toString('latin1');
  const op = raw.startsWith('rand') && raw !== 'rand-ok' ? 'rand' : raw;
  if (op === 'env') {
    assert.equal(setenv('LATE', 'late'), HOST_OK);
    assert.equal(setenv('SEED', null), HOST_OK);
  } else if (op === 'rand') {
    // rand(0) makes no call; 100,000 bytes take two calls within the Web Crypto limit.
    assert.deepEqual(randomCalls, [16, 65536, 34464]);
    const expected = Buffer.concat(randomBytes);
    assert.deepEqual(Buffer.from(request.subarray(4)), expected);
    failRandom = true;
  } else if (op === 'rand-ok') {
    assert.deepEqual(randomCalls.slice(3), [16], 'the failed call');
    failRandom = false;
  } else if (op === 'closed') {
    for (const name of ['close:port_close', 'close:message', 'close:owner_exit', 'close:exit_signal']) {
      assert.equal(closes(name).length, 1, `${name} closed once`);
      const lastCommand = events.findLastIndex(([kind, port]) => kind === 'command' && port === ports.get(name));
      assert(events.indexOf(closes(name)[0]) > lastCommand, `${name} closed after its commands`);
    }
    assert.equal(commands('close:port_close').length, 1);
    assert.equal(commands('close:owner_exit').length, 1);
    assert.equal(events.filter(([kind]) => kind === 'denied').length, 5);
  } else if (op === 'exit:0' || op === 'exit:1') {
    const port = ports.get(op);
    const reason = op === 'exit:0' ? HOST_REASONS.normal : HOST_REASONS.eio;
    assert.equal(wasm.beamrt_wasm_port_exit(port, reason), HOST_OK);
    assert.equal(wasm.beamrt_wasm_port_exit(port, reason), HOST_ERROR, 'already closed');
    assert.equal(closes(op).length, 0, 'port_exit does not echo port_closed');
  } else if (op === 'exit:many') {
    assert.equal(many.length, 16);
    for (const port of many) assert.equal(wasm.beamrt_wasm_port_exit(port, HOST_REASONS.normal), HOST_OK);
  } else if (op === 'done') {
    assert.equal(wasm.beamrt_wasm_port_exit(ctl, HOST_REASONS.normal), HOST_OK);
    return;
  } else {
    throw new Error(`unknown request ${op}`);
  }
  deliver(ctl, 'go');
}

for (let steps = 0; exitCode === undefined; ++steps) {
  assert(steps < 100000, 'the guest did not finish');
  clock += 1n;
  inStep = true;
  const result = wasm.beamrt_wasm_step(clock, 4000n);
  inStep = false;
  assert.notEqual(result, STEP_ERROR);
  for (; seen < events.length; ++seen) {
    const [kind, port, payload] = events[seen];
    if (kind === 'command' && port === ports.get('ctl')) handle(payload);
  }
  switch (tag(result)) {
    case MORE_WORK:
    case IDLE:
      break;
    case WAIT_TIMER:
      clock += BigInt.asUintN(64, result) >> 8n;
      break;
    case EXITED:
      exitCode = Number(result >> 8n);
      break;
    default:
      throw new Error(`invalid step result ${result}`);
  }
}
assert.equal(exitCode, 0);
assert.equal(wasm.beamrt_wasm_exit_code(), 0);
for (const name of ['ctl', 'exit:0', 'exit:1']) assert.equal(closes(name).length, 0, name);
assert.equal(events.filter(([kind]) => kind === 'closed').length, 4);
assert.equal(wasm.beamrt_wasm_port_exit(ports.get('ctl'), 0), HOST_ERROR, 'after exit');
assert.equal(wasm.beamrt_wasm_abi_version(), HOST_ABI_VERSION, 'the guard survived');
assert(reentryChecks > 10);
console.log(`ok reactor host ABI v${HOST_ABI_VERSION}: env before/after init and between steps, ` +
  `5 refused opens, 4 guest closes, port_exit normal and eio, random_bytes and low_entropy ` +
  `(${reentryChecks} reentry checks, initial memory ${initialBytes} bytes)`);
