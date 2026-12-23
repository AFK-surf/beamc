// Platform-neutral conformance suite for @beamc/wasm. Every harness (run-node.mjs for Node
// and Bun, run-browser.mjs for Chromium/WebKit/Firefox, run-workerd.mjs for a Worker and a
// Durable Object) passes the same guest module (test/erlang/js_host_suite.erl) and its
// platform adapter. Only public package entry points are imported.
import { createReactor, GuestOutOfMemory, HOST_REASONS, stdioLines } from '@beamc/wasm';
import {
  FrameReader, FrameWriter, errorFrame, finishPort, streamFromGuest,
} from '@beamc/wasm/protocol';
import { httpDriver, ingressDriver, supportsStreamingUploads, tcpDriver, wsDriver } from '@beamc/wasm/net';
import { rpcDriver } from '@beamc/wasm/rpc';
import { kvDriver } from './thirdparty-kv.mjs';

const text = new TextDecoder();
const utf8 = new TextEncoder();
const CASE_TIMEOUT_MS = 60000;

class Failure extends Error {}

function check(condition, message) {
  if (!condition) throw new Failure(message);
}

function equalBytes(a, b) {
  if (a.length !== b.length) return false;
  for (let i = 0; i < a.length; ++i) if (a[i] !== b[i]) return false;
  return true;
}

function pattern(n, from = 0) {
  const out = new Uint8Array(n);
  for (let i = 0; i < n; ++i) out[i] = ((from + i) * 31 + 7) % 256;
  return out;
}

const hexBytes = hex => Uint8Array.from(hex.match(/../g) ?? [], byte => parseInt(byte, 16));

/** Counts the adapter's live timers, yields and clock reads. */
function countingAdapter(base) {
  const stats = { timers: 0, armed: 0, yields: 0, clockReads: 0 };
  const adapter = {
    name: base.name,
    slice: base.slice,
    monotonicNow() {
      ++stats.clockReads;
      return base.monotonicNow();
    },
    wallNow: () => base.wallNow(),
    yieldTask() {
      ++stats.yields;
      return base.yieldTask();
    },
    setTimer(ms, fire) {
      ++stats.timers;
      ++stats.armed;
      let live = true;
      const cancel = base.setTimer(ms, () => {
        if (!live) return;
        live = false;
        --stats.timers;
        fire();
      });
      return () => {
        if (!live) return;
        live = false;
        --stats.timers;
        cancel();
      };
    },
    randomFill: view => base.randomFill(view),
    compile: source => base.compile(source),
  };
  return { adapter, stats };
}

/** The suite's control port: a queue of guest packets and a reply channel. */
function ctlDriver() {
  const queue = [];
  const waiters = [];
  let opened;
  let ended;
  const ctl = {
    port: undefined,
    opened: new Promise(resolve => {
      opened = resolve;
    }),
    names: ['test:ctl'],
    dataOps: [],
    open(port) {
      ctl.port = port;
      opened(port);
    },
    command(_port, payload) {
      const waiter = waiters.shift();
      if (waiter) waiter.resolve(payload);
      else queue.push(payload);
    },
    /** The guest is gone: whoever waits for a packet learns it now, not at the timeout. */
    guestEnded(why) {
      ended = new Failure(`the guest ended (${why}) without the control packet waited for`);
      for (const waiter of waiters.splice(0)) waiter.reject(ended);
    },
    next(ms = CASE_TIMEOUT_MS) {
      if (queue.length) return Promise.resolve(queue.shift());
      if (ended) return Promise.reject(ended);
      return new Promise((resolve, reject) => {
        const timer = setTimeout(() => {
          waiters.splice(waiters.indexOf(waiter), 1);
          reject(new Failure(`no control packet within ${ms} ms`));
        }, ms);
        const settle = how => value => {
          clearTimeout(timer);
          how(value);
        };
        const waiter = { resolve: settle(resolve), reject: settle(reject) };
        waiters.push(waiter);
      });
    },
    async expect(expected) {
      const got = text.decode(await ctl.next());
      check(got === expected, `expected ${JSON.stringify(expected)}, got ${JSON.stringify(got)}`);
    },
    send(payload) {
      check(ctl.port.deliver(typeof payload === 'string' ? utf8.encode(payload) : payload), 'ctl delivery failed');
    },
  };
  return ctl;
}

const sleep = (ms) => new Promise(resolve => setTimeout(resolve, ms));

async function until(predicate, what, ms = 5000) {
  const start = Date.now();
  while (!predicate()) {
    if (Date.now() - start > ms) throw new Failure(`timed out waiting for ${what}`);
    await sleep(1);
  }
}

async function exitsWith(reactor, code) {
  const status = await reactor.exited;
  check(status === code, `exit status ${status}, expected ${code}`);
  check(reactor.state === 'exited', `state ${reactor.state} after exit`);
}

/** A synthetic reactor that reports host ABI 1. */
function oldAbiModule() {
  const name = s => [s.length, ...utf8.encode(s)];
  const section = (id, body) => [id, body.length, ...body];
  const exports = [3, ...name('memory'), 2, 0, ...name('beamc_program_desc'), 3, 0,
    ...name('beamrt_wasm_abi_version'), 0, 0];
  return new Uint8Array([
    0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00,
    ...section(1, [1, 0x60, 0, 1, 0x7f]),
    ...section(3, [1, 0]),
    ...section(5, [1, 0, 1]),
    ...section(6, [1, 0x7f, 0, 0x41, 0, 0x0b]),
    ...section(7, exports),
    ...section(10, [1, 4, 0, 0x41, 1, 0x0b]),
  ]);
}


// CRC-32 (IEEE), incremental like erlang:crc32/2.
const CRC_TABLE = Array.from({ length: 256 }, (_, n) => {
  let c = n;
  for (let k = 0; k < 8; ++k) c = c & 1 ? 0xedb88320 ^ (c >>> 1) : c >>> 1;
  return c >>> 0;
});

function crc32(crc, bytes) {
  let c = ~crc >>> 0;
  for (let i = 0; i < bytes.length; ++i) c = CRC_TABLE[(c ^ bytes[i]) & 255] ^ (c >>> 8);
  return ~c >>> 0;
}

/** A pull-based stream of `total` pattern bytes in `chunk`-byte pieces, counting what it made. */
function patternStream(total, chunk, counter = { made: 0 }) {
  return new ReadableStream({
    pull(controller) {
      if (counter.made >= total) return controller.close();
      const n = Math.min(chunk, total - counter.made);
      controller.enqueue(pattern(n, counter.made));
      counter.made += n;
    },
  }, { highWaterMark: 0 });
}

function patternCrc(total, from = 0) {
  let crc = 0;
  for (let at = from; at < from + total; at += 1 << 20) crc = crc32(crc, pattern(Math.min(1 << 20, from + total - at), at));
  return crc;
}

async function bodyBytes(body) {
  if (body instanceof Uint8Array) return body.length;
  let n = 0;
  const reader = body.getReader();
  for (;;) {
    const { value, done } = await reader.read();
    if (done) return n;
    n += value.length;
  }
}

/** Counts the CREDIT frames a guest sends through a driver. */
function creditObserver(driver) {
  const counter = { credit: 0 };
  return {
    counter,
    driver: {
      ...driver,
      handle: driver.handle,
      command(port, payload) {
        if (payload[0] === 0x0f) counter.credit += new DataView(payload.buffer, payload.byteOffset).getUint32(1);
        return driver.command(port, payload);
      },
    },
  };
}

export function cases({ module, adapter: baseAdapter, vectors, platform }) {
  // Wraps the port_command import while `start` creates a reactor: `hook(size, command)`
  // answers in its place, seen from the runtime's side.
  const withPortCommand = async (hook, start) => {
    const instantiate = WebAssembly.instantiate;
    WebAssembly.instantiate = (wasm, imports) => {
      const command = imports.beamrt_host.port_command;
      imports.beamrt_host.port_command = (port, ptr, size) => hook(size, () => command(port, ptr, size));
      return instantiate.call(WebAssembly, wasm, imports);
    };
    try {
      return await start();
    } finally {
      WebAssembly.instantiate = instantiate;
    }
  };
  // Records what port_command answers for packets of `len` bytes.
  const withPortCommandSpy = (answers, len, start) => withPortCommand((size, command) => {
    const answer = command();
    if (size === len) answers.push(answer);
    return answer;
  }, start);
  const reactorFor = async (scenario, options = {}) => {
    const reactor = await createReactor(module, {
      adapter: baseAdapter,
      ...options,
      env: { SCENARIO: scenario, ...options.env },
    });
    const ended = why => options.drivers?.forEach(driver => driver.guestEnded?.(why));
    reactor.exited.then(status => ended(`exit status ${status}`), ended);
    return reactor;
  };

  return {
    async 'abi version check'() {
      if (!platform.compilesAtRuntime) return 'skipped: the platform cannot compile Wasm at run time';
      let error;
      try {
        await createReactor(new WebAssembly.Module(oldAbiModule()), { adapter: baseAdapter });
      } catch (caught) {
        error = caught;
      }
      check(/host ABI 1, but @beamc\/wasm needs 2/.test(error?.message), `got ${error}`);
    },

    async 'env is injected before init and set between steps'() {
      const ctl = ctlDriver();
      const reactor = await reactorFor('env', {
        drivers: [ctl],
        env: { BEAMC_A: 'ü✓', NOT_A_STRING: { binding: true }, FILTERED: 'x' },
        injectEnv: key => key !== 'FILTERED',
      });
      await ctl.expect('env:ü✓');
      reactor.setenv('LATE', 'yes');
      reactor.setenv('BEAMC_A', null);
      let invalid;
      try {
        reactor.setenv('A=B', 'x');
      } catch (error) {
        invalid = error;
      }
      check(invalid instanceof RangeError, 'an invalid key throws RangeError');
      ctl.send('check');
      await ctl.expect('late:yes:gone');
      await exitsWith(reactor, 0);
    },

    async 'deliver and setenv during a step are queued'() {
      const ctl = ctlDriver();
      const seen = {};
      let reactor;
      const finish = { names: ['test:finish'], dataOps: [], port: undefined, open(port) { finish.port = port; }, command() {} };
      const queue = {
        names: ['test:queue'],
        dataOps: [],
        admit() {
          // Inside beamrt_wasm_step: an immediate call would be rejected as reentrant.
          seen.state = reactor.state;
          reactor.setenv('QUEUED', 'yes');
          // Invalid variables are refused at the call, during the step too: the caller gets
          // the RangeError, and nothing is queued that could fail the VM later.
          for (const [key, value] of [['BAD=NAME', 'x'], ['', 'x'], ['NUL', 'a\0b']]) {
            try {
              reactor.setenv(key, value);
            } catch (error) {
              if (error instanceof RangeError) seen.refused = (seen.refused ?? 0) + 1;
            }
          }
          seen.delivered = reactor.deliver(ctl.port.id, utf8.encode('queued'));
          // A terminal frame then the exit, both queued: the frame must not be dropped.
          seen.finished = finishPort(finish.port, Uint8Array.of(0x83));
          return true;
        },
        open() {},
        command() {},
      };
      const errors = [];
      reactor = await reactorFor('queue', { drivers: [ctl, finish, queue], onError: error => errors.push(error) });
      await ctl.expect('queue:ready');
      ctl.send('go');
      await ctl.expect('queue:ok');
      check(seen.state === 'running', `state during the step was ${seen.state}`);
      check(seen.refused === 3, `${seen.refused} invalid variables were refused at the call`);
      check(seen.delivered === true, 'a queued delivery reports true');
      check(seen.finished === true && !finish.port.isOpen, 'finishPort during a step');
      check(errors.length === 0, `no error reports: ${errors.map(String)}`);
      await exitsWith(reactor, 0);
    },

    async 'a guest out of memory fails the instance with GuestOutOfMemory'() {
      // The runtime records why (beamrt_wasm_fatal) before it traps; the suite links with a
      // 96 MiB memory limit (BEAMC_WASM_MAX_MEMORY).
      const reactor = await reactorFor('oom', { onFatal: () => undefined });
      let rejection;
      try {
        await reactor.exited;
      } catch (error) {
        rejection = error;
      }
      check(rejection instanceof GuestOutOfMemory && rejection.reason === 'enomem', `exited rejected with ${rejection}`);
      check(rejection.requested > 0 && rejection.memory > 48 << 20 && rejection.memory <= 96 << 20,
        `requested ${rejection.requested}, memory ${rejection.memory}`);
      check(rejection.cause instanceof WebAssembly.RuntimeError, 'the trap is the cause');
      check(reactor.state === 'failed', `state ${reactor.state}`);
    },

    async 'bytes the instance has no memory for end it with GuestOutOfMemory'() {
      // 97 MiB cannot be staged in a 96 MiB instance, at the doubled size or the exact one.
      const ctl = ctlDriver();
      const probe = { names: ['test:probe'], dataOps: [], open() {}, command() {} };
      const reactor = await reactorFor('trap', { drivers: [ctl, probe], limits: { maxFrameBytes: 128 << 20 }, onFatal: () => undefined });
      await ctl.expect('trap:armed');
      check(reactor.deliver(ctl.port.id, new Uint8Array(97 << 20)) === false, 'the delivery failed');
      let rejection;
      try {
        await reactor.exited;
      } catch (error) {
        rejection = error;
      }
      // beamrt_wasm_alloc answers 0 for both sizes: requested is the bytes to hand over.
      check(rejection instanceof GuestOutOfMemory && rejection.requested === 97 << 20, `exited rejected with ${rejection}`);
      check(reactor.state === 'failed' && ctl.port.signal.aborted, 'the instance ended and its ports with it');
    },

    async 'a trap fails the instance and aborts its ports'() {
      const ctl = ctlDriver();
      const fatal = [];
      const probe = { names: ['test:probe'], dataOps: [], port: undefined, cause: undefined,
        open(port) { probe.port = port; }, command() {}, closed(_port, cause) { probe.cause = cause; } };
      const reactor = await reactorFor('trap', { drivers: [ctl, probe], onFatal: error => fatal.push(error) });
      await ctl.expect('trap:armed');
      ctl.send('go');
      let rejection;
      try {
        await reactor.exited;
      } catch (error) {
        rejection = error;
      }
      check(rejection instanceof WebAssembly.RuntimeError, `exited rejected with ${rejection}`);
      check(reactor.state === 'failed', `state ${reactor.state}`);
      check(fatal.length === 1 && fatal[0] === rejection, 'onFatal ran once with the trap');
      check(probe.cause === 'vm' && probe.port.signal.aborted && !probe.port.isOpen, 'the probe port was aborted');
      check(ctl.port.signal.aborted, 'the control port was aborted');
      check(reactor.deliver(ctl.port.id, utf8.encode('late')) === false, 'deliver after failure');
      let threw = false;
      try {
        reactor.setenv('X', '1');
      } catch {
        threw = true;
      }
      check(threw, 'setenv after failure throws');
      reactor.dispose();
      check(reactor.state === 'disposed', 'dispose after failure');
    },

    async 'views stay valid after memory.grow'() {
      const ctl = ctlDriver();
      const reactor = await reactorFor('grow', { drivers: [ctl] });
      await ctl.opened;
      ctl.send('small');
      const big = await ctl.next();
      check(equalBytes(big, pattern(60000)), 'the guest packet read after growth');
      ctl.send(pattern(60001));
      await ctl.expect('grow:ok:100');
      await exitsWith(reactor, 0);
    },

    async 'dispose while waiting on a timer leaves no timer'() {
      const ctl = ctlDriver();
      const { adapter, stats } = countingAdapter(baseAdapter);
      const reactor = await reactorFor('idle', { adapter, drivers: [ctl] });
      await ctl.expect('waiting');
      await until(() => reactor.state === 'waiting', 'the waiting state');
      check(stats.timers === 1, `${stats.timers} live timers while waiting`);
      reactor.dispose(new Error('test dispose'));
      check(stats.timers === 0, `${stats.timers} live timers after dispose`);
      check(reactor.state === 'disposed' && ctl.port.signal.aborted, 'disposed and aborted');
      let reason;
      try {
        await reactor.exited;
      } catch (error) {
        reason = error;
      }
      check(reason?.message === 'test dispose', 'exited rejects with the dispose reason');
      reactor.wake();
      await sleep(20);
      check(stats.timers === 0, 'wake after dispose does nothing');
    },

    async 'dispose while running stops stepping'() {
      const ctl = ctlDriver();
      const { adapter, stats } = countingAdapter(baseAdapter);
      const reactor = await reactorFor('busy', { adapter, drivers: [ctl] });
      await ctl.expect('busy');
      check(reactor.state === 'running', `state ${reactor.state}`);
      reactor.dispose();
      const reads = stats.clockReads;
      const yields = stats.yields;
      await sleep(30);
      check(stats.clockReads === reads, `${stats.clockReads - reads} clock reads after dispose`);
      check(stats.yields <= yields, 'no yield after dispose');
      check(stats.timers === 0, `${stats.timers} live timers after dispose`);
    },

    async 'soft real-time latency under CPU load'(metrics) {
      const ctl = ctlDriver();
      const reactor = await reactorFor('latency', { drivers: [ctl] });
      await ctl.expect('ready');
      const rtts = [];
      const started = Date.now();
      for (let i = 0; i < 40; ++i) {
        await sleep(5);
        const t0 = performance.now();
        ctl.send(`ping${i}`);
        const reply = text.decode(await ctl.next());
        rtts.push(performance.now() - t0);
        check(reply === `ping${i}`, `echo ${reply}`);
      }
      ctl.send('stop');
      const stopped = text.decode(await ctl.next());
      const seconds = (Date.now() - started) / 1000;
      await exitsWith(reactor, 0);
      rtts.sort((a, b) => a - b);
      const pick = q => rtts[Math.min(rtts.length - 1, Math.floor(q * rtts.length))];
      const slice = baseAdapter.slice;
      Object.assign(metrics, {
        slice: slice.kind === 'time' ? `${slice.targetMs} ms` : `${slice.reds} reds`,
        budget: reactor.budget,
        rtt_p50_ms: +pick(0.5).toFixed(2),
        rtt_p90_ms: +pick(0.9).toFixed(2),
        rtt_p99_ms: +pick(0.99).toFixed(2),
        rtt_max_ms: +rtts[rtts.length - 1].toFixed(2),
        calls_per_s: Math.round(Number(stopped.split(':')[1]) / seconds),
      });
      // A ping waits for the slice in progress, one yield and the echo's slice. The bound is
      // on p90 because shared machines preempt the process; p99 and max are reported.
      // Workers freeze the clock during JavaScript, so there it is only a sanity check.
      const bound = slice.kind === 'time' ? 3 * slice.targetMs + 10 : 1000;
      check(pick(0.9) <= bound, `p90 ${pick(0.9).toFixed(1)} ms exceeds ${bound} ms`);
    },

    async 'rpc: replies, credit-bounded streams, timeouts and owner crashes'(metrics) {
      const ctl = ctlDriver();
      const aborted = new Map();
      const granted = new Map();
      let maxAhead = 0;
      const driver = rpcDriver({
        names: ['test:rpc/1'],
        methods: {
          echo: async args => args.slice(),
          bytes: async args => pattern(new DataView(args.buffer, args.byteOffset).getUint32(0)),
          async stream(args, { signal }) {
            const total = new DataView(args.buffer, args.byteOffset).getUint32(0);
            const credit = granted.get(signal);
            let sent = 0;
            return new ReadableStream({
              pull(controller) {
                // The pump reads only within credit: at most one chunk beyond what is granted.
                maxAhead = Math.max(maxAhead, sent - credit.total);
                if (sent >= total) return controller.close();
                const n = Math.min(50000, total - sent);
                controller.enqueue(pattern(n, sent));
                sent += n;
              },
            }, { highWaterMark: 0 });
          },
          hang: (args, { signal }) => new Promise((_resolve, reject) => {
            const key = text.decode(args);
            signal.addEventListener('abort', () => {
              aborted.set(key, true);
              reject(signal.reason);
            });
          }),
          async fail() {
            throw Object.assign(new Error('kaput'), { reason: 'boom' });
          },
          async fail_long() {
            throw Object.assign(new Error('é'.repeat(70000)), { reason: 'long' });
          },
        },
      });
      // Observe CALL windows and CREDIT frames without touching the driver's internals.
      const observed = {
        names: driver.names,
        dataOps: driver.dataOps,
        open(port) {
          granted.set(port.signal, { total: 0 });
          return driver.open(port);
        },
        command(port, payload) {
          const frame = new FrameReader(payload);
          const op = frame.u8();
          if (op === 0x01 || op === 0x0f) granted.get(port.signal).total += frame.u32();
          return driver.command(port, payload);
        },
        closed: (port, cause) => driver.closed?.(port, cause),
      };
      // Drivers whose terminal frame cannot be delivered, or is of an unknown kind, and one
      // whose open() returns a promise: open is synchronous, so that fails the port.
      const broken = {
        names: ['test:oversize', 'test:badop', 'test:async-open'],
        dataOps: [],
        open(port) {
          // An async open() that rejects later: reported, not an unhandled rejection.
          if (port.name === 'test:async-open') return Promise.reject(new Error('open rejected later'));
        },
        command(port) {
          port.deliver(port.name === 'test:badop' ? Uint8Array.of(0x99) : new Uint8Array(70000));
          port.exit('normal');
        },
      };
      const errors = [];
      // An error frame is cut on a character boundary to fit maxFrameBytes.
      const cut = errorFrame('long', 'é'.repeat(70000), 1000);
      const cutReader = new FrameReader(cut);
      check(cut.length <= 1000 && cutReader.u8() === 0xff && cutReader.str() === 'long' &&
        /^é+$/.test(cutReader.str()), 'errorFrame fits and stays UTF-8');
      const reactor = await reactorFor('rpc', { drivers: [ctl, observed, broken], onError: error => errors.push(error) });
      await ctl.expect('rpc:timeout');
      await until(() => aborted.get('timeout'), 'the timed-out call to abort');
      ctl.send('aborted');
      await ctl.expect('rpc:crashed');
      await until(() => aborted.get('crash'), 'the crashed owner\'s call to abort');
      ctl.send('aborted');
      await ctl.expect('rpc:ok');
      await exitsWith(reactor, 0);
      check(errors.length === 6 && errors.filter(error => /exceeds maxFrameBytes/.test(error.message)).length === 2 &&
        errors.filter(error => /open is synchronous/.test(error.message)).length === 2 &&
        errors.filter(error => /open rejected later/.test(error.message)).length === 2,
        `the undeliverable frames were reported: ${errors.map(String)}`);
      check(aborted.get('trapped'), 'the trapping caller\'s timeout aborted the host method');
      metrics.max_bytes_read_beyond_credit = maxAhead;
      check(maxAhead <= 50000, `the pump read ${maxAhead} bytes beyond the guest's credit`);
    },

    async 'streamFromGuest grants credit as the consumer reads, and cancels'() {
      const ctl = ctlDriver();
      const errors = [];
      const streams = new Map();
      const consume = async (port, readable, limit) => {
        const reader = readable.getReader();
        let received = 0;
        for (;;) {
          await sleep(0);
          const { value, done } = await reader.read();
          if (done) return received;
          check(equalBytes(value, pattern(value.length, received)), `upload bytes at ${received}`);
          received += value.length;
          if (received >= limit) {
            await reader.cancel(new Error('client went away'));
            return received;
          }
        }
      };
      const results = {};
      const upload = {
        names: ['test:upload', 'test:upload-cancel'],
        dataOps: [2],
        open(port) {
          const cancel = port.name === 'test:upload-cancel';
          const stream = streamFromGuest(port, {
            onCancel: () => port.exit('econnreset'),
          });
          streams.set(port, stream);
          consume(port, stream.readable, cancel ? 200000 : Infinity)
            .then(n => { results[port.name] = n; }, error => { results[port.name] = error; });
        },
        command(port, payload) {
          const stream = streams.get(port);
          if (payload[0] === 2) stream.push(payload.subarray(1));
          else if (payload[0] === 3) {
            stream.end();
            port.exit('normal');
          }
        },
      };
      const reactor = await reactorFor('upload', { drivers: [ctl, upload], onError: error => errors.push(error) });
      await ctl.expect('upload:done');
      await until(() => results['test:upload'] !== undefined, 'the upload to finish');
      check(results['test:upload'] === 300000, `received ${results['test:upload']}`);
      await ctl.expect('upload:econnreset');
      await until(() => results['test:upload-cancel'] !== undefined, 'the cancelled read to settle');
      check(results['test:upload-cancel'] >= 200000, `cancelled after ${results['test:upload-cancel']}`);
      check(errors.length === 0, `driver errors: ${errors}`);
      await exitsWith(reactor, 0);
    },

    async 'a third-party driver adds a port type through the public interface'() {
      const ctl = ctlDriver();
      const reactor = await reactorFor('plugin', { drivers: [ctl] });
      const registration = reactor.use(kvDriver());
      let duplicate;
      try {
        reactor.use(kvDriver());
      } catch (error) {
        duplicate = error;
      }
      check(/already registered/.test(duplicate?.message), 'a duplicate name throws');
      await ctl.expect('plugin:ok');
      registration.dispose();
      ctl.send('unregistered');
      await ctl.expect('plugin:gone');
      await exitsWith(reactor, 0);
    },

    async 'packets past a step\'s budget get HOST_BUSY uncopied, and their senders go on next step'() {
      const ctl = ctlDriver();
      let commands = 0;
      const sink = { names: ['test:sink'], dataOps: [], open() {}, command() { commands += 1; } };
      const answers = [];
      const reactor = await withPortCommandSpy(answers, 1000,
        () => reactorFor('step-overrun', { drivers: [ctl, sink], limits: { maxFrameBytes: 1024 } }));
      await ctl.expect('step-overrun:ok');
      await exitsWith(reactor, 0);
      // Packets outside dataOps: 64 KiB per step across ports. 65 packets of 1,000 bytes are
      // taken (0); the 66th gets HOST_BUSY (1), uncopied, and its sender waits; next step the
      // runtime offers it again, then the last 4 and one more, all taken.
      const want = [...Array(65).fill(0), 1, ...Array(6).fill(0)];
      check(JSON.stringify(answers) === JSON.stringify(want), `port_command answered ${JSON.stringify(answers)}`);
      check(commands === 71, `${commands} commands reached the driver`);
    },

    async '128 processes sending 60,000-byte head frames in one step are all delivered, none with eio'() {
      const ctl = ctlDriver();
      let commands = 0;
      const sink = { names: ['test:sink'], dataOps: [], open() {}, command() { commands += 1; } };
      const answers = [];
      const reactor = await withPortCommandSpy(answers, 60000, () => reactorFor('busy-burst', { drivers: [ctl, sink] }));
      await ctl.expect('busy-burst:ok');
      await exitsWith(reactor, 0);
      const busy = answers.filter(answer => answer === 1).length;
      check(commands === 128, `${commands} frames reached the driver`);
      check(busy > 0, 'the burst went past the step\'s budget (no HOST_BUSY seen)');
      check(answers.every(answer => answer === 0 || answer === 1), `port_command answered ${JSON.stringify(answers)}`);
    },

    async 'a grant the host refuses ends the exchange with the error, not a stall'() {
      const ctl = ctlDriver();
      const rpc = rpcDriver({
        names: ['test:grantrpc'],
        methods: {
          chunks: async () => new ReadableStream({
            start(c) {
              c.enqueue(new Uint8Array(10));
              c.enqueue(new Uint8Array(10));
            },
          }),
        },
      });
      // CREDIT frames are the only 5-byte packets here: refuse them as a permanent failure.
      const reactor = await withPortCommand((size, command) => (size === 5 ? -1 : command()),
        () => reactorFor('grant-fail', { drivers: [ctl, rpc] }));
      await ctl.expect('grant-fail:ok');
      await exitsWith(reactor, 0);
    },

    async 'a data frame past the credit ends the port before the driver sees it'() {
      const ctl = ctlDriver();
      let commands = 0;
      const nogrant = { names: ['test:nogrant'], dataOps: [2], open() {}, command() { commands += 1; } };
      const reactor = await reactorFor('no-grant', { drivers: [ctl, nogrant] });
      await ctl.expect('no-grant:ok');
      await exitsWith(reactor, 0);
      check(commands === 0, `${commands} commands reached the driver`);
    },

    async 'a port keeps its place in maxOpenPorts until its socket is released'() {
      const ctl = ctlDriver();
      const closes = [];
      const tcp = {
        async connect() {
          return {
            readable: new ReadableStream({}, { highWaterMark: 0 }),
            writable: new WritableStream(),
            remote: 'fake', alpn: '',
            close: () => new Promise(resolve => closes.push(resolve)),
          };
        },
      };
      const reactor = await reactorFor('hold', { drivers: [ctl, tcpDriver(tcp)], limits: { maxOpenPorts: 3 } });
      await ctl.expect('closed');
      await until(() => closes.length === 2, 'both sockets to be closing');
      ctl.send('go');
      await ctl.expect('refused');
      for (const resolve of closes) resolve();
      ctl.send('released');
      await ctl.expect('hold:ok');
      await exitsWith(reactor, 0);
    },

    async 'admission: unknown names, refusals, prefixes and port limits'() {
      const ctl = ctlDriver();
      const errors = [];
      const which = [];
      const handler = label => ({
        open() {},
        command(port, payload) {
          if (text.decode(payload) === 'which') which.push(`${port.name}=${label}`);
        },
      });
      const drivers = [
        ctl,
        { names: ['test:deny'], dataOps: [], admit: () => 'eacces', open() {}, command() {} },
        { names: ['test:throw'], dataOps: [], admit() { throw new Error('admit bug'); }, open() {}, command() {} },
        { names: ['test:pre*'], dataOps: [], ...handler('prefix') },
        { names: ['test:pre/exact'], dataOps: [], ...handler('exact') },
      ];
      const reactor = await reactorFor('admit', {
        drivers,
        limits: { maxOpenPorts: 4 },
        onError: error => errors.push(error),
      });
      await ctl.expect('admit:ok');
      check(which.sort().join() === 'test:pre/exact=exact,test:pre/x=prefix', `routing ${which}`);
      check(errors.length === 1 && errors[0].message === 'admit bug', 'onError saw the admit failure');
      check(HOST_REASONS.emfile === 6, 'reason table');
      ctl.send('done');
      await exitsWith(reactor, 0);
    },

    async 'stdio comes as decoded chunks, and stdioLines splits and bounds lines'() {
      const chunks = [];
      const lines = [];
      const toLines = stdioLines((fd, line) => lines.push(`${fd}:${line}`));
      const reactor = await reactorFor('stdio', {
        stdio: (fd, text, end) => {
          chunks.push([fd, text, end]);
          toLines(fd, text, end);
        },
      });
      await exitsWith(reactor, 0);
      const expected = ['1:héllo wörld ✓', '2:to stderr', '1:tail without newline'];
      check(JSON.stringify(lines) === JSON.stringify(expected), `lines ${JSON.stringify(lines)}`);
      // One chunk per write, not split into lines, then one end per fd.
      check(JSON.stringify(chunks) === JSON.stringify([
        [1, 'héllo ', false], [1, 'wörld ✓\n', false], [2, 'to stderr\n', false], [1, 'tail without newline', false],
        [1, '', true], [2, '', true],
      ]), `chunks ${JSON.stringify(chunks)}`);
      // A long line comes in maxLine pieces, never splitting a surrogate pair; an exact fit is one line.
      const got = [];
      const split = stdioLines((fd, line) => got.push(line), { maxLine: 4 });
      split(1, 'abcd\nabc😀de', false);
      split(1, 'fgh', false);
      split(1, 'ij\n', true);
      check(JSON.stringify(got) === JSON.stringify(['abcd', 'abc', '😀de', 'fghi', 'j']), `pieces ${JSON.stringify(got)}`);
    },

    async 'golden frames match byte for byte in both directions'(metrics) {
      const ctl = ctlDriver();
      const encode = fields => {
        const writer = new FrameWriter();
        for (const [type, value] of fields) {
          if (type === 'rest') writer.rest(hexBytes(value));
          else writer[type](value);
        }
        return writer.finish();
      };
      // JavaScript against the recorded bytes, both ways.
      for (const { name, fields, hex } of vectors) {
        const bytes = hexBytes(hex);
        check(equalBytes(encode(fields), bytes), `JavaScript encodes ${name}`);
        const reader = new FrameReader(bytes);
        for (const [type, value] of fields) {
          const got = type === 'rest' ? [...reader.rest()].map(b => b.toString(16).padStart(2, '0')).join('') : reader[type]();
          check(JSON.stringify(got) === JSON.stringify(value), `JavaScript decodes ${name}.${type}`);
        }
      }
      const reactor = await reactorFor('golden', { drivers: [ctl] });
      // Erlang-encoded frames from the guest against JavaScript's encoding.
      for (const { name, fields, hex } of vectors) {
        const bytes = await ctl.next();
        check(equalBytes(bytes, hexBytes(hex)) && equalBytes(bytes, encode(fields)), `Erlang encodes ${name}`);
      }
      await ctl.expect(`golden:sent:${vectors.length}`);
      // JavaScript-encoded frames decoded by the guest.
      for (const { fields } of vectors) ctl.send(encode(fields));
      await ctl.expect('golden:ok');
      await exitsWith(reactor, 0);
      metrics.vectors = vectors.length;
    },

    async 'ws: subprotocols, headers, text, binary, fragments, both closes, 1009, policy and bad input'() {
      const servers = platform.servers;
      if (!servers) return 'skipped: no peers on this platform';
      const ctl = ctlDriver();
      const policy = req => (new URL(req.url).hostname === 'denied.example' ? 'eacces' : true);
      const reactor = await reactorFor('ws', {
        drivers: [ctl, wsDriver(platform.ws, { policy, maxMessageBytes: 1 << 20 })],
        env: { NET_HOST: servers.host, HTTP_PORT: String(servers.http), BROWSER: platform.browser ? '1' : '0' },
      });
      await ctl.expect('ws:ok');
      await exitsWith(reactor, 0);
    },

    async 'tcp: echo, half-close, TLS with SNI and ALPN, STARTTLS, policy by name and address, refusals'() {
      if (platform.browser) {
        const ctl = ctlDriver();
        const reactor = await reactorFor('tcp-web', { drivers: [ctl, tcpDriver()] });
        await ctl.expect('tcp-web:ok');
        await exitsWith(reactor, 0);
        return 'browsers have no TCP: open_port raises enotsup';
      }
      const servers = platform.servers;
      if (!servers) return 'skipped: no peers on this platform';
      const ctl = ctlDriver();
      const loopback = address => address === '127.0.0.1' || address === '::1' || address.startsWith('::ffff:127.');
      const policy = req => (req.host === 'denied.example' ? 'eacces' : true);
      // Allows the name localhost but none of its addresses: refused by the resolved address.
      const noLoopback = req => (loopback(req.host) ? 'eacces' : true);
      const reactor = await reactorFor('tcp', {
        drivers: [ctl, tcpDriver(platform.tcp, { policy }), tcpDriver(platform.tcp, { names: ['test:tcp-noloopback'], policy: noLoopback })],
        env: {
          NET_HOST: servers.host, TCP_PORT: String(servers.tcp), TLS_PORT: String(servers.tls),
          STARTTLS_PORT: String(servers.starttls), CLOSED_PORT: String(servers.closed), ALPN: platform.alpn ? '1' : '0', STARTTLS: platform.starttls === false ? '0' : '1',
          ADDRESS_POLICY: platform.addressPolicy === false ? '0' : '1',
        },
      });
      await ctl.expect('tcp:ok');
      await exitsWith(reactor, 0);
      if (platform.addressPolicy === false) return 'no policy on resolved addresses here: names only (README, TCP)';
    },

    async 'tcp: a process that takes the messages itself (message/2) gets data past its window, eof and closed'() {
      const ctl = ctlDriver();
      let reads = 0;
      const transport = {
        async connect() {
          let sent = 0;
          const readable = new ReadableStream({
            pull(controller) {
              reads += 1;
              if (sent === 3) controller.close();
              else {
                sent += 1;
                controller.enqueue(new Uint8Array(1000).fill(sent));
              }
            },
          }, { highWaterMark: 0 });
          return { readable, writable: new WritableStream(), remote: 'fake', alpn: '', close: async () => undefined };
        },
      };
      const reactor = await reactorFor('tcp-active', { drivers: [ctl, tcpDriver(transport)] });
      await ctl.expect('tcp-active:ok');
      await exitsWith(reactor, 0);
      check(reads === 4, `${reads} socket reads: three chunks and the end`);
    },

    async 'tcp: before STARTTLS the host reads once per recv, and plaintext left unread fails the upgrade'() {
      // A transport of our own: it counts the socket reads and gives what the test feeds.
      const ctl = ctlDriver();
      let reads = 0;
      // Each connection's data, fed by the test; null ends the stream (EOF).
      const sockets = [];
      const give = (chunk, at = 0) => {
        const socket = sockets[at];
        socket.feed.push(typeof chunk === 'string' ? utf8.encode(chunk) : chunk);
        socket.fed?.();
      };
      const transport = {
        async connect() {
          const socket = { feed: [], fed: undefined };
          sockets.push(socket);
          const readable = new ReadableStream({
            async pull(controller) {
              reads += 1;
              while (!socket.feed.length) await new Promise(resolve => { socket.fed = resolve; });
              const chunk = socket.feed.shift();
              if (chunk === null) controller.close();
              else controller.enqueue(chunk);
            },
          }, { highWaterMark: 0 });
          return {
            readable, writable: new WritableStream(), remote: 'fake', alpn: '',
            close: async () => undefined,
            startTls: async () => { throw new Error('the test does not upgrade'); },
          };
        },
      };
      const reads0 = n => check(reads === n, `${reads} socket reads, expected ${n}`);
      const reactor = await reactorFor('tcp-pull', { drivers: [ctl, tcpDriver(transport)] });
      await ctl.expect('connected');
      reads0(0);
      give('x1'); give('x2'); give('x3');
      ctl.send('go');
      await ctl.expect('three');
      reads0(3);
      // One read of 65,546 bytes goes as two frames: still one read.
      give(new Uint8Array(65546).fill(7));
      ctl.send('go');
      await ctl.expect('split');
      reads0(4);
      // recv times out twice with the read outstanding: still one read.
      ctl.send('go');
      await ctl.expect('waiting');
      reads0(5);
      give('late');
      ctl.send('go');
      // Plaintext read and not taken: the upgrade fails.
      await ctl.expect('asked');
      give('stale');
      await sleep(50);
      ctl.send('go');
      // A read outstanding: the upgrade fails. Then a third connection reaches EOF before
      // any upgrade, and recv answers eof again without waiting for a read that never comes.
      await ctl.expect('eof?');
      give(null, 2);
      ctl.send('go');
      await ctl.expect('tcp-pull:ok');
      await exitsWith(reactor, 0);
    },

    async 'ws: without a transport every open is enotsup'() {
      const ctl = ctlDriver();
      const reactor = await reactorFor('ws-none', { drivers: [ctl, wsDriver()] });
      await ctl.expect('ws-none:ok');
      await exitsWith(reactor, 0);
    },

    async 'a guest that dies fails the wait for its packet at once'() {
      const ctl = ctlDriver();
      await reactorFor('no such scenario', { drivers: [ctl] });
      const started = Date.now();
      const failure = await ctl.next().then(() => undefined, error => error);
      check(/the guest ended \(exit status [1-9]/.test(failure?.message), `got ${failure}`);
      check(Date.now() - started < CASE_TIMEOUT_MS / 2, 'the wait ran into its timeout');
    },

    async 'ws, tcp and http: a send into a port the host has ended says why it ended'() {
      const ctl = ctlDriver();
      const credit = new FrameWriter().u8(0x8f).u32(1 << 20).finish();
      const kinds = {
        ws: { first: [new FrameWriter().u8(0x81).str('').str('').finish()],
          end: [new FrameWriter().u8(0x85).u16(4001).u8(1).rest(utf8.encode('bye')).finish()] },
        tcp: { first: [new FrameWriter().u8(0x81).str('fake').str('').finish()], end: [Uint8Array.of(0x85)] },
        http: { first: [],
          end: [new FrameWriter().u8(0x81).u16(413).str('http://fake.example/').kv([]).finish(),
            new FrameWriter().u8(0x82).rest(utf8.encode('early')).finish(), Uint8Array.of(0x83)] },
      };
      const drivers = [ctl];
      for (const [kind, { first, end }] of Object.entries(kinds)) {
        for (const granted of [true, false]) {
          const lasts = { error: [errorFrame('enomem', 'why')], end, exit: [] };
          for (const [how, last] of Object.entries(lasts)) {
            drivers.push({
              names: [`test:${kind}-${how}-${granted ? 'credit' : 'none'}`],
              dataOps: [],
              open() {},
              // The answer, credit, the last frames and the exit, all before the guest runs on.
              command(port) {
                for (const frame of [...(granted ? [credit] : []), ...first, ...last]) port.deliver(frame);
                port.exit(how === 'exit' ? 'eio' : 'normal');
              },
            });
          }
        }
      }
      const reactor = await reactorFor('ended', { drivers });
      await ctl.expect('ended:credit');
      await ctl.expect('ended:none');
      await ctl.expect('ended:ok');
      await exitsWith(reactor, 0);
    },

    async 'ws and tcp: a guest sending past its credit fails the port'() {
      // Peers that never drain: the WebSocket's bufferedAmount stays high, and TCP writes
      // never complete, so no credit comes back.
      const ctl = ctlDriver();
      const ws = {
        async connect() {
          return { protocol: '', extensions: '', send() {}, close() {}, bufferedAmount: () => 1 << 30 };
        },
      };
      const tcp = {
        async connect() {
          return {
            readable: new ReadableStream({}, { highWaterMark: 0 }),
            writable: new WritableStream({ write: () => new Promise(() => undefined) }),
            remote: 'fake', alpn: '', close: async () => undefined,
          };
        },
      };
      const reactor = await reactorFor('overrun', { drivers: [ctl, wsDriver(ws), tcpDriver(tcp)] });
      await ctl.expect('overrun:ok');
      await exitsWith(reactor, 0);
    },

    async 'tcp: a port killed during a STARTTLS upgrade closes its socket'() {
      const servers = platform.servers;
      if (!servers?.stall || platform.browser) return 'skipped: no peers on this platform';
      const stats = async () => (await fetch(`http://${servers.host}:${servers.http}/stats`)).json();
      const base = (await stats()).tcp;
      const ctl = ctlDriver();
      const reactor = await reactorFor('net-abort', {
        drivers: [ctl, tcpDriver(platform.tcp)],
        env: { STALL_PORT: String(servers.stall) },
      });
      await ctl.expect('upgrading');
      for (let started = Date.now(); (await stats()).tcp !== base + 1; await sleep(20)) {
        if (Date.now() - started > 5000) throw new Failure('the upgrading connection never opened');
      }
      ctl.send('kill');
      await ctl.expect('killed');
      // workerd cannot close a socket in the middle of a TLS handshake: close() neither
      // settles nor closes it, and the request's end frees it (README, TCP).
      const kept = platform.closesDuringTls === false;
      if (!kept) {
        const started = Date.now();
        let now = await stats();
        while (now.tcp !== base && Date.now() - started < 3000) {
          await sleep(20);
          now = await stats();
        }
        check(now.tcp === base, `after the port was killed: ${now.tcp} connections open, ${base} before`);
      }
      ctl.send('go');
      await ctl.expect('net-abort:ok');
      await exitsWith(reactor, 0);
      if (kept) return 'the platform keeps a socket in a TLS handshake until the request ends';
    },

    async 'ws, tcp and http uploads: empty data frames cost credit too'() {
      // Peers that never drain or read, and a window of 1,024: a guest that bypasses the
      // modules and sends empty frames runs out of credit after 1,024 of them. The other way,
      // a peer flooding empty messages at a guest that does not read hits maxBuffered (64)
      // past the guest's window (16): each costs 1 there too.
      const ctl = ctlDriver();
      const flood = { events: undefined, code: undefined };
      const ws = {
        async connect({ url, events }) {
          if (url.hostname === 'flood.example') flood.events = events;
          return {
            protocol: '', extensions: '', send() {}, bufferedAmount: () => 1 << 30,
            close(code) { if (url.hostname === 'flood.example') flood.code ??= code; },
          };
        },
      };
      const tcp = {
        async connect() {
          return {
            readable: new ReadableStream({}, { highWaterMark: 0 }),
            writable: new WritableStream({ write: () => new Promise(() => undefined) }),
            remote: 'fake', alpn: '', close: async () => undefined,
          };
        },
      };
      const http = httpDriver({ fetch: () => new Promise(() => undefined), streamingUploads: true });
      const reactor = await reactorFor('empty-frames', {
        drivers: [ctl, wsDriver(ws, { maxBuffered: 64 }), tcpDriver(tcp), http], limits: { window: 1024 },
      });
      await ctl.expect('flood');
      let sent = 0;
      while (flood.code === undefined && sent < 10000) {
        flood.events.message('');
        sent += 1;
      }
      check(flood.code === 1009 && sent === 16 + 64 + 1, `the flood ended with ${flood.code} after ${sent} messages`);
      ctl.send('flooded');
      await ctl.expect('empty-frames:ok');
      await exitsWith(reactor, 0);
    },

    async 'ws and tcp connections end with the VM: dispose, exit and trap'(metrics) {
      const servers = platform.servers;
      if (!servers || platform.browser) return 'skipped: no peers on this platform';
      const stats = async () => (await fetch(`http://${servers.host}:${servers.http}/stats`)).json();
      const before = await stats();
      const ended = {};
      for (const end of ['dispose', 'exit', 'trap']) {
        const ctl = ctlDriver();
        const handles = platform.activeHandles?.();
        const reactor = await reactorFor('net-hold', {
          drivers: [ctl, wsDriver(platform.ws), tcpDriver(platform.tcp)],
          env: { NET_HOST: servers.host, TCP_PORT: String(servers.tcp), HTTP_PORT: String(servers.http) },
          onFatal: () => undefined,
        });
        await ctl.expect('held');
        const during = await stats();
        check(during.tcp === before.tcp + 1 && during.ws === before.ws + 1, `while held: ${JSON.stringify(during)}`);
        if (end === 'dispose') reactor.dispose();
        else ctl.send(end);
        await reactor.exited.catch(() => undefined);
        const started = Date.now();
        let now = await stats();
        while ((now.tcp !== before.tcp || now.ws !== before.ws) && Date.now() - started < 3000) {
          await sleep(20);
          now = await stats();
        }
        check(now.tcp === before.tcp && now.ws === before.ws, `after ${end}: ${JSON.stringify(now)}, before ${JSON.stringify(before)}`);
        ended[end] = Date.now() - started;
        if (handles !== undefined) {
          await sleep(50);
          const after = platform.activeHandles();
          check(after <= handles, `after ${end}: ${after} active socket handles, ${handles} before`);
        }
      }
      metrics.closed_within_ms = ended;
    },

    async 'http: headers, a 48 MiB download, streamed and buffered uploads, refusals and terminal frames'(metrics) {
      const ctl = ctlDriver();
      const seen = {};
      const large = { made: 0 };
      const fakeFetch = async (url, init) => {
        const { pathname, hostname } = new URL(url);
        if (pathname === '/cookies') {
          seen.header = init.headers.get('x-req');
          return new Response('cookies', { headers: [['set-cookie', 'a=1'], ['set-cookie', 'b=2']] });
        }
        if (pathname === '/large') return new Response(patternStream(48 << 20, 50000, large));
        if (pathname === '/upload') {
          if (hostname === 'buffered') seen.buffered = init.body instanceof Uint8Array;
          else seen.streamed = init.body instanceof ReadableStream && init.duplex === 'half';
          if (hostname !== 'buffered' && !seen.streamed) seen.streamed = false;
          return new Response(String(await bodyBytes(init.body)));
        }
        if (pathname === '/fail') throw new TypeError('network down');
        if (pathname === '/hang') {
          return new Promise((_resolve, reject) => init.signal.addEventListener('abort', () => {
            seen.hangAborted = true;
            reject(init.signal.reason);
          }));
        }
        if (pathname === '/redirect') {
          seen.redirect = init.redirect;
          return new Response(null, { status: 302, headers: { location: '/elsewhere' } });
        }
        if (pathname === '/huge-head') return new Response('x', { headers: { 'x-big': 'a'.repeat(70000) } });
        const redirect = location => new Response(null, { status: pathname === '/redir-303' ? 303 : 302, headers: { location } });
        if (pathname === '/redir-denied') return redirect('http://denied/secret');
        if (pathname === '/redir-cross') return redirect('http://other/echo-auth');
        if (pathname === '/redir-same') return redirect('/echo-auth');
        if (pathname === '/redir-303' || pathname === '/redir-302') return redirect('/echo-method');
        if (pathname === '/echo-auth') {
          const h = new Headers(init.headers);
          return new Response(`auth=${h.get('authorization') ?? 'none'} cookie=${h.get('cookie') ?? 'none'}`);
        }
        if (pathname === '/echo-method') return new Response(`${init.method} ${init.body ? await bodyBytes(init.body) : 0}`);
        if (pathname === '/redirected') {
          // What a browser's fetch returns after following a redirect itself.
          const response = new Response('internal');
          Object.defineProperty(response, 'redirected', { value: true });
          Object.defineProperty(response, 'url', { value: 'http://denied/after-redirect' });
          return response;
        }
        if (pathname === '/early') return new Response(patternStream(1 << 20, 65536));
        return new Response('missing', { status: 404 });
      };
      const policy = request => (new URL(request.url).hostname === 'denied' ? 'eacces' : true);
      const http = creditObserver(httpDriver({ fetch: fakeFetch, policy, redirects: 'driver' }));
      const buffered = httpDriver({ names: ['test:http-buffered'], fetch: fakeFetch, streamingUploads: false, maxBufferedBody: 1 << 20 });
      const fetchMode = httpDriver({ names: ['test:http-fetchmode'], fetch: fakeFetch, policy, redirects: 'fetch' });
      const errors = [];
      const reactor = await reactorFor('http', {
        drivers: [ctl, http.driver, buffered, fetchMode],
        onError: error => errors.push(error),
        env: { BROWSER: platform.browser ? '1' : '0' },
      });
      const report = text.decode(await ctl.next());
      check(report === `http:large:${48 << 20}:${patternCrc(48 << 20)}`, `large download ${report}`);
      // The 48 MiB source was read only within the guest's credit: at most one chunk ahead.
      const ahead = large.made - (256 * 1024 + http.counter.credit);
      check(ahead <= 50000, `the download read ${ahead} bytes beyond the guest's credit`);
      await ctl.expect('http:ok');
      await exitsWith(reactor, 0);
      // Where fetch cannot stream request bodies (Firefox, WebKit), uploads are buffered.
      const streams = supportsStreamingUploads();
      check(seen.header === '1' && seen.streamed === streams && seen.buffered === true, `fetch saw ${JSON.stringify(seen)}`);
      metrics.streaming_uploads = streams;
      check(seen.hangAborted && seen.redirect === 'manual', 'timeout aborted the fetch; manual redirect passed through');
      check(errors.length === 1 && /exceeds maxFrameBytes/.test(errors[0].message), `errors: ${errors.map(String)}`);
      metrics.download_bytes_read_beyond_credit = Math.max(0, ahead);
    },

    async 'ingress: cookies, 100 concurrent requests, streamed upload and download, Range, SSE, slots and 503'(metrics) {
      // Browsers serve no inbound requests (README platform matrix), and their Response
      // objects can carry neither set-cookie nor, outside Chromium, a streamed body.
      if (platform.browser) return 'skipped: ingress is not a Web platform feature';
      const ingress = ingressDriver();
      const observed = creditObserver(ingress);
      const errors = [];
      const reactor = await reactorFor('ingress', { drivers: [observed.driver], onError: error => errors.push(error) });
      const get = (path, init = {}, listener) => ingress.handle(new Request(`http://app${path}`, init), listener);

      const hello = await get('/hello');
      check(hello.status === 200 && (await hello.text()) === 'hello', 'hello');
      check(JSON.stringify(hello.headers.getSetCookie()) === '["a=1","b=2"]', `cookies ${hello.headers.getSetCookie()}`);

      const concurrent = await Promise.all(Array.from({ length: 100 }, () => get('/pid')));
      check(concurrent.every(r => r.status === 200), `statuses ${new Set(concurrent.map(r => r.status))}`);
      const pids = await Promise.all(concurrent.map(r => r.text()));
      check(new Set(pids).size === 100, `${new Set(pids).size} distinct handler processes for 100 requests`);

      // A 10 MiB upload read only as fast as the guest grants credit.
      const upload = { made: 0 };
      const creditBefore = observed.counter.credit;
      const uploaded = await get('/upload', { method: 'POST', body: patternStream(10 << 20, 65536, upload), duplex: 'half' });
      check((await uploaded.text()) === `${10 << 20}:${patternCrc(10 << 20)}`, 'upload size and checksum');
      const uploadAhead = upload.made - (observed.counter.credit - creditBefore);
      check(uploadAhead <= 65536, `the upload was read ${uploadAhead} bytes beyond the guest's credit`);

      // A 40 MiB streamed download and a Range request.
      const download = await get(`/download?bytes=${40 << 20}`);
      let downloaded = 0;
      let crc = 0;
      for (const reader = download.body.getReader(); ;) {
        const { value, done } = await reader.read();
        if (done) break;
        crc = crc32(crc, value);
        downloaded += value.length;
      }
      check(download.status === 200 && downloaded === 40 << 20 && crc === patternCrc(40 << 20), 'download');
      const range = await get(`/download?bytes=${40 << 20}`, { headers: { range: 'bytes=1000-1999' } });
      const part = new Uint8Array(await range.arrayBuffer());
      check(range.status === 206 && equalBytes(part, pattern(1000, 1000)), 'range');

      // SSE: the client cancels, and the handler ends with econnreset within a slice or so.
      const sse = await get('/sse');
      const events = sse.body.getReader();
      for (let i = 0; i < 3; ++i) await events.read();
      const cancelled = performance.now();
      await events.cancel('client gone');
      let stats = '';
      const deadline = Date.now() + 2000;
      while (Date.now() < deadline) {
        stats = await (await get('/sse-stats')).text();
        if (stats === 'econnreset:1') break;
        await sleep(1);
      }
      const sseExitMs = performance.now() - cancelled;
      check(stats === 'econnreset:1', `the SSE handler ended with ${stats}`);

      check((await get('/crash')).status === 502, 'a crashed handler is a 502');
      const bigHead = await get('/hello', { headers: { 'x-big': 'a'.repeat(70000) } });
      check(bigHead.status === 431, `a request head over one frame is a 431, got ${bigHead.status}`);
      check((await get('/hello')).status === 200, 'the slot served the next request');

      // Clients that go away at once leave no handler process behind.
      const before = Number(await (await get('/procs')).text());
      await Promise.all(Array.from({ length: 30 }, () => {
        const abort = new AbortController();
        const response = get('/slow', { signal: abort.signal });
        abort.abort();
        return response;
      }));
      await sleep(300);
      const after = Number(await (await get('/procs')).text());
      check(after <= before + 2, `processes went from ${before} to ${after} after 30 aborted requests`);

      check(errors.length === 0, `errors: ${errors.map(String)}`);
      reactor.dispose();

      // When the VM ends, waiting and later requests answer at once, as handleRequest and
      // BeamDurableObject wire it: before any ACCEPT, after one, and on a trap.
      const ended = async (scenario, path) => {
        const driver = ingressDriver();
        const vm = await reactorFor(scenario, { drivers: [driver] });
        vm.exited.then(() => driver.close('exited'), () => driver.close('failed'));
        const started = Date.now();
        const first = path ? await driver.handle(new Request(`http://app${path}`)) : undefined;
        const next = await driver.handle(new Request('http://app/hello'));
        const ms = Date.now() - started;
        vm.dispose();
        return {
          first: first?.status, firstRetry: first?.headers.get('retry-after'), next: next.status,
          nextRetry: next.headers.get('retry-after'), ms,
        };
      };
      const early = await ended('ingress-exit-early');
      check(early.next === 503 && early.nextRetry === '1' && early.ms < 2000, `exit before ACCEPT: ${JSON.stringify(early)}`);
      // The request the VM ended under is unavailable (503, retry-after), not a handler failure.
      const halted = await ended('ingress', '/halt');
      check(halted.first === 503 && halted.firstRetry === '1' && halted.next === 503 && halted.nextRetry === '1'
        && halted.ms < 2000, `exit after ACCEPT: ${JSON.stringify(halted)}`);
      const trapped = await ended('ingress', '/trap');
      check(trapped.first === 503 && trapped.firstRetry === '1' && trapped.next === 503 && trapped.ms < 2000,
        `trap: ${JSON.stringify(trapped)}`);

      // No acceptor on 'limited': three requests wait, the fourth is refused at once.
      const small = ingressDriver({ maxPending: 3, acceptTimeoutMs: 300 });
      // Wait until 'default' has offered a free slot before saturating the shared pending cap
      // with 'limited', so /open-limited never races acceptor startup and hits 503.
      let defaultAccepted;
      const defaultReady = new Promise(resolve => { defaultAccepted = resolve; });
      const onSmallCommand = small.command;
      small.command = (port, payload) => {
        onSmallCommand(port, payload);
        if (defaultAccepted) {
          const frame = new FrameReader(payload);
          if (frame.u8() === 1) {
            frame.u32();
            if (frame.str() === 'default') {
              const done = defaultAccepted;
              defaultAccepted = undefined;
              done();
            }
          }
        }
      };
      const limited = await reactorFor('ingress', { drivers: [small] });
      await defaultReady;
      const getSmall = (path, listener) => small.handle(new Request(`http://app${path}`), listener);
      const waitingRequests = [0, 1, 2].map(() => getSmall('/hello', 'limited'));
      await sleep(10);
      const refused = await getSmall('/hello', 'limited');
      check(refused.status === 503, `a fourth waiting request is a 503, got ${refused.status}`);
      check((await getSmall('/open-limited')).status === 200, 'open-limited');
      const served = await Promise.all(waitingRequests);
      check(served.every(r => r.status === 200), `queued requests: ${served.map(r => r.status)}`);
      const started = Date.now();
      const timedOut = await getSmall('/hello', 'nobody');
      check(timedOut.status === 503 && Date.now() - started >= 250, 'a request no acceptor takes is a 503 after acceptTimeoutMs');
      limited.dispose();
      Object.assign(metrics, { upload_bytes_read_beyond_credit: Math.max(0, uploadAhead), sse_exit_ms: +sseExitMs.toFixed(1) });
    },
  };
}

/**
 * Slice benchmark behind the default slices: for each workload and slice, two guest
 * processes compete with an echo process for `seconds`, the host pings every 5 ms, and the
 * report gives guest iterations per second and the ping round trip.
 */
export async function benchSlices({ module, adapterFor, slices, workloads = ['spin', 'alloc'], seconds = 2 }) {
  const rows = [];
  for (const work of workloads) {
    for (const slice of slices) {
      const adapter = adapterFor(slice);
      const ctl = ctlDriver();
      const reactor = await createReactor(module, { adapter, drivers: [ctl], env: { SCENARIO: 'latency', WORK: work } });
      await ctl.expect('ready');
      const rtts = [];
      const started = Date.now();
      while (Date.now() - started < seconds * 1000) {
        await sleep(5);
        const t0 = performance.now();
        ctl.send('ping');
        await ctl.next();
        rtts.push(performance.now() - t0);
      }
      ctl.send('stop');
      const iterations = Number(text.decode(await ctl.next()).split(':')[1]);
      const elapsed = (Date.now() - started) / 1000;
      await reactor.exited;
      rtts.sort((a, b) => a - b);
      const pick = q => +rtts[Math.min(rtts.length - 1, Math.floor(q * rtts.length))].toFixed(2);
      rows.push({
        work,
        slice: slice.kind === 'time' ? `${slice.targetMs} ms` : `${slice.reds} reds`,
        iterations_per_s: Math.round(iterations / elapsed),
        rtt_p50_ms: pick(0.5),
        rtt_p99_ms: pick(0.99),
        pings: rtts.length,
        final_budget: reactor.budget,
      });
    }
  }
  return rows;
}

/** Runs every case and returns a report. Each case runs on its own reactor instance. */
export async function runSuite(options) {
  const results = [];
  const all = cases(options);
  for (const [name, body] of Object.entries(all)) {
    if (options.only && !options.only.some(part => name.includes(part))) continue;
    if (options.skip?.some(part => name.includes(part))) continue;
    options.onStart?.(name);
    const metrics = {};
    const started = Date.now();
    let timer;
    try {
      const outcome = await Promise.race([
        body(metrics),
        new Promise((_resolve, reject) => {
          timer = setTimeout(() => reject(new Failure(`timed out after ${CASE_TIMEOUT_MS} ms`)), CASE_TIMEOUT_MS);
        }),
      ]);
      results.push({ name, ok: true, ms: Date.now() - started, ...(typeof outcome === 'string' ? { note: outcome } : {}), ...(Object.keys(metrics).length ? { metrics } : {}) });
    } catch (error) {
      results.push({ name, ok: false, ms: Date.now() - started, error: String(error?.stack ?? error) });
    } finally {
      clearTimeout(timer);
    }
    options.log?.(results[results.length - 1]);
  }
  return { platform: options.platform.name, adapter: options.adapter.name, results, ok: results.every(r => r.ok) };
}
