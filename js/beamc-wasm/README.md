# @beamc/wasm

Host a beamc `wasm32-unknown-unknown` reactor on the Web, Node 22 and later, Bun and
Cloudflare Workers. The package has no runtime dependencies. Its core uses only Web-standard
globals, and each platform entry adds what that platform needs:

| Entry | Contents |
| --- | --- |
| `@beamc/wasm` | `createReactor`, the `Reactor`, `HostDriver` and `PortHandle` interfaces, `RuntimeAdapter`, `defaultAdapter`, `standardAdapter`, `HOST_REASONS` |
| `@beamc/wasm/protocol` | Frame protocol v1: `FrameWriter`, `FrameReader`, `creditFrame`, `errorFrame`, `finishPort`, `failPort`, `pumpToGuest`, `streamFromGuest` |
| `@beamc/wasm/rpc` | `rpcDriver`: one host call per port, with streamed replies |
| `@beamc/wasm/web` | `webAdapter` (browsers, main thread or Worker) |
| `@beamc/wasm/node` | `nodeAdapter`, `loadWasm` |
| `@beamc/wasm/bun` | `bunAdapter`, `loadWasm` |
| `@beamc/wasm/workers` | `workersAdapter` (stateless Workers and Durable Objects) |
| `@beamc/wasm/platform` | `platformAdapter` for the running platform, through the `workerd`, `bun`, `node` and `browser` export conditions |

`node:*` modules appear only in the `node` entry, and nothing imports `cloudflare:*`, `bun:*`
or a platform entry from the core. `scripts/test-beamc-wasm-js.py` checks this. The Erlang
side of the protocol is in `erlang/src`: `beamc_wasm_frame` and `beamc_wasm_rpc`.

The raw host ABI that this package drives is described in
[docs/wasm-host-contract.md](../../docs/wasm-host-contract.md).

## Building

```sh
cd js/beamc-wasm
npm ci
npm run build   # tsc: dist/*.js and dist/*.d.ts
```

Compile `erlang/src/*.erl` with your program and pass the `.beam` files to `beamc`, as for any
other module.

## Running a reactor

```js
import { createReactor } from '@beamc/wasm';
import { platformAdapter, loadWasm } from '@beamc/wasm/platform'; // Node or Bun here

const reactor = await createReactor(await loadWasm('app.wasm'), {
  adapter: platformAdapter(),
  drivers: [myDriver],
  env: { GREETING: 'hi' },          // string properties become os:getenv/1 variables before init
  stdio: (fd, line) => console.log(fd, line),
  onFatal: error => console.error('the instance failed', error),
});
console.log('exit status', await reactor.exited);
```

`createReactor(source, options)` compiles the source with the adapter, checks that the runtime
speaks host ABI 2, injects `env`, calls `beamrt_wasm_init` (with `argv` if given) and starts
the guest in a new macrotask, so the caller can call `use` before guest code runs.

| Platform | Source | Notes |
| --- | --- | --- |
| Web | `WebAssembly.Module`, bytes, `Response` or `fetch(...)` | `compileStreaming` when the server sends `application/wasm` |
| Node, Bun | `WebAssembly.Module`, bytes, `Response`; `loadWasm(path)` | |
| Workers | an imported `WebAssembly.Module` only | Workers cannot compile Wasm at run time. Never create a reactor in global scope, where random values and timers are forbidden: `workersAdapter` refuses with an error. In a stateless Worker, create one reactor per request; its timers end with the request. Keep a long-lived reactor in a Durable Object, where `setTimeout` keeps running after a request ends. |

### Reactor

| Member | Behavior |
| --- | --- |
| `state` | `running`, `waiting` (a guest timer is pending), `idle`, `exited`, `failed` or `disposed` |
| `exitCode`, `exited` | The exit status. `exited` rejects when the instance fails (with the trap or error) or is disposed first (with the dispose reason). An unobserved rejection is not reported as unhandled. |
| `wake()` | Runs a step soon. Input calls wake the reactor themselves. |
| `deliver(dest, bytes)` | Sends a binary to a pid, registered name or port term of this instance. Returns false if the reactor is not running, the term is not valid or the packet exceeds `limits.maxFrameBytes`. |
| `setenv(key, value)` | Sets a variable, or unsets it for `null`. An invalid key or value throws `RangeError`. |
| `use(driver)` | Registers a driver and returns `{ dispose() }`. Ports already open keep their driver. |
| `dispose(reason)` | Aborts every port, cancels every timer and releases the instance. |

Calls of `deliver`, `setenv` and `PortHandle.exit`/`deliver` made while a step runs (from a
driver's `admit`, for example) are queued and run in order when the step returns: the runtime
would reject them as reentrant. A trap, an import that threw or a rejected step puts the reactor
in `failed`: every port is aborted, `exited` rejects and `onFatal` runs. In a Durable Object,
call `ctx.abort()` there to get a fresh instance.

Imports never throw into Wasm. Guest output on fds 1 and 2 is decoded as UTF-8 per fd and
split into lines after each step. A partial last line is flushed when the instance ends.

## Host drivers

A driver adds a port type. The guest opens `erlang:open_port({host, Name}, [binary])`, and the
reactor routes it to the driver whose `names` match: an exact name wins over a prefix (a name
ending in `*`), and the longest prefix wins among prefixes. Registering a name twice throws.
The core knows no driver: `rpcDriver` and the future `http`, `ws`, `tcp` and `ingress` drivers
are written against the same interface as a third-party driver.

```ts
interface HostDriver<Env> {
  readonly names: readonly string[];
  admit?(name: string, env: Env): true | Exclude<PortReason, 'normal'>;
  open(port: PortHandle<Env>): void | Promise<void>;
  command(port: PortHandle<Env>, payload: Uint8Array): void | Promise<void>;
  closed?(port: PortHandle<Env>, cause: 'guest' | 'vm'): void;
}
```

- `admit` runs synchronously inside the step, before the port exists. Return a reason to
  refuse: `open_port/2` raises `error:Reason` in the guest and leaves no port behind. A name
  with no driver raises `enotsup`, and more than `limits.maxOpenPorts` open ports `emfile`.
- `open` and `command` run after the step, in guest event order. If `open` returns a promise,
  that port's commands wait until it settles. The reactor does not await `command`. A throw or
  rejection in either fails the port.
- `closed` reports a close by the guest (`port_close/1`, the owner's exit, a link) or the end
  of the VM. A close by the host itself (`exit`) is not reported back.

```ts
interface PortHandle<Env> {
  readonly id: Term;          // the port term: never reused within an instance
  readonly name: string;
  readonly env: Env;          // ReactorOptions.env
  readonly signal: AbortSignal; // aborts when the port closes for any reason
  readonly isOpen: boolean;
  deliver(bytes: Uint8Array): boolean; // copies; never throws
  exit(reason?: PortReason): void;     // beamrt_wasm_port_exit; idempotent
  fail(error: unknown): void;          // exit('eio') and onError
}
```

`exit('normal')` ends the port like an ERTS `driver_exit`: the owner gets no exit signal and
monitors get `DOWN`. Any other reason is a `driver_failure`: an owner that does not trap exits
ends with that reason.

### Terminal frames

A guest waits for a port's terminal frame (END, CLOSED, ERROR, a reply), so a driver must
never let one go missing:

- `PortHandle.deliver` returns false only when the packet will not arrive. If the port was
  open, the reactor has then failed it with `eio` (a packet over `maxFrameBytes`, or one the
  runtime refused) and reported the error through `onError`, so the owner sees an exit signal
  or a `DOWN` instead of a gap in its stream. A false is never a normal end.
- End a finished resource with `finishPort(port, frame)`: it delivers the terminal frame and
  then calls `exit('normal')`. Messages and the exit reach the guest in that order. End a
  failed one with `failPort(port, reason, message)`, which sends an ERROR frame cut to fit
  `maxFrameBytes`. Build ERROR frames with `errorFrame(reason, message, maxFrameBytes)`, which
  cuts the reason to 255 bytes and the message to the space left, on character boundaries.
- `pumpToGuest`'s `'closed'` means the port is gone, whoever closed it: send nothing more.
- On the guest side, monitor the port (`beamc_wasm_rpc` does) and treat a `DOWN` before the
  terminal frame as an error, so a host failure ends a wait whether or not the process traps
  exits.

### Limits

`limits.maxFrameBytes` (64 KiB) bounds every packet in both directions, and a guest
`port_command` of a larger one raises `eio`. One step accepts guest packets totalling at most
64 x `maxFrameBytes` (4 MiB) across all ports; past that `port_command` raises `eio`. Protocols
that follow credit stay far below it. Whether a guest that ignores credit should instead see
backpressure is left to the J4 drivers. `limits.maxOpenPorts` (unlimited) makes `open_port`
raise `emfile`.

A complete third-party driver, a key-value store written only against these interfaces and
`@beamc/wasm/protocol`, is `test/thirdparty-kv.mjs`. The suite registers it with
`reactor.use` and runs it on every platform.

## Frame protocol v1

One port packet is one frame. Byte 0 is the op: `0x00`-`0x7F` flow from guest to host and
`0x80`-`0xFF` from host to guest. Integers are unsigned big-endian.

| Field | Encoding |
| --- | --- |
| `str` | `<<Len:32, Bytes:Len/binary>>`, UTF-8 |
| `strs` | `<<N:16, str * N>>` |
| `kv` | `<<N:32, (str, str) * N>>`, ordered, keys may repeat |
| data | the rest of the frame |

Shared ops: `0x0F` CREDIT to the host and `0x8F` CREDIT to the guest, both `<<Op, Bytes:32>>`,
and `0xFF` ERROR `<<255, Reason:str, Message:str>>`, a terminal host frame.

Flow control pulls: a sender sends data frames only within the credit the receiver granted.
The initial window is declared in the opening frame (256 KiB by default, `limits.window`).
Credit counts data bytes, not frame headers. `limits.maxFrameBytes` (64 KiB by default) bounds
a whole frame including its op byte, in both directions: the guest's `port_command` of a larger
packet raises `eio`.

`test/vectors.json` holds the golden frames. JavaScript (`FrameWriter`, `FrameReader`) and
Erlang (`beamc_wasm_frame`) encode and decode them byte for byte, checked natively and across
the reactor in both directions.

- `pumpToGuest(port, source, frame, end)` reads `source` only while the guest has credit and
  returns `{ grant(bytes), done }`. Pass the CREDIT frames' values to `grant`. `done` resolves
  with `'ended'` once `end()` is delivered, or with `'closed'` if the port is gone, by a guest
  or host close or by a frame that could not be delivered (the pump then cancels the source,
  and the caller sends nothing more). It rejects with the source's error: the caller then
  calls `failPort`.
- `streamFromGuest(port, grant, highWaterMark?, opts?)` returns
  `{ readable, push, end, error }`. Each pull of `readable` grants the guest what its queue
  wants, as the frame `grant(bytes)` builds. Feed guest data to `push`. A guest that sends
  beyond its credit fails the port. `opts.onCancel(reason)` runs when the consumer cancels; the
  caller decides what that means for the port.

## RPC

`rpcDriver({ names, methods })` serves one call per port. A method gets the argument bytes and
`{ env, signal }`, and resolves to a `Uint8Array` or a `ReadableStream<Uint8Array>`.

| Direction | Frames |
| --- | --- |
| guest to host | `01` CALL `<<1, RecvWin:32, Method:str, Args/binary>>`, `0F` CREDIT |
| host to guest | `81` REPLY `<<16#81, Result/binary>>`, `82` CHUNK `<<16#82, Data/binary>>`, `83` END, `FF` ERROR |

A result that fits the initial window and one frame is a REPLY. Larger results and streams
are CHUNKs within the guest's credit, then END. After REPLY, END or ERROR the host ends the
port normally. A rejected method sends ERROR with its error's string `reason` property (or
`error`) and message. An unknown method sends `undef`. The guest closing the port, by a
timeout or its owner's exit, aborts the method's `signal`.

```erlang
{ok, Value} = beamc_wasm_rpc:call("app:kv/1", "get", Key, 5000),
{ok, Port} = beamc_wasm_rpc:open("app:kv/1", "scan", Prefix, #{window => 65536}),
{chunk, Data} = beamc_wasm_rpc:recv(Port, 5000),  % grants credit back as it reads
eof = beamc_wasm_rpc:recv(Port, 5000).
```

`call` returns `{ok, Binary}`, `{error, timeout}`, `{error, {Reason, Message}}` with binaries
from an ERROR frame, `{error, {port_exit, Reason}}` when the port ended without a terminal
frame, `{error, {badframe, Frame}}` for a frame of an unknown kind, or `{error, Reason}` when
the port cannot open. Host input never creates atoms. The caller monitors the port, so no
outcome leaves it waiting. A host failure (`eio`) ends a caller that does not trap exits, as
for any port; one that traps exits gets `{error, {port_exit, eio}}`. A finished call leaves
no message, monitor or exit signal behind, also in a process that traps exits.

## Slice defaults

Every step runs a bounded slice, and the next step starts in a new macrotask. Platforms whose
clock advances during JavaScript use a time slice: the budget adapts by AIMD in the time domain
(a step that used its whole budget early adds a tenth of the target at the measured rate, an
overrun halves it). Workers freeze the clock while JavaScript runs, so they use a fixed budget.

| Platform | Yield | Default slice |
| --- | --- | --- |
| Web, main thread and Worker | `scheduler.postTask`, else `MessageChannel`; `setTimeout(0)` at least every 16 ms so due timers run | 4 ms |
| Node, Bun | `setImmediate` | 4 ms |
| Workers, Durable Objects | `setTimeout(0)` | 256,000 reductions |

Measured with `benchSlices` in `test/suite.mjs` (two guest processes busy for 2 s, the host
pinging every 5 ms; `spin` is a tight call loop, `alloc` builds lists and maps). Run it with
`node test/bench-node.mjs SUITE.wasm`, `test/run-browser.mjs --bench` or
`test/run-workerd.mjs --bench`. Apple M-series, 2026-12-09:

Time slices: guest throughput (`alloc` iterations per second) shows no trend from 1 to 20 ms
(every value is within 12% of its platform's best), while the ping round trip grows with the
slice.

| Slice | Node 24 | Node 22 | Bun 1.4.4 | Chromium 159 page | WebKit 26 page | WebKit 26 Worker | Round trip p50 |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 1 ms | 39.7 M/s | 35.0 M/s | 50.6 M/s | 42.3 M/s | 39.6 M/s | 41.4 M/s | 0.8-1 ms |
| 2 ms | 40.3 M/s | 35.3 M/s | 51.1 M/s | 42.9 M/s | 40.8 M/s | 41.3 M/s | 1.6-2 ms |
| 4 ms | 40.3 M/s | 35.4 M/s | 50.3 M/s | 37.8 M/s | 42.2 M/s | 42.0 M/s | 3.2-3.3 ms |
| 10 ms | 40.4 M/s | 36.0 M/s | 50.8 M/s | 41.4 M/s | 42.8 M/s | 42.5 M/s | 8-9 ms |
| 20 ms | 40.4 M/s | 35.7 M/s | 49.8 M/s | 41.8 M/s | 42.8 M/s | 42.5 M/s | 15.5-16.8 ms |

4 ms keeps a page's main thread free for rendering, matches the throughput of longer slices
and answers host input in about 3 ms, so it is the default everywhere a clock is available.

Fixed budgets on workerd 2026-11-29 (`setTimeout(0)` per step):

| Budget | Worker `alloc` | Durable Object `alloc` | Worker `spin` | Round trip p50 / p99 (`alloc`) |
| --- | --- | --- | --- | --- |
| 16,000 | 15.6 M/s | 15.2 M/s | 69 M/s | 0 / 1 ms |
| 64,000 | 28.6 M/s | 27.0 M/s | 232 M/s | 1 / 1 ms |
| 256,000 | 35.5 M/s | 37.1 M/s | 689 M/s | 2 / 3 ms |
| 1,000,000 | 39.5 M/s | 40.2 M/s | 1,241 M/s | 8 / 9 ms |
| 4,000,000 | 40.8 M/s | 41.9 M/s | 1,581 M/s | 32-33 / 33-38 ms |

256,000 reductions reach 87-89% of the throughput of the largest budget with a round trip of
2-3 ms on an allocating workload. 1,000,000 would add about 10% for a round trip of 8-9 ms. Pass `{ slice }` to any adapter to change it.

## Tests

`scripts/test-beamc-wasm-js.py` builds the package and the conformance guest, checks import
hygiene and the golden vectors, and runs `test/suite.mjs` on Node, Bun, workerd (a stateless
Worker and a Durable Object) and browsers through Playwright, then the Workers example. Each
runtime is optional unless `--require` names it:

```sh
python3 scripts/test-beamc-wasm-js.py --node node --node /path/to/node22 --bun ~/.bun/bin/bun \
  --workerd /path/to/workerd --browser chromium=/path/to/playwright-core \
  --browser webkit=/path/to/playwright-core --require node22,node24,bun,workerd,chromium,webkit
```
