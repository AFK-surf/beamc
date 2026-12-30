# @beamc/wasm

Host a beamc `wasm32-unknown-unknown` reactor on the Web, Node 22 and later, Bun and
Cloudflare Workers. The package has no runtime dependencies. Its core uses only Web-standard
globals, and each platform entry adds what that platform needs:

| Entry | Contents |
| --- | --- |
| `@beamc/wasm` | `createReactor`, the `Reactor`, `HostDriver` and `PortHandle` interfaces, `RuntimeAdapter`, `defaultAdapter`, `standardAdapter`, `HOST_REASONS` |
| `@beamc/wasm/protocol` | Frame protocol v1: `FrameWriter`, `FrameReader`, `creditFrame`, `errorFrame`, `finishPort`, `failPort`, `pumpToGuest`, `streamFromGuest`, `HostCredit`, `frameCost` |
| `@beamc/wasm/rpc` | `rpcDriver`: one host call per port, with streamed replies |
| `@beamc/wasm/net` | `httpDriver` (outbound HTTP, `beamc:http/1`), `ingressDriver` (inbound requests, `beamc:ingress/1`), `NetPolicy` |
| `@beamc/wasm/web` | `webAdapter` (browsers, main thread or Worker) |
| `@beamc/wasm/node` | `nodeAdapter`, `loadWasm`, `toNodeListener` (serve ingress from `node:http`) |
| `@beamc/wasm/bun` | `bunAdapter`, `loadWasm` |
| `@beamc/wasm/workers` | `workersAdapter`, `handleRequest` (one VM per request in a stateless Worker), `BeamDurableObject` (one VM per Durable Object) |
| `@beamc/wasm/platform` | `platformAdapter` for the running platform, through the `workerd`, `bun`, `node` and `browser` export conditions |

`node:*` modules appear only in the `node` entry and `cloudflare:workers` only in the `workers`
entry (for `BeamDurableObject`); nothing imports `bun:*` or a platform entry from the core.
`scripts/test-beamc-wasm-js.py` checks this. The Erlang side is in `erlang/src`:
`beamc_wasm_frame`, `beamc_wasm_port`, `beamc_wasm_rpc`, `beamc_wasm_http` and
`beamc_wasm_ingress`. A release ships all of it under `share/beamc/wasm/` (`js/`,
`erlang/src`, `erlang/ebin`, this README) and as the asset `beamc-wasm-js-<version>.tgz`.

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
import { createReactor, stdioLines } from '@beamc/wasm';
import { platformAdapter, loadWasm } from '@beamc/wasm/platform'; // Node or Bun here

const reactor = await createReactor(await loadWasm('app.wasm'), {
  adapter: platformAdapter(),
  drivers: [myDriver],
  env: { GREETING: 'hi' },          // string properties become os:getenv/1 variables before init
  stdio: stdioLines((fd, line) => console.log(fd, line)), // the default logs lines too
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
in `failed`: every open port's `signal` aborts and its driver's `closed(handle, 'vm')` runs (a
driver releases what the port held there, such as an unfinished upload), then `exited` rejects
and `onFatal` runs. Failure is fail-stop: the instance is not resumed, and a new one is the way
on. When the guest ran out of memory, a runtime that says so before it traps (the optional
`beamrt_wasm_fatal` export, read after any export throws) makes the error a `GuestOutOfMemory`
(`reason: 'enomem'`, with the bytes `requested` and the linear `memory` size); a runtime that
failed one of its own checks or panicked (`FatalBlock` kind 2) makes it a
`RuntimeInternalError` (`reason: 'internal'`), a runtime defect; a trap without a valid
fatal block (code outside the Rust runtime, a program linked before the export) stays a
`WebAssembly.RuntimeError`. The same happens when the host cannot hand data over:
`beamrt_wasm_alloc` returning 0 for a packet, an environment variable or `argv`, at the exact
size after a larger reused buffer did not fit, means the instance's memory cannot take it, and
the instance ends with `GuestOutOfMemory` (`requested`: the bytes to hand over). No packet is
dropped quietly, and no single port fails in its place. In a Durable Object, call `ctx.abort()` there to get a fresh
instance (`BeamDurableObject` does).

Imports never throw into Wasm. Guest output on fds 1 and 2 is decoded as UTF-8 per fd,
incrementally, and passed to `stdio(fd, text, end)` as it was written, after each step: chunks,
not lines, and each byte is decoded once. When the instance ends, each fd that wrote gets a
last call with `end` true and what the decoder still held (perhaps `''`).
`stdioLines(onLine, { maxLine })` makes lines of it: a line longer than `maxLine` (UTF-16 code
units, default 8,192) comes in pieces of at most `maxLine`, each a line of its own and never
splitting a surrogate pair, so it holds at most `maxLine` per fd; what is left at the end is a
last line. Without `stdio`, the reactor logs `stdioLines` lines with `console.log` (fd 1) and
`console.error` (fd 2).

**Changed:** `stdio` used to receive whole lines, `stdio(fd, line)`, with no bound on a line
the guest never ended. A callback written for lines should be wrapped in `stdioLines`.

## Host drivers

A driver adds a port type. The guest opens `erlang:open_port({host, Name}, [binary])`, and the
reactor routes it to the driver whose `names` match: an exact name wins over a prefix (a name
ending in `*`), and the longest prefix wins among prefixes. Registering a name twice throws.
The core knows no driver: `rpcDriver`, `httpDriver`, `wsDriver`, `tcpDriver` and
`ingressDriver` are written against the same interface as a third-party driver.

```ts
interface HostDriver<Env> {
  readonly names: readonly string[];
  readonly dataOps: readonly number[]; // guest-to-host ops the reactor charges; [] for none
  admit?(name: string, env: Env): true | Exclude<PortReason, 'normal'>;
  open(port: PortHandle<Env>): void;
  command(port: PortHandle<Env>, payload: Uint8Array): void | Promise<void>;
  closed?(port: PortHandle<Env>, cause: 'guest' | 'vm'): void;
}
```

- `admit` runs synchronously inside the step, before the port exists. Return a reason to
  refuse: `open_port/2` raises `error:Reason` in the guest and leaves no port behind. A name
  with no driver raises `enotsup`, and `limits.maxOpenPorts` reached raises `emfile`.
- `dataOps` (required) lists the guest-to-host ops (`0x00`-`0x7F`, byte 0 of a frame of
  protocol v1) whose frames carry data the host may hold. The reactor charges each such frame
  `frameCost(length - 1)` of the port's credit inside `port_command`, before it copies the
  frame; a frame past the credit is not copied, ends the port with an ERROR `badarg` and never
  reaches the driver. The invariant: a port holds at most the credit granted plus one head
  frame (at most `maxFrameBytes`), and an instance at most the sum of credit plus
  `maxOpenPorts` x `maxFrameBytes`. A head frame (CONNECT, REQUEST, CALL, ingress's RESPONSE)
  arrives before any credit for its data, so it is not a data op; every other frame whose data
  the driver keeps beyond `command` (buffers, queues, writes out later) must be one. The driver only grants credit
  back (`port.credit.grant`) as it consumes what it holds. Frames of other ops are the
  driver's, unchecked.
- `open` and `command` run after the step, in guest event order. `open` is synchronous: the
  host holds no guest data for a port on its behalf. A driver whose resource is set up
  asynchronously starts it in `open` and says when it is ready in its own protocol (an OPEN
  frame, or the first CREDIT before which the guest sends no data); an `open` that returns a
  promise is a driver error and fails the port. The reactor does not await `command`. A
  throw in either, or a rejection of `command`, fails the port. **Changed:** `open` could
  return a promise, and the reactor held the port's commands until it settled.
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
  readonly credit: { grant(bytes: number): boolean; readonly left: number }; // see dataOps
  hold(): () => void;                  // keeps the place in maxOpenPorts until released
}
```

`credit.grant(bytes)` delivers a CREDIT frame (`8F`) and counts it; the reactor spends it on
`dataOps` frames. `hold()` is for a driver that holds a platform resource for the port (a
socket, a fetch): call it when acquiring the resource, and call the function it returns once
the resource is really released. A port whose holds are not all released keeps its place in
`limits.maxOpenPorts` after it closes. The ws, tcp and http drivers hold from the connection
or fetch until it has closed or settled, so a transport that cannot be cancelled (a workerd
socket in the middle of its TLS handshake) keeps counting. Transports that cancel release at
once.

**What the framework knows, and what the drivers do.** The reactor keeps both accounts of
data a host may hold: the guest's credit (`port.credit`, spent on `dataOps` frames inside
`port_command`, before the host copies them) and the places in `maxOpenPorts` (`hold`). Of frame protocol v1 it knows
exactly two ops, CREDIT to the guest (`8F`) and ERROR (`FF`), plus which ops a driver declares
as data. A guest that breaks the protocol (a data frame past its credit, a frame its state
does not allow) ends that port with ERROR `badarg`. Everything else,
CREDIT to the host (`0F`, which drivers count in `HostCredit`) included, is the driver's.

`exit('normal')` ends the port like an ERTS `driver_exit`: the owner gets no exit signal and
monitors get `DOWN`. Any other reason is a `driver_failure`: an owner that does not trap exits
ends with that reason.

`signal.reason` says why the port ended: `portEndOf(port.signal.reason)` gives `{ by: 'guest' }`
(the guest closed it or its owner ended), `{ by: 'vm' }` (the VM exited, trapped or was
disposed) or `{ by: 'host', reason }` (`exit` or `fail`). A driver that must answer
differently, like the ingress driver's 503 when the VM ended and 502 when the handler did,
decides in its abort listener from this value.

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
- The host may end a port while the guest is still sending on it. `port_command` then raises
  only `badarg`, and the reason is the terminal frame already in the mailbox: look for it
  before dropping the port's messages, as `beamc_wasm_ws`, `beamc_wasm_tcp` and
  `beamc_wasm_http` do. Their sends answer `{error, {Reason, Message}}` for an ERROR,
  `{error, {closed, Code, Reason, Clean}}` (ws) or `{error, closed}` (tcp) for a CLOSED, and
  `badarg` or `{port_exit, Reason}` only when there was no terminal frame.

### Limits

`limits.maxFrameBytes` (64 KiB) bounds every packet in both directions, and a guest
`port_command` of a larger one raises `eio`. The host pays for a guest packet before it
copies it, inside `port_command`: a frame of the driver's `dataOps` from the port's credit,
so the data the host holds is bounded by the credit it granted; any other packet from one
step's budget of 64 x `maxFrameBytes` (4 MiB) across all ports, at `frameCost` each. A data
frame past the credit breaks the protocol: it is not copied, its port ends with ERROR `badarg`
after the packets queued before, and the port's later packets are dropped. Past the step's
budget a packet is not copied either, but no protocol was broken: `port_command` answers
`HOST_BUSY` (1), the packet stays in the runtime, its sender waits, and the next step goes on
(the runtime reports more work, so the reactor steps again). A step's first packet is always
taken, so a waiting sender always gets through. A runtime up to .15 takes `HOST_BUSY` as any
failure and raises `eio`, which is what this budget did before.

`limits.maxOpenPorts` (default 1024) makes `open_port` raise `emfile` once that many ports are
open or closed with a platform resource not yet released (`hold`). Reaching it means resources
are not being released, not only that many ports are open: sockets a platform cannot close
yet still count. 1024 is the usual soft `RLIMIT_NOFILE` on Linux, and each socket is a file
descriptor on Node and Bun, so a guest is refused before the process runs out of
descriptors. The count is per reactor: a Durable Object that replaces its VM starts a new
count while the old reactor's sockets close. **Changed:** the default was unlimited, and a
port stopped counting as soon as it closed.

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
Each data frame costs `frameCost(bytes)`: its data bytes, and at least 1, so an empty frame
costs 1 (frame headers are free). Both directions count the same way, and each side has one
account per port: `PortHandle.credit` (kept by the reactor) for what the guest may send,
`HostCredit` (kept by the driver) for what the host may deliver (`beamc_wasm_port:frame_cost/1` in the guest modules). `limits.maxFrameBytes` (64 KiB by default) bounds
a whole frame including its op byte, in both directions: the guest's `port_command` of a larger
packet raises `eio`.

`test/vectors.json` holds the golden frames. JavaScript (`FrameWriter`, `FrameReader`) and
Erlang (`beamc_wasm_frame`) encode and decode them byte for byte, checked natively and across
the reactor in both directions.

- `pumpToGuest(port, source, frame, end, credit)` reads `source` only while the guest has
  credit in `credit`, a `HostCredit` the driver creates when the port opens, and returns
  `{ done }`. Add each CREDIT frame's value with `credit.add(bytes)`, which wakes the pump
  (`HostCredit.wait()`). `done` resolves
  with `'ended'` once `end()` is delivered, or with `'closed'` if the port is gone, by a guest
  or host close or by a frame that could not be delivered (the pump then cancels the source,
  and the caller sends nothing more). It rejects with the source's error: the caller then
  calls `failPort`.
- `streamFromGuest(port, opts?)` returns
  `{ readable, push, end, error }`. Each pull of `readable` grants the guest what its queue
  wants, up to `limits.window`, in a CREDIT frame (`8F`). Feed guest data to `push`, which queues the chunk
  itself without copying it: do not reuse or change a buffer after pushing it. Each chunk costs
  `frameCost(bytes)`, its size and at least 1, so empty chunks count too. A guest that sends
  beyond its credit breaks the protocol, and the port ends with `badarg` (an ERROR frame).
  `opts.onCancel(reason)` runs when the consumer cancels; the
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

## Outbound HTTP

`httpDriver(options)` serves `beamc:http/1`: one port per exchange, through `fetch` (or
`options.fetch`). The driver is the capability: a reactor without it has no outbound HTTP.
`options.policy(req)` sees the request URL and every redirect target, and may refuse any of
them with a reason, so it is the place to stop SSRF. It sees them in canonical form (see TCP),
and fetch requests that same URL; a URL that is not `http:` or `https:` is `badarg`. With a policy, outside browsers the
driver follows redirects itself (up to 20): each Location passes the policy before it is
requested, 303 (and 301 or 302 after a POST) turn into a GET without the body, a streamed
upload that cannot be sent again hands the 307 or 308 to the guest, and `authorization`,
`cookie` and `proxy-authorization` are dropped when the origin changes. Browsers hide redirect
targets from scripts, so there fetch follows them and the policy checks the final URL before
the guest sees anything: the redirected request has been sent by then, and its side effects
cannot be prevented.

| Direction | Frames |
| --- | --- |
| guest to host | `01` REQUEST `<<1, Flags:8, RecvWin:32, Method:str, Url:str, Headers:kv, Body/binary>>` (bit 0 STREAM_BODY, bit 1 REDIRECT_MANUAL), `02` BODY, `03` END, `0F` CREDIT |
| host to guest | `81` RESPONSE `<<16#81, Status:16, Url:str, Headers:kv>>`, `82` BODY, `83` END (terminal), `8F` CREDIT for the upload, `FF` ERROR (terminal) |

The response body is read from the network only within the guest's credit. A streamed upload
is sent within the host's credit; where `fetch` cannot stream a request body (Firefox, WebKit)
it is buffered up to `maxBufferedBody` (16 MiB) and a larger one fails with `enotsup`.
Repeated `set-cookie` fields stay apart (browsers never show them to scripts). Timeouts are the
guest's: closing the port aborts the fetch.

```erlang
{ok, 200, Headers, Body} = beamc_wasm_http:request("GET", Url, [{<<"accept">>, <<"*/*">>}], <<>>),
{ok, 201, _, _} = beamc_wasm_http:request("POST", Url, [], LargeIoData, #{timeout => 30000}),
{ok, Port} = beamc_wasm_http:open("GET", Url, [], #{window => 65536}),
{response, Status, FinalUrl, Headers} = beamc_wasm_http:recv(Port, 5000),
{data, Chunk} = beamc_wasm_http:recv(Port, 5000),   % grants credit back as it reads
eof = beamc_wasm_http:recv(Port, 5000).
```

`request/4,5` returns `{ok, Status, Headers, Body}` or `{error, timeout | {Reason, Message} |
{port_exit, Reason} | {badframe, Frame} | Reason}`; bodies above 32 KiB stream by themselves.
For a streamed upload, open with `#{stream_body => true}` (without `body`: both is `badarg`)
and call `send_body/3` (it waits for credit) and `finish_body/1`; both answer `ok` when the whole
response has come first, and `recv/2` then reads it. `request/4,5` stops uploading
when the response comes first. Options: `port_name`, `window`, `redirect => manual`, `timeout`.

The guest modules send data frames of up to 64 KiB, so they need `limits.maxFrameBytes` of at
least 64 KiB, the default; with a smaller limit their uploads and streamed responses fail.

## WebSocket

`wsDriver(transport, options)` serves `beamc:ws/1`: one port per connection, through the
platform's transport, as `tcpDriver` takes its own: `platformWs` from `@beamc/wasm/platform`,
which is `standardWs()` (the global `WebSocket`) on the Web, Node and Bun, and `workersWs()` on
Workers, which connects with `fetch` and an `Upgrade` header and calls `accept()` on the answer.
A new platform needs only a `WsTransport`. Without a transport (or where `platformWs` is
`undefined`, with no global `WebSocket`) every open is refused with `enotsup`; on Workers, a
driver made without `workersWs()` refuses every connection rather than use workerd's global
`WebSocket`. `wsDriver(platformWs, { policy })` is the usual form.
`options.policy(req)` sees `{kind: 'ws', url}` before
anything is sent, and only the URL: a name is not checked against the addresses it resolves to
(the TCP driver does that where it can), and a redirect of the handshake is not followed. The
URL must be `ws:` or `wss:` with a host and no userinfo or fragment, and comes in canonical form
(below); subprotocols must be tokens, and handshake headers token names with plain values,
not `host`, `connection`, `upgrade` or `sec-websocket-*`, which the client sets (`isToken`,
`checkWsHeaders`, `wsUrl` in `@beamc/wasm/net`); otherwise the port ends with `badarg`.
Browsers cannot send handshake headers: `enotsup`.

| Direction | Frames |
| --- | --- |
| guest to host | `01` CONNECT `<<1, Flags:8, RecvWin:32, Url:str, Protocols:strs, Headers:kv>>`, `02` TEXT and `03` BINARY (the last or only piece of a message), `04` FRAGMENT (an earlier piece), `05` CLOSE `<<5, Code:16, Reason/binary>>`, `0F` CREDIT |
| host to guest | `81` OPEN `<<16#81, Protocol:str, Extensions:str>>`, `82`, `83`, `84` as above, `85` CLOSED `<<16#85, Code:16, Clean:8, Reason/binary>>` (terminal), `8F` CREDIT, `FF` ERROR (terminal) |

A message of any size travels as FRAGMENT pieces and one TEXT or BINARY, each within a frame;
the host joins the guest's pieces before sending (up to `maxMessageBytes`, 16 MiB, or it closes
with 1009 and ends the port with `enomem`). WebSocket reading has no backpressure on any
platform, so received data is delivered within the guest's credit and the rest is buffered up
to `maxBuffered` (4 MiB): beyond that the host closes with 1009 (4009 where a client may only
send 1000 and 3000-4999) and ends the port with `enomem`. The platform's WebSocket assembles
each whole message before the driver sees it, so an oversized single message is held in full
by the platform before the driver can close. The guest sends within the host's
credit, granted back piece by piece as the socket's `bufferedAmount` drains, so a message larger
than the window goes through. Workers have `bufferedAmount` since workerd 2026-11-15; on an
older runtime it is missing, and credit comes back as each send returns, without backpressure.
After the guest's CLOSE it sends nothing more; messages the peer sent before its own close still
arrive, then CLOSED.

```erlang
{ok, Ws} = beamc_wasm_ws:connect("wss://example.com/chat", #{protocols => ["v1"], timeout => 5000}),
ok = beamc_wasm_ws:send(Ws, {text, <<"hello">>}),
{text, Reply} = beamc_wasm_ws:recv(Ws, 5000),          % grants credit back as it reads
ok = beamc_wasm_ws:close(Ws, 1000, <<"bye">>),
{closed, 1000, _, true} = beamc_wasm_ws:recv(Ws, 5000).
```

## TCP

`tcpDriver(transport, options)` serves `beamc:tcp/1`: one port per connection, TCP or TLS.
The transport is the platform's: `nodeTcp()` (Node, Bun; `@beamc/wasm/node` and `/bun`) or
`workersTcp()` (`cloudflare:sockets`; `@beamc/wasm/workers`). Without one (browsers) every open
is refused with `enotsup`. `options.policy(req)` sees `{kind: 'tcp', host, port}`, then the
STARTTLS or TLS server name, and every address a name resolves to where the platform tells it
(below). Hosts must be names or IP addresses (`isHost`), ports 1 to 65535, ALPN IDs 1 to 255
bytes: otherwise `badarg`.

Policies see hosts in one canonical form, and the connection is made to that same form
(`canonicalHost`, `canonicalizeUrl` and `httpUrl`, also for the HTTP and WebSocket drivers):
lower case without a trailing dot, IPv6 compressed, and an IPv4-mapped IPv6 address as the IPv4
address. `DENIED.example.` is `denied.example`, and `::ffff:7f00:1` is `127.0.0.1`. This only
unifies spellings: it does not classify addresses. A policy with rules on addresses still has to
cover every form that reaches the same place, such as `0.0.0.0`, the IPv4-compatible
`::7f00:1`, or NAT64 addresses in `64:ff9b::/96`.

| Direction | Frames |
| --- | --- |
| guest to host | `01` CONNECT `<<1, Tls:8, RecvWin:32, Port:16, Host:str, ServerName:str, Alpn:strs>>` (Tls 0 plain, 1 TLS, 2 plain until STARTTLS), `02` DATA, `03` SHUTDOWN, `04` STARTTLS, `05` READ (before STARTTLS only), `0F` CREDIT |
| host to guest | `81` CONNECTED `<<16#81, Remote:str, Alpn:str>>`, `82` DATA, `83` EOF, `84` TLS_READY, `85` CLOSED (terminal), `86` READ_DONE, `8F` CREDIT, `FF` ERROR (terminal) |

Both directions count bytes: the socket is read only within the guest's credit, and the guest
writes within the host's, granted back as writes complete. SHUTDOWN half-closes: the guest
sends no more DATA and keeps reading; EOF says the peer sent everything (not terminal), and
CLOSED follows once both directions ended. STARTTLS: before the upgrade the host reads the
socket only for a READ, once each, and sends READ_DONE once that read is delivered (in as
many DATA frames as it takes); `recv` sends a READ when it has nothing to hand over and none is
outstanding. So no read is outstanding at the upgrade, which Workers' `startTls()` requires, and
no plaintext read ahead can pass for data from inside TLS: `starttls/2` fails and closes with
`{error, read_outstanding}` if a read is outstanding (a `recv` timed out waiting for it), and
with `{error, plaintext_after_starttls}` if plaintext is not taken or arrives during the
upgrade; the host refuses STARTTLS (`badarg`) over undelivered plaintext. On Node the socket
reads ahead of the guest's READs, and what guarantees that nothing read ahead is lost at the
upgrade is `detach()` in `nodeTcp`: it counts the bytes still in its stream queue and the
socket's buffer, and `startTls` fails (the port ends with `eio`) unless that count is 0. After
TLS_READY the host reads ahead within credit, and credit carries over. A frame
the connection's state does not allow ends the port with `badarg`.

| Platform | TLS server name | ALPN | Policy on resolved addresses |
| --- | --- | --- | --- |
| Node, Bun (`nodeTcp`) | any (`server_name`) | yes | yes: every address of the name, checked in the lookup before connecting, so a name cannot resolve to one address for the check and another for the connection |
| Workers (`workersTcp`) | the host only: another name is `enotsup` (`TlsOptions.expectedServerHostname` exists, but `startTls()` refuses or ignores it) | no: `enotsup` (`SocketOptions` has no ALPN) | no: workerd reports the name it connected to, not an address; an IP address it does report is checked after connecting. Rules on names apply; a name pointing at a private address cannot be stopped here and is left to the platform's own outbound limits |
| Web | no TCP | | |

```erlang
{ok, S} = beamc_wasm_tcp:connect("db.example.com", 5432, #{tls => starttls, timeout => 5000}),
ok = beamc_wasm_tcp:send(S, SslRequest),
{ok, <<"S">>} = beamc_wasm_tcp:recv(S, 5000),
ok = beamc_wasm_tcp:starttls(S, 5000),
ok = beamc_wasm_tcp:send(S, Startup),
{ok, Data} = beamc_wasm_tcp:recv(S, 5000),
ok = beamc_wasm_tcp:shutdown(S),                     % half-close; read on until eof
eof = beamc_wasm_tcp:recv(S, 5000).
```

A process that receives the connection's messages itself, as with `gen_tcp`'s active mode (a
`gen_server` that pipelines requests, say), passes each message to
`beamc_wasm_tcp:message(Port, Msg)`: `{ok, Data}`, `eof`, `closed` or `{error, Reason}` as
`recv/2` answers, `ignore` for an internal frame it has handled (credit, a read delivered), or
`unknown` for a message that is not this connection's, `{'EXIT', Port, _}` included (a
process that traps exits gets it after the result that ended the connection: ignore it). It is the same frame handling as
`recv/2`, which waits for messages and passes them to it. Calling it consumes the data and
grants the host credit for more, so data still in the mailbox stays within the receive
window; `send/2` in the same process takes only credit from the mailbox, unless the connection
has ended: its error then ends the connection's messages too. Before a STARTTLS
upgrade the host reads only when asked and `message/2` never asks: use `recv/2` until
`starttls/2` has returned, or no data arrives. A connection's state is kept in the process that connected it, so
use it there (a `gen_server` connects in `init/1`).

```erlang
handle_info(Msg, #{sock := S} = State) ->
    case beamc_wasm_tcp:message(S, Msg) of
        {ok, Data} -> {noreply, parse(Data, State)};
        ignore -> {noreply, State};
        unknown -> {noreply, State};
        Ended -> {stop, Ended, State}              % eof, closed or {error, Reason}
    end.
```

On Workers, an open TCP socket keeps a Durable Object in memory, and billed for duration, for
up to 15 minutes per connection, idle or not; after that the socket goes on working but no
longer keeps the object from being evicted
([TCP sockets](https://developers.cloudflare.com/workers/runtime-apis/tcp-sockets/#considerations),
[Durable Object lifecycle](https://developers.cloudflare.com/durable-objects/concepts/durable-object-lifecycle/)).

A driver instance serves one reactor: create one `wsDriver` and one `tcpDriver` per reactor
and do not share them.

Both drivers end their connections with the VM: on `dispose()`, the guest's exit or a trap,
every WebSocket and socket is closed (WebSocket with 1000), and no timer or handle is left.
When a port closes during a WebSocket handshake, the driver cancels it (`close()`, or an
aborted `fetch` on Workers), and the platform closes the TCP connection: measured on Node 22
and 24, Bun 1.4.4 and workerd 2026-11-29 against a peer that had received the handshake
request and never answered, each closed it within 1.5 s. A STARTTLS upgrade is cancelled the
same way, with one measured exception: on workerd, `close()` on a socket in the middle of its
TLS handshake neither settles nor closes it, and the socket stays open until the request ends.
The drivers set no cap and no timer for either. On Cloudflare's platform, each invocation has
at most six outbound connections (`fetch()`, `connect()` and WebSockets) waiting at once to be
established, and further ones queue
([Workers limits](https://developers.cloudflare.com/workers/platform/limits/#simultaneous-open-connections));
the page does not say whether a socket inside `startTls()` counts. Self-hosted workerd documents
no such limit.

## Inbound requests

`ingressDriver({ maxPending, acceptTimeoutMs })` serves `beamc:ingress/1` and has
`handle(request, listener = 'default')`, which returns the guest's `Response`. A guest acceptor
opens a port and sends ACCEPT: that port is a slot, and its term is the request's id.
`handle()` gives the request to a free slot of its listener, or waits for one; more than
`maxPending` (1024) waiting requests, or a wait over `acceptTimeoutMs` (30 s), answer 503. A
guest handler that ends without a response answers 502, and a request head that does not fit
one frame 431. When the VM ends (exit, trap or disposal), a request whose handler had not
answered yet gets 503, and `close(reason)` answers every waiting and later request with 503 at
once: call it when the VM ends (`reactor.exited.then(close, close)`; `handleRequest` and
`BeamDurableObject` do, and on Node and Bun do it yourself). Every 503 has `retry-after`
(1 s). A response whose head was sent can only be cut off: its body stream
errors.

| Direction | Frames |
| --- | --- |
| guest to host | `01` ACCEPT `<<1, RecvWin:32, Listener:str>>`, `02` RESPONSE `<<2, Flags:8, Status:16, Headers:kv, Body/binary>>` (bit 0 STREAM), `03` BODY, `05` END, `0F` CREDIT for the request body |
| host to guest | `81` REQUEST `<<16#81, Flags:8, Method:str, Url:str, Headers:kv, Body/binary>>` (bit 0 STREAM, then `82` BODY frames and `83` END), `8F` CREDIT as the client reads a streamed response |

The request body is read from the client only within the handler's credit, and a streamed
response is sent only as the client reads it, so a 100 MB upload or download holds about a
window of memory. When the client goes away, the host ends the port with `econnreset`, which
ends a handler that does not trap exits. How soon the host learns that the client went away
depends on the server:

| Server | A streamed response's handler ends | Shown by |
| --- | --- | --- |
| Node (`toNodeListener`), Bun (`Bun.serve`) | within a slice of the client closing the connection | e2e: under 500 ms |
| workerd, client closes (FIN) | at the latest at the next write (measured: at that write, which fails) | e2e: an event every 2 s ends within 3 s |
| workerd, client resets (RST) | at once | probe only |
| `wrangler dev` | observed: after a reset at the next write, after a close at the write after it | probe only |

The difference is how a server reads a FIN. Node and Bun take it as the end of the connection.
workerd takes it as a half-close, which HTTP/1.1 allows (a client may stop sending and still
read), so it learns of the disconnect only when a write fails. The hop from a Worker to a
Durable Object adds nothing: a Worker that returns its own stream waits for the next write just
the same, and passing `request.signal` to the stub's `fetch`, or piping the body through the
Worker with that signal, does not end it sooner. An aborted `fetch` in Node closes with a FIN
when nothing it was sent is unread, and resets the connection otherwise.

On workerd, then, a handler that sends nothing for a while keeps its process until it next
writes: send a keepalive, such as an SSE comment line (`:` and a blank line), as often as the
latency you accept for reclaiming it (every 15 s means up to 15 s; under `wrangler dev`, where
a close is noticed one write later, up to two intervals). The e2e rows run in CI (`test/run-e2e.mjs`); the probe rows were measured once
locally with workerd 2026-11-29 (compatibility date 2026-11-29), wrangler 4.170.0 (miniflare
5.20261129.0-beta), Node 24.22 and Bun 1.4.4. On the Cloudflare network there is more between
the client and the Worker, and we have not tested it there.

```erlang
main() ->
    {ok, _Sup} = beamc_wasm_ingress:serve("default", #{acceptors => 8}, fun handle/1),
    %% main must not return: the VM would exit and the host answer every request with 503.
    receive after infinity -> ok end.

handle(#{method := <<"GET">>} = Req) ->
    beamc_wasm_ingress:reply(Req, 200, [{<<"content-type">>, <<"text/plain">>},
                                        {<<"set-cookie">>, <<"a=1">>}, {<<"set-cookie">>, <<"b=2">>}],
                             <<"hello">>);
handle(#{method := <<"POST">>} = Req) ->
    {ok, Body} = beamc_wasm_ingress:read_body(Req),        % or read_chunk/2 as it streams
    ok = beamc_wasm_ingress:stream_reply(Req, 200, [{<<"content-type">>, <<"text/event-stream">>}]),
    ok = beamc_wasm_ingress:send(Req, [<<"data: ">>, Body, <<"\n\n">>]),  % waits for credit
    beamc_wasm_ingress:finish(Req).
```

Each request runs in a process of its own: the acceptor passes the port with
`port_connect/2` and opens the next slot at once, so concurrency is not limited by the number
of acceptors. A request is `#{port, method, url, headers, body}`, where `body` is a binary or
`stream` (read it with `read_body/1,2` or `read_chunk/2`). Reply with `reply/4`, or
`stream_reply/3`, `send/2,3` and `finish/1`.

## Serving

| Platform | How |
| --- | --- |
| Cloudflare Durable Object | `class App extends BeamDurableObject { wasm = module; }`: one reactor per object, created on the first request; `fetch()` goes to the ingress listener (`beamOptions().listener`). A failed reactor (a trap) aborts the object, and the next request gets a fresh object and VM; a VM whose guest exited is replaced by a new one on the next request. Requests waiting for an ended VM answer 503 at once. `alarm()` only wakes the reactor and the class sets no alarm: guest timers run on `setTimeout`, which a Durable Object keeps running; set alarms yourself only to come back after an eviction. Override `beamOptions()` for drivers, limits, `stdio`, `ingress` or `http` options (`http: false` leaves outbound HTTP out). |
| Stateless Worker | `fetch: (req, env, ctx) => handleRequest(module, req, env, ctx, options)`: a reactor for this request, kept until its response body ends. Timers and outbound requests end with the request: keep long-lived work in a Durable Object. |
| Node | `http.createServer(toNodeListener(req => ingress.handle(req)))`: request bodies stream as the guest grants credit, responses as the socket drains. A handler that answers before reading the whole body still reaches the client: the rest is read and discarded. `CONNECT` and `TRACE` answer 405. The guest's URL is the Host header's origin with the target's path and query (`requestUrl`): a Host that is not host[:port], a target that is not origin-form or `http(s)://` absolute-form (`OPTIONS *` is not supported), a character outside visible ASCII, a `\` or `#`, or a `.` or `..` segment answer 400. |
| Bun | `Bun.serve({ fetch: req => ingress.handle(req), maxRequestBodySize })`: Bun refuses request bodies over 128 MB unless `maxRequestBodySize` is raised. |

### Answering before the request body is read

On Node and Bun, a handler that answers without reading the whole request body still gets
its answer to the client: our listeners read and discard the rest. On Workers they cannot.
workerd's HTTP server (kj-http, `HttpServerSettings`) discards at most
`canceledUploadGraceBytes` (65,536 bytes) of an unread body, for at most
`canceledUploadGracePeriod` (1 s), after a response that left it unread, then closes the
socket. A client still writing the body can then fail with `EPIPE` or `ECONNRESET` instead of
reading the answer, and the Worker cannot read the body after answering (`Can't read from
request stream after response has been sent.`). Those are kj's defaults; whether Cloudflare's
network uses others we do not know. What we observed with a local workerd 2026-12-07 and
Node's `fetch`, out of 300 sequential POSTs each:

| Worker | 1 MiB body: answers read |
| --- | --- |
| answers 413 at once (no beamc) | 249 |
| `await request.body.cancel()`, then 413 | 226 |
| forwards to a Durable Object that answers 413 | 257 |
| reads the whole body, then 413 | 300 |
| answers 413, then reads the body in `waitUntil` | 264 |
| beamc ingress, guest answers 413 without reading | 277 |

With the Worker that answers 413 at once, bodies of 1, 16 and 64 KiB gave 300, 256 KiB 299,
and 1 MiB 211. A client gets an early refusal reliably only when the body is within 64 KiB
and sent within 1 s; otherwise read the body before answering.

### The request URL the guest sees

On Bun and Workers the platform builds `request.url`; on Node, `node:http` gives only the raw
request target, and `toNodeListener` builds the URL with `requestUrl` (rules in the Node row
above, and `test/request-url.mjs`). It refuses dot segments (`.`, `..`, `%2e`) and `\` instead
of normalizing them, because the platforms themselves disagree there, and a refusal is the
conservative common ground. In what we observed with a local workerd 2026-12-07 (not
Cloudflare's network), Bun builds the URL the WHATWG way (`/a/../admin` becomes `/admin`,
`/a\b` becomes `/a/b`, the host is lower-cased), while workerd does not normalize an
origin-form target (`/a/../admin` and `/a\b` stay as they came) and does not check the Host
header (`EXAMPLE.com` stays upper-case, and a Host with `/` or `#` ends up in the URL).

Measured once, locally, by sending the 72 request targets and Host headers of
`test/request-url.mjs` raw to `Bun.serve` (Bun 1.4.4) and to a Worker (workerd 2026-12-07)
that echo `request.url`. Bun and workerd give exactly the same answer on 34 of 72, or on 38
if two different refusals (505 and 400, say) count as the same. All three of Bun, workerd and
a candidate implementation (WHATWG `new URL` of Host and target, with our Host check,
absolute-form handling and the check that the host is unchanged) agree on 29. Examples of
each kind of difference:

| Input | Bun | workerd | Node (`requestUrl`) |
| --- | --- | --- | --- |
| `/a/../admin` | `http://h:1/admin` | `http://h:1/a/../admin` | 400 |
| `/\x` | `http://h:1//x` | `http://h:1/\x` | 400 |
| Host `0x7f.1:8` | `http://127.0.0.1:8/x` | `http://0x7f.1:8/x` | `http://127.0.0.1:8/x` |
| `/x?a='b'` | `http://h:1/x?a=%27b%27` | `http://h:1/x?a='b'` | `http://h:1/x?a=%27b%27` |
| Host `h/admin#` | `/x` (not absolute) | `http://h/admin#/x` | 400 |
| `http://user@other/x` | `http://h:1/x` | `http://h:1/x` | 400 |
| `/a b` (a space or a tab) | 505 | 400 | 400 |
| `*`, `ftp://other/x` | 400 | `http://h:1*`, `http://h:1/x` | 400 |

An application that routes or authorizes on `request.url` should therefore normalize the path
itself: with the local workerd we measured, it got an origin-form target unnormalized and the
Host header unchecked in the URL. We have not measured Cloudflare's network.

The recommended Workers deployment is a thin stateless Worker in front of a Durable Object:

```js
import module from './app.wasm';
import { BeamDurableObject } from '@beamc/wasm/workers';

export class App extends BeamDurableObject {
  wasm = module;
}

export default {
  fetch(request, env) {
    // Shard by name as needed; locationHint places the object near its users.
    return env.APP.get(env.APP.idFromName('app')).fetch(request);
  },
};
```

The VM lives only in memory. When Cloudflare evicts the object, or `ctx.abort()` resets it
after a failure, the VM and all its processes, ETS tables and timers are gone, and the next
request starts a fresh one: keep state that must survive in Durable Object storage and
restore it at start.

A failed VM aborts its object, whether it failed while starting or later, with a fixed reason
(`abortReason`):

| Reason | When | Retry? |
| --- | --- | --- |
| `beamc: enomem: <requested> <memory>` | The guest ran out of memory (`GuestOutOfMemory`). | Yes: a fresh object starts empty. |
| `beamc: internal: <requested> <memory>` | The runtime failed an internal check or panicked (`RuntimeInternalError`, `FatalBlock` kind 2; `requested` is 0 for a panic): a runtime defect. | No: report it; a check that failed fails the same way again. |
| `beamc: trap: <message>` | Any other failure: an unknown trap, a failed start. | Yes. |

The ingress driver still answers every request in flight 503 with `retry-after`, whichever the
reason: the requests themselves did nothing wrong. The `onFatal` option runs first, and its
throwing does not keep the object from aborting. What the
calling Worker then sees, measured with workerd 2026-11-29: every `stub.fetch()` in flight on
that object, and every later one on the same stub, rejects with an `Error` whose `message` is
that reason and that has `durableObjectReset: true` (and `remote: true` for the calls the
object was serving); there is no `retryable` flag. A new stub reaches a fresh object. To answer
503 there instead of an exception:

```js
export default {
  async fetch(request, env) {
    try {
      return await env.APP.get(env.APP.idFromName('app')).fetch(request);
    } catch (error) {
      if (error?.durableObjectReset && String(error.message).startsWith('beamc: ')) {
        return new Response('try again', { status: 503, headers: { 'retry-after': '1' } });
      }
      throw error;
    }
  },
};
```

String vars and secrets in `env` reach the guest as `os:getenv/1`
variables. With Wrangler,
declare the class in `durable_objects.bindings` and a migration, as `examples/wasm-workers`
does.

TypeScript: `dist/platform/workers.d.ts` imports `cloudflare:workers`, so a project that
type-checks against it needs `@cloudflare/workers-types` (Wrangler projects have it).

### Platform matrix

| | Web | Node 22+ | Bun | Stateless Worker | Durable Object |
| --- | --- | --- | --- | --- | --- |
| Outbound HTTP | yes (CORS; uploads buffered outside Chromium) | yes | yes | yes, within the request | yes |
| Inbound requests | no | `toNodeListener` | `Bun.serve` | `handleRequest`, one VM per request | `BeamDurableObject`, one VM |
| Background timers | yes | yes | yes | no (they end with the request) | yes |
| WebSocket | yes (no handshake headers) | yes | yes | `workersWs()` (`fetch` Upgrade) | `workersWs()` |
| TCP / TLS | no | `nodeTcp` | `nodeTcp` | `workersTcp` (no ALPN, server name is the host) | `workersTcp` |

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
