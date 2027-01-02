# Hosting a beamc Wasm reactor

Build a `wasm32-unknown-unknown` executable with `beamc --emit exe --target wasm32-unknown-unknown`.
Instantiate it on a runtime that supports Wasm tail calls. Each instance owns one BEAM VM,
including its atom table, processes, mailboxes, ETS tables and timers.

The [`@beamc/wasm`](../js/beamc-wasm/README.md) package implements this contract for the Web,
Node, Bun and Cloudflare Workers, with pluggable host drivers for port types, frame protocol v1
and an RPC driver. This document describes the underlying ABI.

## Imports

This is host ABI version 3. The module imports these functions from `beamrt_host`. In
JavaScript, Wasm `i64` arguments and results are `BigInt` values. Every reactor module imports
all of them. Imports run synchronously inside `step`.

| Import | Contract |
| --- | --- |
| `monotonic_ms() -> i64` | Nondecreasing monotonic time in milliseconds. Use the same clock and origin as the argument to `step`. |
| `system_time_ms() -> i64` | Wall-clock time in milliseconds since the Unix epoch. |
| `write(fd: i32, ptr: i32, len: i32) -> i32` | Write stdout (fd 1) or stderr (fd 2). The runtime's `user` I/O server (`standard_io`) writes fd 1 and its `standard_error` server fd 2, without kernel's `user` or `standard_error` modules. Return the number of bytes accepted or a negative error. Buffer the bytes and print them after `step` returns. |
| `port_open(port: i64, name_ptr: i32, name_len: i32) -> i32` | Admit `open_port({host, Name}, Options)` with the UTF-8 name before the port exists. Return 0 to accept or a reason code from the table below. The guest then raises `error:Reason`, and the refused port leaves no port, link or pending input behind. Decide from the name alone. Start any asynchronous work after `step` returns. |
| `port_command(port: i64, ptr: i32, len: i32) -> i32` | Accept an outgoing host-port packet. Return 0 to take it, 1 (`HOST_BUSY`) to take none of it for now, or any other value to refuse it for good, which raises `eio` in the guest. See [Busy ports](#busy-ports). |
| `port_closed(port: i64)` | The guest closed an admitted port, with `port_close/1`, `{Port, close}`, `exit(Port, Reason)` or the exit of its owner or a linked process. Called once per port, after the port's last `port_command`. A close by `beamrt_wasm_port_exit` is not reported. When the VM exits or traps, the runtime does not report each open port. |
| `random_bytes(ptr: i32, len: i32) -> i32` | Fill the range with cryptographically secure random bytes and return 0, or return nonzero on failure. The runtime asks for at most 65,536 bytes per call, the `crypto.getRandomValues` limit. `crypto:strong_rand_bytes/1` raises `error:low_entropy` on failure. |
| `socket_*` | Functions behind `gen_tcp`, `gen_udp` and name lookups. See [Sockets](#sockets). A host without a network answers -66 to `socket_open`, and the guest gets `{error, eprotonosupport}`. |

Sample both clocks once when a step starts and return the same values until it returns.
Byte ranges passed to imports are valid for the call. Copy them before returning if the host
needs to retain them. An allocator or scheduler call can grow linear memory and invalidate
previous JavaScript views.

An import must never throw. A JavaScript exception unwinding through Wasm skips the runtime's
reentrancy guard release, so every later export fails as reentrant. Catch errors in each import,
return an error status and treat the instance as failed.

Reason codes are defined by `beamc_wasm_abi::HostReason`. The guest sees the atom:

| Code | Atom | Code | Atom |
| --- | --- | --- | --- |
| 0 | `normal` (open accepted) | 6 | `emfile` |
| 1 | `eio` | 7 | `econnrefused` |
| 2 | `enoent` | 8 | `econnreset` |
| 3 | `eacces` | 9 | `etimedout` |
| 4 | `enotsup` | 10 | `epipe` |
| 5 | `enomem` | other | `eio` |

## Exports

| Export | Contract |
| --- | --- |
| `memory`, `beamc_program_desc` | Linear memory and the address of this program's descriptor. |
| `beamrt_wasm_init(desc: i32) -> i32` | Register the linked program, materialize literals and create init. Call once. Guest code starts in `step`. |
| `beamrt_wasm_init_argv(desc: i32, argc: i32, argv: i32) -> i32` | Optional initializer with a valid vector of 32-bit pointers to NUL-terminated strings. The runtime copies the strings before returning. |
| `beamrt_wasm_step(now_ms: i64, budget_reds: i64) -> i64` | Run runnable processes and timers within a reduction budget and return a status. Start with 4000 reductions for one normal quantum. |
| `beamrt_wasm_exit_code() -> i32` | Return the exit status after `EXITED`. |
| `beamrt_wasm_alloc(len: i32) -> i32` | Allocate a guest-owned host buffer. Zero means allocation failed. |
| `beamrt_wasm_deliver(dest: i64, ptr: i32, len: i32) -> i32` | Copy bytes from an allocated buffer into the target's mailbox, or deliver them through a host port. The zero pointer is also valid for an empty payload. |
| `beamrt_wasm_free(ptr: i32, len: i32) -> i32` | Release that host buffer with the length originally passed to `alloc`. |
| `beamrt_wasm_abi_version() -> i32` | Return the host ABI version, 3. Check it before `init` to reject an older runtime. |
| `beamrt_wasm_port_exit(port: i64, reason: i32) -> i32` | End an open host port with a reason code. 0 is a normal ERTS `driver_exit`: the owner leaves the port's links first, so it gets no exit signal even when it traps exits, while other linked processes and monitors are notified with `normal`. Other codes are a `driver_failure_posix`: links get an exit signal with the reason, which ends an owner that does not trap exits, and monitors get `DOWN`. The host does not receive `port_closed`. Returns -1 for an unknown or closed port. |
| `beamrt_wasm_setenv(ptr: i32, key_len: i32, value_len: i32) -> i32` | Set an environment variable read by `os:getenv/0,1,2` and `os:env/0`. `ptr` is the start of an allocated buffer holding the key followed by the value. A `value_len` of -1 unsets the key. The key must be nonempty without `=`, and both must be UTF-8 without NUL. Valid before and after `init` and between steps. |
| `beamrt_wasm_last_step_reds() -> i64` | Optional. Reductions charged during the last step, including the full cost of a turn that overran its allowance. Read between steps. |
| `beamrt_wasm_set_schedule_seed(seed: i64) -> i32` | Optional; on the reactor and on WASI. Seed the scheduler's choices (see "Seeded schedules"). Zero restores the default order. Call it before `init` or between steps. |
| `beamrt_wasm_socket_ready(fd: i32, events: i32) -> i32` | Report between steps that a socket is ready (see [Sockets](#sockets)). |
| `beamrt_wasm_fatal() -> i32` | Optional; on the reactor and on WASI. After any export throws (`step`, `_start`, or any other), call it once: it returns the address of four little-endian `u32`s, `magic`, `kind`, `requested` and `memory`. A `magic` of `0xBEA7FA7A` means the runtime ended the instance on purpose, for the reason in `kind` (see "Memory and Durable Objects"), a panic of the runtime included (kind 2); any other value is an unknown trap: one without a valid fatal block, such as a trap in code outside the Rust runtime (a NIF's `unreachable`, say). A program linked before this export has none: treat its traps as unknown. Call no other export afterwards. |

The status codes for `deliver`, `free`, `port_exit`, `setenv`, `socket_ready` and `set_schedule_seed` are 0 for success, -1 for
invalid input or runtime state, and -2 for reentrant use. Call `port_exit` and `setenv`
between steps. Variables set before `init` are visible to the guest's first step. On the
reactor, the environment starts empty and lives in the instance: `os:putenv/2` returns `true`
and `os:unsetenv/1` removes a variable. A WASI command reads the WASI environment. Initialization returns 0 for success and a nonzero status
for failure. Imports must never call back into exports. Queue input received during `step`
and deliver it after `step` returns. The runtime guards against reentrancy with errors,
a zero pointer for `alloc`, or an all-ones status for `step`.

## Driving the scheduler

The low byte of the `step` result is the tag. Check for all ones (`-1n` in JavaScript) before
decoding it. Use an unsigned right shift of the 64-bit value for the timer delay, and a signed
arithmetic shift for the exit status.

| Tag | Meaning | Host action |
| --- | --- | --- |
| 0 `MORE_WORK` | Runnable work remains | Call `step` again from a **new macrotask**, for example `setTimeout(0)`. |
| 1 `WAIT_TIMER` | No runnable process and a timer is pending | Schedule a wake in the returned number of milliseconds. In a Durable Object, `setTimeout` keeps running after a request ends. `storage.setAlarm` also wakes an evicted object, but each alarm is a billed storage write and the VM does not survive eviction. |
| 2 `IDLE` | No runnable process or timer | Wait for a delivery or another external event. |
| 3 `EXITED` | VM halted or the last user process exited | Record the signed exit code and stop scheduling the instance. |

Time can stay constant across any number of calls. CPU work, messages and trapped BIFs can
still advance. A future timer stays pending until a `step` supplies a sufficiently large
timestamp. Use a macrotask after `MORE_WORK` so the host can process I/O and update its clock.
A resolved-promise loop or `queueMicrotask` can starve those events.

The WASI command uses the same scheduler. It sleeps on timer waits and exits when idle with
no external input source.

### Seeded schedules

By default ready processes of one priority run in turn, each until it waits or spends its
reductions. That order is one of many that parallel schedulers can produce, and it never
separates two adjacent runtime calls, such as an `ets:lookup/2` and the `ets:insert/2` that
depends on it. After `beamrt_wasm_set_schedule_seed` with a nonzero seed, a generator chooses the
ready process that runs next and the length of its slice, and switches processes out right before
some builtin, NIF and dynamic calls and sends. Seeds differ in how often they do that. Priorities
keep their meaning.

A run is a function of the module, the seed and what the host supplies: clocks, random bytes,
step budgets, deliveries and import results. A host that repeats these repeats the run, so a test
can search seeds for a failure and then replay it. Setting a new seed between steps continues the
same state on another schedule.

## Port delivery

Guest code opens `erlang:open_port({host, "application"}, [binary])` and sends payloads via
`erlang:port_command/2`. The host receives the opaque tagged port value in `port_open` and
later imports, and can use that same value for a later `beamrt_wasm_deliver`. Port values are
never reused within an instance. The guest then receives `{Port, {data, Binary}}`. A delivery
to a local PID or registered atom instead sends a binary directly to its mailbox. These
destinations are tagged terms from the current instance.

Use one port per resource, such as a request or a connection. When its owner exits, the port
closes and the host receives `port_closed`, so it can cancel the resource. When the resource
ends on the host side, deliver any final packet and then call `beamrt_wasm_port_exit`.
Messages and exit signals from one port reach the guest in that order. A process blocked in
`receive` with no timer is woken only by host input, and the reactor reports `IDLE` until then.

### Busy ports

A host that cannot take more this step returns `HOST_BUSY` (1) from `port_command`. It copies
nothing of that packet. The port is then busy, as an ERTS port that set busy: the runtime
queues the packet and every later one for the port, in order, and suspends their senders
(`port_command/2,3` until its packet is sent, a `Port ! {Owner, {command, Data}}` sender at its
next reduction check). `port_command(Port, Data, [nosuspend])` returns `false` and
`erlang:send(Port, Msg, [nosuspend])` returns `nosuspend` instead, and neither queues.

The port's queue is sent at the start of the next `step`, in order, until the host answers
`HOST_BUSY` again; then the step sends no more queued packets. Queued ports take turns: a port
the step did not reach goes first in the next one, and the refused port last. While packets
wait, `step` reports `MORE_WORK`, not `IDLE`: call it again from a new macrotask as usual, which
lets the host drain its output first. Closing the port drops the queue; a waiting
`port_command` raises `badarg`. An owner that exits with packets of its own queued leaves the
port open until they are sent, then the port closes: what the host delivers to it meanwhile is
accepted and dropped. When the last process ends normally, `step` keeps reporting `MORE_WORK`
until the queued packets (and the closes behind them) are sent, and only then `EXITED`; a
`halt` exits at once and drops them.

- Return `HOST_BUSY` only when the step's own budget is spent, never to the first
  `port_command` of a step: then every step sends at least one packet, and senders cannot wait
  forever. A packet that will never be taken (a closed port, one past the host's size limit) is
  not busy: return -1.
- The value needs no version check. A runtime without busy ports reads it as a failure, `eio`,
  and a host that never returns it never makes a port busy.

## Sockets

On the reactor, `gen_tcp`, `gen_udp` and `inet` run OTP's own Erlang code and the runtime's native
`inet` driver: packet modes, active modes, buffers, timeouts and options are the guest's. The host
supplies nonblocking sockets, much like the system calls they are named after. Its `i32` answers
are a descriptor or count, or a negated errno with the WASI number (`EAGAIN` is 6, so -6). On
WASI, opening a socket returns `{error, eprotonosupport}`.

An address is 19 bytes: the family (4 or 6), the port and the IP address, both in network order. An
IPv4 address fills the first 7. Given to the host, its length is 7 or 19; the host writes all 19.

| Import | Contract |
| --- | --- |
| `socket_lookup(family, name_ptr, name_len, ips, cap) -> i32` | Write the IP addresses of a UTF-8 host name, 4 or 16 bytes each, at most `cap` bytes, and answer how many bytes. 0 or an error is `nxdomain`. Not asked for `localhost`. |
| `socket_open(family, kind) -> i32` | A new socket. `family` is 4 or 6, `kind` 1 for TCP or 2 for UDP. |
| `socket_bind(fd, addr, addr_len) -> i32` | Bind. Port 0 asks for a free one. |
| `socket_listen(fd, backlog) -> i32` | Listen. |
| `socket_accept(fd) -> i32` | The descriptor of the next connection, or `EAGAIN`. |
| `socket_connect(fd, addr, addr_len) -> i32` | Connect: 0, or `EINPROGRESS` (26) with the socket writable when the outcome is known. On UDP it sets the peer, and a zero `addr_len` removes it. |
| `socket_connect_result(fd) -> i32` | 0 for a connection made, or the error, once. |
| `socket_name(fd, peer, addr, addr_cap) -> i32` | Write the local address, or the peer's if `peer` is 1. |
| `socket_send(fd, ptr, len, addr, addr_len) -> i32` | Take some of the bytes, or the whole datagram, and answer how many. `addr_len` is 0 without a destination. |
| `socket_recv(fd, ptr, cap, addr, addr_cap) -> i32` | Give up to `cap` bytes, or one datagram. 0 is the end of a TCP stream. For UDP, write the sender's address. |
| `socket_shutdown(fd, how) -> i32` | End receiving (0), sending (1) or both (2). |
| `socket_watch(fd, events)` | What the runtime waits for on this socket from now on: 1 readable, 2 writable, 3 both, 0 nothing. |
| `socket_close(fd, reset)` | Close. The host still sends what it took, unless `reset` is 1: then the peer sees a reset connection. |

Between steps, the host calls `beamrt_wasm_socket_ready` with the watched events that hold, then
`step`. A report uses up the events it names: the runtime watches again when it needs more. Errors
and the end of a stream make a socket ready for what is watched. An unknown descriptor is not an
error, since the guest may have closed it. A process that waits for a socket has no timer, so
`step` answers `IDLE` or `WAIT_TIMER` with sockets still watched.

Options that the host would have to act on, such as `nodelay` and `keepalive`, are remembered for
`inet:getopts/2` and not reported. `inet:gethostname/0` gives the environment variable `HOSTNAME`, or `localhost`.

`crates/beamrt/tests/wasm/sim_net.mjs` implements these imports over a network in memory whose
delays and segment sizes come from a seed. With the same seed in `set_schedule_seed`, a cluster of
reactors in one JavaScript process repeats its run.

## The `crypto` subset

Both Wasm targets implement a subset of OTP's `crypto` API as runtime functions written in
Rust, without OpenSSL: `hash/2`, `hash_init/1`, `hash_update/2`, `hash_final/1`, `mac/4` with `hmac`,
`hash_equals/2`, `exor/2`, `strong_rand_bytes/1`, and `generate_key/2`, `sign/4` and `verify/5` for
`mldsa87` with digest type `none`. The digests are `sha`, `sha224`, `sha256`,
`sha384`, `sha512` and `md5`. Results and exceptions match OTP 29. Other digests that OTP
knows raise its `notsup` error, and other `crypto` functions are `undef`. A hash state is an
immutable binary: `hash_update/2` returns a new state, and an abandoned state needs no
cleanup. Large inputs are processed across reduction slices. When the compiler inputs
include the `crypto` application's modules, the driver leaves them out of a Wasm program and
says so on stderr. Calls then reach the runtime functions, and the application's `crypto.app`
is still bundled, so `application:ensure_all_started(crypto)` succeeds. The driver also lists
on stderr every `crypto:F/A` that the inputs import outside the subset, with the importing
modules, because such a call raises `undef` at run time. The list comes from the modules'
import tables before reachability pruning, so it can name a call that never runs. Linking
still succeeds.

## Memory and Durable Objects

By default the driver lets wasm-ld size the initial linear memory to the 1 MiB runtime stack
and the program's static data, and links a 128 MiB maximum. The runtime grows memory from
there. Set `BEAMC_WASM_INITIAL_MEMORY` and `BEAMC_WASM_MAX_MEMORY` at link time to byte counts
aligned to 64 KiB. If either limit is below what the stack and static data need, the driver
reports the required byte count and the variable to change. For Workers, set the maximum below the platform's 128 MB **per-isolate** limit to
leave room for the JavaScript heap and other instances. For example, the Workers example
links at 96 MiB. Linear memory can grow and cannot shrink. Releasing guest allocations
makes that storage reusable inside the instance.

As in OTP and on native targets, `max_heap_size` defaults to no limit (`size => 0`). A
per-process limit is the application's to set, with `erlang:system_flag/2`,
`erlang:process_flag/2` or `spawn_opt/2,4`, and it uses OTP's accounting: a collection counts
the space it copies from plus its new spaces (a to-space of about 2 to 2.7 times the live
data, and a new old generation on a first promotion) and live BEAM stack words, so a process
whose limit is L words is killed while it holds well under L words of live heap. Runtime
structures, reserved stack memory and JavaScript are not counted. Memory the instance as a
whole does not have ends the instance, below.

When linear memory cannot grow far enough for an allocation, the instance ends, as OTP ends
the node (`erts_exit` with "Cannot allocate …"). No process gets a catchable exception, so
no `try` or `catch` turns an exhausted memory into a wrong answer. Before that, the
collector retries a space it cannot get at the exact size the collection needs, and binary
construction (`<<A/binary, B/binary>>`) does without the room it reserves for later appends.
This holds for one oversized request too: a `binary:copy/2` whose result would be 1 GiB
ends the instance. Only a size beyond what the runtime can represent at all (a result over
2 GiB on Wasm, over 2^63 bytes natively) raises `error:system_limit` in the process that
asked for it, checked before anything is allocated.

The runtime writes `beamrt: fatal: out of memory: cannot allocate <N> bytes` to stderr (fd 2)
and records the reason before the trap, where `beamrt_wasm_fatal` finds it:

| `kind` | Reason | `requested` | `memory` |
| --- | --- | --- | --- |
| 1 | Linear memory could not grow far enough | Bytes the failed allocation asked for (`u32::MAX` if more) | Linear memory size in bytes when it failed |
| 2 | A runtime invariant failed, a bug in the runtime: a collection left fewer free words than the heap check that asked for it, or the runtime panicked (the panic hook, `fatal::panicked`, records it; its stderr line starts `beamrt: fatal: internal error: panic`). Every kind 2 stderr line starts `beamrt: fatal: internal error:` | Bytes the heap check needed; 0 for a panic | Linear memory size in bytes |

Other values of `kind` are reserved. A host serving requests should treat kind 1 as
"retry later" (the instance as a whole ran out, not the request), start a new instance, and
admit requests by the memory they may need. Inside an instance, `max_heap_size` is the
limit per process: it ends just that process with reason `killed`, as in OTP.

A native program ends the same way, with the same line on stderr. For kind 1 it exits with
status 75 (`EX_TEMPFAIL`), without a core dump; OTP writes a crash dump and exits with
status 1. For kind 2 it calls `abort()`, which leaves a core dump to debug the runtime with,
as OTP does when one of its own invariants fails (`ERTS_ABORT_EXIT`).

`beamrt_wasm_alloc` is the exception: its buffer comes from the system allocator, not the
runtime's, and a failure returns 0 to the host instead of ending the instance. What the
host does with the 0 is up to it; treating it as the instance running out of memory is the
consistent choice.

The `erl_nif` allocation functions of a static NIF also keep OTP's contract: `enif_alloc`
and `enif_realloc` return `NULL`, and `enif_alloc_binary` and `enif_realloc_binary` return
0, when the memory is not there, and the NIF decides what to do. Only the runtime's own
allocations end the instance.

A Durable Object alarm can run after Cloudflare evicts the object from memory. Transparent
survival of the BEAM VM across eviction is out of scope. Restore application state from
durable storage at initialization if needed. Between steps the VM has no suspended host
stack. That boundary could support a future linear-memory snapshot design.

- [Cloudflare Workers limits](https://developers.cloudflare.com/workers/platform/limits/)
- [Durable Object alarms](https://developers.cloudflare.com/durable-objects/api/alarms/)
- [Workers example](../examples/wasm-workers/README.md)
