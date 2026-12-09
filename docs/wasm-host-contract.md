# Hosting a beamc Wasm reactor

Build a `wasm32-unknown-unknown` executable with `beamc --emit exe --target wasm32-unknown-unknown`.
Instantiate it on a runtime that supports Wasm tail calls. Each instance owns one BEAM VM,
including its atom table, processes, mailboxes, ETS tables and timers.

## Imports

The module imports these functions from `beamrt_host`. In JavaScript, Wasm `i64` arguments and
results are `BigInt` values.

| Import | Contract |
| --- | --- |
| `monotonic_ms() -> i64` | Nondecreasing monotonic time in milliseconds. Use the same clock and origin as the argument to `step`. |
| `system_time_ms() -> i64` | Wall-clock time in milliseconds since the Unix epoch. |
| `write(fd: i32, ptr: i32, len: i32) -> i32` | Write stdout (fd 1) or stderr (fd 2). Return the number of bytes accepted or a negative error. |
| `port_command(port: i64, ptr: i32, len: i32) -> i32` | Accept an outgoing host-port packet. Return 0 for success or a nonzero value to raise `eio` in the guest. |

Byte ranges passed to imports are valid for the call. Copy them before returning if the host
needs to retain them. An allocator or scheduler call can grow linear memory and invalidate
previous JavaScript views.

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

The status codes for `deliver` and `free` are 0 for success, -1 for invalid input or runtime
state, and -2 for reentrant use. Initialization returns 0 for success and a nonzero status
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
| 1 `WAIT_TIMER` | No runnable process and a timer is pending | Schedule a wake in the returned number of milliseconds. On a Durable Object, call `storage.setAlarm(Date.now() + delay)`. |
| 2 `IDLE` | No runnable process or timer | Wait for a delivery or another external event. |
| 3 `EXITED` | VM halted or the last user process exited | Record the signed exit code and stop scheduling the instance. |

Time can stay constant across any number of calls. CPU work, messages and trapped BIFs can
still advance. A future timer stays pending until a `step` supplies a sufficiently large
timestamp. Use a macrotask after `MORE_WORK` so the host can process I/O and update its clock.
A resolved-promise loop or `queueMicrotask` can starve those events.

The WASI command uses the same scheduler. It sleeps on timer waits and exits when idle with
no external input source.

## Port delivery

Guest code opens `erlang:open_port({host, "application"}, [binary])` and sends payloads via
`erlang:port_command/2`. The host receives the opaque tagged port value in its import and
can use that same value for a later `beamrt_wasm_deliver`. The guest then receives
`{Port, {data, Binary}}`. A delivery to a local PID or registered atom instead sends a binary
directly to its mailbox. These destinations are tagged terms from the current instance.
For cross-language protocols, a port can publish its destination through an initial packet.

## Memory and Durable Objects

The driver links both Wasm targets with an 8 MiB initial linear memory and a 128 MiB maximum.
Set `BEAMC_WASM_INITIAL_MEMORY` and `BEAMC_WASM_MAX_MEMORY` at link time to byte counts aligned
to 64 KiB. For Workers, set the maximum below the platform's 128 MB **per-isolate** limit to
leave room for the JavaScript heap and other instances. For example, the Workers example
links at 96 MiB. Linear memory can grow and cannot shrink. Releasing guest allocations
makes that storage reusable inside the instance.

Wasm defaults to a per-process collection limit of 8,388,608 words (64 MiB), with
`kill` enabled. This limit uses the existing OTP `max_heap_size` accounting and is
configurable with `erlang:system_flag/2`, `erlang:process_flag/2` or `spawn_opt/2,4`. It accounts for live BEAM stack words and
coexisting collector spaces. Runtime structures, reserved stack memory and JavaScript
have separate accounting. Heap block pools
and the released stack chunk retained by each process have separate limits. If the guest
allocator aborts on out-of-memory, treat the resulting Wasm trap as a failed instance.
A failed `beamrt_wasm_alloc` is reported via its zero result.

A Durable Object alarm can run after Cloudflare evicts the object from memory. Transparent
survival of the BEAM VM across eviction is out of scope. Restore application state from
durable storage at initialization if needed. Between steps the VM has no suspended host
stack. That boundary could support a future linear-memory snapshot design.

- [Cloudflare Workers limits](https://developers.cloudflare.com/workers/platform/limits/)
- [Durable Object alarms](https://developers.cloudflare.com/durable-objects/api/alarms/)
- [Workers example](../examples/wasm-workers/README.md)
