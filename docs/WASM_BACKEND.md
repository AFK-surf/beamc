# Wasm backend invariants

This file lists invariants of the `beamc-wasm` code generator that the
emitted code depends on. The host-facing contract is in
[`wasm-host-contract.md`](wasm-host-contract.md).

## Stack chunks at direct-tier entry

BEAM frames live in per-process stack chunks in linear memory. A new chunk
starts with a link record whose `site` is `SITE_CHUNK_LINK`, directly above
the first frame of the chunk.

A direct body does not keep its caller's stack pointer. When it pops its
frame, it reads the frame header at the new stack pointer. If that header is
a chunk link, the frame started the chunk, and the body retires the chunk.

This is correct only if the header above a frame is a link exactly when the
frame starts a chunk. Two invariants make it so.

No direct body starts with its stack pointer at a chunk link:

- A direct or Scheme S caller passes the stack pointer of its own live frame.
- Scheme S retires an empty top chunk (`pop_resume_frame`) before it
  tail-calls a direct-tier function, resumes one at its entry, or enters an
  x-entry after a dynamic tail call.
- The runtime pops a resumed tail site through every empty chunk before it
  continues.

Every caller of a direct body that has a frame has published a site in its own
frame header first, so that header is never stale memory. A framed callee can
collect garbage or raise, and the runtime then walks the stack through the
caller's site, so collection and stack traces already depend on this:

- A direct call or forward call stores the call site before the call
  (`call_direct`). A moved `HeapCheck(2)` publishes its own site and then
  restores the call site.
- A Scheme S call stores the call site before its tail call (`call`).
- A dynamic call publishes its site before the runtime enters an x-entry.
- A direct or Scheme S tail call pops its own frame first. The callee then
  sees the header of the tail caller's caller, which published it before its
  own call.
- A resume adapter pops its frame and returns through its parent, whose site
  was published when it called or suspended.
- The root frame has `SITE_ROOT`.
- Direct leaves have no frame and never pop one.

Only builds with GC stress instrumentation (`BEAMC_WASM_STRESS_GC=1`) check
these invariants. They write a poison site into each new frame header and trap
at the entry of a direct body that starts at a chunk link, or of a framed
direct body whose caller's header still holds the poison. Other builds do not
check them. The `wasm_chunk_entry` fixture in `scripts/test-beamc-wasm.py`
tail-calls direct-tier functions from Scheme S continuations, a million frames
deep, with stack stress.

## Rematerialized constants

Values defined by `ConstSmall`, `ConstAtom`, `ConstNil`, `ConstLiteral`, and
by `ConstFloatBits` with an unboxed `F64` type, are emitted again at each use.
They are never live across a call, a safepoint or a region boundary, and they
have no spill slot, region input or root descriptor. Immediates and static
literals are not in the collected heap, so the collector does not need them.
A `ConstFloatBits` of type `Term` allocates a float box under its `HeapCheck`,
so it stays an ordinary value.

## Reductions compared with native

The Wasm backend charges at least the reductions that native code charges for
the same code, so a Wasm process yields no later than a native one and the
preemption bound holds. It can charge more. Native code tests a pure entry
guard before its entry reduction check (`emit_entry_fast_return` in
`beamc-core/src/mach.rs`): when a function's first clause matches through one
fused test and returns a constant or an argument, the native function returns
without a frame and without a charge. A Wasm function charges its entry check
before the test, so each such return costs one more reduction.

To compare exact counts, build native with `CONTEXT_REDS = 1` and run Wasm
with a step budget of 1. Both report the reductions of a process only when it
switches out, so with the default quantum the counts move in large steps.

The corpus checks that reductions match across the Wasm direct, Scheme S and
min-budget tiers, with and without reduction stress (`check_reductions` in
`scripts/test-beamc-wasm.py`). It does not compare them with native code. The
min-budget tier makes every call, so it also checks that inlined base clauses
charge what their calls charged.

## Float checks

A checked float operation raises `badarith` when its result is not finite.
`x - x` is `+0.0` exactly when `x` is finite and NaN otherwise, so the backend
tests finiteness with that difference.

An operation whose failure leaves the function (no `try` in it) defers its
test. The deferred results are tested together, by whether the sum of their
differences is NaN, before the first instruction that is not a float
operation, a float comparison, a float unboxing, a tuple or list field read or
a `Line`, and at the end of each node. A deferred result changes only values
computed from it, and none of those instructions has an effect, so nothing
observable happens before the test. When the test fails, the code tests the
deferred results again in program order and raises at the first one that is
not finite, with that operation's site. A float unboxing that fails while
tests are deferred does the same before it reports its own failure. The
reason, line and stack trace are those of the same failure without deferral.

A float unboxing that can fail reads the header word of its argument, or of a
static word that is not a float header when the argument is not a pointer, and
compares it with the one float header that every float box has.
