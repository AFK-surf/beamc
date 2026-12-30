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

## Helpers that suspend

A helper of class `Suspend` can return `BLOCK`. Compiled code then materializes its frame,
installs the continuation of the call and returns to the scheduler, which calls the helper again
with the saved arguments. Only calls that the CFG splits (`splits_call`, or `cold_after` for the
ones that rarely suspend) have a continuation. A helper called elsewhere must not return `BLOCK`
unless the process ends.

`beamrt_send` and `beamrt_call_bif_direct` suspend before they act when a schedule seed asks for
it ([`wasm-host-contract.md`](wasm-host-contract.md#seeded-schedules)). The saved arguments are not
collector roots: `gc::collect_at_suspend` defers a collection until the helper has resumed.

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

## Performance status

### Target

On workerd, the geometric mean over the seven programs below of the symmetric
ratio (Wasm time / native time) is at most 1.43x, that is, Wasm runs at no
less than 70% of native speed, and it does not regress. There is no
per-program target.

The ratio compares the native process's wall time with one scheduler
(`BEAMRT_SCHEDULERS=1`) against the workerd request time minus an empty
request's, both at the large input, as the median of interleaved rounds. It is
measured with `scripts/bench-wasm-symmetric.py`.

A pull request that changes code generation, the call protocol or the
collector includes that script's table before and after the change in its
description. Wall-clock time is not a CI gate.

### Measurements

Three runs of 12 interleaved rounds each on an Apple M5 Pro (15 cores), macOS
27.2.1, workerd 2026-06-16, load 1.4-9.3, with a Node port of the script's
procedure on prebuilt artifacts (this machine cannot link native code):

| program | N | run 1 | run 2 | run 3 | median |
|---|---:|---:|---:|---:|---:|
| binarytrees | 17 | 1.492x | 1.494x | 1.530x | 1.494x |
| fannkuchredux | 10 | 1.458x | 1.446x | 1.449x | 1.449x |
| fasta | 3500000 | 1.396x | 1.398x | 1.405x | 1.398x |
| mandelbrot | 3000 | 0.937x | 0.921x | 0.919x | 0.921x |
| nbody | 5000000 | 1.836x | 1.804x | 1.838x | 1.836x |
| pidigits | 5500 | 1.466x | 1.416x | 1.452x | 1.452x |
| spectralnorm | 2000 | 1.485x | 1.520x | 1.483x | 1.485x |
| **geometric mean** | | 1.415x | 1.405x | 1.415x | **1.415x** |

The geometric mean is within the target (Wasm at about 71% of native
speed). Five programs are individually above 1.43x; their causes follow.

Code generation was main at `8848429` (unchanged in `beamc-wasm` since, up to
`e66ff08`; `e66ff08` splits wide `MapGetElements` lookups in `lower_rt`).
sha256 prefixes: compiler `46f9b349ce1d9598`, wasm32 runtime
`16b3aa57120c7d77`, native runtime `e1510a01f3775ef0`; artifacts (Wasm /
native): binarytrees `96474a073583c8a7` / `922173dfcacd6598`, fannkuchredux
`5114345fed2a26e7` / `6cc895d90f5cf406`, fasta `ce465d4a7f0a0b9c` /
`9c5b46e610f3b9e0`, mandelbrot `9af26f0325b343c3` / `c0f767eaf87875b9`, nbody
`1f37a7eb10c7668d` / `b5fad82061b80bf2`, pidigits `d9c92977dc7f1773` /
`3a6bce7629628361`, spectralnorm `e0db681965ff81bd` / `394bcd931041f5f8`.

This table reports only the artifacts of code generation at `8848429`. #981 also lists one
later run, at `e66ff08` on a heavily loaded machine (geometric mean 1.622x, noted there as
not representative). The table does not show the performance of the current main. binarytrees was measured at N=17, while the script's
large input for it is now 18 (the first row of `TASKS` in
`scripts/bench-wasm-symmetric.py`, which has no option for N): reproducing that row needs
N=17 set there.

### Programs above 1.43x

- **nbody**: about 40% of the gap is the check that a term is a boxed float
  before it is unboxed and the finiteness checks after float operations; a
  Wasm load-compare-branch chain costs more than native code's, and dropping
  the checks needs type facts that `beamc-core` does not derive.
- **spectralnorm**: about 40% of the gap is the overflow check of tagged small
  integer arithmetic, which Wasm, lacking an overflow flag, does in five
  instructions per add or subtract; the loop counter stays a tagged term
  because its range cannot be proved (it starts from `list_to_integer/1`).
- **pidigits**: 97% of the gap is in the runtime's bignum code: Wasm has no
  64x64->128 multiply and no carry flag, although the Wasm path writes results
  straight into the heap where native code copies them from scratch memory.
  Measure again once workerd enables the wide-arithmetic proposal by default.
- **binarytrees**: a recursive direct-tier call costs about 59 instructions of
  protocol against about 17 natively (a stack chunk check per frame, spills
  around calls because V8's Wasm ABI has no callee-saved registers, root
  spills for the collector), and each minor collection takes about 2.2x as
  long because every field access computes an address from the memory base.
- **fannkuchredux**: the gap is in the small functions each permutation calls
  (`work/8`, `next/3`, `next_aux/2`, `reset/1`): Scheme S to direct-tier
  transitions through entry adapters, and frames allocated on paths that
  return at once; `flip/2` itself runs at about 1.18x native.

### Measures tried and set aside

- Deferring float finiteness checks and unboxing floats with one branch: 1-2%
  on nbody and spectralnorm, for cold-path recheck logic that has to be kept
  in step with the hot path.
- A fused scan-and-evacuate loop in the collector: binarytrees 1-2% faster,
  pidigits unchanged; it rewrites the collector's core loop.
- A larger adaptive young generation: also about 4% faster natively, so it
  does not narrow the gap, and it costs memory (fannkuchredux 6.9 to 12.9 MiB).
- Charging direct-tier frames to the nesting budget instead of checking the
  stack chunk per frame: binarytrees about 9% faster, size +1.3%; set aside
  because it packs host stack units and linear stack bytes into one counter,
  and its prototypes deadlocked once and corrupted memory once. Resuming it
  needs a single invariant, for example one linear stack reservation per
  direct chain with frame sizes bounded by their weights.
- 32-bit limbs, carry-lookahead addition or SIMD for bignums: slower or within
  noise.
- Raising the recovery-size limit so more functions enter the direct tier, or
  compiling every function in the direct tier: no gain or slower, and larger.
