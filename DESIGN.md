# beamc design

[Compiler and runtime](#compiler-and-runtime) · [Build from source](#build-from-source) ·
[Command line](#command-line) · [OTP releases](#otp-releases) ·
[Validation and proofs](#validation-and-proofs) ·
[Package compatibility](#package-compatibility) · [Benchmarks](#benchmarks)

For links to source files and reports outside the release archive, see
[the repository](https://github.com/AFK-surf/beamc/blob/main/DESIGN.md).

## Compiler and runtime

beamc is a closed-world ahead-of-time compiler written in Rust. Its inputs are
OTP 29 modules produced by Erlang (`erlc`), Elixir (`mix`), Gleam (`gleam build`),
LFE and OTP itself. Supply the application and its dependencies together.
The compiler resolves calls across modules and emits a single object. The
driver links the object with `libbeamrt.a` for a standalone executable.

There is no runtime bytecode interpreter or JIT. `code:load_binary/3` returns
`{error, dynamic_code_loading_disabled}`, which rules out dual-version hot
code upgrades. Native extensions follow a separate loading path.

| Target | Output and calling convention |
| --- | --- |
| `linux-x86_64`, `openbsd-x86_64` | ELF64, System V AMD64 |
| `linux-aarch64`, `openbsd-aarch64` | ELF64, AAPCS64 |
| `macos-aarch64` | Mach-O, Darwin AAPCS64 |
| `wasm32-wasip1` | WASI command |
| `wasm32-unknown-unknown` | WebAssembly reactor |

See [cross-compilation](docs/CROSS_COMPILATION.md) for native linkers, runtime archives
and sysroots. The [Wasm backend](docs/WASM_BACKEND.md) uses per-process stack
chunks in linear memory. The [host contract](docs/wasm-host-contract.md) describes
how a host drives a reactor in bounded slices.

### Native pipeline

| Stage | Work |
| --- | --- |
| V1 · `beam` | Decode, inflate and validate the modules. |
| V2 · `ssa` | Lift bytecode into CoreSSA. Check well-formedness and reduction charges on control-flow cycles. |
| V3 · `opt` | Check optimization witnesses for value ranges, exceptions and escape behavior. Apply optimizations. |
| V4 · `lower_rt` | Lower runtime calls, GC safepoints and bit syntax. |
| V5–V6 · `mach` | Select instructions and check register allocation. |
| V7 · `encode` | Emit x86-64 or AArch64 code, relocations and metadata. |

The compiler separates **planning** from **checking**. `beamc-oracle` uses
parallel whole-program analysis to infer types and ranges, plan inlining,
scalar replacement (SROA) and in-place reuse (FBIP), and allocate registers
by iterated register coalescing. It treats OTP's `Type` chunk as a hint.
`beamc-core` checks the resulting `Witness` data in linear time. Invalid
witnesses cause a fallback or a compile error.

Optimization goals include a boxed entry (`f_boxed`) alongside specialized
unboxed workers (`f_spec_k`), multi-register returns for tuples such as
`{ok, V}`, process-local stack allocation for non-escaping values, conversion
of tail calls to loops, GVN, LICM, SCCP, bounds-check elimination and dead-code
elimination. The [certified build](#certified-build) uses a narrower pipeline.

### Workspace

| Path | Responsibility |
| --- | --- |
| [`beamc-core`](crates/beamc-core) | Compiler kernel and witness checkers. Uses `no_std` with `alloc`, forbids unsafe Rust and has no external dependencies. |
| [`beamc-oracle`](crates/beamc-oracle) | Analysis, optimization plans and register allocation. |
| [`beamc-driver`](crates/beamc-driver) | CLI, ELF64 and Mach-O writers, content-addressed cache and linker invocation. |
| [`beamrt`](crates/beamrt) and [`beamrt-static`](crates/beamrt-static) | Runtime and its static archive. |
| [`beamc-wasm`](crates/beamc-wasm) and [`beamc-wasm-abi`](crates/beamc-wasm-abi) | WebAssembly code generator and ABI. |
| [`beamc-bench`](crates/beamc-bench) | Cross-language benchmarks and scheduler latency tests. |
| [`proofs`](proofs/README.md) | Extracted models, Lean specifications, proof work and open obligations. |
| [`docs`](docs) | Conformance, compatibility audits, platform guides and benchmark reports. |

### Scheduling, memory and native extensions

- A native BEAM process starts with a 2 KiB growable stack. BIF and NIF calls
  switch to the scheduler's OS stack. Each process has its own heap and
  generational copying collector. Precise `StackMap[pc]` entries identify roots
  including those in unboxed workers. Collecting a process requires no global pause.
- Every control-flow cycle charges reductions. V4 checks that every function
  starts with a positive charge after lowering and checks all entries again
  when assembling a program. Every call cycle enters such a function, including
  tail calls, dynamic dispatch and callbacks. Native selection can omit the
  check on bounded call-free paths. In ordinary images each nested `apply` layer costs one
  reduction, and `erlang:yield/0` suspends before returning `true`.
  Native code pins the counter in `r14` or `x27`. Wasm
  uses `ProcessCtx.reds_left`. The design targets 100,000 concurrent processes
  and p99 scheduling latency at or below 20 µs. The [soft real-time
  measurements](#soft-real-time-under-load) below cover message delivery
  and timer wakeups, which include more than scheduling alone.
- The runtime implements EEP-76 priority messages, `recv_marker`, ETS, ports,
  distribution and the External Term Format (ETF).
- Native targets support OTP 29's `erl_nif` C ABI (NIF 2.18) for dynamic
  libraries loaded with `dlopen` (including Rustler precompiled NIFs) and
  static archives. This includes `enif_alloc_resource`, destructors, `enif_send`, `enif_schedule_nif`, `enif_select`
  and dirty CPU and I/O schedulers. Wasm accepts static objects and archives
  built with `-DSTATIC_ERLANG_NIF`.
- Traversals of arbitrary-depth terms use an explicit heap work stack. This
  applies to ETF, comparison, hashing, copying, printing, iolists, chardata,
  ETS match specs and sub-binary chains. Recursive code needs a small structural
  bound such as HAMT `MAX_DEPTH = 12`. Recursive input parsers enforce depth limits.
- Each boxed `HDR_*` layout has one definition shared across literals, GC,
  BIFs, NIFs, ETS and ETF. Compile-time `size_of` and `offset_of` assertions
  guard cross-crate ABI layouts.

#### Native scheduler handoff

The loop owner publishes a numbered turn before process preparation and
closes it after switch-out, including GC, signal handling and exit work.
Solo continuations and successive island processes advance the number.
The timer wheel queues idle heap collections as process turns so the
collector runs with the same protection, without resuming the receive.

Only bounded work belongs in the even phase between turns. This is
where the owner dispatches controls, advances timers and polls for I/O.
Operations that scale with user data belong in open (odd) turns. In
particular, reclaiming retired persistent terms gets its own turn for
both the process scan and fragment destruction. In an island the runner
already covers that work. One existing exception is a cross-Scope
`TimerKind::Send`. The timer loop can decode the entire message during
the even phase, where a replacement cannot take over.

The monitor reads turn numbers every 2 ms. If it sees the same open
turn again, it samples the owner's CPU time and checks for queued work,
pending controls, due timers or integrated I/O to poll. With work waiting,
a blocked owner can be replaced immediately. For a runnable owner the
monitor checks again every 0.5 ms until the owner uses at least 0.25 ms of
CPU after the first sample. This gives a preempted thread time to run.
Late scans still count. A successful launch reserves that ticket until
it changes, even if the new thread starts late.

After observing all schedulers asleep for 10 ms the monitor sets its
park flag and rechecks the sleeper count. The first scheduler out of
sleep decrements that count before checking the flag. Sequential
consistency ensures that the monitor sees the change or gets a wake.
Normal queue publications never need to signal the monitor.

Linux reads the thread CPU clock and checks procfs for a suspected stall.
Only S and D count as blocked. An externally stopped or traced thread
(T or t) keeps its process until resumed. On macOS Mach thread_info
supplies CPU and state together. Without platform support (including
OpenBSD), two unchanged intervals with demand suffice. Ownership changes
invalidate the sampled kernel identifiers through the turn number.

On a busy Linux x86-64 host (16 logical CPUs, load average 46–50), one
scheduler pinned to two CPUs took 3.414 / 8.859 / 11.060 ms (p50 / p95 /
maximum, 32 trials) to run another process during a blocked stdout write.
Successive ETS lock contenders waited 3.564 / 7.308 / 21.378 ms across
96 observations. These times include OS scheduling and thread startup.
The OS can delay any of these steps.

The winner owns the loop and the scheduler's
wall-time counter. The interrupted process keeps its original thread
and stack until it switches out. It can still send, requeue, park or
exit. Queue affinity alone never permits skipping a wake.

A replacement starts a fresh scheduler loop. The original call to
`beamrt_ctx_switch_in` always returns on its own OS thread. Its scope and
account guards, ticket and local caches stay on that thread through
`after_switch_out`. A suspended **process** can resume on a different
thread, both after work stealing and after handoff. A compiler can retain
a TLS address in a register or stack slot even across a function call.
Retiring the previous thread then makes that address invalid.

Native Rust adapters use `asm_ctx::drive`. Each step returns before the
driver switches stacks or enters compiled code. An opaque, non-inlined
step call keeps TLS access inside one thread even under LTO. Only the
process context, owned adapter state and a compiled return word cross
the boundary. The scope runner enters and leaves the island inside one
OS-stack thunk. A spawned apply has no Rust continuation and tail-calls
the compiled entry adapter. Exiting and hibernating discard their stacks.
Stackful Rust closures and `Proc` are test-only. Their methods are kept
out of line, and test bodies must isolate their own thread-local access
and drop thread-bound guards before suspending.

A Rust step can call any registered builtin through `bif::call_entry`,
including the I/O server's `put_chars` callback. A dirty builtin returns
a trap with a job in the process. The driver requests migration only
after the step returns. The dirty worker runs the job on its OS stack
and stores the result for the next normal step. A compiled NIF instead
resumes its compiled continuation. Tests assert at the boundaries that
no builtin is live and inspect the linked driver for TLS instructions.
The fuzz generators and their nested calls share one pinned future.
Each poll finishes before its process gives up the thread.

A backlog on other queues alone does not trigger a handoff for stealing.
The owners of those queues can still schedule their processes. An extra
thread competing with a CPU-bound owner would contend for the same cores.

With N normal schedulers, at most max(4, N) extra scheduler threads can
exist, including those still exiting. This allows several blocked callers
even on small hosts and reserves at most one extra set of scheduler
stacks on hosts with four or more schedulers. Threads are joined before
their slots are reused so their thread-local pools are released. When
all slots are in use or thread creation fails, current owners continue
and the monitor retries on later samples. Handoff cannot release a lock
held by another process or guarantee CPU time from the OS.

### Frozen binary ABI

The [ABI module](crates/beamc-core/src/abi.rs) defines the bit-level constants.

| 64-bit `Eterm` tag | Meaning |
| --- | --- |
| `term & 0x3 == 0x1` | List, cons cell at `term - 1` |
| `term & 0x3 == 0x2` | Boxed pointer at `term - 2`. The header has low bits `0b00` and subtag in bits `[5:2]`. |
| `term & 0xF == 0xF` | Signed 60-bit small integer, `(term as i64) >> 4` |
| `term & 0x3F == 0x0B` | Atom, `atom_id = term >> 6` |
| `term & 0x3F == 0x03` | Local PID, `pid_id = term >> 6` |
| `term & 0x3F == 0x07` | Local port, `port_id = term >> 6` |
| `term == 0x1B` | NIL, `[]` |
| `term == 0x13` | Exception sentinel `THE_NON_VALUE` |

| Pinned register | x86-64 | AArch64 |
| --- | --- | --- |
| `ProcessCtx*` | `r15` | `x28` |
| `reds_left` | `r14` | `x27` |
| `heap_top` | `r13` | `x26` |

Darwin reserves `x18`. The `#[repr(C)] ProcessCtx` field offsets from
`0x00` through `0xE8` are defined in `abi.rs` and checked statically in
`beamrt::process`.

The `beamc_program_desc` descriptor (`beamrt::program::ProgramDesc`) has
fourteen 64-bit words. Bit 50 of its magic (`PROGRAM_DESC_FLAG_BIF_FAMILIES`)
adds a fifteenth word pointing at `beamc_bif_families`, a `u64` count
followed by that many addresses of `beamrt::bif::BifFamily` statics.

### BIF and NIF families

A standalone program lists the families it can reach in `beamc_bif_families`. The driver selects the `re`, `ets`, and `prim_file` BIF families by module atom and uses the same rule for the preloaded NIF descriptors for `prim_file`, `prim_buffer`, and `zlib`. The atom set includes `LitT` literals and the `Attr` and `CInf` reflection data. Startup registers the selected BIFs and installs the selected preloaded NIFs for modules present in the compiled program. Linker section GC can discard the unselected families. The BIF index resolves their direct-call slots, and runtime reflection reports the linked modules.

The driver retains every family when the program contains an atom source or supplies native link inputs. In addition to atom creation, ETF decoding, distribution, `load_nif`, and `erts_debug:dist_ext_to_term/2`, this includes `list_to_existing_atom` and `binary_to_existing_atom`. These conversions can retrieve a name already interned by the runtime registry, including `load_nif` itself. Programs that reach a preloaded NIF or require full family retention also link the `erlang:load_nif/2` family and export the full 180-symbol `enif_*` C API.

The runtime rejects descriptors whose family table predates bit 50. The `erts_debug` family is selected by module name. Trace and distribution control BIFs share core modules and select their families by function name. Rust embedders without a program descriptor can call `beamrt::bif::link_all_bif_families()` or enable the opt-in `beamrt/all-bif-families` feature.

## Build from source

Use Rust 1.100 or later for the runtime's C-variadic NIF functions
(`enif_make_tuple`, `enif_snprintf`). Linking a native executable requires a C
toolchain. Install OTP 29 for `erlc` if you need to compile Erlang sources.

```sh
cargo build --release -p beamc-driver
cargo build --profile runtime -p beamrt-static
```

The compiler is `target/release/beamc`. The archive is
`target/runtime/libbeamrt.a`. The `runtime` profile inherits `release` and sets
`panic = "abort"`, so a runtime panic ends the instance.

## Command line

The default output is a relocatable object. Choose any native target listed
[above](#compiler-and-runtime) for cross-target object emission.

```sh
target/release/beamc --target linux-x86_64 -o app.o mod1.beam mod2.beam
```

Use `--emit exe` to link an executable. An entry of arity one receives command-line
arguments as a list of Erlang strings. An arity-zero entry takes no arguments.

```sh
target/release/beamc --emit exe --entry mod:main/1 \
  --runtime target/runtime/libbeamrt.a --cache-dir .beamc-cache \
  -o app mod.beam /path/to/otp/stdlib/ebin/lists.beam
```

- `--runtime PATH` selects the archive. `BEAMRT_LIB` can also supply it.
- `--entry mod:fun[/0|/1]` selects the entry point. By default the driver looks
  for an exported `main/1` or `main/0` in the first module.
- Modules are numbered by name, independent of paths and input order.
  Command-line order controls default entry selection and the order of
  `-on_load` callbacks. With `--entry init:boot/1`, the boot script orders them.
- `--timings` or `BEAMC_TIMINGS=1` prints per-stage wall times on stderr.
  `BEAMC_THREADS=N` limits compiler worker threads.
- `--no-opt` skips oracle witnesses for debugging and comparison.

### Build cache

`--cache-dir DIR` enables content-addressed caching for per-function optimization,
register allocation, backend code and whole-program objects. Keys include the
compiler executable, linker input bytes and archive member names and contents.
Reinstalling identical tools or rebuilding an identical NIF archive preserves hits.
The compiler aims for linear scaling with input size and identical object
bytes across serial and parallel builds, with a cold or warm cache. For
comparisons with `go build`, report cold and warm times separately.

```sh
beamc cache gc --cache-dir DIR --used-since UNIX_SECONDS [--dry-run] [--json] [--force]
```

Builds record the entries they use in `DIR/usage`. Collection keeps entries
used since the cutoff and recent writes whose build records may still be
pending. It repacks each namespace into one segment and discards the rest,
including damaged segments and temporary files older than an hour.
Builds can continue during collection. `DIR/gc.lock` allows one collector at a time.

Builds ignore caches with an incompatible `DIR/LAYOUT`. Collection refuses an
incompatible or missing layout and, unless given `--force`, refuses to collect
when no use was recorded since the cutoff. In CI, restore the cache before the
build and save it after successful collection.

```sh
T0=$(date +%s)
beamc --cache-dir DIR -o app.o mod1.beam mod2.beam
# Run only after all builds succeed.
beamc cache gc --cache-dir DIR --used-since "$T0"
```

### Static NIFs and embedded files

Use `--link-extra FILE` for an object or archive. The driver recognizes a
static NIF by its global `<name>_nif_init` symbol (`-DSTATIC_ERLANG_NIF`).
With `--emit exe` it registers the library in the bundle.
`erlang:load_nif/2` then finds it by module name. When no release supplies
the application on disk, `code:lib_dir/1` and `code:priv_dir/1` resolve to
`/__beamrt__/lib/<app>[/priv]`. The application must be compiled in, either
via an adjacent `.app` listing an input module or via `--keep-app`.

With an executable entry, `--embed APP/priv=DIR` includes regular files in
`.rodata`. Repeat the flag for more applications. A symbolic link outside
`DIR` or to a directory fails the build. Embedded applications resolve to
`/__beamrt__/lib/APP[-VSN][/priv]` even with a release on disk. `prim_file`
and its clients (`file`, `filelib`, `erl_prim_loader`) read, list and stat
the shared bytes in the executable. Writes fail with `erofs`.

### Execution scopes and Islands

`--island NAME=PAT[,PAT...]` marks modules as an Island. An Island runs only in execution scopes, with a
memory limit and without the files, the network, and the names, tables and processes of the rest of the
program, the Mainland. [`lib/beamc_scope`](lib/beamc_scope/README.md) starts scopes from Erlang, Elixir
and Gleam and says what they are held to. The code of an Island is taken to be hostile.

- **One mechanism.** Every process belongs to a scope (`beamrt/src/scope.rs`), those of the Mainland to
  the root scope, which has no limit. A scope holds what used to be global: the process table,
  registered names, timers, ETS tables, `persistent_term`, run-time atoms and the memory account
  (`account.rs`). A lookup starts from the running scope and otherwise takes the steps it always took;
  only a pid that is not found leads to the code for other scopes.
- **Marks.** An Island's modules are compiled like all others. The mark refuses direct calls that leave
  for an Island (`beamc-driver/src/islands.rs`), and travels in the program's `BundleDesc`. The runtime
  resolves a name it is given at run time to a function of the Mainland or of the scope's Island only
  (`exports.rs`).
- **Safety of the code.** Of a program with Islands the compiler proves, before optimization and for all
  modules alike, that no instruction reads past a tuple, takes a term for what it is not, or forges a
  binary match state or a return address, whatever arguments an exported function gets
  (`facts::safe` in `beamc-core/src/opt/facts`). It trusts nothing in the `.beam` files. Without a proof
  there is no program (compile error, stage `safety`).
- **One type inference.** A build infers the types of a program once. `beamc-oracle/src/type_infer` finds
  a `ValFact` for every value, `facts::check` checks them, and the optimizer uses them. The proof starts
  from the same checked facts: what they say of a value or of a block that never runs, it takes as it is.
  It needs more (what a list or tuple holds, what a function returns for which arguments), so
  `facts::fine` adds that, and only that, in the types of `facts::types`. What it adds is found by the
  untrusted `type_infer::fine`, and checked block by block: a block starts from what is claimed of it, and
  every edge into it has to bring that. A program without Islands needs only the optimizer's facts.
- **Built-in functions.** Each entry of the table in `bif.rs` says who may call it: `any` for all
  scopes, `root` for the Mainland. One that `any` may call has the scope's account charged before
  it allocates. It may go through its arguments in one go, however large they are, but what it goes
  through is counted at its unfolded size, and more than fits in the scope's memory ends the scope
  (`scope/meter.rs`). A search with a regular expression, which can take far longer than its text is
  long, gives up its turn and goes on.
- **Running and ending.** The processes of a scope take turns inside one process of the Mainland, its
  runner. The scope never runs on two cores at once and gets the share of one process. To end it, the
  runner is stopped at the next yield point and frees all that the account holds. That can take
  as long as what the scope holds is large: a builtin that has begun is not cut short.
- **Between scopes.** A message to another scope is copied and stays in the sender's account until it is
  received. A pid from another scope can be sent to and monitored, nothing else.

## OTP releases

### Boot from the executable

With `--entry init:boot/1`, stock OTP `init` can boot from the embedded tree.
Without `BEAMRT_RELEASE_ROOT`, `init:get_argument(root)` and `code:root_dir/0`
use `/__beamrt__`. The tree contains these files in addition to embedded data.

- Compiled-in applications supply `lib/<app>[-<vsn>]/ebin/<app>.app`. An
  application with only its `.app` embedded is looked up on disk first.
- Each `--keep-boot FILE` provides `bin/<name>.boot`. The first also supplies
  `bin/start.boot`.
- For modules with an `-on_load` hook, OTP's loader activates the callback at
  boot if listed by the script, otherwise on first call. The embedded path
  `lib/<app>[-<vsn>]/ebin/<Module>.beam` contains the original object's
  32-byte digest. Reading it through `code:get_object_code/1` returns that
  digest. A module without a neighboring application's `.app` has no place
  in this tree and needs an on-disk release for activation.

The driver supplies default `-root` and `-bindir` when omitted, followed by
the repeated `--boot-arg ARG` values in order, then the command line. For
example, `--boot-arg -noshell` always starts without a shell. Pass flag values
as separate `--boot-arg` arguments. A leading plain argument such as `version`
gets a preceding `--` so `init:get_plain_arguments/0` receives it.

Linux startup needs the native resolver helper. A port opened on
`/__beamrt__/bin/inet_gethost` speaks the helper's protocol and uses
`getaddrinfo` and `getnameinfo` on dedicated threads. It returns the
canonical host name without aliases, including for IPv4, where the separate
helper uses `gethostbyname`.

### Boot from disk

Compile the release's BEAM modules with `--emit exe --entry init:boot/1`. Run the
executable with the release root, ERTS bin directory and boot script as OTP
arguments. The `.boot` script controls when the linked modules' on-load functions
run.

```sh
BEAMRT_RELEASE_ROOT="$release_root" ./my_release \
  -- -root "$release_root" -bindir "$erts_bin_dir" \
  -boot "$release_root/releases/1.0/start" -mode embedded -noshell
```

Keep the original release objects available on the OTP code path. During the
boot sequence, the loader verifies each on-load object's digest against the
linked input before activating its native callback.

## Tests and subset check

```sh
bash scripts/check-aeneas-subset.sh
cargo test -p beamc-core
cargo test --workspace
cargo clippy --workspace --all-targets -- -D warnings
```

## Validation and proofs

Formal verification of `beamc-core` is **in progress**. The goal is to relate
BEAM execution to the emitted instructions, including bounded preemption,
GC roots and the checks on oracle output. The command-line checks below run
on individual builds. Their success does not establish end-to-end correctness.

### Proof development

[Charon](https://github.com/AeneasVerif/charon) and
[Aeneas](https://github.com/AeneasVerif/aeneas) extract slices of the Rust
kernel into [`BeamcCore`](proofs/BeamcCore). Do not edit the generated models.
The specifications and proofs live in [`BeamcProofs`](proofs/BeamcProofs).
See the [proof guide](proofs/README.md) for assumptions, open obligations and
the distinction between models and production code.

#### Index of component proofs

These Lean 4.36 modules state properties of individual models and checks.
Each result depends on the assumptions in its theorem statement.

| Module | Scope |
| --- | --- |
| [Abi](proofs/BeamcProofs/Abi.lean) | Round trips for 64-bit `Eterm` tags (small integers, atoms, headers, lists and boxed pointers), `ProcessCtx` layout and x86-64 and AArch64 register roles. |
| [Frontend](proofs/BeamcProofs/Frontend.lean) | Cursor bounds, panic freedom and big-endian decoding for the extracted `Reader`, opcode table totality and the operand checks in `validate`. |
| [EncodeX86](proofs/BeamcProofs/EncodeX86), [EncodePatch](proofs/BeamcProofs/EncodePatch.lean) | REX, ModRM, SIB, displacements, immediates, `mov_ri` and `patch_u32`. |
| [EncodeAArch64](proofs/BeamcProofs/EncodeAArch64) | The `decode_bitmask` witness check, four `mov_imm` paths, load/store offsets and large immediates in `lea` and `alu_ri`. |
| [Opt](proofs/BeamcProofs/Opt) | `NothrowSound` relates `opt::wf::compute_nothrow` to the greatest fixed point for exception freedom. `FactsSound` and `FactsCheckSound` cover the facts lattice, interval arithmetic in `arith_proven_small` and local checks in `check_function`. |
| [Register allocation](proofs/BeamcProofs/Opt/RegCheckSound.lean) | `RegCheckSound`, `RegCheckInterf` and `RegCheckLiveness` cover register classes, interference, spills across calls, `liveness_is_postfix` and `missing_location`. |
| [Ssa](proofs/BeamcProofs/Ssa) | `VerifyWF`, `VerifyReds` and `VerifyCert` relate `ssa::verify::verify_code` to structural validity, the absence of uncharged cycles and an intraprocedural `ReductionCertificate` for bounded preemption. |

#### Forward simulation

1. [BEAM to CoreSSA](proofs/BeamcProofs/Sim/BeamToSsa) relates traces and
   outcomes for the 37 constructors of the [reference instruction set](proofs/BeamcProofs/Spec/BeamSpec.lean).
   It models x/y registers, frames (`allocate`, `deallocate`), calls
   (`call`, `call_only`, `call_last`, `ret`), handlers (`try`, `try_end`,
   `try_case`), `select_val`, `test_arity`, fixnum and bignum arithmetic
   and yields at reduction checks.
2. [CoreSSA to Mach](proofs/BeamcProofs/Sim/SsaToMach) handles overlapping
   and cyclic `parallel_move` operations. `ForwardSim.comp` composes the
   stages in `SimBeamToMach`. The connections to the checkers include
   `lower_bounded_preemption` and `RegCheck`. For copying GC on `FullSsa`,
   see `gc_preserves_full`, `checked_stack_maps_full` and the GC bridge
   premises in the [proof guide](proofs/README.md).
3. [Mach to ISA](proofs/BeamcProofs/Sim/MachToIsa) studies the extracted
   per-operation emitters (`x86_emit_op_straight` and `emit_op_straight`).
   The `ENCODE` obligation concerns the final image after branch relaxation,
   AArch64 pair fusion and fixups. The [legacy `emit_ops` simulations](proofs/legacy-emit-ops.txt)
   used in differential fuzzing model a different layout path.

The reduction contracts `a64_reds_contract` and `x86_reds_contract` assume
positive checkpoint costs. Given a reduction certificate with bound `R`
and initial counter `reds₀`, [`RedsBackend.quiet_bound`](proofs/BeamcProofs/Sim/MachToIsa/RedsBackend.lean)
bounds a run without a yield by `reds₀ * (R + 1) + R` model steps. Under
the instruction expansion assumptions of `expand_quiet`, each step takes
at most two instructions, giving a bound of `2 * (reds₀ * (R + 1) + R)`.

#### Native return chains

An arbitrarily deep stack can unwind without traversing a control-flow
cycle. **Certified images have no bound on this return chain.** The proof
model observes the physical stack and cannot express a yield, signal
delivery or process exit at RET. The certified flag in the program
descriptor disables marking and return accounting from startup. Certified
dispatch also retains single-step apply unwrapping and the existing BIF
gate. No user switch controls marks.

In ordinary images, on dispatch the runtime uses the suspended PC's stack map to mark
the top frame's return slot when the distance to the next mark or stack
bottom reaches 32 KiB. Marks are private to a process and keyed by the
caller's stack pointer (CFA). A tail call reuses that CFA. Both normal
returns and exception propagation pass through the same slot. The stack
walker resolves the original PC for collection, inspection and tracebacks.

When a mark fires, the runtime removes it. If the gap below it exceeds
256 KiB, the runtime follows up to 128 mapped callers, moving the mark
down unless it reaches the short suffix or the end of compiled code.
This keeps a helper that yields just before returning from consuming every
mark above a growing stack. The runtime charges the walk separately. At
deep dispatch and at a mark it charges only net upward stack movement since
the last settlement. Shallow dispatch skips settlement and stack-map lookup,
retaining the previous position. Returns hidden by intervening growth correspond to
charged calls. A new stack starts with no marks or outstanding distance.

For a slice adding at most Q frames and G bytes, the unmarked stretch is
bounded by `256 KiB / 16 + 128 + Q + 1` frames and
`256 KiB + (128 + 1) * F + G` bytes, with F the maximum frame stride.
These conservative bounds include a walk that ends at the short suffix
and the top frame. They concern compiled stack progress, not wall time
spent in GC, native helpers or OS descheduling.

On exhaustion the stub saves all result registers, including unboxed bits,
and resumes at the original return PC. The caller has yet to move the
results to mapped locations. A nonzero resume helper therefore defers
moving GC until the next safe point. The marks live in the runtime and
are outside the instruction-level reduction contracts above.

#### Running the proof tools

```sh
bash proofs/scripts/setup-aeneas.sh
bash proofs/scripts/extract.sh --check
(cd proofs && lake build BeamcProofs)       # import closure of BeamcProofs.Top
(cd proofs && lake build BeamcProofsExtra)  # remaining modules
bash proofs/scripts/audit.sh --verbose
```

The Rust subset check keeps the kernel extractable. The Lean audit checks for
`sorry`, `bv_decide` and dependencies outside the allowed axioms.

### Certified build

`--certified` selects the restricted
[`compile_program_certified`](crates/beamc-core/src/lib.rs) pipeline. The
driver inflates gzip inputs, puts modules in canonical order and prepares
the oracle witness. Driver decoding and witness generation can run in
parallel. Core runs sequentially. It decodes, lifts, checks the IR
without running the optimizer, lowers, checks the lowered program, selects
instructions and validates the encoding. It skips the driver's parallel
pipeline, function masks and dead-function and literal pruning. This can
produce larger objects. The [driver tests](crates/beamc-driver/tests/certified_build_tests.rs)
compare the library entry's output with core's image serialized by `write_object`.

#### Inputs and restrictions

The [`CERTIFIED-CLOSED-INPUTS` policy](proofs/scoreboard/SCOPE_REJECT.jsonl)
limits the build to the selected bytecode, OTP boot data (script, arguments
and embedded application specs) and a pinned runtime archive.

- The current build targets Linux x86-64 and accepts a restricted BEAM
  fragment. `--emit check` runs the checks without writing output. `--emit exe`
  links an executable. The CLI refuses relocatable object output in this mode.
- The [input policy](crates/beamc-driver/src/certified_inputs.rs) accepts
  `--certified`, `--target`, `--emit`, `--entry`, `-o`, `--keep-module`,
  `--tree-shake`, `--no-tree-shake`, `--keep-boot`, `--boot-arg`, `--runtime`
  and `--timings`. The driver selects modules. Application specs come from
  the boot script. The driver ignores adjacent `.app` files and refuses
  `--app-dir`, `--keep-app` and `--cache-dir`.
- Variables starting with `BEAMC_`, `BEAMRT_LIB` or `WASM_LD` are refused
  except `BEAMC_TIMINGS`, `BEAMC_LINEAR_CHECK` and the harness's `BEAMC_OTP29`.
  The linear check is always strict here.
- Modules with `-on_load` hooks are rejected with either entry. Activation
  would require a callback before program entry or a dynamic call during OTP boot.
- At stage 101, `split_wide_ops_checked` rejects a wide operation with no
  checked split or one whose failure enters an exception landing.
  `exports_fit_mode` checks each export's arity against its parameter count.
  See [the F0 notes](proofs/F0.md) for coverage measurements.
- [`mach_verify::linear::check_program_strict`](crates/beamc-core/src/mach_verify/linear/mod.rs)
  checks each function's selected instructions. `linear_check` produces a
  certificate that `cert::check_func_cert` must accept. An uncovered function,
  mismatch or rejected certificate fails the whole build. Core also runs
  the restricted encoding check.

#### Historical coverage of the lowering checks

The [OTP 29.1.2 measurements](https://github.com/AFK-surf/beamc/blob/fb6ea707d458474280f49d9279d3d50682edbad5/README.md?plain=1#L240-L255)
count rejections by individual checks in [`lower_rt`](crates/beamc-core/src/lower_rt.rs).
Other stages can still reject the same program.

| Check | Result in that run |
| --- | --- |
| Stage 101 before checked splitting | 31 functions rejected across 26 modules. |
| `a wide operation has no checked split` | 12 functions rejected for named record updates or binary construction. |
| `a wide operation fails into an exception landing` | 8 functions rejected because the failure edge entered an exception handler. |
| `an export row's arity is not its function's parameter count` | 0 mismatches in 45,424 export rows from 1,321 modules lifted together. |

`LowerRtSplitWideStageExt.wide_stage_ext` addresses checked splitting.
`ExportArity` relies on the explicit `exports_fit_mode` check in
`lower_program_mode`.

#### Executable and trust boundary

The runtime archive must match the SHA-256 embedded at compiler build time
(`BEAMC_CERTIFIED_RUNTIME_SHA256`). The driver reads it once and uses that
checked copy in a private directory. It rejects thin archives. The absolute
paths and hashes of Clang and LLD are also embedded
(`BEAMC_CERTIFIED_CLANG[_SHA256]` and `BEAMC_CERTIFIED_LLD[_SHA256]`).
Linking requires those settings and runs with only `TMPDIR` in the environment,
without a Clang configuration file or sysroot.

The driver adds entry glue and bundle tables, writes the program descriptor
and its magic, and prunes symbols ([`META-DRIVER`](proofs/scoreboard/ASSUMED_DRIVER.jsonl)).
Core emits static NIF C wrappers. The linker and loader remain trusted
([`TCB-LINK`](proofs/scoreboard/TCB.jsonl)).
The check hashes linker binaries before executing them by path. Loaded
libraries, the Clang resource directory, startup objects, libc, the dynamic
loader and the host environment remain outside that check.

### Post-encoding validation

In a regular native build, `--verify-encoded` or `BEAMC_VERIFY_ENCODED=1`
enables [`verify_encoded`](crates/beamc-core/src/encode/verify.rs). It is off
by default. The checker re-emits instruction groups and compares the bytes
with the final `.text` using a layout it walks itself. It checks relocations,
branches, calls, stubs, stack maps, line tables, exports, on-load entries,
primitives and literals. Validation reads the output without changing it.
The driver bypasses cached code and objects and fails on unvalidated code.
Wasm targets reject this option. In core, `encode_program` always validates.
[`assemble_program_with_options`](crates/beamc-core/src/encode/entries.rs)
validates when all functions are freshly encoded and have witnesses.

The validation work uses the following identifiers in the proof guide and
[encoding notes](proofs/scoreboard/ENCODE_GAPS.jsonl).

| Identifier | Scope |
| --- | --- |
| V1.7a, V1.7b (`R-CACHE-0`) | The opt-in driver switch and the work to validate code-cache hits. Cached functions lack the witnesses needed for this check. |
| V1.7c (`REDS-SITE`) | Deriving reduction checkpoints from the instruction layout walked by the validator. |
| V1.7d | Repacked object sections (`obj_stackmap`, `obj_pcln`, `obj_literals`, `obj_startup`), including symbol checks (V1.7d-a) and descriptor relocations (V1.7d-b). |

When validation is enabled, including in certified builds, the driver also
checks the serialized object before writing it.
[`verify_object_tables`](crates/beamc-core/src/encode/verify/objtab.rs)
checks the repacked stack maps, line tables and primitives at their symbols.
The runtime follows relocated descriptor pointers such as
`ProgramDesc.stackmap_table` and `ProgramDesc.pcln_table`. Checking a symbol alone
cannot establish where those pointers lead or cover all driver and linker
changes to literals, startup tables and code.

The proposed budget for enabling validation by default is at most 7% extra
wall and CPU time on a four-thread cold corpus build, with validation of
code-cache hits. [Switch tests](crates/beamc-driver/tests/verify_switch_tests.rs)
compare emitted bytes with the switch on and off. Use the mutation harness
for larger corpora and the extraction check for changes to the validator.

```sh
cargo run --release -p beamc-bench --bin beamc-verify-check -- --each --mutations 100 /path/to/ebin
bash scripts/check-verify-extractable.sh
```

## Package compatibility

[Crater](https://github.com/AFK-surf/beamc/blob/main/crater/README.md)
runs upstream package tests on stock OTP and
on a native executable built from the same bytecode. A pass requires a
successful run with the same number of passing and total tests as OTP
and no extra skips. The [manifest](https://github.com/AFK-surf/beamc/blob/main/crater/manifest.json)
pins each package and records exclusions shared by both runtimes.

| Library | Examples from the test suite | Tests passed on both | Limits of this run |
| --- | --- | ---: | --- |
| Plug | HTTP routing and request handling | 690 | Seven tests compile modules at runtime and were excluded. |
| Jason | JSON encoding and decoding | 442 | Two tests compile modules at runtime and were excluded. |
| Phoenix.PubSub | Local subscriptions and broadcasts | 88 | Excludes 53 clustered tests. |
| `gproc` | Local process registration and lookup | 115 | Excludes two distributed test modules. |
| Gleam standard library | Collections, strings and other core functions | 1,553 | Tested on the Erlang target. |

On 2026-12-08 we tested 47 packages on Linux x86-64 against OTP 29.1.3.
Of the 32 packages with a passing OTP baseline, **29 passed on beamc
(90.6%)**. These results cover only the tests Crater ran at the pinned
package revisions.

| Language | Selected | Passed on OTP | Passed on both | Failed on beamc | No comparison |
| --- | ---: | ---: | ---: | ---: | ---: |
| Erlang | 16 | 9 | 6 | 3 | 7 |
| Elixir | 17 | 13 | 13 | 0 | 4 |
| Gleam | 14 | 10 | 10 | 0 | 4 |
| **Total** | **47** | **32** | **29** | **3** | **15** |

We ran all 47 packages at [`ee627d69`](https://github.com/AFK-surf/beamc/commit/ee627d691bb89d2aa96618dba116a65f1a7d2900)
and retried 13. Taking the last completed result for each package gave
27 passes out of 31 comparable packages.
The table incorporates [two reruns after changes to Crater](https://github.com/AFK-surf/beamc/pull/740)
using beamc `ba17b7b1` for `gproc` and Phoenix.PubSub.
The other 45 results come from the original run.

### Results by package

- **Erlang passes** — `bbmustache`, `cowlib`, `getopt`, `gproc`,
  `parse_trans`, `telemetry`.
- **Elixir passes** — `decimal`, `earmark_parser`, `floki`, `jason`, `mint`,
  `nimble_csv`, `nimble_options`, `nimble_pool`, `phoenix_html`,
  `phoenix_pubsub`, `plug`, `plug_crypto`, `telemetry_metrics`.
- **Gleam passes** — `gleam_crypto`, `gleam_erlang`, `gleam_http`,
  `gleam_json`, `gleam_regexp`, `gleam_stdlib`, `gleam_time`,
  `gleam_yielder`, `gleeunit`, `glint`.
- **Failed on beamc** — `cowboy`, `ranch`, `recon`.
- **Build or upstream test failures** — `bandit`, `gleam_bitwise`,
  `gleam_otp`, `gun`, `jose`, `jsx`, `mist`, `poolboy`, `sweet_xml`,
  `thousand_island`, `uuid`, `wisp`.
- **Crater setup or test adapter failures** — `meck`, `nimble_parsec`,
  `proper`.

The last two groups account for the 15 packages without a valid comparison.
For example, `meck` and `nimble_parsec` passed with their own test runners
but failed under Crater on both engines. On beamc, `meck` tried to load
code dynamically, which the runtime does not support.

Coverage varies by package. Crater ran only one test each for `cowlib`
and `parse_trans`. Mint matched OTP's test counts after an OTP retry, but
its test helper tried to compile code at runtime and failed on beamc.

## Benchmarks

The [README chart](docs/benchmarks.svg) compares beamc with OTP 29.1.2 BEAM
(BeamAsm JIT), Go 1.24.4, Node.js 24.22.1 and Bun 1.4.5. The two suites
ran on different machines and beamc revisions. Read each column separately.

- **Netbench throughput** divides each runtime's rate by BEAM's rate in the
  same workload and CPU condition.
- **CLBG speed** divides BEAM's elapsed time by each runtime's elapsed time
  on the same program and input.

Each bar is the geometric mean of ten equally weighted ratios. BEAM is
1.00× in each suite. A value of 2.00× means twice the throughput or half
the elapsed time. The tables below give the underlying measurements.

### Soft real-time under load

A process running a tight Erlang loop shares one scheduler with the processes
we time. Pinning the runtime to one logical CPU leaves no spare core to run
the receiver. The loop must give other processes a turn.

We ran the [Erlang latency probe](crates/beamc-bench/erl/beamc_bench.erl)
on 2026-12-17 with [beamc v2026.12.25](https://github.com/AFK-surf/beamc/releases/tag/v2026.12.25)
and OTP 29.1.2 BEAM (JIT). Both used the same `.beam` file on an Ubuntu 24.04 VM
with 12 vCPUs (Intel Xeon at 2.20 GHz). We alternated which runtime ran
first over five rounds. Each run started a fresh runtime and collected
1,000 samples per metric after a 50 ms warmup.

All times are in microseconds. Each percentile column gives the median
of five per-round percentiles. The range shows the lowest and highest
p99 across runs. The maximum is the largest of all 5,000 observations
for that metric and runtime.

| Metric | Runtime | p50 | p95 | p99 | p99 range | Maximum |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| One way | beamc | 2.3 | 3.1 | 9.4 | 8.3–12.0 | 127.7 |
| One way | BEAM | 14.0 | 15.8 | 20.9 | 20.2–29.6 | 67.4 |
| Round trip | beamc | 3.8 | 4.5 | 8.7 | 8.2–10.5 | 62.3 |
| Round trip | BEAM | 27.1 | 32.9 | 44.2 | 41.5–45.8 | 87.0 |
| Timer offset | beamc | -0.1 | 1.1 | 1.6 | 1.3–3.7 | 10.4 |
| Timer offset | BEAM | 999.7 | 1,009.2 | 1,012.6 | 1,011.5–1,012.8 | 1,081.5 |

- **One way** measures the time from the sender's timestamp to the receiver
  reading the message. The sender waits with `receive after 1` between sends.
- **Round trip** times a message and its reply. The sender yields for about
  200 µs between samples, outside the timed interval.
- **Timer offset** is elapsed time for `receive after 1` minus 1 ms.
  The runtimes use millisecond timers. Tick alignment can give a negative
  offset. This measurement includes timer granularity and scheduling.

The one-way and round-trip tests use different send intervals and separate
samples. A round trip can therefore have a lower p99 than a one-way send.
In this workload beamc had a lower one-way p99 than BEAM but a higher
maximum. Soft real-time scheduling provides no fixed deadline. Long native
calls and OS scheduling can delay a process.

To reproduce one round on Linux with OTP 29 and the beamc release on
`PATH`, pick an available logical CPU (we used CPU 2).

```sh
erlc crates/beamc-bench/erl/beamc_bench.erl
lists=$(erl -noshell -eval 'io:put_chars(code:which(lists)), halt().')
beamc --emit exe -o probe beamc_bench.beam "$lists"
BEAMRT_SCHEDULERS=1 taskset -c 2 ./probe p99_preempt_latency 1
taskset -c 2 erl +S 1:1 -noshell -pa . \
  -eval 'beamc_bench:main(["p99_preempt_latency","1"]), halt().'
```

### Netbench

The 2026-12-17 netbench run used beamc [`d17ede53`](https://github.com/AFK-surf/beamc/commit/d17ede53cc24316b3fa73bbc1b71830113014b0b)
on a 48-vCPU AMD EPYC 9B45 Linux VM. The Elixir implementation ran on both
beamc and BEAM. Go and JavaScript used separate implementations of the
same services. The load generator drove the clusters over loopback TCP.

- **Normal** allowed the cluster and load generator to use CPUs 0–47.
- **Contended** placed the cluster and four CPU burners on CPUs 0–3 and
  the load generator on CPUs 4–7.

Each node had four workers. The tables use three interleaved rounds per
cell and report the median, with one exception described below.
The five runtimes shown here account for 150 error-free runs.
The private netbench repository records the workload at `e5be997` and the
results at `8ca53ed`. The run also measured Pion, which is excluded from
this five-way comparison.

#### Throughput

Higher is better. Units are requests per second for KV and both gateways,
message deliveries per second for pub/sub, and operations per second for
the Raft-style replicated log.

| CPU load | Workload | beamc | BEAM | Go | Node.js | Bun |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| Normal | Quorum KV | 270,185.6 | 175,449.2 | 260,407.3 | 93,095.0 | 95,650.3 |
| Normal | Pub/sub | 3,331,035.7 | 2,480,647.8 | 4,197,280.1 | 658,314.0 | 727,576.6 |
| Normal | Raft log | 230,757.8 | 171,117.1 | 310,500.9 | 67,293.5 | 81,179.3 |
| Normal | Gateway | 238,028.8 | 136,046.5 | 166,120.6 | 55,284.0 | 97,476.4 |
| Normal | Gateway burst | 39,476.8 | 23,229.1 | 35,920.8 | 11,668.1 | 41,161.1 |
| Contended | Quorum KV | 128,904.8 | 53,680.6 | 91,617.5 | 80,323.5 | 100,637.1 |
| Contended | Pub/sub | 1,677,628.7 | 1,723,089.6 | 2,032,972.5 | 793,960.6 | 837,543.3 |
| Contended | Raft log | 91,237.1 | 48,808.0 | 80,053.5 | 52,735.4 | 68,194.0 |
| Contended | Gateway | 44,467.1 | 25,485.6 | 37,739.5 | 14,908.5 | 36,596.6 |
| Contended | Gateway burst | 12,877.0 | 7,642.0 | 10,970.1 | 3,910.2 | 11,538.3 |

The KV test used 256 connections and 80,000 requests with an 80/20 read/write
mix. Pub/sub delivered 12,000 publications to 600 subscribers for 360,000 total
deliveries. Raft used 64 connections and 50,000 operations. The gateway used
128 connections and a 5% share of heavy requests. Its regular and burst
tests issued 30,000 and 6,000 requests respectively. The burst test increases
CPU work per heavy request to expose head-of-line blocking.

Normal Raft throughput fell into two groups. Following the source report,
we take the median below 290,000 ops/s when such samples exist, otherwise
the median of all three. The number at or above that threshold was 1/3
for beamc, 3/3 for Go and 0/3 for the other runtimes. For beamc the individual
rates were 235,826.2, 225,689.4 and 347,793.6 ops/s. Taking all three gives
235,826.2 instead of 230,757.8, with the same ranking. Latency always uses
all three rounds. Gateway throughput also varied across rounds.

#### Tail latency

Milliseconds at p99, lower is better. Pub/sub measures cross-node deliveries.
The gateway rows measure fast requests so that delays behind heavy work
are visible. The README throughput chart does not include latency.

| CPU load | Workload | beamc | BEAM | Go | Node.js | Bun |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| Normal | Quorum KV | 2.041 | 5.599 | 2.378 | 3.828 | 3.826 |
| Normal | Pub/sub | 2.935 | 2.731 | 2.685 | 1.641 | 2.296 |
| Normal | Raft log | 0.411 | 0.516 | 0.533 | 1.754 | 1.420 |
| Normal | Gateway | 1.168 | 2.360 | 1.655 | 6.117 | 2.521 |
| Normal | Gateway burst | 0.981 | 6.645 | 16.986 | 50.584 | 8.996 |
| Contended | Quorum KV | 7.069 | 11.474 | 8.762 | 9.363 | 7.131 |
| Contended | Pub/sub | 14.146 | 30.974 | 39.020 | 7.510 | 8.589 |
| Contended | Raft log | 4.154 | 6.130 | 4.698 | 5.854 | 4.586 |
| Contended | Gateway | 8.523 | 10.902 | 10.252 | 23.416 | 8.358 |
| Contended | Gateway burst | 10.219 | 60.152 | 41.703 | 143.364 | 34.050 |

In each gateway burst round, 5,683 requests were fast and 317 were CPU-heavy.
The table below gives the median p99 for the heavy requests in those same
rounds, in milliseconds.

| CPU load | Workload | beamc | BEAM | Go | Node.js | Bun |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| Normal | Gateway burst, heavy | 102.840 | 130.582 | 19.465 | 71.671 | 12.227 |
| Contended | Gateway burst, heavy | 275.716 | 226.996 | 55.078 | 202.043 | 41.212 |

Under contention, beamc's p99 was 83% lower than BEAM's for fast requests
and 21% higher for heavy requests. These are end-to-end request times.
They include queueing, network I/O and application work.

### Computer Language Benchmarks Game

We ran the ten [CLBG](https://benchmarksgame-team.pages.debian.net/benchmarksgame/)
programs on 2026-12-17 with beamc [`fb6ea707`](https://github.com/AFK-surf/beamc/commit/fb6ea707d458474280f49d9279d3d50682edbad5).
The host was an x86-64 Linux VM with 12 vCPUs (Intel Xeon at 2.20 GHz,
six cores with two threads each) running Ubuntu 24.04. The inputs use the
[repository benchmark sizes](crates/beamc-driver/tests/clbg_tests.rs).
These measurements include process startup and I/O, which can dominate
short tasks. Compilation and linking are excluded.

The table shows median wall time in **milliseconds**, lower is better.
For stdin tasks the size is the argument to the Go FASTA generator.

| Program | Size | JS ID | beamc | BEAM | Go | Node.js | Bun |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| binarytrees | 18 | 6 | 509.31 | 513.08 | 963.63 | 642.19 | 557.41 |
| fannkuchredux | 10 | 5 | 210.40 | 404.64 | 67.34 | 224.78 | 207.19 |
| fasta | 2,500,000 | 5 | 1,182.81 | 2,238.96 | 127.58 | 332.07 | 274.24 |
| knucleotide | 250,000 | 2 | 731.24 | 976.26 | 113.91 | 502.68 | 452.95 |
| mandelbrot | 2,000 | 3 | 93.11 | 739.32 | 32.62 | 201.94 | 130.90 |
| nbody | 200,000 | 6 | 97.78 | 575.96 | 22.22 | 75.89 | 46.02 |
| pidigits | 5,000 | 2 | 579.84 | 984.17 | 529.12 | 2,398.34 | 672.75 |
| regexredux | 250,000 | 3 | 225.15 | 1,028.09 | 1,108.51 | 251.03 | 89.21 |
| revcomp | 50,000 | 2 | 26.36 | 268.03 | 3.42 | 62.31 | 36.35 |
| spectralnorm | 1,000 | 6 | 135.30 | 462.55 | 20.90 | 194.77 | 117.21 |

#### Reproducing the comparison

1. Use the [Erlang and Go fixtures](crates/beamc-driver/tests/clbg_fixtures/README.md)
   from the same CLBG snapshot. Build one native executable per task with
   the release compiler and `runtime` archive (Rust 1.100). Use
   `--emit exe --entry <task>:main/1` and the modules listed by `world` in
   [the test harness](crates/beamc-driver/tests/clbg_tests.rs). The standalone
   binarytrees executable uses the repository's local `rpc:pmap/3` shim.
   BEAM uses stock OTP. Both run the same task bytecode.
2. Run BEAM with `erl -noshell -pa <fixtures> -run <task> main <N>`, adding
   `-noinput` except for knucleotide and revcomp. Build Go with
   `go build -o <task> go/<task>/main.go` from the fixtures directory.
3. For Node.js and Bun use identical unmodified programs saved as `.js` from
   the [upstream source archive](https://salsa.debian.org/benchmarksgame-team/benchmarksgame/-/raw/40296663ed350d5fe4a6ab5e367bab61cb77c219/public/download/benchmarksgame-sourcecode.zip).
   The fixture guide records its SHA-256. The JS ID column identifies the
   `<task>/<task>.node-<id>.node` file. We chose the fastest successful
   standard-library entries in the upstream timing data that passed output
   checks on both runtimes. This excludes pidigits #4 (external `mpzjs`)
   and knucleotide #3 (incorrect frequencies at the test size).
4. Pass the same decimal argument to all programs. For knucleotide,
   regexredux and revcomp pass `0` and redirect the same Go FASTA output
   to stdin. Check each implementation against the fixture's expected output
   at the small size before timing.
5. Run each program in a fresh process five times, rotating the starting
   runtime each round in the order beamc, BEAM, Go, Node.js and Bun.
   Compare stdout with BEAM at the timed size after stopping the clock.

All 50 small runs matched the fixture outputs byte for byte. All 250 timed
outputs matched BEAM byte for byte. Capture stdout with a pipe except for
FASTA, where all five runtimes write to a regular file. In a preliminary
run the Node.js program reused its output buffer before the pipe drained,
so we discarded that whole FASTA round and repeated the task with files.

### Other benchmarks and compatibility tests

The [corpus audit](docs/CORPUS_AUDIT.md) follows 1,323 OTP 29.1.2 modules through
decoding, optimization, code generation and object parsing on Linux x86-64,
Linux AArch64 and macOS AArch64. The [Erlang and Elixir audit](docs/POPULAR_APPS_AUDIT.md)
covers 1,023 modules across 30 applications and distinguishes compilation from
running upstream tests. Each report identifies the revision and the gaps
found in that run. See also [OTP conformance](docs/OTP29_CONFORMANCE.md).

The kernel suite compares computation, binary scanning, tuple and record
processing and message passing with Go and OTP BeamAsm. The historical
[CLBG report](docs/CLBG_BENCHMARKS.md) describes the original three-way test.

```sh
# Core kernels (beamc vs Go vs OTP BeamAsm)
cargo run --release -p beamc-bench -- --beamc-compile

# CLBG correctness and benchmarks
cargo test -p beamc-driver --test clbg_tests
BEAMC_CLBG_BENCH=1 cargo test --release -p beamc-driver --test clbg_tests -- --nocapture

# Corpus & popular Erlang/Elixir apps regression suites
cargo test -p beamc-driver --test corpus_tests
cargo test -p beamc-driver --test popular_apps_tests
```
