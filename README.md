# beamc

**`beamc`** is a closed-world, ahead-of-time (AOT) native compiler for Erlang/OTP 29 `.beam` bytecode written in Rust, paired with a soft real-time BEAM runtime (`beamrt`) and Lean 4.36 formal verification of the compiler kernel (`beamc-core`) extracted via [Charon](https://github.com/AeneasVerif/charon) and [Aeneas](https://github.com/AeneasVerif/aeneas).

It compiles standard OTP 29 `.beam` files produced by Erlang (`erlc`), Elixir (`mix`), Gleam (`gleam build`), LFE, and OTP standard libraries (`erts`, `kernel`, `stdlib`, ...) directly into standalone ELF64 / Mach-O native executables with **no runtime bytecode interpreter and no runtime JIT**.

## Highlights

- **Pure closed-world AOT**: No BEAM interpreter or JIT ships at runtime (formal BEAM/CoreSSA operational semantics exist strictly inside Lean 4 as specification). Dynamic BEAM code loading (`code:load_binary/3`, hot code upgrade) is explicitly out of scope and returns `{error, dynamic_code_loading_disabled}`.
- **Native multi-target codegen**:
  - Linux x86-64 (ELF64, System V AMD64)
  - Linux AArch64 (ELF64, AAPCS64)
  - macOS AArch64 (Mach-O, Darwin AAPCS64)
- **Full OTP 29 `erl_nif` C ABI (NIF 2.18)**: Supports both dynamic `dlopen` `.so` NIFs (including `rustler_precompiled`, C/C++, etc.) and static `.a` NIFs (`enif_alloc_resource`, destructors, `enif_send`, `enif_schedule_nif`, dirty CPU/IO schedulers, 180 exported `enif_*` symbols).
- **Soft real-time BEAM runtime (`beamrt`)**:
  - Per-process isolated heaps with per-process generational copying GC driven by precise `StackMap[pc]` tables (zero global stop-the-world pauses).
  - Dual-stack execution: lightweight growable per-process native stacks (2 KiB initial, supporting 100k+ processes) with fast OS stack switching for BIF/NIF calls.
  - Deterministic reduction-based preemption pinned in hardware registers (`r14` on x86-64, `x27` on AArch64) with low tail latency (`p99 <= 20 us`).
  - EEP-76 priority messages & `recv_marker`, ETS, ports, and OTP distribution / ETF interop.
- **Zero-TCB optimizing compiler**:
  - `beamc-oracle` runs whole-program type/range inference (treating OTP 29 `Type` chunks as untrusted hints), inlining, SROA, FBIP reuse planning, escape analysis, and iterated register coalescing (IRC) to emit untrusted `Witness`es.
  - `beamc-core` (`#![no_std]`, `extern crate alloc`, `#![forbid(unsafe_code)]`, zero external dependencies) verifies every witness in linear time before applying it and rejects or falls back cleanly on forged or malformed witnesses.
- **Formally verified compiler kernel (`proofs/`)**: `beamc-core` obeys an Aeneas-extractable Rust subset enforced on every commit (`scripts/check-aeneas-subset.sh`) and is extracted directly into Lean 4.36 with CI-enforced axiom auditing (`proofs/scripts/audit.sh`: zero `sorry`, zero `bv_decide`, standard Lean axioms only).

## Architecture

```text
  .beam files (OTP 29)
         │
         ▼
  ┌─────────────────────────────────────────────────────────────────────┐
  │  beamc-core  (#![no_std], #![forbid(unsafe_code)], 0 deps, Aeneas)  │
  │                                                                     │
  │  V1 beam      ──► decode, inflate, structural validation            │
  │  V2 ssa       ──► CoreSSA lifting + well-formedness & RedsCheck CFG │
  │  V3 opt       ──► witness checking (facts, nothrow, escape) + opts  │
  │  V4 lower_rt  ──► runtime/GC lowering, safepoints, bit-syntax webs  │
  │  V5/V6 mach   ──► instruction selection + regcheck witness verifier │
  │  V7 encode    ──► native x86-64 & AArch64 machine-code emitters     │
  └──────────────────────────▲──────────────────────────────────────────┘
                             │ untrusted Witness (zero-TCB)
                   ┌─────────┴──────────┐
                   │    beamc-oracle    │  type/range inference, SROA,
                   │   (full std, par)  │  inlining, FBIP, IRC regalloc
                   └────────────────────┘
                             │
                             ▼
            beamc-driver (ELF64 / Mach-O + CAS cache)
                             │ link with libbeamrt.a
                             ▼
                Standalone native executable
```

### Workspace Layout

| Path | Description |
|---|---|
| `crates/beamc-core` | `#![no_std]`, `#![forbid(unsafe_code)]`, zero-dependency compiler kernel (V1–V7) and witness verifiers, extracted to Lean 4 via Charon + Aeneas. |
| `crates/beamc-oracle` | Untrusted whole-program analysis, optimization planner, and IRC register allocator producing `Witness` certificates. |
| `crates/beamc-driver` | `beamc` CLI driver, ELF64 / Mach-O object writers, content-addressed build cache (`--cache-dir`), and native linker driver. |
| `crates/beamrt` | Soft real-time BEAM runtime (`libbeamrt.a`): process scheduler, isolated generational GC, BIFs, ETS, ports, ETF/distribution, and OTP 29 `erl_nif` ABI. |
| `crates/beamc-bench` | Cross-language benchmark harness comparing `beamc`, Go, and OTP 29 BeamAsm. |
| `proofs/` | Lean 4.36 formalization and Aeneas-extracted models of `beamc-core` (`BeamcCore/**` + `BeamcProofs/**`). |
| `docs/` | Benchmark reports and corpus compatibility audits (`CLBG_BENCHMARKS.md`, `CORPUS_AUDIT.md`, `POPULAR_APPS_AUDIT.md`). |
| `DESIGN.md` | Architecture notes and frozen binary ABI (`Eterm` tagging, pinned registers, `ProcessCtx` layout). |

## Quick Start

### Prerequisites

- Rust toolchain (see `Cargo.toml`; `beamrt` uses stabilized C-variadic functions for `enif_make_tuple`/`enif_snprintf` and requires a recent Rust 1.100+ / nightly toolchain)
- A C linker (`cc` / `clang` / `lld`) for `--emit exe`
- Erlang/OTP 29 (`erlc`) to produce `.beam` files (optional for compiling pre-existing `.beam` inputs)

### Build

```sh
cargo build --release -p beamc-driver
cargo build --profile runtime -p beamrt-static
```

This produces `target/release/beamc` and `target/runtime/libbeamrt.a` (the `runtime` profile is
`release` with `panic = "abort"`: any panic of the runtime ends the program).

### Compile `.beam` Modules

Emit a single closed-world native object file:

```sh
./target/release/beamc \
  --target linux-x86_64 \
  -o app.o \
  mod1.beam mod2.beam
```

Compile and link a standalone native executable running `mod:main/1` (passing CLI arguments as Erlang strings):

```sh
./target/release/beamc \
  --emit exe \
  --entry mod:main/1 \
  --runtime target/runtime/libbeamrt.a \
  --cache-dir .beamc-cache \
  -o app \
  mod.beam /path/to/otp/stdlib/ebin/lists.beam
```

Useful CLI flags:

- `--target linux-x86_64|linux-aarch64|macos-aarch64` — cross-target object emission
- `--emit obj|exe` — emit a relocatable object (default) or link a standalone executable
- `--entry mod:fun[/1]` — entry MFA for standalone executables (`BEAMRT_LIB` env var can supply `libbeamrt.a`)
- Input order — the compiler numbers modules by name, so the order and directory of the `.beam` inputs do not change the output. The command line orders only two things: without `--entry`, the first input module's exported `main/1` or `main/0` is the entry, and the `-on_load` functions of the inputs run in command-line order (with `--entry init:boot/1`, OTP's boot script orders them instead)
- `--cache-dir DIR` — enable content-addressed caching for per-function V3/IRC/backend stages and whole-program objects
- `beamc cache gc --cache-dir DIR --used-since UNIX_SECONDS [--dry-run] [--json] [--force]` — trim a cache directory to what builds used since a given time. Every cache key names its inputs by content (the compiler by the bytes of its executable, linker inputs by their bytes, an `ar` archive by its members' names and bytes), so a reinstalled compiler or a rebuilt but identical NIF archive still hits. Builds record which entries they read or wrote (`DIR/usage`, never on a read); gc keeps those used at or after the given time, plus entries written since then by a build whose record it cannot see yet, rewrites each pack namespace into one segment, and removes the rest (damaged segments and temp files older than an hour too). Builds may run meanwhile; only one gc runs at a time (`DIR/gc.lock`). A directory whose `DIR/LAYOUT` names another layout is ignored by builds and refused by gc; gc also refuses a directory without `DIR/LAYOUT` (a build writes it when it opens the cache), and refuses when no build recorded a use since the given time (pass `--force` to collect anyway), so run it only after the builds succeeded. In CI, so that a cache restored and saved on every run keeps only the working set:

  ```sh
  # restore DIR from the CI cache, then
  T0=$(date +%s)
  beamc --cache-dir DIR ...            # every build of the job
  beamc cache gc --cache-dir DIR --used-since "$T0"   # only after the builds succeeded
  # save DIR
  ```
- `--timings` — print per-stage wall-time breakdown on `stderr` (or set `BEAMC_TIMINGS=1`; `BEAMC_THREADS=N` caps worker threads)
- `--no-opt` — skip `beamc-oracle` witnesses (A/B baseline and debugging)
- `--link-extra FILE` — pass extra static archives / object files (e.g. static NIF `.a` libraries) to the linker. A static NIF library among them (an `.o` or `.a` built with `-DSTATIC_ERLANG_NIF`: a global `<name>_nif_init`) needs no registration code: `--emit exe` lists it in the executable's bundle, `erlang:load_nif/2` finds it by module name, and `code:lib_dir/1` / `code:priv_dir/1` of an application compiled in (its `.app` beside an input `.beam` and listing one of the input modules, or `--keep-app`) answer `/__beamrt__/lib/<app>[/priv]` when no release on disk has the application
- `--embed APP/priv=DIR` — with `--emit exe` and an entry: carry the regular files under `DIR` in the executable's `.rodata` as the priv directory of `APP` (repeatable; a symbolic link out of `DIR` or to a directory is an error). `code:lib_dir/1` / `code:priv_dir/1` then answer `/__beamrt__/lib/APP[-VSN][/priv]` whatever is on disk, and `prim_file` (so `file`, `filelib`, `erl_prim_loader`) reads, lists and stats those paths from the executable itself, sharing the bytes instead of copying them. The tree is read-only: every change fails with `erofs`. Without `BEAMRT_RELEASE_ROOT`, the release root (`init:get_argument(root)`, `code:root_dir/0`) is `/__beamrt__`
- The executable's own release tree — the files above, plus the `.app` file of every application compiled in (`lib/<app>[-<vsn>]/ebin/<app>.app`, the directory named as on disk) and every `--keep-boot` script (`bin/<name>.boot`; the first is also `bin/start.boot`) — is laid out under `/__beamrt__` as an OTP release. With `--entry init:boot/1` the stock `init` therefore boots from the executable alone: `-root` and `-bindir` default to the tree when the command line gives none, and `init` finds `bin/start.boot`, the applications' `.app` files and their code paths there. An application that has only its `.app` in the tree (no `--embed`) is still looked for on disk first. A release on disk also has helper programs beside the emulator, which the tree cannot hold. The one the kernel application cannot start without on Linux, the `native` name resolver's `inet_gethost`, is built into the runtime: a port opened on `/__beamrt__/bin/inet_gethost` speaks that program's protocol and answers from the C library's resolver (`getaddrinfo` / `getnameinfo`) on threads of its own, so such an executable boots in an empty directory with no argument, environment variable or configuration file. It answers with a host's canonical name without its aliases, for IPv4 too (the C program asks `gethostbyname` there)
- `--boot-arg ARG` — with `--entry init:boot/1`: an argument OTP's `init` is given before the command line's own, as if the executable were always started with it (`--boot-arg -noshell`; repeatable, in order, a flag's value being one more `--boot-arg`). The arguments such an executable hands `init` are: `-root` and `-bindir` unless the command line has them, the `--boot-arg`s, then the command line. When the command line begins with a plain argument (`app version`), `--` is put before it, so that it stays a plain argument (`init:get_plain_arguments/0`) instead of becoming one more value of the flag before it
- Modules with an `-on_load` callback in such an executable are activated by OTP's own loader, as in a release on disk: at boot when the boot script lists them, else when first called. The loader looks for the module's object file on the code path. The tree has no object code; in its place, at `lib/<app>[-<vsn>]/ebin/<Module>.beam`, it holds the digest of the object file the module was compiled from, which the runtime accepts for it (so `code:get_object_code/1` and anything else that reads that file gets the 32-byte digest, not object code). A module beside no application's `.app` has no place in the tree and is not activated without a release on disk

### Boot an OTP release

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

### Tests & Subset Check

```sh
bash scripts/check-aeneas-subset.sh
cargo test -p beamc-core
cargo test --workspace
cargo clippy --workspace --all-targets -- -D warnings
```

## Formal Verification (`proofs/`)

Phase 2 verifies **`crates/beamc-core` only** in Lean 4.36 by extracting Rust slices directly with Charon + Aeneas into `proofs/BeamcCore/**` (never edited by hand) and proving properties in `proofs/BeamcProofs/**`.

What is verified on `main`:

- **Frozen Binary ABI (`Abi.lean`)**: 64-bit `Eterm` tagging/untagging round-trips (small integers, atoms, headers, lists, boxed pointers), `ProcessCtx` field layout, and x86-64 / AArch64 register roles.
- **V1 Frontend (`Frontend.lean`)**: Extracted `.beam` `Reader` never panics, keeps cursors in bounds, decodes big-endian values exactly; opcode table totality; `validate` operand checks never panic and are sound.
- **Native Encoders (`EncodeAArch64/*`, `EncodeX86/*`, `EncodePatch.lean`)**: Bit-level encode/decode soundness for x86-64 (REX/ModRM/SIB/disp/imm, `mov_ri`, `patch_u32`) and AArch64 (`decode_bitmask` witness checker, 4-path `mov_imm`, load/store offset dispatch, `lea`/`alu_ri` large immediates).
- **Zero-TCB Witness Verifiers (`Opt/*`, `Ssa/*`)**:
  - `opt::wf::compute_nothrow`: greatest-fixpoint equivalence and exception-freedom soundness (`NothrowSound`).
  - `opt::facts`: lattice soundness, interval arithmetic overflow discharge (`arith_proven_small`), and `check_function` local soundness (`FactsSound`, `FactsCheckSound`).
  - `opt::regcheck`: register-class safety, non-interference, cross-call spilling, `liveness_is_postfix`, and `missing_location` (`RegCheckSound`, `RegCheckInterf`, `RegCheckLiveness`).
  - `ssa::verify::verify_code`: structural well-formedness (`VerifyWF`), uncharged-edge cycle absence (`VerifyReds`), and intraprocedural `ReductionCertificate` yielding machine-level bounded preemption (`VerifyCert`).
- **Three-Stage Forward Simulation (`Sim/*`)**:
  - `Sim/BeamToSsa`: full reference translation covering all 37 `Beam.Instr` constructors (x/y registers, frames, `allocate`/`deallocate`, `call`/`call_only`/`call_last`/`ret`, `try`/`try_end`/`try_case`, `select_val`, `test_arity`, fixnum+bignum arithmetic, and exact reduction yields) with trace and outcome preservation.
  - `Sim/SsaToMach`: CoreSSA-to-machine forward simulation (including arbitrary overlapping/cyclic `parallel_move`), composed via `ForwardSim.comp` into `SimBeamToMach`, bridged to `ssa::verify` (`lower_bounded_preemption`), `RegCheck`, and copying-GC root preservation over `FullSsa` (`gc_preserves_full`, `checked_stack_maps_full`; see `proofs/README.md`, "GC bridge premises").
  - `Sim/MachToIsa`: per-op block lemmas on the Aeneas-extracted `encode::{aarch64,x86_64}::emit_op`, which production calls op by op (`x86_emit_op_straight` / `emit_op_straight`; the end-to-end `ENCODE` obligation consumes them over the final image), plus ISA-level reduction accounting (`a64_reds_contract`, `x86_reds_contract`) bounding quiet ISA instructions to `2 * (reds₀ * (R + 1) + R)`. The older layout simulations over `emit_ops` (`a64_emit_ops_sim`, `x86_emit_ops_sim`) are kept only for the differential fuzz runners: production does not call `emit_ops` (it relaxes branches, fuses A64 pairs and patches fixups), so they say nothing about production bytes.

Run the proof suite locally (see [`proofs/README.md`](proofs/README.md) for details):

```sh
bash proofs/scripts/setup-aeneas.sh    # install Charon/Aeneas + Mathlib cache (idempotent)
bash proofs/scripts/extract.sh --check # verify extracted Lean models match crates/beamc-core
cd proofs && lake build BeamcProofs    # build all proofs
bash proofs/scripts/audit.sh --verbose # enforce 0 sorry / 0 bv_decide / standard axioms only
```

### Certified build (`--certified`)

`--certified` compiles the program with core `beamc_core::compile_program_certified`, the
function the top theorems are stated over. Its pipeline is decode, lift, optimize, lower,
select, then encode with `verify_encoded`. It is called with mode `CERTIFIED | OPT_VERIFY`,
but no core stage reads the mode yet. The driver writes
that image to an object and links it as usual. Before the call, the driver only does three
things: it inflates gzip inputs, puts the modules in `canonical_module_order`, and computes
the oracle witness, which core validates.

None of the driver's parallel pipeline runs. The library entry (`compile_beams` with the
certified switch) gives, byte for byte, core's image written by `write_object`;
`crates/beamc-driver/tests/certified_build_tests.rs` checks this.

**Closed inputs** (CERTIFIED-CLOSED-INPUTS). In a certified build, only the `.beam` inputs, the
OTP boot data (the `--keep-boot` script, `--boot-arg`s and the `.app` specs the boot script
gives: embedded verbatim, read by the compiled code at run time) and the runtime archive whose
SHA-256 is baked into this beamc shape the image. Non-certified builds are unaffected:
- Only `--certified`, `--target`, `--emit exe|check`, `--entry`, `-o`, `--keep-module`,
  `--tree-shake` / `--no-tree-shake`, `--keep-boot`, `--boot-arg`, `--runtime` and `--timings`
  are accepted (`beamc_driver::certified_inputs`). Any other option is refused,
  naming it. No `.app` file is taken from beside the inputs or from a search directory
  (`--app-dir`, `--keep-app` are refused).
- No object is written to be linked elsewhere: `--emit exe` links the image, and
  `--emit check` runs the certified compile and every check and writes nothing.
- Any `BEAMC_*`, `BEAMRT_*` or `WASM_LD*` variable is refused except `BEAMC_TIMINGS`
  and `BEAMC_LINEAR_CHECK`.
- The runtime archive (`--runtime`, or the usual place) is read once and must hash to the
  SHA-256 baked into beamc when it was built (`BEAMC_CERTIFIED_RUNTIME_SHA256`); the link uses
  that checked copy, written with the object into a new directory only this user can enter.
  A thin archive is refused. The linker is the clang and ld.lld whose absolute paths and
  SHA-256 were baked in (`BEAMC_CERTIFIED_CLANG[_SHA256]`, `BEAMC_CERTIFIED_LLD[_SHA256]`),
  checked before the link and run with an environment holding only `TMPDIR` (that
  directory), no clang configuration file and no sysroot. A beamc built without these makes
  no certified executable. The release bakes them.
- What this does not close: the linker programs are checked by content but run by path (a
  window remains, and on many distributions the hash pins only a launcher whose code is in a
  dynamically linked libLLVM / libclang-cpp: the check catches a different version, not a
  deliberate swap), and clang's resource directory, the CRT objects and the libraries it reads are
  not checked; libc, the CRT
  objects, the dynamic loader and the run-time environment (`LD_PRELOAD`) come from the host.
  They are TCB-LINK items.

**What a certified build gives up**
- Core compiles sequentially. The driver's input decoding and the oracle witness still run in
  parallel.
- It has no dead-function or literal pruning, and no function masks, so objects are larger.

**Rejected with an error**
- **Every function the selection gate does not accept.** Core checks the final Mach of every
  function (`mach_verify::linear::check_program_strict`): `linear_check` produces a certificate
  and the function is accepted on `cert::check_func_cert`'s verdict alone. Any other verdict
  (uncovered, mismatch, a refused certificate) is a `linear_check` error, and the whole
  program fails.
- **Wide operations (stage 101).** A certified build splits wide operations only through
  `split_wide_ops_checked`, whose proof is `LowerRtSplitWideStageExt.wide_stage_ext`. It rejects
  a function, and so the whole program, in two cases:
  - some wide operation has no checked split (a record update by name, a binary construction):
    "certified build: a wide operation has no checked split (stage 101)";
  - a wide operation's failure edge enters an exception landing: "certified build: a wide
    operation fails into an exception landing (stage 101)".

  In OTP 29.1.2 the first case rejects 12 functions and the second 8. Before the checked split,
  31 functions in 26 modules were rejected (`proofs/F0.md`, coverage).
- **An export row whose arity is not its function's parameter count.** `lower_program_mode`
  checks every export row in a certified build (`exports_fit_mode`) and rejects the program:
  "certified build: an export row's arity is not its function's parameter count". The proof
  (`ExportArity`) rests on this check instead of on the lift. In OTP 29.1.2 it rejects nothing:
  0 of the 45,424 export rows of the 1,321 modules, lifted as one program, differ from their
  function's parameter count.
- `BEAMC_LINEAR_CHECK` is accepted and redundant: core always runs the checker strictly in a
  certified build. `verify_encoded` always runs inside core.
- **`--cache-dir`.** A certified build uses no build cache. All caches live in the one CAS
  that `--cache-dir` opens; there is no implicit cache directory.
- **Wasm targets.** Core has no Wasm target. OpenBSD targets are accepted: they use core's
  Linux code generation.
- **Modules with an `-on_load` hook**, with either entry ("the certified build refuses a
  module with an on_load hook"). Outside the OTP boot the runtime runs the hook before the
  program's entry, and the hook is not an image entry, so that code is outside the theorems;
  with the OTP boot the runtime calls it back later, a dynamic call.

**Not yet covered**
- **The optimizer.** It still runs inside core until its certified bypass reads the mode.
- **Executable post-processing.** For an executable, the driver adds its entry glue and bundle
  tables to core's image and prunes symbols. Static-NIF C-ABI wrappers are always present,
  because core emits them.
- **Object repacking.** The driver repacks the stack map, line table, literals and startup
  tables into the object. In a certified build, `verify_object_tables` (extracted, V1.7d-a)
  decodes the serialized object bytes (after serialization, before they are written to disk)
  and checks that the stack map and line table found at their symbols decode, in the form the
  descriptor selects (`abi_names::desc_mode`, shared with the runtime), to the compiled
  program's validated tables; a mismatch is a build error. Not yet covered: with a program
  descriptor the runtime reaches these tables through its relocated pointers
  (`ProgramDesc.stackmap_table` / `pcln_table`), not by symbol, so "the runtime reads the
  checked bytes" closes only with the relocation check of V1.7d-b, which also checks the
  literals, startup tables and `.text`. For an executable, the descriptor and its magic are
  written by the driver's entry glue (`META-DRIVER`).
- **Linking.** The linker (`TCB-LINK`) remains trusted.
- **Module selection.** Module-level tree-shaking, which decides which modules form the
  program, is still done by the driver.

### Post-encoding validation (`verify_encoded`)

`crates/beamc-core/src/encode/verify.rs` checks a native build's final `.text` and tables
against the Mach program before the object is written, and fails closed. Each group of Mach
ops is re-emitted by the per-op emitter (or its rewrite rule) and compared byte for byte.
Every relocation, branch, call, stub, StackMap / Pcln row, export, on-load, primitive and
literal entry is checked against the layout the checker walked itself.

- **It is off by default.** `--verify-encoded` or `BEAMC_VERIFY_ENCODED=1` turns it on. The
  object bytes are the same either way, because the checker only reads the output. A default
  build is **not** covered by the encoding guarantee.
- **Condition for turning it on by default** (done in its own PR, with the full cost table):
  on a large corpus, a cold build's 4-thread wall time and CPU time each grow by ≤ 7 %, and
  V1.7b covers the code-cache path.
- With the switch on, the build reuses no cached encoded code or cached object (backend
  code cache, whole-program object, pre-tree-shake object, executable object; it still
  writes them), so every function is encoded and validated; an output with unvalidated code
  is a `verify` error, never a successful build. V1.7b makes cache hits verifiable
  (`R-CACHE-0` in `proofs/README.md`).
- Wasm targets have no encoding validator: `--verify-encoded` with a `wasm32-*` target is an
  error.
- Not validated yet: the reduction-checkpoint table (`REDS-SITE`; V1.7c derives it from the
  verified layout) and the sections the driver repacks into the object after this check
  (`obj_stackmap`, `obj_pcln`, `obj_literals`, `obj_startup`; V1.7d).
- `beamc_core::encode::encode_program` and `assemble_program_with_options` validate
  unconditionally; only the driver has the switch.
- CI gate:
  - `crates/beamc-driver/tests/verify_switch_tests.rs`: with the switch on, every module of
    the repository corpus is accepted on all three native targets, with the same bytes as
    with the switch off;
  - `beamc-verify-check`'s unit test: every text and metadata mutation is rejected.
- The OTP stdlib / full-OTP runs and larger mutation counts use
  `cargo run --release -p beamc-bench --bin beamc-verify-check -- [--each] [--mutations N] <dir>`.
- `scripts/check-verify-extractable.sh` keeps the checker inside the Aeneas subset until it is
  extracted into `proofs/` (V1.7c).

## Corpus Compatibility & Benchmarks

- **OTP 29 & Hex ecosystem corpus**:
  - 100% of OTP 29.1.2 (1,323 / 1,323 `.beam` modules) compiles cleanly across Linux x86-64, Linux AArch64, and macOS AArch64.
  - 100% of the 30-package Erlang/Elixir Hex audit (1,023 / 1,023 modules across `cowlib`, `cowboy`, `ranch`, `jsx`, `ra`, `plug`, etc.) compiles cleanly across all three targets; see [`docs/CORPUS_AUDIT.md`](docs/CORPUS_AUDIT.md) and [`docs/POPULAR_APPS_AUDIT.md`](docs/POPULAR_APPS_AUDIT.md).
- **Compile speed**: Linear `O(N)` scaling with parallel stages and content-addressed caching (`--cache-dir`), achieving cold and warm multi-module compile times competitive with or faster than `go build` on comparable module counts while producing byte-identical `.o` outputs across sequential/parallel and cold/warm builds.
- **Runtime performance**:
  - Matches or beats Go on core compute, binary scanning, tuple/record pipeline, and ping-pong message-passing kernels (`crates/beamc-bench`).
  - All 10 official [Computer Language Benchmarks Game](https://benchmarksgame-team.pages.debian.net/benchmarksgame/) Erlang programs compile into standalone executables, match OTP 29 `erl` stdout byte-for-byte, and outperform OTP 29 BeamAsm across all 10 tasks; see [`docs/CLBG_BENCHMARKS.md`](docs/CLBG_BENCHMARKS.md).

Reproduce benchmarks locally:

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

## License

Copyright (c) 2026 AFK AI, Inc.

Licensed under the [MIT License](LICENSE).
