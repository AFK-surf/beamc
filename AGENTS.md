# AGENTS.md — `AFK-surf/beamc` Engineering & Verification Rules

## 1. Non-Negotiable Architecture Invariants
1. **Pure Closed-World AOT — ZERO Runtime Interpreter / ZERO JIT**:
   - Never add a BEAM bytecode interpreter or runtime JIT anywhere in `beamc-core`, `beamc-driver`, or `beamrt`.
   - Dynamic BEAM code loading (`code:load_binary/3`, hot code upgrade) is explicitly out of scope and returns `{error, dynamic_code_loading_disabled}`.
   - Native targets MUST support dynamic `dlopen` NIFs and static NIFs with the OTP 29 `erl_nif` C ABI. The Wasm targets do not support dynamic `.so` loading and MUST support static `.o` and `.a` NIFs built with `-DSTATIC_ERLANG_NIF` and the `erl_nif` C ABI.
2. **Targets**:
   - Linux x86-64 (ELF64, System V AMD64)
   - Linux AArch64 (ELF64, AAPCS64)
   - macOS AArch64 (Mach-O, Darwin AAPCS64)
   - OpenBSD x86-64 (ELF64, System V AMD64)
   - OpenBSD AArch64 (ELF64, AAPCS64)
   - WebAssembly 32-bit WASI (`wasm32-wasip1`)
   - WebAssembly 32-bit bare reactor (`wasm32-unknown-unknown`)
3. **Aeneas-Extractable `beamc-core` Discipline (Enforced from Day 1!)**:
   - `crates/beamc-core` is `#![no_std]` + `extern crate alloc` + `#![forbid(unsafe_code)]` with **ZERO external crate dependencies**.
   - Even though Lean 4 proof writing starts in Phase 2, **`beamc-core` MUST pass `scripts/check-aeneas-subset.sh` on every PR**:
     - Use flat index-addressed `Vec<T>` arenas (`FuncId(u32)`, `BlockId(u32)`, `ValId(u32)`).
     - Use sorted `Vec` + binary search instead of `HashMap`/`BTreeMap` (not in `no_std` core/alloc anyway, and never add `BTreeMap`!).
     - Avoid `Vec::pop`, `Vec::truncate`, `Vec::remove`, `Vec::swap_remove`, `Vec::drain` inside `beamc-core` (use index cursors or `Vec::resize` per Aeneas stdlib coverage).
     - No labeled outer-loop breaks (`break 'label` / `continue 'label`) and no `return` from inside nested loops.
     - No closures / `Fn` / `FnMut` callback parameters in public or core pass functions (use explicit enums/state structs).
     - No `f32`/`f64` arithmetic in `beamc-core` (represent IEEE-754 float constants strictly as `u64` bit patterns).
     - No `if c { false } else { !y }` negated-bool branch returns (use literal `true`/`false` to avoid Aeneas `Prop` extraction bugs).
     - No `let x = if … { if … { true } else { f(…) } } else if … { g(…) } else { … };` (a `let` of an `if` / `else if` chain whose branches call functions): Aeneas's `simplify_let_branching` crashes on it. Put the rule in a helper that returns from each branch.
4. **Oracle Zero-TCB Isolation**:
   - `beamc-oracle` may freely use `std`, `HashMap`, parallelism, heuristics, and OTP 29 `Type` chunk hints.
   - `beamc-core` MUST NEVER trust any oracle witness or `.beam` `Type` chunk without O(N) verification; invalid witnesses MUST cleanly fall back or return `CompileError`, never miscompile.
5. **Strict BEAM Soft Real-Time**:
   - Every CFG cycle in compiled code MUST decrement `reds_left` (`r14` on x86-64, `x27` on AArch64) and branch to `beamrt_yield` when `<= 0`.
   - Check a positive reduction charge at every V4 function entry after rewriting and at whole-program assembly. This includes targets of indirect calls, tail calls and BIF re-entry. Only bounded call-free paths may bypass the charge in native code. In ordinary images charge nested `apply` and suspend on explicit `erlang:yield/0`.
   - In non-certified images normal and exceptional native returns MUST bound uninterrupted unwinding. Preserve return marks across tail calls and expose original PCs to all stack walkers. Save all ABI results before suspending and defer moving GC until the caller has consumed them. Discard marks with the stack. Certified images MUST keep the physical stack unchanged and cannot suspend at RET or while unwrapping apply.
   - Per-process isolated heaps + per-process generational copying GC driven by `StackMap[pc]` (zero global STW).
   - WebAssembly charges `ProcessCtx.reds_left`. Scheme S uses stackless CPS and per-process stack chunks in linear memory. A single scheduler drives bounded slices through `step`.
   - Bound ordinary and exceptional Wasm returns with typed continuation marks. Keep unmarked returns unchanged. Skip chunk links and preserve the caller across tail calls. Map all saved term and raw heap results for moving GC, including while a return is suspended.
   - Native dual-stack execution: BEAM code runs on tiny growable per-process stacks (initial 2 KB); runtime BIF/NIF calls switch to the per-scheduler OS stack.
6. **No Unbounded OS-Stack Recursion (Hard Rule Across All Crates)**:
   - **NEVER** recurse on the OS call stack over arbitrary-depth runtime terms (lists, left-nested cons spines, tuples, maps, iolists/chardata, sub-binary chains, match-specs, ETF streams) or untrusted compiler inputs.
   - All general term traversals in `beamrt` (`copy_term`, `size_of_term`, `cmp`/`eq`, `hash_term`, `etf::{encode,decode}`, `display`/`fmt`, `iolist`/`chardata`/bitlist walkers, ETS match-spec compile/match/eval, `binary::parts`) MUST be **iterative using an explicit heap work-stack (`Vec<...>`)**, or strictly bounded by a small compile-time structural depth invariant (e.g., HAMT `MAX_DEPTH = 12`). Tail-only loops that still recurse on list heads or tuple elements are NOT sufficient.
   - Recursive parsers/decoders in `beamc-core` (e.g., `beam::etf`) MUST enforce an explicit compile-time depth cap (`MAX_ETF_DEPTH`) and return `Err`, never stack-overflow.
7. **Single Source of Truth (SSOT) for Term Layouts & Cross-Crate Contracts**:
   - Every boxed `HDR_*` layout has **one** canonical definition in `beamrt` (`term.rs` / `heap.rs` / `map.rs` / `binary.rs` / `record.rs`) shared across GC, NIF, ETS, ETF, and BIFs. NEVER introduce a parallel boxed layout, duplicate off-heap binary struct, or tag-guessing heuristic between compiler literals and runtime terms.
   - Cross-crate ABI constants, well-known atom names, linker symbol names, and shared binary-table structs MUST have a single authoritative source locked by compile-time `size_of`/`offset_of!` assertions.

## 2. Frozen Cross-Crate Contracts
Do NOT change frozen ABI layouts in `crates/beamc-core/src/abi.rs` or `crates/beamrt/src/term.rs` without Architect (Neon) approval!
All tracks share:
- `beamc_core::abi` — 64-bit tagged `Eterm` bit layout, `ProcessCtx` field offsets, pinned registers, runtime helper symbol names, `StackMap` / `Pcln` / `ExportTable` / `RecordTable` binary layouts.
- `beamc_core::beam` — OTP 29 `BeamModule` / `BeamProgram` AST.
- `beamc_core::ssa` — `CoreSSA` IR.
- `beamc_core::witness` — Oracle witness structs.

## 3. Fast-Check & PR Workflow
- Every track works on its own dedicated branch (`feat/<track>-<topic>`), NEVER force-pushing `main`.
- Fast inner-loop check (10–20s):
  ```sh
  cargo test -p <your-crate> <specific_test>
  bash scripts/check-aeneas-subset.sh
  ```
- Changing extracted `beamc-core` code: before a slice re-extraction (30+ minutes), run
  `python3 scripts/aeneas-probe.py` (needs `proofs/scripts/setup-aeneas.sh`). It runs Charon + Aeneas on only
  the functions changed since `origin/main`, every other function opaque, and reports translation errors
  such as `Could not match the contexts` in seconds to minutes. It runs the full Lean translation, so
  internal errors of Aeneas's pure micro-passes (e.g. `simplify_let_branching`) appear too;
  `--borrow-check` is the faster check that misses those.
- Before requesting Neon review:
  ```sh
  cargo check --workspace --all-targets
  cargo test --workspace
  cargo clippy --workspace --all-targets -- -D warnings
  bash scripts/check-aeneas-subset.sh
  ```
- Report conclusions and evidence separately (`file:line`, exact command output, test names).
