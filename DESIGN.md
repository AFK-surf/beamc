# `beamc` — Closed-World Formally Verifiable AOT BEAM Compiler Design

## 1. Goals & Hard Constraints
- **Full OTP 29 `.beam` Compatibility**: Compiles standard OTP 29 `.beam` bytecode produced by Erlang (`erlc`), Elixir (`mix`), Gleam (`gleam build`), LFE, and OTP 29 standard libraries (`erts`/`kernel`/`stdlib`/`ssl`/`ssh`/`public_key`/`inets`...).
- **Closed-World Pure AOT**:
  - **No dynamic BEAM code loading** (`code:load_binary/3` returns `{error, dynamic_code_loading_disabled}`, no dual-version hot code upgrade).
  - **No runtime BEAM interpreter and no runtime JIT** (a formal BEAM operational semantics / reference interpreter exists **only** inside Lean 4 as specification in Phase 2).
- **Full Dynamic + Static NIF Support**: Complete OTP 29 `erl_nif` C ABI supporting both dynamic `dlopen` `.so` NIFs (including `rustler_precompiled` `.so`, C/C++ `unifex`/`fine`, Lean C NIFs) and static `.a` NIFs (`enif_alloc_resource`, destructors, `enif_send`, dirty CPU/IO schedulers, `enif_select`).
- **Dual Native Backends**:
  1. Linux x86-64 (ELF64, System V AMD64)
  2. Linux AArch64 (ELF64, AAPCS64)
  3. macOS AArch64 (Mach-O, Darwin AAPCS64)
- **Go-Level Performance + Strict BEAM Soft Real-Time**:
  - Dual ABI (`f_boxed` + unboxed `f_spec_k`), SROA multi-value register returns (`{ok, V}`), process-local escape stack allocation, whole-program FBIP in-place reuse, cross-module inlining, TCO→loop, GVN/LICM/SCCP/BCE/DCE, IRC graph-coloring regalloc.
  - Per-process isolated 2 KB growable native stack + young/old copying GC (zero global STW), 3-instruction dual-stack switch for BIF/NIF calls, deterministic reduction preemption (`r14`/`x27`, `p99 <= 20 us`), precise `StackMap[pc]` covering unboxed workers, EEP-76 priority mailbox & `recv_marker`, dirty CPU/IO schedulers.
- **Verification Scope & Phasing**:
  - Phase 1: Full end-to-end runnable compiler + runtime + Go-level benchmarks (`l4h-sandbox` Gleam + `Cue` Elixir readiness).
  - Phase 2: Extract **`beamc-core` only** via Charon + Aeneas → Lean 4, proving end-to-end semantic preservation, bounded preemption, GC StackMap soundness, and Oracle zero-TCB isolation.
  - `beamc-core` enforces the Aeneas Rust subset from commit 1 (`scripts/check-aeneas-subset.sh`).
- **Stack Safety & SSOT Engineering Invariants**:
  - **No unbounded OS-stack recursion**: All traversals over arbitrary-depth Erlang terms or inputs (`etf`, `cmp`/`eq`, `hash_term`, `copy_term`, `size_of_term`, `display`/`fmt`, `iolist`/`chardata`, ETS match-specs, sub-binary chains) MUST use an explicit heap work-stack (or a proven small constant structural bound such as HAMT `MAX_DEPTH = 12`).
  - **Single Source of Truth (SSOT)**: Exactly one canonical boxed `HDR_*` word layout is shared across compiler literals, GC, BIFs, NIFs, ETS, and ETF; cross-crate ABI tables and structs are locked by compile-time `size_of`/`offset_of!` assertions.

## 2. Crate Architecture & Ownership
- `crates/beamc-core` (`#![no_std]`, `alloc`, `#![forbid(unsafe_code)]`, 0 deps): Verified compiler kernel (V1 `beam` → V2 `ssa` → V3 `opt` → V4 `lower_rt` → V5/V6 `mach` + `regalloc_validate` → V7 `encode/{x86_64,aarch64}`).
- `crates/beamc-oracle` (full `std`, zero-TCB): Whole-program type/shape inference (OTP 29 `Type` chunk as untrusted hint), inlining/SROA/FBIP planner, IRC register allocator producing `Witness`.
- `crates/beamc-driver`: CLI, ELF64 + Mach-O emitters, module-level CAS build cache (for 6,900-module Cue scale), native linker invocation.
- `crates/beamrt`: Soft-RT Rust runtime (`term`, `process`, `gc`, `scheduler`, `mailbox`, `bif`, `port`, `ets`, `dist`, `nif`).
- `crates/beamc-bench`: Cross-language benchmarks (AOT BEAM vs Go vs BeamAsm) & soft-RT tail-latency harness.

## 3. Frozen Binary ABI (`beamc_core::abi`)
See `crates/beamc-core/src/abi.rs` for authoritative bit-level constants:
- **64-bit tagged `Eterm`**:
  - `term & 0x3 == 0x1`: List (cons cell pointer = `term - 1`)
  - `term & 0x3 == 0x2`: Boxed pointer (`ptr = term - 2`; header word `[ptr]` has low 2 bits `0b00`, subtag in bits `[5:2]`)
  - `term & 0xF == 0xF`: 60-bit signed Small Integer (`(term as i64) >> 4`)
  - `term & 0x3F == 0x0B`: Atom (`atom_id = term >> 6`)
  - `term & 0x3F == 0x03`: Local PID (`pid_id = term >> 6`)
  - `term & 0x3F == 0x07`: Local Port (`port_id = term >> 6`)
  - `term == 0x1B`: NIL `[]`
  - `term == 0x13`: `THE_NON_VALUE` (exception / sentinel)
- **Pinned Registers**:
  - x86-64: `r15 = ProcessCtx*`, `r14 = reds_left`, `r13 = heap_top`
  - AArch64: `x28 = ProcessCtx*`, `x27 = reds_left`, `x26 = heap_top` (never touch `x18` on Darwin)
- **`#[repr(C)] ProcessCtx`**: Frozen byte offsets `0x00..0xE8` defined in `abi.rs` and statically asserted in `beamrt::process`.
- **Program descriptor (`beamc_program_desc`)**: fourteen 64-bit words (`beamrt::program::ProgramDesc`). Bit 50 of the magic (`PROGRAM_DESC_FLAG_BIF_FAMILIES`) adds a fifteenth word: the address of `beamc_bif_families` (`u64 count`, then that many addresses of `beamrt::bif::BifFamily` statics).

## 4. BIF and NIF families (`beamc_core::abi_names::bif_family`)

A standalone program lists the families it can reach in `beamc_bif_families`. The driver selects the `re`, `ets`, and `prim_file` BIF families by module atom and uses the same rule for the preloaded NIF descriptors for `prim_file`, `prim_buffer`, and `zlib`. The atom set includes `LitT` literals and the `Attr` and `CInf` reflection data. Startup registers the selected BIFs and installs the selected preloaded NIFs for modules present in the compiled program. Linker section GC can discard the unselected families. The BIF index resolves their direct-call slots, and runtime reflection reports the linked modules.

The driver retains every family when the program contains an atom source or supplies native link inputs. In addition to atom creation, ETF decoding, distribution, `load_nif`, and `erts_debug:dist_ext_to_term/2`, this includes `list_to_existing_atom` and `binary_to_existing_atom`. These conversions can retrieve a name already interned by the runtime registry, including `load_nif` itself. Programs that reach a preloaded NIF or require full family retention also link the `erlang:load_nif/2` family and export the full 180-symbol `enif_*` C API.

The runtime rejects descriptors whose family table predates bit 50. The `erts_debug` family is selected by module name. Trace and distribution control BIFs share core modules and select their families by function name. Rust embedders without a program descriptor can call `beamrt::bif::link_all_bif_families()` or enable the opt-in `beamrt/all-bif-families` feature.
