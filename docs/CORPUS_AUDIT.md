# Real-corpus compilation audit (Track 6C)

Full merged pipeline on real production `.beam` files: V1 `beam::decode_module` → V2
`ssa::lift_program` → `beamc_oracle::analyze_program_for` → V3 `opt::optimize_program_with_stats`
→ V4 `lower_rt::lower_program` → V5/V6 `mach::select_and_validate` → V7 `encode::encode_program`
→ `beamc_driver::write_object` + structural re-parse, for **all three targets** (Linux x86-64
ELF64, Linux AArch64 ELF64, macOS AArch64 Mach-O). A unit "passes" only if every stage succeeds
on every target.

- Compiler: `main` @ `74f288e` (Milestone 1, all 5 tracks merged).
- Host: `pvg-office-2`, AMD Ryzen 7 PRO 8845HS (16 hw threads, 13 GB), shared machine with
  load average 5–12 during the runs; release build, 8 worker threads.
- OTP: 29.1.2 (`erts-17.1.1`, all 1,323 `.beam` under `lib/`).
- `l4h-sandbox` @ `d399a9c` (2026-11-30): `gleam export erlang-shipment` of `control/` with
  Gleam 1.19 — 305 `.beam` (72 `sbx_cp` modules incl. its 14 Erlang FFI `sbx_*.erl`, plus the
  Gleam/Erlang dependency closure: `gleam_stdlib`, `gleam_otp`, `gleam_erlang`, `mist`, `wisp`,
  `glisten`, `pog`, `pgo`, `epgsql`, `pg_types`, `opentelemetry_api`, …).
- `beamc_bench.erl` compiled by OTP 29 `erlc`.
- `Cue` (Elixir) was not compiled here (no Elixir toolchain on the host); §5 projects it.

Reproduce (writes `target/beamc-corpus/corpus-*.{md,json}` and `coverage.md`):

```sh
cargo run -p beamc-bench --release --bin beamc-corpus -- --otp \
    --dir l4h=<shipment dir> --dir bench=<dir with beamc_bench.beam> --threads 8
cargo run -p beamc-bench --release --bin beamc-corpus -- \
    --scale <otp>/lib/stdlib-8.1.1/ebin --scale-steps 10,20,40,80,160 --out target/beamc-corpus/scale
cargo test -p beamc-driver --test corpus_tests -- --nocapture          # CI-safe subset
BEAMC_CORPUS_DIRS=<shipment dir> cargo test -p beamc-driver --test corpus_tests extra_corpus
cargo test -p beamc-driver --test corpus_tests -- --ignored otp29_full_tree
```

Units are compiled **one module per unit** (open world: calls to other modules become
`CallApply` and are resolved by `beamrt` at run time). The closed-world (whole-program) mode is
measured separately in §4.

## 1. Stage funnel

| stage | OTP 29.1.2 (1,323) | l4h-sandbox shipment (305) | `beamc_bench.erl` (1) |
|---|---|---|---|
| V1 decode | 1,323 (100.0%) | 305 (100.0%) | 1 (100%) |
| V2 lift (+ `verify_function`) | 1,323 (100.0%) | 305 (100.0%) | 1 (100%) |
| oracle (`analyze_program_for`) | 1,322 (99.9%) | 304 (99.7%) | 1 (100%) |
| V3 optimize | 1,322 (99.9%) | 304 (99.7%) | 1 (100%) |
| V4 `lower_rt` | 1,322 (99.9%) | 304 (99.7%) | 1 (100%) |
| V5/V6 select + regalloc validation | 1,294 (97.8%) | 274 (89.8%) | 1 (100%) |
| V7 encode | 1,294 (97.8%) | 274 (89.8%) | 1 (100%) |
| ELF64 / Mach-O object + re-parse | **1,294 (97.8%)** | **274 (89.8%)** | **1 (100%)** |

Per-application OTP results with failures: stdlib 88/98, kernel 99/104, ssl 72/78, ssh 40/43,
common_test 48/49, debugger 23/24, diameter 46/47, et 5/6, snmp 89/90; every other application
(incl. compiler 59/59, erts 22/22) 100%.

V3 optimizer post-validation **fell back to its input** (whole result discarded) on 23 OTP units
(`asn1ct_imm`, `beam_core_to_ssa`, `beam_dict`, `beam_ssa_codegen`, `cerl_trees`, `sys_core_fold`,
`sys_coverage`, `v3_core`, `dialyzer_codeserver`, `megaco_per_media_gateway_control_v2/v3`,
`observer_perf_wx`, `yecc`, `erl_eval`, `erl_expand_records`, `erl_parse`, `erl_tar`, `qlc`, `rand`,
`zip`, `xmerl_sax_old_dom`, `xmerl_sax_simple_dom`, `xmerl_xsd`) and on 1 l4h unit. These still
compile (unoptimized), so they count as passing.

### Register allocation (V5/V6)

| corpus | target | IRC witness accepted | baseline, no witness | baseline after rejected witness |
|---|---|---|---|---|
| OTP | linux-x86_64 | 92,440 (92.4%) | 0 | 7,621 (7.6%) |
| OTP | linux-aarch64 | 92,439 (92.4%) | 0 | 7,622 (7.6%) |
| OTP | macos-aarch64 | 92,439 (92.4%) | 0 | 7,622 (7.6%) |
| l4h | all three | 4,295 (77.9%) | 0 | 1,215 (22.1%) |
| bench | all three | 46 (90.2%) | 0 | 5 (9.8%) |

Rejection reasons (re-running `mach::validate_regalloc` on each rejected witness, x86-64):

| reason | OTP functions (units) | l4h functions (units) |
|---|---|---|
| `regalloc witness: interference or safepoint-root violation` | 7,459 (756) | 1,181 (108) |
| `regalloc witness: FPR location Reg(N..N) is not supported (FN values live in GPRs)` | 162 (62) | 34 (12) |

Every rejection falls back to the built-in linear scan, so no miscompile — but 1 function in 13
(OTP) / 1 in 5 (l4h, Gleam-heavy) loses IRC quality.

### Output size and time

| corpus | input | lifted functions | .text x86-64 / a64 | objects x86-64 / a64 ELF / Mach-O | wall (8 thr) | CPU | CPU/module mean |
|---|---|---|---|---|---|---|---|
| OTP | 51.7 MB | 102,699 | 105.59 / 109.60 MB | 225.22 / 231.90 / 204.33 MB | 15.55 s | 113.8 s | 86.0 ms (median 30.0 ms) |
| l4h | 3.9 MB | 8,133 | 5.65 / 6.01 MB | 13.03 / 13.68 / 12.06 MB | 1.43 s | 8.72 s | 28.6 ms |
| bench | 9 KB | 46 | 0.05 / 0.06 MB | 0.12 / 0.12 / 0.11 MB | 0.03 s | 0.03 s | 30 ms |

The same OTP run earlier under lower load took 10.23 s wall / 74.7 s CPU (56.4 ms/module) with
identical pass/fail results; both are reported because the host is shared.

CPU split (OTP): oracle **46.1%** (it runs the V3 optimizer internally to allocate registers on
its output), V3 optimize 28.1%, select+regalloc 8.8%, `lower_rt` 6.5%, object writing 3.1%, lift
1.9%, encode 1.9%, decode 0.5%. **74% of compile time is the optimizer running twice**; caching
the oracle's optimized program (or having the core return it) halves that.

Slowest OTP modules (all three targets): `unicode_util` 4.2 s (72 functions — huge literal
tables), `megaco_text_parser_v2/v3` 1.8 s, `megaco_per_media_gateway_control_v1/v2/v3` 1.6–1.8 s,
`erl_types` 1.3 s.

## 2. Failure groups (every failure, nothing omitted)

| # | stage | error | OTP units | l4h units | site |
|---|---|---|---|---|---|
| F1 | V5/V6 select (x86-64 first) | `[mach] dynamic call arity exceeds the x register file` | 26 | 28 | `crates/beamc-core/src/mach.rs:2640` (`store_xargs`) |
| F2 | V5/V6 select | `[mach] MakeFun arity mismatch` | 2 | 2 | `crates/beamc-core/src/mach.rs:2787` (`sel_make_fun`) |
| F3 | oracle (in core V3) | `panic: index out of bounds: the len is 6 but the index is 6` | 1 | 1 | `crates/beamc-core/src/opt/sroa.rs:310` |

- **F1** units — OTP: `ct_run`, `diameter_codec`, `et_wx_viewer`, `inet_dns`, `logger_olp`,
  `logger_std_h`, `raw_file_io_delayed`, `raw_file_io_inflate`, `snmpm_server`, `ssh_message`,
  `ssh_options`, `ssh_transport`, `dtls_handshake`, `ssl_gen_statem`, `ssl_handshake`,
  `tls_gen_connection`, `tls_handshake_1_3`, `tls_server_connection_1_3`, `base64`, `binary`,
  `dets_v9`, `gen_fsm`, `gen_server`, `gen_statem`, `io_ansi`, `zip`. l4h: `gleam@erlang@process`,
  `gleam@list`, `gramps@websocket`, `mist`, `mist@internal@{clock,http,http2@frame,http2@handler,
  http2@stream,websocket}`, `pgo_pool`, `pog`, `pog_ffi`, `sbx@actions@pools`, `sbx@nfs`,
  `sbx@nodes`, `sbx@persist`, `sbx@sandboxes`, `sbx@ssh_auth`, `sbx@wallet`, `sbx@web`,
  `sbx@web_api`, `sbx_ffi`, `sbx_persist_ffi`, `sbx_ssh`, `wisp`, `wisp@simulate`,
  `wisp@wisp_mist`.
  Root cause: every runtime-dispatched instruction passes its operands through
  `ctx.x_regs[0..16]` (`abi::CTX_X_REG_COUNT = 16`, frozen ABI), but BEAM allows up to 255. The
  instructions over the limit (lifted SSA):

  | instruction | OTP count (units) | l4h count (units) |
  |---|---|---|
  | `Prim::MapPutAssoc` (map literal / update with ≥ 8 keys: 2·N+1 operands) | 19 (15) | 80 (27) |
  | `Prim::BsCreateBin` (binary construction with ≥ 9 segments) | 13 (9) | 1 (1) |
  | `Prim::UpdateRecord` | 2 (2) | 0 |
  | `MakeFun` free variables > 16 | 0 | 73 (6) |
  | `MakeFun` callee arity > 16 (→ F2) | 30 (2) | 84 (6) |

  Gleam record/constructor maps and `gen_server`/`gen_statem` state maps hit `MapPutAssoc` most.
- **F2** units: OTP `dbg_ieval`, `erl_eval`; l4h `sbx@config`, `sbx@sandbox_requests` (closures
  over > 16 values; `erl_eval` builds funs of arity up to 20).
- **F3** units: OTP `qlc_pt`, l4h `epgsql_fdatetime`. Root cause: `sroa::rewrite_calls` records
  `(block, instr)` indices of every eligible `CallDirect` up front, then drops the `TupleGet`s of
  each rewritten site, which shifts the indices of later sites in the same block; the next site's
  stale index runs past the end (panic) — or, when still in range, silently skips the call while
  still forwarding its `TupleGet`s to values that are never defined (caught only by the
  post-validation fallback). This is a panic inside `beamc-core` (TCB), reached through the
  oracle's internal `optimize_program` call and again in V3. It also aborts every closed-world
  build that contains one of these modules (§4).

No failures in decode, lift, `lower_rt`, encode or object emission on any target.

## 3. BIF / `PrimOp` / runtime-symbol coverage

Full matrix: `target/beamc-corpus/coverage.md` (generated by `beamc-corpus`; 459 rows). Summary
over all 1,629 units:

- **BIFs called** (`CallBif`/`TailCallBif` after lifting, i.e. `erlang:is_builtin/3` MFAs):
  459 distinct; **155 (33.8%) registered in `beamrt::bif::BIFS`** (189 entries); 11,327 of
  17,166 (unit, BIF) pairs (66.0%) resolve. **0 units** have every BIF implemented, because:
- `erlang:get_module_info/1,2` (every module's `module_info/0,1`) is missing — 1,629/1,629 units.

| corpus | distinct BIFs | in beamrt | missing (top, by #units) |
|---|---|---|---|
| OTP | 455 | 153 | `get_module_info/1,2` (1,323), `erlang:raise/3` (208), `ets:insert/2` (129), `ets:lookup/2` (106), `ets:new/2` (103), `erlang:apply/3` (101), `ets:delete/2` (69), `ets:delete/1` (61), `erlang:error/2` (61), `erlang:system_info/1` (59), `binary_to_term/1` (53), `term_to_binary/1` (42), `erlang:apply/2` (41), `ets:lookup_element/3` (39), `erlang:nif_error/1` (39), `os:getenv/1` (38), `re:run/3` (36), `unicode:characters_to_list/2` (35), `group_leader/0` (33), `ets:match_object/2`, `ets:select/2` (32) |
| l4h | 165 | 103 | `get_module_info/1,2` (305), `binary:split/3` (14), `os:getenv/1` (8), `binary:split/2` (8), `ets:insert/2` (8), `ets:new/2` (8), `persistent_term:put/2` (7), `ets:lookup/2` (7), `list_to_bitstring/1` (6), `math:floor/1` (5), `binary:part/3` (5), `binary:match/2` (5), `persistent_term:get/2` (5), `binary:encode_unsigned/1` (4), `ets:delete/2` (4), `math:pow/2` (3), `ets:info/1` (3), `binary_to_term/1` (3), `unicode:characters_to_{list,binary}/2` (2), `math:exp/1` (2), `decode_packet/3` (2), `ets:lookup_element/3` (2), `persistent_term:get/1` (2), `re:run/3` (2), … 62 in total |
| bench | 15 | 11 | `get_module_info/1,2`, `erlang:system_info/1`, `binary:copy/2` |

Note: `beamrt` already contains the ETS engine (`ets.rs`, `ets/pterm.rs` for `persistent_term`,
atomics, counters) but none of it is registered in `bif::BIFS`, so compiled code cannot reach it.
`erlang:apply/2,3` arrive as `CallBif` (they are BIFs in OTP) and miss the registry, although
`beamrt_apply_mfa` exists.

**Calls leaving a unit** (`CallApply` with constant `M:F/A`, 9,988 distinct): top
`lists:reverse/1` (494 units), `lists:map/2` (355), `io_lib:format/2` (339), `lists:foldl/3`
(269), `lists:flatten/1` (254), `wxe_util:*` (217), `unicode:characters_to_binary/1` (181),
`proplists:get_value/2,3`, `lists:sort/1`, `io:format/2` (150), … These need either the callee
module in the closed world or a `beamrt` BIF-registry fallback (the apply resolver already falls
back to `bif::lookup`, so e.g. `erlang:spawn/1`, a plain Erlang function in OTP, resolves).

**`PrimOp`s** (lifted occurrences; the "via `beamrt_prim`" column is what V5 selects as
`call beamrt_prim(ctx, desc, nargs)`): inline-only — `Cmp` (87,384), `IsTaggedTuple` (39,668),
`TestArity` (21,848); mostly inline — `TypeTest` (115,582; 3,798 runtime); everything else is
runtime-dispatched: `BsGet` 8,554, `UpdateRecord` 9,560, `BsEnsureAtLeast` 8,195, `BsGetTail`
6,087, `BsEnsureExactly` 5,007, `BsSetPosition` 4,312, `BsStartMatch` 3,785, `GetException`
3,806, `BsCreateBin` 3,746, `MapGetElements` 3,245, `BsEqual` 3,043, `BsGetPosition` 2,652,
`MapPutAssoc` 2,147, `ReRaise` 2,110, `CatchValue` 1,765, `BsSkip` 1,260, `RecvNext` 866,
`BuildStacktrace`, `RecvMarker*`, `Raise`, `FloatArith`, `RecvTimeout`, `FloatFromTerm`,
`BsMatchString`, `FloatBox`, `IsFunctionArity`, `MapPutExact`, `NifStart` (300), `CheckTimeout`,
`HasMapFields`, `FloatUnbox`, `BsInitWritable`, `RawRaise`.

**Runtime symbols** referenced by the emitted objects vs. `nm -g --defined-only
target/release/libbeamrt.a`: all present (`beamrt_apply_{fun,mfa}`, `beamrt_bif_{add,sub,mul,cmp}`,
`beamrt_gc_alloc`, `beamrt_grow_stack`, `beamrt_make_fun`, `beamrt_raise`,
`beamrt_recv_{peek,remove,wait}`, `beamrt_send`, `beamrt_yield`) **except `beamrt_prim`**,
referenced by 1,103 of 1,629 units (every binary match, map update, record update, try/catch,
selective receive). Linking `beamc_bench` (+ `lists`) into an executable today fails with
`undefined reference to 'main'` and `undefined reference to 'beamrt_prim'` (see §6).

## 4. Whole-program (closed-world) scaling

The design target is closed-world compilation. Measured with `beamc-corpus --scale` on growing
name-sorted prefixes of OTP `stdlib` (single thread; oracle = `plan_program`, i.e. without the
regalloc pass):

| modules | lifted functions | lift | oracle plan | V3 optimize | V3 fell back | result |
|---|---|---|---|---|---|---|
| 10 | 911 | 24 ms | 0.32 s | 0.54 s | no | ok |
| 20 | 1,739 | 33 ms | 0.98 s | 1.46 s | no | ok |
| 40 | 4,648 | 98 ms | 12.63 s | 9.41 s | **yes** | ok |
| 80 | 8,524 | 131 ms | 33.85 s | 26.82 s | – | F3 panic (`qlc_pt`) |
| 98 (all) | 10,370 | 214 ms | 112.95 s | 32.69 s | – | F3 panic (`qlc_pt`) |

and `--otp-closed-world stdlib,kernel,compiler` (21,047 lifted functions): **390.3 s in the
oracle**, then the F3 `sroa` panic (`qlc_pt` is in `stdlib`); nothing after the oracle ran.

Oracle planning and the V3 optimizer are both super-linear in the number of functions
(1,739 → 10,370 functions, ×6.0: oracle planning ×115, i.e. ≈ F^2.6; V3 ×22, ≈ F^1.7 even
while it was panicking/falling back; 21 k functions: 390 s), and the optimizer's post-validation gives up
(`fell_back = true`, the whole optimization discarded) once the program has more than a few
thousand functions.

## 5. Cue projection (6,900 modules)

Assumptions: Cue modules have the OTP mean of 78 lifted functions/module (≈ 538 k functions) and
the measured per-module CPU (28.6 ms l4h … 86.0 ms OTP under load; 56.4 ms OTP lightly loaded).

| mode | cold | incremental (1 module changed) |
|---|---|---|
| per-module (as measured here), 8 threads | 6,900 × 28.6–86.0 ms = 197–593 CPU-s → **≈ 25–75 s** wall | ≈ 30–90 ms for the module **if** objects were cached per module; today `beamc --cache-dir` keys the CAS on the whole program (`program_key` over all modules), so any change recompiles everything |
| closed world (current oracle + V3) | (538 k / 21 k)² × 390 s ≈ **2.6 × 10⁵ s (≈ 70 h)** for the oracle alone with an optimistic F² (the measured exponent is ≈ 2.6), single-threaded; infeasible | same as cold (whole-program witness) |

Closed-world Cue therefore needs modular (per-SCC / per-module summary) analysis in the oracle
and the optimizer, plus per-module object caching, before the 6,900-module target is realistic.

## 6. `beamc-bench` status

- `beamc_bench.erl` now only depends on BIFs plus `lists` (seq/foldl/nth/sort/last) and prints
  with `erlang:display_string/2` (no `io`, `io_lib`, `timer`), so a closed world of
  `beamc_bench` + `lists` is enough; its entry is `beamc_bench:main/1` with argv as strings —
  the contract of `beamrt_entry_main`.
- `cargo run -p beamc-bench --release -- --beamc-compile` builds `beamc` and `libbeamrt.a` on
  demand, compiles `beamc_bench.beam` + `lists.beam` with `beamc --emit exe --cache-dir`, and runs
  the result like the Go and BeamAsm binaries; `--beamc-exe PATH` runs a prebuilt one. A failed
  beamc build is reported per kernel while Go and BeamAsm still run.
- Run on this host (`--repeat 1 --beamc-compile`): Go and BeamAsm ran all six kernels with equal
  checksums; beamc compiled both modules (391,189 bytes `.text`, 2,476 stack maps) and failed to
  link: no `main` (the driver does not emit a `main` → `beamrt_entry_main` shim yet) and
  `beamrt_prim` undefined. `git status` was unchanged; all outputs went to `target/beamc-bench/`
  (`--out` inside the source tree, outside `target/`, is refused).

## 7. Prioritized checklist to 100% l4h-sandbox and Cue

1. **Runtime `beamrt_prim` dispatcher** (Track 6A): decode `beamc_prim_table` descriptors and
   implement every runtime-dispatched `PrimOp` above (binary matching/construction, map
   put/get, record update, exceptions, receive markers, floats). Blocks every non-trivial module
   (1,103/1,629) at link time.
2. **Executable entry** (Track 6A): emit `main` → `beamrt_entry_main(argc, argv, <entry
   module>:main/1 x-entry)` (`--entry M` flag), so `beamc-bench --beamc-compile` runs end to end.
3. **F1/F2: more than 16 x-register operands** (core V5/V6, ABI owner approval): pass long
   operand lists through a spill area (heap/stack block pointer in `x_regs[0]`) or split
   `MapPutAssoc`/`BsCreateBin` into ≤ 16-operand chunks in `lower_rt`; raise the `MakeFun` limit
   the same way. Fixes 26 OTP (incl. `gen_server`, `gen_statem`, `binary`, `base64`) and 30 l4h
   modules (incl. `gleam@list`, `gleam@erlang@process`, `mist`, `wisp`, `pog`).
4. **F3 `sroa::rewrite_calls` stale indices** (core V3): find the call by its `dsts == [t]`
   instead of a stored index (or process sites from the end of each block); panics in the TCB must
   become `CompileError`/fallback. Fixes `qlc_pt`, `epgsql_fdatetime` and every closed world
   containing them.
5. **BIF registry** (Track 6A): register `erlang:get_module_info/1,2` (or lower `module_info`
   statically), `erlang:apply/2,3`, `erlang:raise/3`, `error/2,3`, the existing ETS /
   `persistent_term` engine (`ets:new/insert/lookup/delete/lookup_element/info/select/match*`,
   `persistent_term:get/put`), `binary:*` (split, match, part, copy, encode/decode_unsigned),
   `os:getenv/putenv/unsetenv`, `math:*`, `unicode:characters_to_{list,binary}/2`,
   `term_to_binary`/`binary_to_term`, `system_info/1`, `re:run/compile` — this is the full l4h
   list (62 missing) and the top of the OTP list (302 missing).
6. **Regalloc witness acceptance** (Track 6B oracle): 7.6% (OTP) / 22.1% (l4h) of functions fall
   back to linear scan, 96% of them for "interference or safepoint-root violation"; also stop
   emitting FPR locations until the validator supports them.
7. **Compile time** (Track 6B + core): avoid running V3 twice (oracle + core); make oracle
   planning and V3 modular so closed-world cost is ~linear; investigate the V3 `fell_back` on 23
   OTP units and on every closed world above a few thousand functions; key the CAS per module.
8. **Closed-world inputs**: Cue (Elixir) needs the Elixir stdlib + Cue `.beam` set; the audit
   tool takes it unchanged (`--dir cue=_build/prod/lib`, `--group`), to be run on a host with
   the Elixir toolchain.
