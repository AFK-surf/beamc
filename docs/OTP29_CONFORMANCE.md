# Erlang/OTP 29.1.2 Official Test Suite Conformance

This report tracks end-to-end semantic conformance of `AFK-surf/beamc` against unmodified upstream Erlang/OTP `OTP-29.1.2` (`d199a49a01a2079afb6f2c5c9ae047cd4555e68d`, `erts-17.1.1`) Common Test suites.

## 1. Methodology & Harness Architecture

- **Compiler baseline**: `AFK-surf/beamc` `c19ba2e5` (Linux x86-64, debug build with assertions and overflow checks enabled).
- **Zero-modification upstream corpus**: `tools/otp_suites/run_otp_suites.py` sparse-checks out `OTP-29.1.2` (`d199a49a01a2079afb6f2c5c9ae047cd4555e68d`) outside git (`~/.cache/beamc-otp-tests/OTP-29.1.2`) and verifies `HEAD` and clean tracked status before every run.
- **Dual-engine parity**: each suite and its local OTP test helpers are compiled once by stock OTP 29.1.2 `erlc`. The exact same `.beam` files are executed by the identical serial CT subset runner (`tools/otp_suites/beamc_ct_runner.erl`, `ct.erl`, `test_server.erl`) on:
  1. Stock OTP 29.1.2 `erl` (`+S 2:2 +SDcpu 1 +SDio 1`), and
  2. A standalone native executable compiled and linked by `beamc --emit exe --entry beamc_ct_runner:main/1`.
- **Standalone closed-world boundary**:
  - `tools/otp_suites/beamc_ct_inventory.erl` omits OTP's `kernel` boot tree (`application`, `application_controller`, `code`, `peer`, `logger`, `user`, `user_drv`, ...).
  - `tools/otp_suites/native_adapters/application.erl` (compiled **only** for `beamc`, never on stock OTP's code path) returns `{error, {closed_world, App}}` for `application:start/1,2` and `ok` for `application:stop/1`. Four emulator suites (`tuple_SUITE`, `map_SUITE`, `binary_SUITE`, `process_SUITE`, 243 cases total) opportunistically call `application:start(sasl)` and `application:start(os_mon)` in `init_per_suite` and explicitly tolerate non-`ok` returns.
  - `test_server:start_peer/*` throws `{beamc_ct_closed_world, otp_peer}` (counted as `SKIP_CLOSED_WORLD` on both engines). Three additional cases that dynamically compile/load/purge BEAM modules at runtime are listed in `tools/otp_suites/closed_world.json`.
  - **Opt-in `erts_debug` init probe (`--erts-debug-init-shim`, disabled by default)**: `timer_bif_SUITE` (23), `persistent_term_SUITE` (22), and `ets_SUITE` (162) call `erts_debug:set_internal_state(available_internal_state, true)` in `init_per_suite`. Strict mode (default) leaves `erts_debug` unstubbed and reports all 207 cases as `FAIL` (`undef`). The opt-in probe stubs only the two `init_per_suite` hook clauses so real test bodies can be measured separately (§3).
- **Fault isolation**: `run_otp_suites.py` enforces a 20 s per-case Erlang timetrap, a 35 s unpreempted native stall watchdog, and a 240 s per-suite wall cap. After any fatal native crash (`SIGABRT`/`SIGSEGV`) or stall, a fresh native process automatically resumes only the unreported cases so downstream tests are never hidden as `NOT_RUN`.

### Reproducing

```sh
# 1. Fast harness integrity + single-case dual-engine smoke test (requires OTP cache or BEAMC_OTP_SUITES=1)
cargo test -p beamc-driver --test otp_suites_tests

# 2. Re-run specific suites (supports comma-separated --suites or repeatable --suite)
python3 tools/otp_suites/run_otp_suites.py \
  --download --suites map,tuple,bs_construct,fun \
  --output /tmp/otp29-subset --jobs 2

# 3. Full Layer 1 (33 suites), Layer 2 (14 suites), or both (--layer all)
python3 tools/otp_suites/run_otp_suites.py --download --layer 1 --output /tmp/otp29-l1 --jobs 2
python3 tools/otp_suites/run_otp_suites.py --download --layer all --output /tmp/otp29-all --jobs 2

# 4. Opt-in erts_debug init probe for timer_bif / persistent_term / ets
python3 tools/otp_suites/run_otp_suites.py \
  --suites timer_bif,persistent_term,ets --erts-debug-init-shim \
  --output /tmp/otp29-erts-debug-probe

# 5. Regenerate the live 556-BIF registry matrix against a run's results.json
BEAMC_OTP_BIF_MATRIX=1 cargo test -p beamc-driver --test otp_suites_tests otp29_bif_registry -- --nocapture > /tmp/bifs.txt
python3 tools/otp_suites/bif_matrix.py /tmp/bifs.txt /tmp/otp29-l1/results.json /tmp/bif_matrix.tsv
```

## 2. Layer 1 Strict Conformance Summary (`c19ba2e5`, 33 Suites / 970 Cases)

All 33 Layer 1 suites are included below (no suites omitted). **32 / 33 suites (97.0%)** compile and link to standalone native executables; `bs_match_tail_SUITE` fails in BEAM decoding (`COMPILE_FAIL`).

- **Stock OTP 29.1.2 (same runner)**: `790 / 970` PASS (`81.4%`), `51` `SKIP_CLOSED_WORLD`, `17` `SKIP`, `30` `TIMEOUT`, `9` `FAIL`, `73` `NOT_RUN` (mostly `ets_SUITE` hitting the 240 s wall cap under `ets_force_trap`).
- **`beamc` (`c19ba2e5`, strict default)**: `332 / 970` PASS (`34.2%` overall; **`42.0%` of the 790 stock-passing cases**), `545` `FAIL`, `30` `TIMEOUT`, `17` `SKIP_CLOSED_WORLD`, `14` `SKIP`, `11` `CRASH`, `17` `NOT_RUN` (`process_SUITE`), `4` `COMPILE_FAIL` (`bs_match_tail_SUITE`).

| Suite | Cases | Stage | Stock OTP PASS | `beamc` PASS | `beamc` Full Breakdown |
|---|---:|---|---:|---:|---|
| `bif_SUITE` | 34 | `LINKED` | 26 (76.5%) | 8 (23.5%) | `PASS=8, FAIL=19, SKIP_CW=4, TIMEOUT=2, CRASH=1` |
| `num_bif_SUITE` | 11 | `LINKED` | 11 (100.0%) | 7 (63.6%) | `PASS=7, FAIL=3, TIMEOUT=1` |
| `float_SUITE` | 15 | `LINKED` | 13 (86.7%) | 11 (73.3%) | `PASS=11, FAIL=2, SKIP_CW=1, TIMEOUT=1` |
| `list_bif_SUITE` | 9 | `LINKED` | 8 (88.9%) | 5 (55.6%) | `PASS=5, FAIL=3, SKIP_CW=1` |
| `tuple_SUITE` | 20 | `LINKED` | 20 (100.0%) | 12 (60.0%) | `PASS=12, FAIL=3, SKIP=3, TIMEOUT=2` |
| `map_SUITE` | 64 | `LINKED` | 63 (98.4%) | 36 (56.3%) | `PASS=36, FAIL=21, CRASH=4, TIMEOUT=2, SKIP_CW=1` |
| `binary_SUITE` | 55 | `LINKED` | 40 (72.7%) | 10 (18.2%) | `PASS=10, FAIL=27, SKIP=11, CRASH=3, SKIP_CW=2, TIMEOUT=2` |
| `bs_construct_SUITE` | 31 | `LINKED` | 30 (96.8%) | 23 (74.2%) | `PASS=23, FAIL=6, CRASH=1, TIMEOUT=1` |
| `bs_match_int_SUITE` | 10 | `LINKED` | 10 (100.0%) | 9 (90.0%) | `PASS=9, FAIL=1` |
| `bs_match_bin_SUITE` | 9 | `LINKED` | 9 (100.0%) | 6 (66.7%) | `PASS=6, FAIL=3` |
| `bs_match_tail_SUITE` | 4 | `COMPILE_FAIL` | 4 (100.0%) | 0 (0.0%) | `COMPILE_FAIL=4` |
| `bs_bincomp_SUITE` | 6 | `LINKED` | 6 (100.0%) | 5 (83.3%) | `PASS=5, FAIL=1` |
| `guard_SUITE` | 6 | `LINKED` | 6 (100.0%) | 3 (50.0%) | `PASS=3, FAIL=2, TIMEOUT=1` |
| `exception_SUITE` | 16 | `LINKED` | 14 (87.5%) | 6 (37.5%) | `PASS=6, FAIL=10` |
| `fun_SUITE` | 18 | `LINKED` | 17 (94.4%) | 10 (55.6%) | `PASS=10, FAIL=4, CRASH=2, SKIP_CW=2` |
| `receive_SUITE` | 25 | `LINKED` | 21 (84.0%) | 5 (20.0%) | `PASS=5, FAIL=12, SKIP_CW=4, TIMEOUT=4` |
| `process_SUITE` | 104 | `LINKED` | 66 (63.5%) | 0 (0.0%) | `FAIL=82, NOT_RUN=17, TIMEOUT=4, SKIP_CW=1` *(see note below)* |
| `gc_SUITE` | 10 | `LINKED` | 10 (100.0%) | 0 (0.0%) | `FAIL=10` |
| `timer_bif_SUITE` | 23 | `LINKED` | 19 (82.6%) | 0 (0.0%) | `FAIL=23` *(`init_per_suite`: `erts_debug`)* |
| `persistent_term_SUITE` | 22 | `LINKED` | 14 (63.6%) | 0 (0.0%) | `FAIL=22` *(`init_per_suite`: `erts_debug`)* |
| `atomics_SUITE` | 6 | `LINKED` | 6 (100.0%) | 2 (33.3%) | `PASS=2, FAIL=4` |
| `counters_SUITE` | 6 | `LINKED` | 6 (100.0%) | 2 (33.3%) | `PASS=2, FAIL=4` |
| `native_record_SUITE` | 11 | `LINKED` | 10 (90.9%) | 3 (27.3%) | `PASS=3, FAIL=7, SKIP_CW=1` |
| `record_SUITE` | 14 | `LINKED` | 14 (100.0%) | 0 (0.0%) | `FAIL=14` *(`init_per_suite`: `code:which/1` disasm)* |
| `lists_SUITE` | 78 | `LINKED` | 78 (100.0%) | 66 (84.6%) | `PASS=66, FAIL=11, TIMEOUT=1` |
| `maps_SUITE` | 32 | `LINKED` | 32 (100.0%) | 11 (34.4%) | `PASS=11, FAIL=18, TIMEOUT=3` |
| `binary_module_SUITE` | 19 | `LINKED` | 19 (100.0%) | 6 (31.6%) | `PASS=6, FAIL=12, TIMEOUT=1` |
| `json_SUITE` | 28 | `LINKED` | 23 (82.1%) | 22 (78.6%) | `PASS=22, FAIL=6` |
| `base64_SUITE` | 19 | `LINKED` | 19 (100.0%) | 14 (73.7%) | `PASS=14, FAIL=2, TIMEOUT=3` |
| `re_SUITE` | 37 | `LINKED` | 36 (97.3%) | 9 (24.3%) | `PASS=9, FAIL=28` |
| `unicode_SUITE` | 20 | `LINKED` | 17 (85.0%) | 2 (10.0%) | `PASS=2, FAIL=17, TIMEOUT=1` |
| `string_SUITE` | 46 | `LINKED` | 45 (97.8%) | 39 (84.8%) | `PASS=39, FAIL=6, TIMEOUT=1` |
| `ets_SUITE` | 162 | `LINKED` | 78 (48.1%) | 0 (0.0%) | `FAIL=162` *(`init_per_suite`: `erts_debug`)* |
| **Total (33 suites)** | **970** | **32/33 LINKED** | **790 (81.4%)** | **332 (34.2%)** | **`PASS=332, FAIL=545, TIMEOUT=30, SKIP_CW=17, NOT_RUN=17, SKIP=14, CRASH=11, COMPILE_FAIL=4`** |

> **`process_SUITE` note**: After unblocking `application:start(sasl)`, all test bodies execute, but `process_SUITE:end_per_testcase/2` unconditionally calls `erlang:system_flag(max_heap_size, #{...})` which currently raises `badarg` in `beamrt`. Inspecting the wrapped inner `TestResult` shows `6` passing test bodies, `12` `SKIP_CLOSED_WORLD`, `5` `SKIP`, and `52` failing bodies masked by `end_per_testcase`.

## 3. Secondary Probe: `erts_debug` `init_per_suite` Unblocked (`--erts-debug-init-shim`)

Three Layer 1 suites (207 cases) call `erts_debug:set_internal_state(available_internal_state, true)` in `init_per_suite` before any test case runs. Re-running with `--erts-debug-init-shim` (which stubs only those two `init_per_suite` clauses while leaving every other `erts_debug` call failing) exposes the actual test-body behavior:

| Suite | Cases | Strict Mode (`beamc`) | `--erts-debug-init-shim` (`beamc`) | Notes |
|---|---:|---|---|---|
| `timer_bif_SUITE` | 23 | `FAIL=23` | `PASS=8, FAIL=12, SKIP_CW=3` | Core `start_timer`/`send_after`/`cancel_timer`/`read_timer_trivial` pass; 6 fail on `erts_debug:set_internal_state(wait, ...)` in `mem/0`, 6 on `read_timer`/`cancel_timer_sync`/scheduler edge cases |
| `persistent_term_SUITE` | 22 | `FAIL=22` | `PASS=3, FAIL=19` | `whole_message`, `shared_magic_ref`, `gc_binary_orig` pass; 15 fail on further `erts_debug` calls (`get_internal_state(persistent_term)`, `set_internal_state(reds_left, ...)`), 1 on `persistent_term:module_info/1`, 1 on `file:native_name_encoding/0`, 1 on NIF `.so` load, 1 on `non_message_signal` |
| `ets_SUITE` | 162 | `FAIL=162` | `PASS=13, FAIL=143, CRASH=3, SKIP=1, SKIP_CW=1, TIMEOUT=1` | **91 / 143** failures hit a single missing BIF: `ets:internal_request_all/0` (called via `get_etsmem/0` in `ets_SUITE:319`); 3 crashes (`t_match_spec_run`, `otp_6338`, `smp_ordered_iteration`) hit the ~17.5 TB OOM abort (§4.5) |

## 4. P0 Native Crashes & Compile Failure (Verified Root Causes)

Every native crash (`CRASH=11` across 5 suites) and the single compile failure have been localized to exact source lines with standalone `.erl` reproducers:

1. **SIGABRT #1 — Bitstring negative size overflow (`bs_construct_SUITE:testf`)**
   - **Site**: `crates/beamrt/src/binary.rs:574:50` (`beamrt::binary::write_segments`)
   - **Cause**: `size_t.as_small().map(|x| x as u64 * unit)` runs *before* checking `x < 0`. A negative small integer cast to `u64` and multiplied by `unit > 1` panics with `attempt to multiply with overflow` across `extern "C" beamrt_prim`. Positive large smalls × `unit` (up to 256) also need `checked_mul`.
   - **Minimal repro**: `Sz = id(-16), <<42:Sz/unit:8>>` (OTP: `error:badarg`; `beamc`: exit 134).

2. **SIGABRT #2 — `HDR_FUN` layout mismatch in ETF & NIF heap (`fun_SUITE:equality`, `fun_SUITE:ordering`, `binary_SUITE:bad_terms`, `binary_SUITE:otp_8117`)**
   - **Site**: `crates/beamrt/src/dist/etf.rs:229:36` (`encode_term`) and `crates/beamrt/src/nif/heap.rs` (`size_words`, `copy_term`, `format_term`, `Heap::fun`)
   - **Cause**: Runtime `make_fun` (`crates/beamrt/src/term.rs:16`) stores `HDR_FUN` as `[0] = *const FunEntry, [1..] = free_vars` (length `1 + num_free`). `etf.rs` and `nif/heap.rs` still assume the legacy 8-word provisional layout `[arity, uniq_hi, uniq_lo, index, module, old_index, old_uniq, pid, free_vars...]`. Encoding a 0-free-var closure indexes `words[1]` out of bounds (`SIGABRT`), `format_term` reads OOB heap words as bogus module atoms, and `NEW_FUN_EXT` decoding constructs an invalid 8-word `HDR_FUN`.
   - **Minimal repro**: `F = fun() -> 1 end, binary_to_term(term_to_binary(F))` (OTP: roundtrips; `beamc`: exit 134).

3. **SIGABRT #3 — Literal flatmap key-count tag collision (`map_SUITE`: `t_build_and_match_literals_large`, `t_update_assoc_large`, `t_guard_update_large`)**
   - **Site**: `crates/beamrt/src/map.rs:30-38` (`meta`) → `crates/beamrt/src/term.rs:286:18`
   - **Cause**: Compiled literal flatmaps store raw key count `N` in `word(0)`. `map::meta` checks `w & abi::TAG_SMALL_MASK == abi::TAG_SMALL` (`0xF`) to detect runtime tagged meta words. Whenever `N % 16 == 15` (`15, 31, 47, 63, ...`), the literal map is misclassified:
     - `N = 15`: silently corrupted to an empty flatmap (`map_size == 0`);
     - `N = 31`: misclassified as `KIND_INNER` HAMT, dereferencing keys as boxed pointers (`misaligned pointer dereference`, `SIGABRT`);
     - `N = 47` / `63`: misclassified as `KIND_ROOT` / `KIND_COLL`.
   - **Minimal repro**: `map_size(id(#{1=>1, ..., 15=>15}))` prints `0`; 31-key literal map aborts with exit 134.

4. **SIGSEGV #4 — Unbounded recursion in ETF encoder (`binary_SUITE:deep`)**
   - **Site**: `crates/beamrt/src/dist/etf.rs:111` (`encode_term`)
   - **Cause**: `encode_term` recurses directly on the OS stack without an explicit heap worklist; encoding a 1,000,000-level nested list overflows the stack (`SIGSEGV`, exit `-11`).

5. **SIGABRT #5 — ~17.5 TB OOM abort (`map_SUITE:main/t_erts_internal_hash`, `ets_SUITE`: `t_match_spec_run`, `otp_6338`, `smp_ordered_iteration`)**
   - **Fingerprint**: `memory allocation of 17528424235272 / 17543112688480 / 17478755287272 / 17479367656384 bytes failed` (exit `-6`).
   - **Diagnostic clue**: Shifting each requested byte count left by 3 bits (`(bytes / 8) << 6`, inverting `header_arity(hdr) * 8`) yields valid Linux x86-64 heap/mmap addresses (`0x7f8b5c6fa040`, `0x7fa6b8fd8b00`, `0x7f2edadbc740`, `0x7f2ffeddd600`), indicating a GC forwarding pointer or raw `0x7f...` pointer is being read as a boxed header word (`arity = hdr >> 6`) in multi-case / concurrent execution (cases pass or reach `undef` when run alone).

6. **Premature VM exit (`bif_SUITE:erlang_halt`)**
   - **Site**: `crates/beamrt/src/bif.rs:1774-1779` (`b_halt`)
   - **Cause**: `a.first().and_then(|t| t.as_small()).unwrap_or(0)` calls `std::process::exit(0)` on `erlang:halt(undefined)` instead of raising `error:badarg`.

7. **Compile failure (`bs_match_tail_SUITE`, 4 cases)**
   - **Site**: `beamc-core` BEAM decoder (`[beam_decode]: unsigned operand exceeds 64 bits at byte 1826`)
   - **Cause**: Bitstring pattern `<<B:8, _:16#1_0000_0000_0000_0000>>` encodes an oversized integer literal operand > 64 bits.

## 5. Semantic Failure Taxonomy (Remaining Non-Crash Gaps)

| Root-Cause Bucket | Impacted Suites | Representative Failures / Missing BIFs |
|---|---|---|
| **ERTS internal test hooks** | `ets_SUITE` (162), `timer_bif_SUITE` (23), `persistent_term_SUITE` (22), `binary_SUITE`, `binary_module_SUITE`, `lists_SUITE`, `maps_SUITE`, `num_bif_SUITE`, `bs_match_*`, `re_SUITE`, `unicode_SUITE` | `erts_debug:set_internal_state/2`, `erts_debug:same/2`, `erts_debug:unaligned_bitstring/2`, `erts_debug:flat_size/1` |
| **Process & GC flags / introspection** | `process_SUITE` (104), `gc_SUITE` (10), `bif_SUITE`, `tuple_SUITE` | `erlang:system_flag(max_heap_size, Map)`, `erlang:garbage_collect/1,2`, `erlang:process_info/1`, `erlang:ports/0`, `erlang:memory/0`, `erlang:make_tuple/3` |
| **Stacktrace & `error_info` formatting** | `maps_SUITE` (10+), `exception_SUITE` (8), `lists_SUITE`, `binary_module_SUITE`, `unicode_SUITE`, `bs_construct_SUITE`, `re_SUITE` | Top stack frame reports arity instead of argument list (`[{M, F, 3, [{line,0}]}]` vs `[{M, F, Args, [{error_info, ...}]}]`); `erlang:error/3`; `backtrace_depth`; `pending_errors` |
| **`system_info` & module metadata** | `atomics_SUITE` (3), `counters_SUITE` (3) | `erlang:system_info({wordsize, external})` / `ethread_info` (`badarg`); `atomics:module_info/1`, `counters:module_info/1` (`undef`) |
| **PCRE2 / `re` option & error parity** | `re_SUITE` (28) | `re:inspect/2`, `re:version/0`, `re:import/1`, `re:replace/4`, `re:split/3`, `ucp`, `dupnames`, `no_start_optimize`, `never_utf`, `match_limit` |
| **Unicode edge cases & `file` encoding** | `unicode_SUITE` (17), `json_SUITE`, `fun_SUITE`, `string_SUITE` | Malformed UTF-8/16/32 `{error, ...}` / `{incomplete, ...}` tuples; `unicode:bin_is_7bit/1`; `file:native_name_encoding/0`; `erts_internal:list_to_integer/2`; `string:list_to_float/1` |
| **Priority messages & receive opt** | `receive_SUITE` (16) | `alias([priority])`, `erlang:send(To, Msg, [priority])`, `process_flag(message_queue_data, off_heap)`, `gh_5235_*` timeouts |
| **Native records** | `native_record_SUITE` (7) | Missing module check on `R#Mod:Rec.field` (should raise `{badrecord, R}`); unknown field raises `{novalue, ...}` instead of `{badfield, ...}`; ETF & `records` module gaps |
| **Stdlib & BIF semantics** | `lists_SUITE`, `num_bif_SUITE`, `bif_SUITE`, `base64_SUITE`, `binary_module_SUITE`, `guard_SUITE`, `bs_construct_SUITE`, `bs_match_bin_SUITE` | `lists:keyfind/3` & `keysearch/3` accept non-list 3rd arg; `float_to_list(F, [short])` tie-breaking (`2.9802322387695313e-8` vs `...12e-8`); `erlang:display_string` returns `ok` instead of `true`; `atom_to_binary`/`binary_to_atom` latin1/utf8 edge cases; guard `abs(Bignum)`; `base64:decode` `{badkey, mode}`; `bs_construct` fp16/float32; `bs_match_bin:empty_binary` `system_limit` |
| **Unpreempted large allocations / CPU loops** | `tuple_SUITE` (`t_list_to_tuple`, `t_make_tuple_2`), `bif_SUITE` (`group_leader_prio`, `is_process_alive`), `base64_SUITE`, `maps_SUITE`, `num_bif_SUITE`, `float_SUITE` | 16M-element list/tuple allocation or high-priority busy loops exceeding 20 s timetrap / 35 s stall watchdog |

## 6. OTP 29 BIF Registry Coverage (`beamc-core` vs Live `beamrt`)

Generated from `BEAMC_OTP_BIF_MATRIX=1 cargo test -p beamc-driver --test otp_suites_tests otp29_bif_registry -- --nocapture` at `c19ba2e5`: **331 / 556 (59.5%)** BIFs in `beamc_core::ssa::bifs::BIFS` are registered in `beamrt::bif::lookup` (`225` missing).

| Module | Registered | Total | Coverage |
|---|---:|---:|---:|
| `erlang` | 203 | 268 | 75.7% |
| `erts_internal` | 2 | 71 | 2.8% |
| `ets` | 28 | 51 | 54.9% |
| `math` | 24 | 24 | 100.0% |
| `binary` | 21 | 22 | 95.5% |
| `erts_debug` | 0 | 20 | 0.0% |
| `erl_debugger` | 0 | 13 | 0.0% |
| `maps` | 12 | 12 | 100.0% |
| `os` | 7 | 10 | 70.0% |
| `re` | 5 | 8 | 62.5% |
| `records` | 7 | 8 | 87.5% |
| `atomics` | 7 | 7 | 100.0% |
| `code` | 0 | 7 | 0.0% |
| `erl_ddll` | 0 | 7 | 0.0% |
| `persistent_term` | 6 | 7 | 85.7% |
| `lists` | 5 | 5 | 100.0% |
| `prim_file` | 0 | 4 | 0.0% |
| `unicode` | 2 | 3 | 66.7% |
| `erts_literal_area_collector` | 0 | 2 | 0.0% |
| `erts_trace_cleaner` | 0 | 2 | 0.0% |
| `error_logger` | 0 | 1 | 0.0% |
| `file` | 0 | 1 | 0.0% |
| `io` | 1 | 1 | 100.0% |
| `net_kernel` | 1 | 1 | 100.0% |
| `string` | 0 | 1 | 0.0% |
| **Total** | **331** | **556** | **59.5%** |

## 7. Layer 2 Suites Ready for Follow-Up (`--layer 2` / `--layer all`)

Fourteen additional OTP 29.1.2 suites are wired into `tools/otp_suites/suites.json` under Layer 2 for one-command execution once runtime I/O, networking, crypto, and ETS BIFs land:

- `erts/emulator/test`: `ets_bif_SUITE`, `hibernate_SUITE`, `port_SUITE`, `time_SUITE`
- `lib/kernel/test`: `zlib_SUITE`, `prim_file_SUITE`, `os_SUITE`, `file_SUITE`, `gen_tcp_api_SUITE`, `gen_tcp_misc_SUITE`, `gen_udp_SUITE`, `socket_SUITE`, `inet_SUITE`
- `lib/crypto/test`: `crypto_SUITE`
