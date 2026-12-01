# Erlang/OTP 29.1.2 Common Test conformance

This report compares stock Erlang/OTP 29.1.2 with Linux x86-64 executables built by `beamc` in debug mode. The suite sources are pinned to upstream tag `OTP-29.1.2` (`d199a49a01a2079afb6f2c5c9ae047cd4555e68d`, ERTS 17.1.1). The tables combine the full manifest run on `e4f61d9b` with ten reruns on `d8155678`. Each row identifies the compiler and runtime revision used.

## Harness and reproduction

- Stock `erlc` compiles the upstream suites and their local helpers. The suites and their helpers run in stock OTP (`+S 2:2 +SDcpu 1 +SDio 1`) and in executables linked by `beamc --emit exe --entry beamc_ct_runner:main/1`.
- Both paths use the serial Common Test subset in `tools/otp_suites`. It expands nested group lists, exposes timetrap information in suite and group hooks, and enforces a 20-second testcase cap. Subgroup property overrides and testcase properties are ignored. The native watchdog gives a stalled executable 35 seconds and starts a fresh process for remaining cases when the 240-second suite budget permits.
- Standalone executables link OTP's preloaded BEAM dependencies when available and attempt to start the real file server, socket registry, inet database and global name server as needed. The harness supplies a native `application` adapter with the pinned `crypto.app` defaults. The adapter also reports `sasl` as already started for suites that use it as an optional logging dependency. The runner points `BEAMRT_RELEASE_ROOT` at the stock installation so the native executable can load the real `crypto.so`. The inventory omits `zstd.beam` because its on-load hook needs a static NIF. This lets the rest of `file_SUITE` execute and leaves the `zstd` case visible in the results.
- All reported runs use strict mode with the `erts_debug` init shim disabled. Tests that launch OTP peers are excluded in both paths. Additional cases requiring dynamic BEAM loading are listed in `tools/otp_suites/closed_world.json`.

```sh
cargo build -p beamc-driver -p beamrt
cargo test -p beamc-driver --test otp_suites_tests

python3 tools/otp_suites/run_otp_suites.py --download --layer all --output /tmp/otp29-all --jobs 4

python3 tools/otp_suites/run_otp_suites.py --download \
  --suites crypto,gen_tcp_api,gen_tcp_misc,gen_udp,socket,inet,hibernate,port,record,native_record \
  --output /tmp/otp29-rerun --jobs 4

BEAMC_OTP_BIF_MATRIX=1 cargo test -p beamc-driver --test otp_suites_tests otp29_bif_registry -- --nocapture > /tmp/bifs.txt
python3 tools/otp_suites/bif_matrix.py /tmp/bifs.txt /tmp/otp29-all/results.json /tmp/bif_matrix.tsv
```

## Strict results

The matrix covers all 47 manifest entries. All 46 suites present in the pinned upstream tag linked as standalone executables. `ets_bif_SUITE` has no source at its manifest path. The pinned tag contains `ets_SUITE`, `ets_tough_SUITE` and `match_spec_SUITE` instead.

The PASS percentages use all enumerated cases in each row. Stock runs use the same Common Test subset and time limits. `SKIP_CW` records an explicit closed-world exclusion and `SKIP` includes skips returned by Common Test hooks. `Harness` counts failures the runner identifies as `HARNESS_LIMITATION`. `CRASH` counts a native executable that exited before reporting the active case.

Layer 1 rose from **332/970 (34.2%)** on `c19ba2e5` to **406/970 (41.9%)**, a gain of **+74 cases**, **+7.6 percentage points** and **+22.3% relative**. The historical baseline recorded 11 native crashes, 17 unrun native cases, and one suite that failed to compile.

| Scope | Linked | Cases | Stock PASS | beamc PASS | FAIL | CRASH | TIMEOUT | SKIP_CW | SKIP | Harness | NOT_RUN |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Layer 1 | 33/33 | 970 | 803 (82.8%) | 406 (41.9%) | 464 | 0 | 41 | 40 | 19 | 0 | 0 |
| Layer 2 | 13/13 | 929 | 606 (65.2%) | 343 (36.9%) | 170 | 0 | 9 | 7 | 398 | 2 | 0 |
| Combined | 46/46 | 1899 | 1409 (74.2%) | 749 (39.4%) | 634 | 0 | 50 | 47 | 417 | 2 | 0 |

### Layer 1

| Suite | Cases | Stock PASS | beamc PASS | Baseline PASS | Δ PASS | FAIL | CRASH | TIMEOUT | SKIP_CW | SKIP | Harness | NOT_RUN | Revision |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | --- |
| `bif_SUITE` | 34 | 28 (82.4%) | 10 (29.4%) | 8 | +2 | 17 | 0 | 2 | 5 | 0 | 0 | 0 | `e4f61d9b` |
| `num_bif_SUITE` | 11 | 11 (100.0%) | 9 (81.8%) | 7 | +2 | 0 | 0 | 2 | 0 | 0 | 0 | 0 | `e4f61d9b` |
| `float_SUITE` | 15 | 13 (86.7%) | 12 (80.0%) | 11 | +1 | 1 | 0 | 1 | 1 | 0 | 0 | 0 | `e4f61d9b` |
| `list_bif_SUITE` | 9 | 8 (88.9%) | 6 (66.7%) | 5 | +1 | 1 | 0 | 1 | 1 | 0 | 0 | 0 | `e4f61d9b` |
| `tuple_SUITE` | 20 | 20 (100.0%) | 12 (60.0%) | 12 | 0 | 2 | 0 | 3 | 0 | 3 | 0 | 0 | `e4f61d9b` |
| `map_SUITE` | 64 | 63 (98.4%) | 41 (64.1%) | 36 | +5 | 20 | 0 | 2 | 1 | 0 | 0 | 0 | `e4f61d9b` |
| `binary_SUITE` | 55 | 40 (72.7%) | 21 (38.2%) | 10 | +11 | 19 | 0 | 2 | 2 | 11 | 0 | 0 | `e4f61d9b` |
| `bs_construct_SUITE` | 31 | 30 (96.8%) | 24 (77.4%) | 23 | +1 | 6 | 0 | 1 | 0 | 0 | 0 | 0 | `e4f61d9b` |
| `bs_match_int_SUITE` | 10 | 10 (100.0%) | 10 (100.0%) | 9 | +1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | `e4f61d9b` |
| `bs_match_bin_SUITE` | 9 | 9 (100.0%) | 8 (88.9%) | 6 | +2 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | `e4f61d9b` |
| `bs_match_tail_SUITE` | 4 | 4 (100.0%) | 3 (75.0%) | 0 | +3 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | `e4f61d9b` |
| `bs_bincomp_SUITE` | 6 | 6 (100.0%) | 5 (83.3%) | 5 | 0 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | `e4f61d9b` |
| `guard_SUITE` | 6 | 6 (100.0%) | 3 (50.0%) | 3 | 0 | 3 | 0 | 0 | 0 | 0 | 0 | 0 | `e4f61d9b` |
| `exception_SUITE` | 16 | 14 (87.5%) | 6 (37.5%) | 6 | 0 | 9 | 0 | 0 | 1 | 0 | 0 | 0 | `e4f61d9b` |
| `fun_SUITE` | 18 | 17 (94.4%) | 13 (72.2%) | 10 | +3 | 3 | 0 | 0 | 2 | 0 | 0 | 0 | `e4f61d9b` |
| `receive_SUITE` | 25 | 21 (84.0%) | 5 (20.0%) | 5 | 0 | 12 | 0 | 4 | 4 | 0 | 0 | 0 | `e4f61d9b` |
| `process_SUITE` | 104 | 66 (63.5%) | 13 (12.5%) | 0 | +13 | 59 | 0 | 8 | 19 | 5 | 0 | 0 | `e4f61d9b` |
| `gc_SUITE` | 10 | 10 (100.0%) | 0 (0.0%) | 0 | 0 | 10 | 0 | 0 | 0 | 0 | 0 | 0 | `e4f61d9b` |
| `timer_bif_SUITE` | 23 | 19 (82.6%) | 8 (34.8%) | 0 | +8 | 12 | 0 | 0 | 3 | 0 | 0 | 0 | `e4f61d9b` |
| `persistent_term_SUITE` | 22 | 15 (68.2%) | 4 (18.2%) | 0 | +4 | 15 | 0 | 3 | 0 | 0 | 0 | 0 | `e4f61d9b` |
| `atomics_SUITE` | 6 | 6 (100.0%) | 4 (66.7%) | 2 | +2 | 2 | 0 | 0 | 0 | 0 | 0 | 0 | `e4f61d9b` |
| `counters_SUITE` | 6 | 6 (100.0%) | 2 (33.3%) | 2 | 0 | 4 | 0 | 0 | 0 | 0 | 0 | 0 | `e4f61d9b` |
| `native_record_SUITE` | 11 | 10 (90.9%) | 1 (9.1%) | 3 | -2 | 9 | 0 | 0 | 1 | 0 | 0 | 0 | `d8155678` |
| `record_SUITE` | 14 | 14 (100.0%) | 0 (0.0%) | 0 | 0 | 14 | 0 | 0 | 0 | 0 | 0 | 0 | `d8155678` |
| `lists_SUITE` | 78 | 78 (100.0%) | 74 (94.9%) | 66 | +8 | 3 | 0 | 1 | 0 | 0 | 0 | 0 | `e4f61d9b` |
| `maps_SUITE` | 32 | 32 (100.0%) | 12 (37.5%) | 11 | +1 | 17 | 0 | 3 | 0 | 0 | 0 | 0 | `e4f61d9b` |
| `binary_module_SUITE` | 19 | 19 (100.0%) | 6 (31.6%) | 6 | 0 | 10 | 0 | 3 | 0 | 0 | 0 | 0 | `e4f61d9b` |
| `json_SUITE` | 28 | 23 (82.1%) | 22 (78.6%) | 22 | 0 | 5 | 0 | 1 | 0 | 0 | 0 | 0 | `e4f61d9b` |
| `base64_SUITE` | 19 | 19 (100.0%) | 14 (73.7%) | 14 | 0 | 2 | 0 | 3 | 0 | 0 | 0 | 0 | `e4f61d9b` |
| `re_SUITE` | 37 | 36 (97.3%) | 11 (29.7%) | 9 | +2 | 26 | 0 | 0 | 0 | 0 | 0 | 0 | `e4f61d9b` |
| `unicode_SUITE` | 20 | 18 (90.0%) | 4 (20.0%) | 2 | +2 | 16 | 0 | 0 | 0 | 0 | 0 | 0 | `e4f61d9b` |
| `string_SUITE` | 46 | 45 (97.8%) | 43 (93.5%) | 39 | +4 | 2 | 0 | 1 | 0 | 0 | 0 | 0 | `e4f61d9b` |
| `ets_SUITE` | 162 | 87 (53.7%) | 0 (0.0%) | 0 | 0 | 162 | 0 | 0 | 0 | 0 | 0 | 0 | `e4f61d9b` |

### Layer 2

| Suite | Cases | Stock PASS | beamc PASS | FAIL | CRASH | TIMEOUT | SKIP_CW | SKIP | Harness | NOT_RUN | Revision |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | --- |
| `ets_bif_SUITE` | 0 | — | — | — | — | — | — | — | — | — | Source absent |
| `hibernate_SUITE` | 10 | 10 (100.0%) | 4 (40.0%) | 5 | 0 | 1 | 0 | 0 | 0 | 0 | `d8155678` |
| `port_SUITE` | 74 | 9 (12.2%) | 0 (0.0%) | 74 | 0 | 0 | 0 | 0 | 0 | 0 | `d8155678` |
| `time_SUITE` | 18 | 14 (77.8%) | 8 (44.4%) | 6 | 0 | 1 | 1 | 2 | 0 | 0 | `e4f61d9b` |
| `zlib_SUITE` | 36 | 36 (100.0%) | 30 (83.3%) | 6 | 0 | 0 | 0 | 0 | 0 | 0 | `e4f61d9b` |
| `prim_file_SUITE` | 41 | 40 (97.6%) | 36 (87.8%) | 4 | 0 | 1 | 0 | 0 | 0 | 0 | `e4f61d9b` |
| `os_SUITE` | 21 | 15 (71.4%) | 14 (66.7%) | 5 | 0 | 0 | 2 | 0 | 0 | 0 | `e4f61d9b` |
| `file_SUITE` | 91 | 83 (91.2%) | 68 (74.7%) | 14 | 0 | 3 | 3 | 3 | 0 | 0 | `e4f61d9b` |
| `gen_tcp_api_SUITE` | 30 | 24 (80.0%) | 0 (0.0%) | 0 | 0 | 0 | 0 | 30 | 0 | 0 | `d8155678` |
| `gen_tcp_misc_SUITE` | 90 | 69 (76.7%) | 0 (0.0%) | 0 | 0 | 0 | 0 | 90 | 0 | 0 | `d8155678` |
| `gen_udp_SUITE` | 47 | 37 (78.7%) | 0 (0.0%) | 0 | 0 | 0 | 0 | 47 | 0 | 0 | `d8155678` |
| `socket_SUITE` | 98 | 43 (43.9%) | 0 (0.0%) | 0 | 0 | 0 | 0 | 98 | 0 | 0 | `d8155678` |
| `inet_SUITE` | 36 | 20 (55.6%) | 0 (0.0%) | 36 | 0 | 0 | 0 | 0 | 0 | 0 | `d8155678` |
| `crypto_SUITE` | 337 | 206 (61.1%) | 183 (54.3%) | 20 | 0 | 3 | 1 | 128 | 2 | 0 | `d8155678` |

## Remaining failures

The table ranks blockers with concrete case counts. A suite or group setup failure accounts for every case whose body the runner could not reach.

| Cases | Outcome | Observed blocker and source |
|---:|---|---|
| 265 | SKIP | `gen_tcp_api_SUITE` (30), `gen_tcp_misc_SUITE` (90), `gen_udp_SUITE` (47) and `socket_SUITE` (98) skip in suite setup when the kernel test system monitor fails to start. The helper registers with OTP `global`. The standalone inventory links `global`, whose initialization requires `process_flag(async_dist, true)` and `net_kernel:monitor_nodes/2`. Check the process flag dispatch in `crates/beamrt/src/bif.rs` and distribution monitoring in `crates/beamrt/src/dist`. |
| 162 | FAIL | `ets_SUITE` stops in setup when `erts_debug:set_internal_state(ets_force_trap, true)` returns `badarg`. The debug-state dispatcher in `crates/beamrt/src/erts_debug.rs` handles `available_internal_state` and lacks an `ets_force_trap` arm. The strict run therefore supplies no testcase-body evidence for this suite. |
| 88 | FAIL | `port_SUITE` (74) fails in `ignore_cores:init/1` at `code:get_path/0`. `record_SUITE` (14) fails in the disassembly smoke check at `code:which/1`. Check `crates/beamrt/src/code_reg.rs` and the `code` entries in `crates/beamrt/src/bif.rs`. |
| 36 | FAIL | `inet_SUITE` fails in testcase setup at `process_info(self(), monitors)`. The process info dispatch in `crates/beamrt/src/process_request.rs` lacks the `monitors` selector. |
| 19 | FAIL | `crypto_SUITE` hash and HMAC cases with long test vectors exit the testcase worker with `system_limit`. All 19 pass on stock OTP. The logs contain the worker exit reason, and the raising operation remains unlocalized. |
| 10 | FAIL | `gc_SUITE` hits `undef` on `erlang:garbage_collect/1`. The runtime BIF table in `crates/beamrt/src/bif.rs` exposes `garbage_collect/0` and `erts_internal:garbage_collect/1`. |
| 5 | FAIL | `native_record_SUITE` reports `{novalue, {{native_record_SUITE,a},z}}` in `term_order`, `gc`, `external_term_format`, `messages`, and `records_module`. The exception originates in the record construction primitive in `crates/beamrt/src/prim.rs`. |
| 1 | FAIL | `file_SUITE:zstd` calls the omitted module. Supporting it requires the static `zstd` NIF in `crates/beamrt/src/nif`. |

The stock and native runs both pass the same 183 crypto cases, or 88.8% of the 206 stock passes. Three native AES-GCM bad-key-length cases exceed the testcase timetrap. The `app` and `appup` checks require unsupported `test_server` helpers in both runs. The native `doctests` case reports `FAIL` because `ct_doctest:module/2` is unavailable.

Stock `socket_SUITE` and `port_SUITE` both reach the 240-second wall cap, leaving 33 and 42 stock cases unrun, respectively. The native runs for those suites finish with the setup outcomes shown above.

Other failures span process semantics, exception and stacktrace formatting, regular expressions, Unicode and collection operations. A shared root cause has not been established for those cases. The timeout column includes testcase timetraps and watchdog deadlines. Its counts alone cannot distinguish runtime stalls from cases whose workloads exceed the configured limits.

## OTP BIF dispatch coverage

The live matrix on `d8155678` found **554/556 (99.6%)** entries in the runtime BIF registry, up from 331/556 (59.5%) on `c19ba2e5` and 528/556 (95.0%) on `e4f61d9b`. The compiler lowers `erlang:apply/2` and `erlang:apply/3` through the apply primitives. Including those two entries gives **556/556 (100.0%)** dispatch coverage for the inventory in `beamc_core::ssa::bifs::BIFS`. The suite results above measure semantic behavior separately.

| Module | Runtime registry | Direct dispatch | Effective coverage |
| --- | ---: | ---: | ---: |
| `erlang` | 266/268 | 2 | 268/268 (100.0%) |
| `erts_internal` | 71/71 | 0 | 71/71 (100.0%) |
| `ets` | 51/51 | 0 | 51/51 (100.0%) |
| `math` | 24/24 | 0 | 24/24 (100.0%) |
| `binary` | 22/22 | 0 | 22/22 (100.0%) |
| `erts_debug` | 20/20 | 0 | 20/20 (100.0%) |
| `erl_debugger` | 13/13 | 0 | 13/13 (100.0%) |
| `maps` | 12/12 | 0 | 12/12 (100.0%) |
| `os` | 10/10 | 0 | 10/10 (100.0%) |
| `re` | 8/8 | 0 | 8/8 (100.0%) |
| `records` | 8/8 | 0 | 8/8 (100.0%) |
| `atomics` | 7/7 | 0 | 7/7 (100.0%) |
| `code` | 7/7 | 0 | 7/7 (100.0%) |
| `erl_ddll` | 7/7 | 0 | 7/7 (100.0%) |
| `persistent_term` | 7/7 | 0 | 7/7 (100.0%) |
| `lists` | 5/5 | 0 | 5/5 (100.0%) |
| `prim_file` | 4/4 | 0 | 4/4 (100.0%) |
| `unicode` | 3/3 | 0 | 3/3 (100.0%) |
| `erts_literal_area_collector` | 2/2 | 0 | 2/2 (100.0%) |
| `erts_trace_cleaner` | 2/2 | 0 | 2/2 (100.0%) |
| `error_logger` | 1/1 | 0 | 1/1 (100.0%) |
| `file` | 1/1 | 0 | 1/1 (100.0%) |
| `io` | 1/1 | 0 | 1/1 (100.0%) |
| `net_kernel` | 1/1 | 0 | 1/1 (100.0%) |
| `string` | 1/1 | 0 | 1/1 (100.0%) |
| **Total** | **554/556 (99.6%)** | **2** | **556/556 (100.0%)** |
