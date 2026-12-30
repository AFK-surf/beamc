# Erlang/OTP 29.1.2 Common Test conformance

This report compares stock Erlang/OTP 29.1.2 with Linux x86-64 executables built by `beamc` in debug mode. The suite sources are pinned to upstream tag `OTP-29.1.2` (`d199a49a01a2079afb6f2c5c9ae047cd4555e68d`, ERTS 17.1.1). The tables combine the full manifest run on `e4f61d9b`, the reruns reported in PR #60, and ten new strict reruns on `0b45616`. Each row identifies the compiler and runtime revision used.

## Harness and reproduction

- Stock `erlc` compiles the upstream suites and their local helpers. The suites and their helpers run in stock OTP (`+S 2:2 +SDcpu 1 +SDio 1`) and in executables linked by `beamc --emit exe --entry init:boot/1 --keep-boot <root>/bin/no_dot_erlang.boot`, which boot stock OTP and then evaluate the same `-eval` as `erl`. (The tables below predate this: their executables entered `beamc_ct_runner:main/1` directly, with stand-ins for `application`, `logger` and `error_logger`.)
- Both paths use the serial Common Test subset in `tools/otp_suites`. It expands nested group lists, exposes timetrap information in suite and group hooks, and enforces a 20-second testcase cap. Subgroup property overrides and testcase properties are ignored. The native watchdog gives a stalled executable 35 seconds and starts a fresh process for remaining cases when the 240-second suite budget permits.
- The executables are given every module of kernel, stdlib, compiler, eunit, crypto, sasl, os_mon and erts (tree-shaken; the suite, its helpers, the runner, sasl and os_mon kept whole), so the real `init`, code server, application controller, logger, file server, inet database and global name server are up before the runner starts; the runner starts the file server, socket registry, inet database and global name server only when they are not running. The runner points `BEAMRT_RELEASE_ROOT` at the stock installation so the native executable can load the real `crypto.so`. The suite and runner BEAM directories are on the code path (`-pa`) and in `BEAMRT_CODE_PATH`, so `code:which/1` can locate the BEAM object for read-only inspection. `zstd.beam` is left out because its on-load hook needs a static NIF. This lets the rest of `file_SUITE` execute and leaves the `zstd` case visible in the results.
- All reported runs use strict mode with the `erts_debug` init shim disabled. Tests that launch OTP peers are excluded in both paths. Additional cases requiring dynamic BEAM loading are listed in `tools/otp_suites/closed_world.json`.

```sh
# The test builds the debug runtime it links (`beamrt-static` is a dev-dependency); a debug
# archive unwinds, and the panic hook ends the instance all the same.
cargo build -p beamc-driver -p beamrt-static
cargo test -p beamc-driver --test otp_suites_tests
BEAMC_OTP29_BIN=/path/to/otp-29.1.2/bin cargo test -p beamc-driver --test otp_suites_tests otp29_unblock_differential

python3 tools/otp_suites/run_otp_suites.py --download --layer all --output /tmp/otp29-all --jobs 4

python3 tools/otp_suites/run_otp_suites.py --download \
  --suites gen_tcp_api,gen_tcp_misc,gen_udp,socket,ets,port,record,inet,gc,native_record \
  --output /tmp/otp29-unblock10 --jobs 4

cargo test -p beamc-driver --test otp_suites_tests otp29_bif_registry -- --ignored --nocapture > /tmp/bifs.txt
python3 tools/otp_suites/bif_matrix.py /tmp/bifs.txt /tmp/otp29-all/results.json /tmp/bif_matrix.tsv
```

## Strict results

The matrix covers all 47 manifest entries. All 46 suites present in the pinned upstream tag linked as standalone executables. `ets_bif_SUITE` has no source at its manifest path. The pinned tag contains `ets_SUITE`, `ets_tough_SUITE` and `match_spec_SUITE` instead.

The PASS percentages use all enumerated cases in each row. Stock runs use the same Common Test subset and time limits. `SKIP_CW` records an explicit closed-world exclusion and `SKIP` includes skips returned by Common Test hooks. `Harness` counts failures the runner identifies as `HARNESS_LIMITATION`. `CRASH` counts a native executable that exited before reporting the active case.

Layer 1 rose from **332/970 (34.2%)** on `c19ba2e5` to **441/970 (45.5%)**, a gain of **+109 cases**, **+11.2 percentage points** and **+32.8% relative**. The historical baseline recorded 11 native crashes, 17 unrun native cases, and one suite that failed to compile.

| Scope | Linked | Cases | Stock PASS | beamc PASS | FAIL | CRASH | TIMEOUT | SKIP_CW | SKIP | Harness | NOT_RUN |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Layer 1 | 33/33 | 970 | 765 (78.9%) | 441 (45.5%) | 425 | 0 | 43 | 41 | 20 | 0 | 0 |
| Layer 2 | 13/13 | 929 | 605 (65.1%) | 364 (39.2%) | 132 | 0 | 10 | 9 | 412 | 2 | 0 |
| Combined | 46/46 | 1899 | 1370 (72.1%) | 805 (42.4%) | 557 | 0 | 53 | 50 | 432 | 2 | 0 |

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
| `gc_SUITE` | 10 | 10 (100.0%) | 3 (30.0%) | 0 | +3 | 7 | 0 | 0 | 0 | 0 | 0 | 0 | `0b45616` |
| `timer_bif_SUITE` | 23 | 19 (82.6%) | 8 (34.8%) | 0 | +8 | 12 | 0 | 0 | 3 | 0 | 0 | 0 | `e4f61d9b` |
| `persistent_term_SUITE` | 22 | 15 (68.2%) | 4 (18.2%) | 0 | +4 | 15 | 0 | 3 | 0 | 0 | 0 | 0 | `e4f61d9b` |
| `atomics_SUITE` | 6 | 6 (100.0%) | 4 (66.7%) | 2 | +2 | 2 | 0 | 0 | 0 | 0 | 0 | 0 | `e4f61d9b` |
| `counters_SUITE` | 6 | 6 (100.0%) | 2 (33.3%) | 2 | 0 | 4 | 0 | 0 | 0 | 0 | 0 | 0 | `e4f61d9b` |
| `native_record_SUITE` | 11 | 10 (90.9%) | 4 (36.4%) | 3 | +1 | 6 | 0 | 0 | 1 | 0 | 0 | 0 | `0b45616` |
| `record_SUITE` | 14 | 14 (100.0%) | 12 (85.7%) | 0 | +12 | 2 | 0 | 0 | 0 | 0 | 0 | 0 | `0b45616` |
| `lists_SUITE` | 78 | 78 (100.0%) | 74 (94.9%) | 66 | +8 | 3 | 0 | 1 | 0 | 0 | 0 | 0 | `e4f61d9b` |
| `maps_SUITE` | 32 | 32 (100.0%) | 12 (37.5%) | 11 | +1 | 17 | 0 | 3 | 0 | 0 | 0 | 0 | `e4f61d9b` |
| `binary_module_SUITE` | 19 | 19 (100.0%) | 6 (31.6%) | 6 | 0 | 10 | 0 | 3 | 0 | 0 | 0 | 0 | `e4f61d9b` |
| `json_SUITE` | 28 | 23 (82.1%) | 22 (78.6%) | 22 | 0 | 5 | 0 | 1 | 0 | 0 | 0 | 0 | `e4f61d9b` |
| `base64_SUITE` | 19 | 19 (100.0%) | 14 (73.7%) | 14 | 0 | 2 | 0 | 3 | 0 | 0 | 0 | 0 | `e4f61d9b` |
| `re_SUITE` | 37 | 36 (97.3%) | 11 (29.7%) | 9 | +2 | 26 | 0 | 0 | 0 | 0 | 0 | 0 | `e4f61d9b` |
| `unicode_SUITE` | 20 | 18 (90.0%) | 4 (20.0%) | 2 | +2 | 16 | 0 | 0 | 0 | 0 | 0 | 0 | `e4f61d9b` |
| `string_SUITE` | 46 | 45 (97.8%) | 43 (93.5%) | 39 | +4 | 2 | 0 | 1 | 0 | 0 | 0 | 0 | `e4f61d9b` |
| `ets_SUITE` | 162 | 49 (30.2%) | 17 (10.5%) | 0 | +17 | 141 | 0 | 2 | 1 | 1 | 0 | 0 | `0b45616` |

### Layer 2

| Suite | Cases | Stock PASS | beamc PASS | FAIL | CRASH | TIMEOUT | SKIP_CW | SKIP | Harness | NOT_RUN | Revision |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | --- |
| `ets_bif_SUITE` | 0 | — | — | — | — | — | — | — | — | — | Source absent |
| `hibernate_SUITE` | 10 | 10 (100.0%) | 4 (40.0%) | 5 | 0 | 1 | 0 | 0 | 0 | 0 | `d8155678` |
| `port_SUITE` | 74 | 9 (12.2%) | 10 (13.5%) | 62 | 0 | 1 | 0 | 1 | 0 | 0 | `0b45616` |
| `time_SUITE` | 18 | 14 (77.8%) | 8 (44.4%) | 6 | 0 | 1 | 1 | 2 | 0 | 0 | `e4f61d9b` |
| `zlib_SUITE` | 36 | 36 (100.0%) | 30 (83.3%) | 6 | 0 | 0 | 0 | 0 | 0 | 0 | `e4f61d9b` |
| `prim_file_SUITE` | 41 | 40 (97.6%) | 36 (87.8%) | 4 | 0 | 1 | 0 | 0 | 0 | 0 | `e4f61d9b` |
| `os_SUITE` | 21 | 15 (71.4%) | 14 (66.7%) | 5 | 0 | 0 | 2 | 0 | 0 | 0 | `e4f61d9b` |
| `file_SUITE` | 91 | 83 (91.2%) | 68 (74.7%) | 14 | 0 | 3 | 3 | 3 | 0 | 0 | `e4f61d9b` |
| `gen_tcp_api_SUITE` | 30 | 24 (80.0%) | 0 (0.0%) | 0 | 0 | 0 | 0 | 30 | 0 | 0 | `0b45616` |
| `gen_tcp_misc_SUITE` | 90 | 68 (75.6%) | 0 (0.0%) | 0 | 0 | 0 | 0 | 90 | 0 | 0 | `0b45616` |
| `gen_udp_SUITE` | 47 | 37 (78.7%) | 0 (0.0%) | 0 | 0 | 0 | 0 | 47 | 0 | 0 | `0b45616` |
| `socket_SUITE` | 98 | 43 (43.9%) | 0 (0.0%) | 0 | 0 | 0 | 0 | 98 | 0 | 0 | `0b45616` |
| `inet_SUITE` | 36 | 20 (55.6%) | 11 (30.6%) | 10 | 0 | 0 | 2 | 13 | 0 | 0 | `0b45616` |
| `crypto_SUITE` | 337 | 206 (61.1%) | 183 (54.3%) | 20 | 0 | 3 | 1 | 128 | 2 | 0 | `d8155678` |

### Ten-suite rerun compared with PR #60

PASS percentages use all enumerated cases. The strict rerun leaves the network boot blockers visible in the SKIP column.

| Suite | Cases | PR #60 PASS | Rerun PASS | Δ PASS |
| --- | ---: | ---: | ---: | ---: |
| `gc_SUITE` | 10 | 0 (0.0%) | 3 (30.0%) | +3 |
| `native_record_SUITE` | 11 | 1 (9.1%) | 4 (36.4%) | +3 |
| `record_SUITE` | 14 | 0 (0.0%) | 12 (85.7%) | +12 |
| `ets_SUITE` | 162 | 0 (0.0%) | 17 (10.5%) | +17 |
| `port_SUITE` | 74 | 0 (0.0%) | 10 (13.5%) | +10 |
| `gen_tcp_api_SUITE` | 30 | 0 (0.0%) | 0 (0.0%) | +0 |
| `gen_tcp_misc_SUITE` | 90 | 0 (0.0%) | 0 (0.0%) | +0 |
| `gen_udp_SUITE` | 47 | 0 (0.0%) | 0 (0.0%) | +0 |
| `socket_SUITE` | 98 | 0 (0.0%) | 0 (0.0%) | +0 |
| `inet_SUITE` | 36 | 0 (0.0%) | 11 (30.6%) | +11 |
| Total | 572 | 1 (0.2%) | 57 (10.0%) | +56 |

## Remaining failures

The table ranks observed outcomes in the strict runs. Suite setup outcomes count each case whose body could not run. The broader suite rows group distinct failures with examples.

| Cases | Outcome | Observed blocker and source |
| ---: | --- | --- |
| 265 | SKIP | The four network suites stop in suite setup while starting the kernel test system monitor. A direct `global:init/1` probe reaches `application:set_env/4` and fails with `undef`. On the normal startup path, `logger:allow/2` is also undefined while `proc_lib` reports the crash. The local monitor then requires the legacy `erlang:system_monitor/2` API and runtime monitor events. |
| 91 | FAIL | `ets_SUITE` reaches the testcase bodies. This group reports `badarg` in `get_etsmem/0` around the memory-deallocation and allocator queries. |
| 62 | FAIL | `port_SUITE` reaches the testcase bodies. The failures include unavailable dynamic drivers and port message/exit expectations. Suite teardown also calls the unavailable `code:set_path/1`. |
| 19 | FAIL | `crypto_SUITE` hash and HMAC cases with long vectors exit their testcase worker with `system_limit`. All 19 pass on stock OTP. The raising operation remains unlocalized. |
| 6 | SKIP | `inet_SUITE` reaches the testcase bodies. This group is skipped by the upstream suite with "TC failure with system events". |
| 6 | FAIL | `native_record_SUITE` reaches later checks for record visibility, definition identity, malformed ETF and code deletion. The current term representation cannot distinguish otherwise identical record shapes with different visibility. The former same-name `novalue` failures are absent. |
| 3 | FAIL | `gc_SUITE` reaches the testcase bodies. This group calls legacy `erlang:trace/3` to observe garbage collection. Other failed cases cover heap limits and signal handling. |
| 2 | FAIL | `record_SUITE` passes the disassembly check. The remaining cases exercise tuple record tests and guard semantics. |
| 1 | FAIL | `file_SUITE:zstd` calls the omitted module. Supporting it requires the static `zstd` NIF in `crates/beamrt/src/nif`. |

The stock and native runs both pass the same 183 crypto cases, or 88.8% of the 206 stock passes. Three native AES-GCM bad-key-length cases exceed the testcase timetrap. The `app` and `appup` checks require unsupported `test_server` helpers in both runs. The native `doctests` case reports `FAIL` because `ct_doctest:module/2` is unavailable.

The stock rerun left cases unrun after watchdog deadlines in `socket_SUITE` (33 stock cases unrun), `ets_SUITE` (104 stock cases unrun), and `port_SUITE` (41 stock cases unrun). The native rows include testcase and watchdog timeouts where reported.

Other failures span process semantics, exception and stacktrace formatting, regular expressions, Unicode and collection operations. A shared root cause has not been established for those cases. The timeout column includes testcase timetraps and watchdog deadlines. Its counts alone cannot distinguish runtime stalls from cases whose workloads exceed the configured limits.

## Known distribution gaps

| Status | Area | Difference from OTP 29.1.2 |
| --- | --- | --- |
| OPEN | `spawn/2,4`, `spawn_link/2,4`, `spawn_monitor/2,4`, `spawn_opt/3,5` with a remote `Node` | beamc starts a local process that exits at once with `noconnection` (`spawn_common` and `exit_noconnection_entry` in `crates/beamrt/src/exports.rs`), even while the node is connected. OTP sends a spawn request (`erlang:spawn/4` and the others go through `erts_internal:dist_spawn_request/4`), so the process runs on `Node`. `erlang:spawn_request/5` to a remote node already follows OTP. |

## OTP's boot: the first process

A program whose entry is `init:boot/1` starts as ERTS's first process does: the init process runs `erl_init:start(init, BootArgs)`, compiled from OTP's `erl_init`, with the command line as binaries (`exports.rs`, `Boot::advance`). As in OTP 29.1.2 (`erts/preloaded/src/erl_init.erl`), `erl_init` then:

1. calls `zlib:on_load/0`, `erl_tracer:on_load/0`, `prim_buffer:on_load/0` and `prim_file:on_load/0`, each of which loads ERTS's statically linked NIF library of that name with `erlang:load_nif/2`; `prim_file:on_load/0` first starts its helper process (`prim_file:start/0`, a system process);
2. calls `prim_socket:on_load/0` and `prim_net:on_load/0` if `prim_socket` is loaded;
3. calls `init:boot(BootArgs)`.

beamrt carries those libraries (`nif.rs`, `builtin_library`): `prim_file`, `prim_buffer` and `zlib` (their BIF families), `prim_tty`, `erl_tracer` (a port of OTP's `erl_tracer_nif.c`), and `prim_socket` / `prim_net` on native targets. The driver refuses `--entry init:boot/1` without `erl_init` among the inputs.

Before `erl_init`, the runtime starts `erts_code_purger:start/0` as a system process, as ERTS does.

**Known differences:**

- ERTS also starts `erts_literal_area_collector`, `erts_dirty_process_signal_handler` and `erts_trace_cleaner` as system processes before its first process. beamrt does not start them: their BIFs are `notsup`, and the runtime does their work without them (literal areas, dirty signal handling, trace cleanup).
- `prim_file`'s helper process starts and waits, but receives nothing. OTP sends it `{close, Ref}` for a file whose owner died, and it calls `delayed_close_nif`; beamrt closes such a file itself.
- **A program not booted by OTP** (any other entry) has no `erl_init`; OTP has no such mode. The runtime calls the `on_load/0` of steps 1 and 2, in `erl_init`'s order, for each of those modules the program links (`exports.rs`, `ERL_INIT_ON_LOADS`). Unlike `erl_init`, it calls `prim_net:on_load/0` when the program links `prim_net` without `prim_socket`: in ERTS a missing `prim_socket` means no socket support, here it means tree shaking dropped it (a program that calls only `net:gethostname/0`, say), and `prim_net`'s library still serves the program. A program that links `prim_file` therefore runs `prim_file`'s helper process, as OTP does. Then come the program's own on-load functions (see "On-load functions of a standalone program"), then its entry. A certified executable (`--certified`) runs only its entry: the build refuses the modules and functions that would come before it.

## On-load functions of a standalone program

A program linked without `--keep-boot` runs the `-on_load` functions of its modules in its init process, before its entry, in the order of the on-load table, which is the order of the command line. OTP itself guarantees no order: `init`'s handler collects the modules by prepending (`on_load_loop/2`), and loading can run in parallel. Every module is loaded before any code runs, which corresponds to modules loaded at boot in OTP, not to modules loaded later by the code server. The rule therefore follows `init:run_on_load_handler/2` in OTP 29.1.2 (`lib/erts-17.1.1/src/init.erl` in an installation, `erts/preloaded/src/init.erl` in the source tree):
- OTP compares the exit reason of the process that ran the function with `ok`, so both returning `ok` and `exit(ok)` keep the module.
- If the result is anything but `ok`, the program ends before its entry with `{on_load_function_failed, Module, Result}`. That covers a returned value such as `{error, _}`, any other raised exception, and a NIF library that cannot be loaded. In OTP the same term ends kernel's start, inside `{application_start_failure,kernel,{{shutdown,{failed_to_start_child,on_load,{on_load_function_failed,…}}},{kernel,start,[normal,[]]}}}`. A standalone program has no kernel, so it reports the inner term.
- No later on-load function runs.
- `Result` is what the exit reason of a process running the function would be: `Reason` for `exit`, `{Reason, Stack}` for `error`, and `{{nocatch, Value}, Stack}` for `throw`.

For an `error` or a `throw`, the runtime also sends the `Error in process ~p with exit value:~n~p~n` report that any process ended by one sends, as OTP's emulator does for the process that ran the function. Without a logger nothing prints it, as for any other process. On-load tables in the two older formats carry no module names, so `Module` is `undefined` there.

Programs linked with `--keep-boot` run OTP's own `init`, which applies the same rule. A module whose on-load function needs a dynamic NIF library therefore stops a Wasm program from starting, and a native one when the library is not found. stdlib's `zstd` is such a module: its `on_load() -> ok = erlang:load_nif("zstd", zstd).` raises `badmatch`, so the program ends with `{on_load_function_failed,zstd,{{badmatch,{error,{load_failed,…}}},[…]}}`. It is kept when `raw_file_io_inflate` or `raw_file_io_deflate` from kernel is linked. Leave `zstd.beam` out of the input (the suites above do), or leave out those two kernel modules.

## Calls into a module while its on-load function runs

As in OTP 29.1.2, under `--keep-boot` (checked against OTP by `scripts/test-beamc-on-load-nif-window.py`):

- Another process's external call to the module (direct, `apply`, any export) waits until the on-load function returns. It goes through `resolve_unloaded_export` while `on_load::is_available` is false.
- The loading process reaches the body of a `-nifs` stub (`erlang:nif_error(not_loaded)`) before its `erlang:load_nif/2`, and the NIF after it.
- A fun of the module, running in another process, calls a stub locally and gets the NIF as soon as `erlang:load_nif/2` has loaded it, before the on-load function returns. That is why the stub's `nif_start` check asks only whether the NIF is loaded (`prim.rs` `nif_loaded`), not which process asks.

**Known difference.** The frames of a stub's `not_loaded` error carry no `file`. Its top frame is OTP's `{erlang,nif_error,[not_loaded],[{error_info,#{module => erl_erts_errors}}]}`, as for every failing BIF (see "BIF errors and `erlang:is_builtin/3`"). This is one of the stack trace formatting differences counted under "Remaining failures".

## Calls to a function that does not exist

In OTP, a call to a function that is not loaded goes to the process's error handler, `ErrorHandler:undefined_function(M, F, Args)` (`process_flag(error_handler, ErrorHandler)`, default `error_handler`). The default handler then tries `M:'$handle_undefined_function'(F, Args)` if `M` exports it, and otherwise raises `undef`. beamrt raises `error:undef` at once and calls neither (`exports.rs`, `resolve_call`: `CallResolution::Missing`). It calls the error handler only for a module that exists but whose on-load function has not finished (`resolve_unloaded_export`), as ERTS does. No code is loaded at run time, so a handler cannot load the missing function.

OTP 29.1.2 against beamc on the same program. `eh_dyn` exports `'$handle_undefined_function'/2`, which returns `{handled_by_module, F, Args}`; `eh_probe:undefined_function/3` returns `{handled_by_custom, M, F, A}`; the calls run inside `catch`:

| call | OTP 29.1.2 | beamc |
|---|---|---|
| `eh_dyn:missing(1)`, default handler | `{handled_by_module,missing,[1]}` | `{'EXIT',{undef,[{eh_dyn,missing,[1],[]},...]}}` |
| `no_such_module:nofun(2)`, `process_flag(error_handler, eh_probe)` | `{handled_by_custom,no_such_module,nofun,[2]}` | `{'EXIT',{undef,[{no_such_module,nofun,[2],[]},...]}}` |
| `eh_dyn:missing(3)`, same handler | `{handled_by_custom,eh_dyn,missing,[3]}` | `{'EXIT',{undef,[{eh_dyn,missing,[3],[]},...]}}` |
| `no_such_module:nofun(4)`, default handler again | `{'EXIT',{undef,[{no_such_module,nofun,[4],[]},...]}}` | the same |

## `apply` with long argument lists

`erlang:apply/2,3` copy their argument list into x registers. OTP 29.1.2 (`erts/emulator/beam/beam_common.c`, `apply` at lines 1440-1525, `apply_fun` at 1735-1760) checks `M` and `F` first (`badarg`), walks the list into at most `MAX_REG - 1` registers (`MAX_REG` = 1024, `erl_vm.h:55`) and raises `system_limit` past that, raises `badarg` for an improper list, then looks the function up: no function has more than `MAX_ARG` = 255 arguments (`erl_vm.h:54`), so 256 to 1023 arguments end in `undef`. The `system_limit` comes at the 1024th cell, before the tail is looked at, so an improper list of 1024 cells or more is `system_limit`, not `badarg`. An apply layer is no extra reduction: a call through one, two or three nested `apply/3` layers costs what the direct call costs, and the unwrapping of nested layers (as many as the argument term is deep, an iterative loop) is not counted in reductions, as in OTP. beamc has no automated check of that: a process's `process_info(reductions)` is updated at the end of its time slice, so one call's cost is not visible; the evidence is the OTP measurement.

beamc follows this since APPLY-OTP-DIVERGENCE (`crates/beamrt/src/exports.rs` `resolve_call`, `apply_past_max_arity`; e2e `e2e_apply_long_argument_lists_follow_otp`). Before, every apply layer charged one reduction of its own, 256 or more arguments were `badarg`, and an improper list was `badarg` whatever its length.

| Status | Call | OTP 29.1.2 | beamc |
|---|---|---|---|
| KEPT DIFFERENT | `apply(Fun, Args)` with `length(Args)` ≥ 256 | the fun's arity is compared in 8 bits (`fun_arity`, `erl_fun.h:92-93`: `(thing_word >> FUN_HEADER_ARITY_OFFS) & 0xFF`, against the list length in `call_fun`, `beam_common.c:1629-1630`): `apply(fun(X) -> {x, X} end, lists:seq(1, 257))` returns `{x, 1}`, `apply(fun() -> zero end, lists:seq(1, 256))` returns `zero`, `apply(fun m:k/1, lists:seq(1, 257))` calls `m:k(1)` | `{badarity, {Fun, Args}}`: no fun has that arity, and calling it with the first `Args rem 256` arguments is a wraparound, not a semantics. Repro: the three calls above on `erl -noshell` (OTP) and in a beamc-built program. |

## BIF errors and `erlang:is_builtin/3`

- **The failing BIF's own frame.** A BIF called through the runtime that fails puts its own frame `{M, F, Args, Info}` on top of the stack trace, as OTP 29.1.2's `save_stacktrace` does (`erts/emulator/beam/beam_common.c`). Only that frame is built when the BIF fails; the rest of the trace stays as raw return addresses until the program reads the stack trace (`try ... catch error:badarg -> ...` in a loop builds nothing more). `Info` is `[{error_info, #{module => Mod}}]`, where `Mod` is the module OTP names for that BIF module: `erl_erts_errors` for `atomics`, `counters`, `erlang`, `erts_internal` and `persistent_term`; `erl_kernel_errors` for `code` and `os`; `erl_stdlib_errors` for `binary`, `ets`, `lists`, `maps`, `math`, `re` and `unicode`. For any other module `Info` is `[]`.
- **The caller's frame instead.** `erlang:error/1,2,3`, `exit/1` and `throw/1` keep the caller's frame, as in OTP.
- **Builtins for Erlang functions.** The same frame appears when beamrt runs as a builtin a function that OTP defines in Erlang and that raises with `error_info`. Examples are `erlang:list_to_integer/1,2`, `binary_to_integer/1,2`, `atom_to_binary/1`, `binary_to_atom/1`, `binary_to_existing_atom/1` and `binary:bin_to_list/1,2,3`.
- **`erlang:is_builtin/3`** answers as OTP 29.1.2 does for every exported function of the OTP modules: `true` for exactly its 556 BIFs. beamc's BIF table (`ssa/bifs.rs`, `is_otp_bif`) also lists `erlang:system_monitor/0,1,2`, which OTP 29 defines in Erlang; `erlang:is_builtin/3` answers `false` for them (`bif_apps.rs`, `OTP_ERLANG_WRAPPERS`).
- **Check.** `scripts/test-beamc-bif-errors.py` compares with OTP's output, byte for byte, 62 calls through `apply/3` (30 names), `is_builtin/3` and `function_exported/3` for 37 name and arity pairs, and the BIF frame through `catch` and through a re-raise of a caught stack trace.
- **Known differences, not covered:**
  - **BIFs that compiled code evaluates inline** (arithmetic, `element/2`, `hd/1`, `tuple_size/1`, comparisons and other guard BIFs in a function body) do not go through the runtime. When they fail, the stack trace still has no frame of their own; OTP's has one.
  - **`error/2` with an improper argument list** (`error(R, [a | b])`): OTP puts the list in the top frame of the stack trace, in place of the arity. beamrt keeps the arity there.
  - **No `file` in a frame's location.** A compiled function's frame has `[{line, L}]`; OTP's has `[{file, F}, {line, L}]`.
  - **`raise/3` called through the BIF table** (`apply(erlang, raise, [C, R, St])`, a fun of it): with a valid class the exception gets the caller's stack trace, not `St` as in OTP. With an invalid class it raises `badarg`, where OTP returns the atom `badarg`.
  - **`error_info`'s `cause` key** appears only for `re`. OTP also gives one for, for example, `ets` (`cause => id` for a table that does not exist).
  - **Builtins standing in for Erlang functions** when the program does not link their module, for example `erlang:spawn/1..4`, `binary:replace/3,4` and `lists:reverse/1`, also get the BIF frame with `error_info`. In OTP, some of these raise without `error_info`; `lists:reverse(foo)` is a `function_clause` there. `test-beamc-bif-errors.py` links all of erts, kernel and stdlib, so it does not exercise this case.

## ETS and BIFs without side effects at the edges of their arguments

Checked against OTP 29.1.2 by calling each function with every combination of a set of edge-case arguments (#2152: 342,829 calls of `erlang`, `binary`, `maps`, `lists`, `unicode` and `math` BIFs; #2156, #2157: 5,704 ETS calls on the four table types). Tests: `e2e_bif_arguments_answer_as_otp`, `e2e_ets_arguments_answer_as_otp`.

**Known differences:**

| | OTP 29.1.2 | beamc |
|---|---|---|
| `ets:new(T, [compressed])` | objects are stored compressed | stored as they are; `ets:info(T, compressed)` is `true` |
| traversal of a `set`, `bag` or `duplicate_bag` (`first`, `next`, `tab2list`, `select`, ...) | ERTS's hash order | another order; ETS leaves it open |
| `ets:info(T, memory)` | ERTS's allocation | beamrt's own |
| `ets:safe_fixtable(T, true)`, then `ets:info(T, fixed)` | `true` | `false`: no fixation is recorded (tables are never rehashed under a traversal) |
| `ets:safe_fixtable(T, true)` on another process's `private` table | `badarg` | `true`: access is not checked |
| `ets:info/1,2` of a reference that never was a table | `badarg`; `undefined` for a deleted table | `undefined` for both |
| `binary:compile_pattern/1` of one pattern | `{bm, Reference}` | `{bm, Pattern}`; the type is opaque |
| `binary:referenced_byte_size/1` of a binary that was appended to | the size of the allocation | the bytes in use |
| `erlang:posixtime_to_universaltime(-(1 bsl 59) - 1)`, a date about 18 billion years back | `{{-18267312070,10,25},{17,1,51}}` | the 26th, as the Gregorian rules give |

## Atoms that exist

`list_to_existing_atom/1`, `binary_to_existing_atom/1,2`, `binary_to_term/2` with `safe` and `enif_make_existing_atom` know the atoms that OTP 29.1.2's emulator makes before anything runs: those of `atom.names` and `bif.tab`, the names of HTTP headers and methods, and those of the network driver (`crates/beamrt/src/erts_atoms.txt`). They know those of the program's modules and those made since, too (`e2e_existing_atoms.erl`).

**Known differences:**

- **The atoms of OTP's own modules** exist only if the program links the module. In OTP the preloaded modules, `kernel` and `stdlib` have brought theirs before a program starts.
- **A few other names of the emulator's C code** (such as `characters_to_utf8_trap` in `erl_unicode.c`, and the network driver's for SCTP) are not in the list.
- **The runtime's own words that are not in the list** (such as `put_chars`, `nofile`) exist from their first use on, or if the program has them.

## Map iteration order

**Known difference.** OTP leaves the order of a map's elements unspecified (`maps:to_list/1`: "in any order"), and beamrt's order differs from OTP 29.1.2's:

- **Maps of more than 32 keys.** OTP hashes keys with `erts_map_hash` (32 bits, salted) into a 16-way HAMT that rehashes after 8 levels (`erts/emulator/beam/erl_map.h`). beamrt hashes with `term::hash_term` (64 bits) into a 32-way HAMT (`map.rs`). Different hashes and branching give different orders.
- **Maps of up to 32 keys with atom keys.** OTP sorts atom keys by their index in the atom table (`erts_cmp_flatmap_keys`, `erts/emulator/beam/erl_utils.h`); beamrt sorts them in term order. `maps:keys(#{b => 1, a => 2, c => 3})` is `[c,b,a]` on OTP and `[a,b,c]` on beamc. Small maps with other keys have the same order on both.
- **Literal maps of more than 32 keys** (status: open, owner RC; not scheduled: same class as the runtime HAMT order divergence above; revisit after b1). beamc emits every literal map as a flat map in its serialized order (`crates/beamc-core/src/encode/mod.rs`, `LitNode::Map`), and the OTP compiler serializes a map literal in term order; OTP loads one of more than 32 keys as a hashmap and iterates it in hash order. `maps:keys/1` of the literal `#{k1 => 1, ..., k40 => 40}` is `[k25,k10,k5,k24,...]` on OTP 29.1.2 and `[k1,k10,k11,...]` on beamc. Measured 12-18 (lead ruling read 12-18 05:11 UTC): a module whose `main/0` calls `erlang:display({map_size(M), maps:keys(M)})` and `erlang:display(M)` for the literals of 32, 33 and 40 keys `k1 => 1, ...`, built with beamc on main `ea6c0f648` (production build: the `hello88` OTP boot closure minus `hello` plus this module, `--emit exe --entry init:boot/1 --keep-boot start.boot -s <module> main -s init stop`, the command of `scripts/headline/b3.py`) and run with `erl -noshell -s <module> main -s init stop`. 32 keys: the same output in this case (both sorted). 33 and 40 keys: different from 33 on, OTP in hash order (`[k25,k10,k24,k23,k30,...]`), beamc sorted (`[k1,k10,k11,...]`). A static scan of the literals of the 88 `hello88` modules (`beam_disasm`, maps nested in other terms included) finds no map of more than 32 keys, so `hello88` does not meet this and it does not block b1. The certified build refuses a literal map of more than 32 keys (`mach_verify/cert.rs`, reason 81): such a literal also iterates in another order than the equal map beamrt builds at run time (a HAMT), while its value (`=:=`, compare, hash, lookup, merge) agrees (`beamrt` test `literal_flat_map_value_matches_runtime_map`). Literal maps of up to 32 keys are admitted when their keys are stored in beamrt's flat-map order (small integers by value, then atoms by name; reason 89 refuses any other order or key type, except in a map of at most one key). The OTP compiler serializes them in term order, the same order on these keys (census 12-21 of all 1321 OTP 29.1.2 modules: 1344 literal maps of up to 32 keys with small-integer or atom keys, none out of order; 3 with other keys, all in `edlin_key:key_map/0`, refused; one of 69 keys, in `edlin_key:normal_map/0`, refused).

Comparisons that sort first see no difference; `tools/diff-fuzz/diff_beam.py` and the e2e fixtures sort keys and pairs. Two kinds of output are not covered by that:

1. Unsorted printing and iteration of a map: `~p` / `~w`, `maps:to_list/1`, `maps:keys/1`, `maps:fold/3`, iterators.
2. The bytes of `term_to_binary/1,2` of a map, which follow the iteration order. The decoded term is the same.

Matching OTP's order for large maps would need OTP's map hash and HAMT shape, a change of the `HDR_MAP` layout. Matching it for small maps would need OTP's atom numbering. Neither is planned while no user depends on OTP's bytes.

### Iterators that have been used

A map comprehension over `{K, V, Iterator}` first checks the iterator (`erts_internal:mc_iterator/1`). For an ordered
one, `{K, V, [Keys | Map]}`, OTP 29.1.2 looks for the first `max(1, Reductions div 32)` of the `Keys`
(`erts_internal_map_next_3`, `erl_map.c`), so its answer depends on how much of the turn is left. Measured, with one key
that is not in the map: at the start of a turn it is found among the first 124, after 3000 reductions among the first 31,
after 3990 only if it is the first. beamrt looks for all of them, in as many turns as that takes. An iterator with such a
key, which only a program that puts it together itself can have, is always refused at once; OTP may refuse it only when
the comprehension gets there.

## Order of the process dictionary

`get/0`, `get_keys/0,1`, `erase/0` and `process_info(Pid, dictionary)` have the entries in the order of the hash table, as
in OTP, where the documentation names none either. The hashes differ, and so does the order. What prints or compares such
a list sorts it first.

## `demonitor/2` with `flush`

OTP 29.1.2 runs `receive {_, Ref, _, _, _} -> ... after 0 -> ... end` (`erts_internal:flush_monitor_messages/3`), which
also looks at the messages that come while it goes through the mailbox. beamrt looks at those that are there when the
monitor is removed, and at no others, so that it ends however fast messages come. A `'DOWN'` that is still on its way then
is dropped by both, for want of a monitor. The one difference: a message of that form that a process has made itself and
that comes while the mailbox is gone through stays there, and OTP removes it.

## Runtime-provided I/O servers

A program built without kernel still gets two I/O servers from `beamrt` (`crates/beamrt/src/stdio.rs`). They are a deliberate deviation, so that OTP's unmodified `io` module works: on a real BEAM without kernel there is no process behind either name. Both are system processes. Like every live process, they appear in `erlang:processes/0` once started. They keep an executable alive only while they have work: it ends once they have written what they were sent.

| Name | Started | Writes | Without kernel on a real BEAM |
| --- | --- | --- | --- |
| `user` (`standard_io`) | On the first lookup of a process's group leader. OTP-boot programs set their own group leaders, so it does not start there. | fd 1; reads fd 0 | No `user` process |
| `standard_error` | When the program is initialized, before any of its code runs, unless the program contains a module named `standard_error` (kernel's), whose server owns the name once kernel starts it. It is found by name, and starting it on a name lookup would race with concurrent first lookups. | fd 2; input requests answer `{error, {request, Request}}` | No `standard_error` process |

Who owns the name `standard_error` is decided when the program is linked, so `register/2` has no special case for it. The test is whether the linked program contains a module named `standard_error`. With tree shaking, an input module is kept when its name appears as an atom in any kept module (`crates/beamc-driver/src/treeshake.rs`). So `io:format(standard_error, ...)` anywhere in the program keeps kernel's `standard_error.beam` whenever that file is among the inputs.
- A program without such a module gets the runtime's server, and `registered/0` lists `standard_error` from the start. While the name is taken, `register(standard_error, Pid)` is `badarg`, as for any name; otherwise the usual rules apply.
- A program with the module gets no runtime server. As in OTP, the name is there once kernel's `standard_error` server runs. Before that, `whereis(standard_error)` is `undefined` and `io:format(standard_error, ...)` is `badarg`.
- A program that does not start kernel should therefore not have kernel's `standard_error.beam` among its inputs.

## When the `user` I/O server ends

In OTP 29.1.2 `user` is a `group` server that traps exits (`group.erl:133`): an exit signal other than `kill` from an unrelated process is a message it ignores. It ends when killed, or when it fails. `user_drv` links to it and traps exits; when `user` ends with a reason other than `shutdown`, `user_drv` starts a new `group` server and registers it as `user` unless another process has the name (`user_drv.erl:582-587`, `start_user/0` at :379-385, `group.erl:122-127`). This is a dedicated branch, not supervision (kernel's `user` child is `temporary`, `kernel.erl:148-151`), and `init` sets `user = start_user()` in all three start-up branches (`:196`, `:202`, `:215`), not only under `-noshell`.

beamc's `user` is the runtime's portable service (`crates/beamrt/src/stdio.rs`). It ends when killed, or with `system_limit` when compiled code it runs for a `{put_chars, Enc, M, F, A}` request exhausts its stack reservation (#1763, `v2026.12.24`; the instance continues).

- **`v2026.12.24` and earlier:** the service did not trap exits, so any exit signal but `normal` ended it, and it was never restarted.
- **Now (OTP-aligned):** the service traps exits, and the runtime restarts it under OTP's conditions: any reason but `shutdown`, the name taken only if free, no retry limit or delay (`stdio::service_exited`, called from the scheduler's `finalize`).

Measured with the same program on both sides: kill `user`, wait for its `'DOWN'`, then do I/O. OTP: `erl -noshell` (OTP 29.1.2), with `exit(GL, kill)`, since OTP has no stack reservation to exhaust; beamc: the #1763 stack-exhaustion case. The other two lines come from the `hello88` OTP boot closure built with beamc, and from the logger source.

| After `user` ends | OTP 29.1.2 | beamc `v2026.12.24` and earlier | beamc now |
| --- | --- | --- | --- |
| fd 1 | stays open | stays open | stays open |
| `whereis(user)` | a new pid, started by `user_drv` | `undefined` | a new pid |
| `io:format(user, ...)`, `io:put_chars(user, ...)` from any process | write to stdout, return `ok` | `error:badarg` (no process has the name; `io.erl` `conv_reason(arguments)`) | write to stdout, return `ok` |
| `io:format/1` in a process whose group leader is the old `user` | `error:terminated` | `error:terminated` | `error:terminated` |
| logger (`logger_std_h` writes `standard_io` with `io:put_chars(user, ...)` and falls back to stderr on error, `logger_std_h.erl:680-686`) | stdout | stderr (`Failed to write log message to stdout, trying stderr`) | stdout |
| `exit(user, shutdown)` or another reason but `kill` | ignored | ends `user` (not restarted) | ignored |
| a `get_line` or `get_chars` request to the new `user`, with input still to come on stdin | `{error, enotsup}`: `user_drv` keeps the old server as its current group and refuses reads from any other (`user_drv.erl:496-504`), so stdin is no longer read | no process has the name | `{error, enotsup}` |

`error:terminated` comes from `io.erl` `execute_request` (the server's `'DOWN'` gives `{error, terminated}`, kept by `conv_reason(terminated)`). Processes keep the group leader they had, as in OTP: the new server gets the name `user`, not the old server's clients.

Tests: `e2e_user_io_stack_exhaustion_ends_only_the_io_server` (the #1763 case, then rows 2-4 through the I/O protocol, as `io.erl` speaks it), `e2e_user_io_ignores_exit_signals_other_than_kill` (the `exit(user, shutdown)` row) and `e2e_user_io_restarted_user_refuses_input` (the input row: the old server reads a line, is killed, then the test writes another line and closes stdin). The expected outputs equal OTP 29.1.2's for the same module, with `killed` for `system_limit` in the first. Through the `io` module and `logger` they were measured with the `hello88` OTP boot closure built by beamc: after `exit(user, kill)` `whereis(user)` is a new pid, `io:format(user, ...)` and `io:put_chars(user, ...)` return `ok` and write stdout, `io:format/1` with the old group leader raises `error:terminated`, and `logger:error/1` output reaches stdout (as the line `DEFAULT FORMATTER CRASHED` in that closure, which has no `logger_formatter`: #1816, also without killing `user`).

## Host name lookups (`inet_gethost`)

The kernel's `native` resolver (`inet_gethost_native`) talks to OTP's helper program `inet_gethost`; an executable that carries its own release tree has the program served inside the runtime (`crates/beamrt/src/port/inet_gethost.rs`). OTP's program asks `gethostbyname` / `gethostbyaddr` for IPv4, which give the host's name, its aliases and every address, and `getaddrinfo` / `getnameinfo` for IPv6, which give the canonical name only (`erts/etc/common/inet_gethost.c`).

- **`v2026.12.25` and earlier:** IPv4 went through `getaddrinfo` / `getnameinfo` too, so a reply had no aliases: `inet:gethostbyname("localhost")` gave `h_aliases = []` where OTP gives the aliases the C library's resolver has (for example `ip6-localhost` and `ip6-loopback` from `/etc/hosts`), and resolver errors were mapped from `EAI_*` codes, so `no_recovery` and `no_data` never occurred.
- **Now (OTP-aligned):** IPv4 asks the same resolver calls in their thread-safe form (the program's workers are threads here, processes in OTP): `gethostbyname_r` / `gethostbyaddr_r` on Linux (glibc, musl); `getipnodebyname` / `getipnodebyaddr` on macOS; on OpenBSD, which has no reentrant form, `gethostbyname` / `gethostbyaddr` under one process-wide lock held until the entry is copied. Errors come from `h_errno` as in the C program's `map_netdb_error`. On OpenBSD the IPv4 lookups therefore run one at a time, so one slow lookup delays the others; OTP's program runs them in parallel worker processes (same answers, different timing). IPv6 still asks `getaddrinfo` / `getnameinfo`; a reply now carries no name when the C library gives no canonical name (macOS for a numeric address), as the C program's, where it used to carry the name asked for: `inet_gethost_native` puts that name in, so `inet:gethostbyname/2` gives the same entry. The runtime does not read `/etc/hosts` itself: the C library's resolver (nsswitch, hosts file, DNS) decides, as for OTP's program.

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

## Off-heap binaries under `max_heap_size`

With `include_shared_binaries => true`, `max_heap_size` also counts the refc binaries a process references, as OTP counts `bin_old_vheap` and the off-heap overhead (`erl_gc.c`, `has_reached_max_heap_size`). A binary grown in place by `<<Acc/binary, X/binary>>` is charged for the bytes each append adds, as OTP's `update_wb_overhead` does (`erl_bits.c`), so appending up to N bytes charges about N bytes.

One difference remains: OTP keeps one `BinRef` per buffer and points every binary that extends it at that `BinRef`, while beamc gives each of them its own ProcBin. After a collection, beamc counts every live one at its full size. A process that keeps many of the intermediate binaries of one buffer alive (each `Acc` of a fold, say) is therefore counted for each of them, where OTP counts the buffer once.

## Memory exhaustion

As in OTP, an allocation the memory is not there for ends the whole instance: a native
program, or a Wasm instance. OTP's `erts_alc_fatal_error` calls
`erts_exit(ERTS_DUMP_EXIT, "Cannot allocate …")` (`erts/emulator/beam/erl_alloc.c`), which
writes a crash dump and exits with status 1. beamrt writes no crash dump: it prints
`beamrt: fatal: out of memory: cannot allocate <N> bytes` on stderr and exits with status 75
(`EX_TEMPFAIL`), or on Wasm traps after recording the reason for the host
(`beamrt_wasm_fatal`, see `docs/wasm-host-contract.md`). No process gets a catchable
exception. `error:system_limit` is raised only for sizes beyond what can be represented, as
OTP's bit syntax raises it when a size overflows (`erl_bits.c`). `max_heap_size` keeps its
per-process OTP semantics: the process alone ends, with reason `killed`.

Integer arithmetic has the same kind of bound. OTP raises `system_limit` when the integer result
of `+`, `-` or `*` needs more than `BIG_ARITY_MAX` = 65,535 digits of 64 bits (`erl_term.h`,
`erl_arith.c` `do_big`). The reference semantics follows OTP (`Spec/PureBif.lean` `intFits`),
and so does beamrt for `+`, `-` and `*` (#1225): `bignum::BIG_ARITY_MAX` is the same bound, and
the `big_limit` fixture checks the compiled program against OTP 29.1.2 on both sides of it. The
other operations that build integers, where OTP 29.1.2 does not always hold the limit, are in
[Integer size limit](#integer-size-limit).

In bit syntax construction, OTP's boundary itself depends on the JIT architecture. Both raise
`system_limit` for a size operand that is not a small integer, and x86-64 otherwise only for
a bit count past a signed 64-bit number (`x86/instr_bs.cpp`). arm64 also raises it whenever
the unit is not 1 and the size is 2^52 or more (`arm/instr_bs.cpp`): on OTP 29 arm64
`<<1:(1 bsl 52)/unit:8>>` is `system_limit`, while `<<1:(1 bsl 51)/unit:8>>` and
`<<1:(1 bsl 57)>>` try to allocate and end the VM. beamc takes the x86-64 rule on every
target: a bit count that is a non-negative signed 64-bit number is allocated, unless the
target cannot hold that many bytes (a wasm32 binary of 2^31 bytes or more is
`system_limit`). For a unit above 1 with 2^52 ≤ size and size × unit ≤ 2^63 − 1, beamc
therefore differs from OTP on arm64: OTP raises a catchable `system_limit`, beamc allocates,
and memory that is not there ends the instance.

Like OTP, a construction sizes every segment before it writes any, so a size error of a later
segment wins over a value error of an earlier one. Where the segment sizes add up past 2^64
bits, beamc raises `system_limit` in that size pass; OTP adds them without a check there.

Where the boundary lies:
- **The runtime's own allocations** end the instance. This covers the process heaps, messages, ETS, ports, runtime modules such as `prim_file` and `zlib`, and Rust's `Vec` and `Box` inside the runtime.
- **The `erl_nif` allocation functions** keep OTP's contract. As in OTP 29 (`enif_alloc` and `enif_realloc` are `erts_alloc_fnf`, `erl_nif.c`), `enif_alloc` and `enif_realloc` return `NULL`, and `enif_alloc_binary` and `enif_realloc_binary` return 0, when the memory is not there; the NIF must act on it.
- **On Wasm, `beamrt_wasm_alloc`** returns 0 to the host.

A broken invariant of the runtime is reported the same way, as an internal error, not as memory running out. A collection that leaves fewer free words than its heap check needs is one. Natively it calls `abort()`, leaving a core dump as OTP's `ERTS_ABORT_EXIT` does; on Wasm it traps with kind 2.

`libbeamrt.a`, the archive every program links, carries the runtime's global allocator. The archive is built by `crates/beamrt-static` (`cargo build --profile runtime -p beamrt-static`). The runtime library itself (`crates/beamrt`, a Rust library) defines none, so Rust hosts that link it keep their own allocator. Those hosts are the compiler's tests and the benchmarks, and in them a failed allocation is Rust's default abort.


## Integer size limit

No integer has more than 65535 64-bit digits (OTP's `BIG_ARITY_MAX` on 64-bit,
`beamrt::bignum::BIG_ARITY_MAX`). Every operation whose integer result would need more raises
`system_limit`, as OTP's `big_norm` makes it: `+ - *`, `bsl`/`bsr`, `band`/`bor`/`bxor`/`bnot`,
`binary_to_integer`, `list_to_integer` (with OTP's order of text checks: a text of more than
4194304 characters, or 1262611 in a base of 10 or more, is `system_limit` before its digits are
looked at, then a non-digit is `badarg`; a list's first `digits_per_small + 1` digits are read
as a small first) and `binary:decode_unsigned`; `binary_to_term` of a larger bignum is
`badarg`, an integer segment of a binary match that would be larger fails the match, and
`erlang:convert_time_unit/3` and `erlang:time_offset/1` raise `badarg` when the product
`To * Time` they compute first is past the limit. `crates/beamc-driver/tests/float_fixtures/big_limit.erl` checks this against
OTP 29.1.2. Where OTP 29.1.2 itself does not hold the limit, beamc does:

| Expression (`W = 64 * 65535`, `Max = 2^W - 1`) | OTP 29.1.2 | beamc |
| --- | --- | --- |
| `binary:decode_unsigned(<<1, 0:W>>)` | an integer of 65536 digits (it prints and compares, but `X band X` is `[]` and `binary_to_term(term_to_binary(X))` is `badarg`) | `system_limit` |
| `(-Max) band -2` | a malformed term (`X < 0` is `false`) | `system_limit` |
| `(-Max) band -(1 bsl (W - 1))` | `badarith` | `system_limit` |
| `<<X:(W + 1)>> = <<1:1, 0:W>>` | segmentation fault | the match fails |

## Runtime failures (panics, stack overflow)

A broken invariant of the runtime ends the whole instance, as OTP's `erl_exit`/`ERTS_ABORT_EXIT`
ends the node:
- **A panic** of the runtime on any thread (a failed `expect`, an `unreachable!`, a thread or
  descriptor that could not be had) aborts the native program after one line
  `beamrt: fatal: internal error: panic at <file>:<line>: <message>` on stderr (`SIGABRT`, a
  core dump), or on Wasm records `FATAL_INTERNAL_ERROR` and traps. Every program installs this
  panic hook at start, so the ending does not depend on the build's panic strategy or on which
  thread panicked. The `runtime` archive (Cargo profile `runtime`, what programs link) is built
  with `panic = "abort"` on every target; the `debug` and test archives still unwind, and the
  panic hook ends the instance there all the same. A Rust host's `Proc` body that panics no longer exits its process with
  `{rust_panic, Message}`: it ends the instance too.
- **A fatal line is best effort**: it is written only when stderr can take it at once; when
  stderr is not writable (a full pipe nobody reads, for one) it is skipped and the instance
  ends immediately, with the same status. When stderr says it can take the line but the write
  waits all the same, the instance ends the same way after at most one second, unless a signal
  cannot interrupt the write (a file on a network disk that does not answer) or the program
  calls `os:set_signal(sigalrm, _)` within that second.
- **An OS stack overflow** of a scheduler thread hits the thread's guard page and ends the
  native program with `SIGSEGV`. Process stacks are checked by the runtime itself.

## Per-process stack reservation

OTP has no separate limit on a process's stack: its stack shares one block with the heap and
grows with it, under `max_heap_size` if that is set, until memory runs out and the node ends.
beamc runs compiled code on a separate stack per process with a fixed size, and ends just the
process when it is used up. Certified and other images behave alike.

- **Native targets**: compiled code runs on a separate native stack per process, committed
  lazily inside a fixed virtual reservation: 64 MiB for a spawned process and 1 GiB for the
  init process of a standalone executable (OpenBSD, which charges a whole writable mapping to
  `RLIMIT_DATA`: 1 MiB and 64 MiB; `crates/beamrt/src/exports.rs` `COMPILED_STACK_RESERVE`,
  `INIT_STACK_RESERVE`). The reservation cannot grow later: frames hold addresses into the
  stack (catch frames, frame pointers, the frames of Rust-native bodies), so a stack cannot
  move to a larger mapping. Its size is an address-space budget: 64 MiB × 2^20 processes
  (OTP's default process limit) is 64 TiB, half of the 128 TiB of user address space on
  x86-64 Linux, leaving the other half for heaps; twice that would fill the address space at
  the same process count. When reserving a new slab of stacks fails, the spawn that needed it
  is refused (below). So the process limit on native targets is set by the address space, and
  `erlang:system_info(process_limit)` reports it: the stacks the address space holds, at most
  2^21 of 64 MiB in 128 TiB on x86-64 Linux, fewer with the heaps (`exports::process_limit`:
  the user address space less a soft `RLIMIT_AS`, or `RLIMIT_DATA` on OpenBSD, divided by
  `COMPILED_STACK_RESERVE`, at most OTP's largest `+P`, `1 bsl 27`). OTP 29.1.2 reports its
  `+P`, 1048576 by default. The address bits are each system's default; on a kernel with
  fewer (AArch64 Linux with 39-, 42- or 47-bit virtual addresses) the value is above the real
  limit. That value is an upper bound and is not checked. A spawn from Erlang code reaches the
  process limit when its stack cannot be reserved (the slab `mmap` fails: the address space is
  used up, or on OpenBSD `RLIMIT_DATA`; under Linux `vm.overcommit_memory=2` the reservation
  also counts against the commit limit, so there the refusal can also mean that limit is used
  up). It is then refused as in OTP, and the instance runs on (`scheduler::spawn_stack`):
  `spawn`, `spawn_link`, `spawn_monitor` and `spawn_opt` raise `error:system_limit`;
  `spawn_request` returns its reference and replies `{Tag, Ref, error, system_limit}` unless told
  not to reply on error; a remote node's spawn request is answered `system_limit`. Like OTP, a
  refused local spawn logs the error report `Too many processes`; OTP also logs it for a remote
  node's request (to the requester's group leader, `erl_create_process`), beamrt does not. At the
  first refusal the address space has no room left for another stack slab (1 GiB for the 64 MiB
  class), so a heap that needs a new mapping soon after can fail too, and that still ends the
  instance. Any memory failure after the reservation (committing or touching stack pages, heap
  allocation) still ends the instance, and so does a stack the runtime cannot reserve for a
  process it starts itself (standard I/O, the init process, runtime helpers). On Wasm, where a
  stack is not a reservation, nothing refuses a spawn and `process_limit` is `1 bsl 27`, OTP's
  largest, which is not a bound the target reaches: linear memory, at most 4 GiB, ends the
  instance much sooner.
- **Wasm**: a process stack is a chain of chunks in linear memory, at most 64 MiB in all
  (`crates/beamrt/src/wasm_stack.rs` `MAX_STACK_BYTES`).

At the end of its stack, the rest of the instance runs on in both cases, but the two
targets differ:
- **native**: the process exits with reason `system_limit` (`grow_stack_impl` →
  `stack_exhausted`, `crates/beamrt/src/exports.rs`); no `catch` sees it;
- **Wasm**: the call raises `error:system_limit` (`wasm_stack::grow` → `exports::fail`), which a
  `try ... catch error:system_limit` can catch; uncaught, the process exits with
  `{system_limit, Stacktrace}`.

Measured against OTP 29.1.2 on x86-64 Linux, with the 64 MiB reservation of a spawned process
(the bounds below scale with it: 1 MiB on OpenBSD, 1 GiB for the init process, and with the
frame size), a process running `rec(N) -> 1 + rec(N - 1)` or an unbounded non-tail recursion,
its parent reading the `'DOWN'` reason:

| Case | OTP 29.1.2 | beamc |
| --- | --- | --- |
| Body recursion 3·10^6 levels deep | completes | completes |
| Body recursion 10^7 levels deep | completes | the process exits with `system_limit` |
| Unbounded body recursion | the node ends: `eheap_alloc: Cannot allocate … (of type "heap")`, crash dump | the process exits with `system_limit` within about a second; the instance runs on |
| Unbounded body recursion under `max_heap_size` (`kill => true`) | the process exits with `killed` | the process exits with `system_limit`: `max_heap_size` does not count the stack, and the stack limit is reached first |

A process stack must also lie above `2^31 + 64` in the address space, so that compiled code's
stack check cannot wrap (`asm_ctx::MIN_STACK_LO`). If the system maps a stack lower than that,
even after a second attempt that asks for an address at the bound, the instance ends as on
memory exhaustion, with the line
`beamrt: fatal: a process stack was mapped at <address>, below the lowest address compiled code supports (<bound>)`.

## `re`: what a search from an offset sees before it

With `unicode` and an `offset` above zero, PCRE2 checks the subject, and looks at it, from `max_lookbehind` characters before the offset only: what is before that is the start of the subject for `\b`, `\B` and lookbehind (`check_subject` in `pcre2_match.c`). `max_lookbehind` is the longest single lookbehind of the pattern, at least 1 with `\b` or `\B`; one within another does not add to it. So a lookbehind with `\b`, `\B` or another lookbehind in it can see too little.

**Known difference:** beamrt always sees the whole subject, as OTP does without `unicode`:

| Call | OTP 29.1.2 | beamrt |
|---|---|---|
| `re:run("aaa", "(?<!\\Ba)", [unicode, {offset, 2}])` | `{match,[{2,0}]}` | `nomatch` |
| `re:run("Ac11", "(?<=(?>(\\B\|c))?)", [unicode, {offset, 2}])` | `{match,[{2,0},{1,1}]}` | `{match,[{2,0},{2,0}]}` |

In OTP, too, both calls answer as in beamrt without `unicode`, or if `(?:(?<=zzzz)y)?`, which matches nothing here, is added to the pattern.

## `re`: where OTP's own answer is a mistake

OTP 29.1.2 answers these calls by accident of how `re.erl` and `erl_bif_re.c` work. beamrt gives what the documentation says, or what the same call gives in another form:

| Call | OTP 29.1.2 | beamrt |
|---|---|---|
| `re:run("b", "(?J)(?<n>a)\|(?<n>b)", [{capture, [n], list}])`: groups that share a name by `(?J)`, without `dupnames` | `{match,[[]]}` | `{match,["b"]}`, as with `dupnames` |
| `re:run("ab", "(a)(b)", [global, {capture, first, list}, {capture, all}])`: the type of an earlier `capture` stays, only with `global` | `{match,[["ab","a","b"]]}` | `{match,[[{0,2},{0,1},{1,1}]]}`, the last one counts |
| `re:split("aab", "\|aa\\K")`, `re:replace("ab", "\|.b?\\K.?", "x", [global])`: a match that begins before the one before it ended | `badmatch` in `re:do_split/6`, `function_clause` in `re:do_mlist/5` | what is between them is taken as empty |
| `re:replace("ab", "a", "\\g{1")`: a template that ends within `\g{` | `{badmatch,...}` in `re:precomp_repl/1` | `badarg` |

The limits on the work of a search, `{match_limit, N}`, `{match_limit_recursion, N}`, `(*LIMIT_MATCH=N)`, `(*LIMIT_DEPTH=N)`, `(*LIMIT_RECURSION=N)` and `(*LIMIT_HEAP=N)`, are accepted and checked, and change nothing. They count steps within PCRE2, which there is no such thing as in beamrt, and are there to end a search that would hold up its scheduler; in beamrt every search gives up its turn and goes on in the next. So OTP 29.1.2 answers these with a limit, and beamrt with the match:

| Call | OTP 29.1.2 | beamrt |
|---|---|---|
| `re:run("a", "a", [report_errors, {match_limit, 1}])` | `{error,match_limit}` | `{match,[{0,1}]}` |
| `re:run("a", "a", [report_errors, {match_limit_recursion, 1}])` | `{error,match_limit_recursion}` | `{match,[{0,1}]}` |
| `re:run("a", "a", [{match_limit, 1}])` | `nomatch` | `{match,[{0,1}]}` |
| `re:run("aa", "(*LIMIT_MATCH=1)(a)\\1")` | `nomatch` | `{match,[{0,2},{0,1}]}` |

From `{match_limit, 10}` on, OTP finds these matches, too. beamrt has one limit of its own, which these do not change: a search that backtracks gives up after 10,000,000 choices, the number that is OTP's default `match_limit`, with `nomatch`, or `{error,match_limit}` with `report_errors`.

**Not supported:** `(*CASELESS_RESTRICT)` and `(*TURKISH_CASING)` at the start of a pattern, which OTP 29.1.2 takes (the second only with `unicode`). They change which characters are the same with `caseless`; beamrt answers `badarg`, and `re:compile/1,2` with an error, as for any `(*...)` it does not know.

A program that beamrt compiles a pattern to has room for 131072 instructions. Whatever OTP compiles fits (`what_otp_has_room_for_there_is_room_for`), and so do some patterns that OTP refuses as too large.

## Exit signals of ports

A port that ends `normal`, however it ends, tells the linked processes that trap exits. A message a port does not take leaves it open and sends its connected process the exit signal `badsig`. Both as OTP 29.1.2 (`e2e_port_signals.erl`), and so is what a port says when its program ends: `{exit_status, N}`, then `eof` (`e2e_port_eof.erl`).

**Known differences:**

- **The program's first process** gets `{'EXIT', Port, normal}` without trapping exits, unless it closed the port itself with `port_close/1`. OTP runs a program's entry (`erl -s`, `-run`) in a process that traps exits; beamrt's first process does not, so that the failure of a linked process ends the program. Programs that read an input port to its end, such as CLBG's `regexredux`, wait for the message.
- **A command with data that is no iodata** is dropped with `badsig`; OTP also logs `Bad value on output port`.

## Busy ports on the Wasm reactor

A reactor host port is busy when the host answers `HOST_BUSY` (`docs/wasm-host-contract.md`).
beamrt then does what OTP does with the output of a busy port: it queues the command as the
port's own, in order (`erts_port_output`, `erts/emulator/beam/io.c`, with
`ERTS_PT_FLG_WAIT_BUSY`), and suspends the sender. `port_command/2,3` returns `true` once the
command is sent, and raises `badarg` if the port ends first, as OTP replies to an aborted output
task (`port_sig_output`, `io.c`). A queued command is sent even if its sender has ended since.
Any other signal a process sends the port while one of its own ops is queued (`close`,
`connect`, `exit/2`, its exit as the owner or a linked process) waits behind that op, as OTP
moves a signal behind its caller's tasks in the busy queue (`check_sig_dep_move_to_busy_queue`,
`erts/emulator/beam/erl_port_task.c`). With `nosuspend`, `port_command/3` returns `false` and
`erlang:send/3` returns `nosuspend`, and nothing is queued. A program whose last process
ends normally exits only after the queued commands are sent. `erlang:halt/0,1,2` exits at once
and drops them: the reactor's `halt` flushes no host port, whatever its `flush` option.

Only commands, `close`, `connect`, `exit/2` and a link's or owner's exit wait in the queue.
`port_info/1,2`, `link/1`, `unlink/1` and `monitor/2` take effect at once. In OTP `port_info`
is a port signal too, with `ERTS_PT_FLG_SIG_DEP`, so it waits behind its caller's queued
commands there: a known difference.

Two more differences concern a `Port ! {Owner, {command, Data}}` sender:
- OTP suspends it at the send (`erl_send`, `bif.c`: `ERTS_PORT_OP_BUSY_SCHEDULED`). beamrt
  suspends it at its next reduction check, because a compiled `send` returns to straight-line
  code. That code runs on. Its later signals to the same port queue behind the first command,
  so the port still sees them in order, and the queue holds at most the sends of that code. A
  message to another destination can leave before the port took the command, which Erlang's
  ordering, kept per pair of sender and receiver, allows.
- Its `process_info(Pid, status)` is `runnable`, not `suspended`.

## Load-time differences

`beam::validate::validate_module` rejects every opcode the OTP 29 loader rejects: an opcode is
refused exactly when its `OpInfo.obsolete` flag is set (`beam/opcodes.rs`), which includes
`allocate_zero`, `allocate_heap_zero`, `init`, `fclearerror`, `fcheckerror` and `bs_test_unit`.
Two lambdas (FunT entries) sharing an entry label are rejected, as the loader does.

beamc also rejects four table shapes that the OTP 29 loader accepts. The OTP compiler never
emits them; they only occur in hand-built `.beam` files:

| Input | OTP 29.1.2 | beamc |
|---|---|---|
| Two ExpT entries with the same name and arity | loads; the last entry wins | `duplicate export` |
| An ExpT entry whose name differs from the `func_info` name of the function at its label | loads; the export runs that function under the ExpT name | `export name differs from its function` |
| Two FunT entries with the same `index` | loads; both funs become the last one | `duplicate lambda index` |
| Two native records (`Recs`) with the same name | loads; the first definition is used | `duplicate record name` |

Before the module's first `func_info` only `label` and the line annotations (`line`,
`executable_line`, `debug_line`, the ones a function head admits) may occur, besides
`int_code_end` (no instruction of a function: the whole code of a module without functions); any
other instruction
there is rejected (`instruction before the first func_info`), in every build. Such an instruction
belongs to no function: `nif_start` (179), for one, reads its `M:F/A` from the nearest earlier
`func_info`. The OTP compiler never emits it: the 1,321 modules of OTP 29.1.2 all pass, as do
the test fixtures; modules compiled with `+beam_debug_info` or for coverage put
`executable_line` / `debug_line` there, which the rule admits.

Atom names are compared as names: an AtU8 table that repeats a name is accepted, as by the
loader. The unit tests in `beam/validate.rs` build one counterexample for each row.

An integer operand with no bytes is rejected (`empty integer operand`). The compact term
format cannot encode one, so no `.beam` file that OTP loads is affected; the check makes every
decoded integer operand a value of the reference semantics.

The lifter refuses a tail call (`call_last` 5, `call_only` 6, `call_ext_last` 8, `call_ext_only` 78,
`apply_last` 113) reached while a `try` / `catch` handler of its own frame is still open (`ssa/lift.rs`:
`tail call inside an exception handler region`). The tail call leaves the frame, so an exception in the
callee would skip that handler.

- The validator rejects the shape when the callee may return: `validate_tail_call`
  (`beam_validator.erl:1204-1224`) ends in `verify_return` (`unfinished_catch_try`). It admits it when the
  callee never returns (`erlang:error/1`, a local function known to fail), and there the lifter is stricter.
- No case that `erlc` 29.1.2 produces is known. None of the 1,366 modules of the OTP library has one. The
  one place found that emits a tail call without a return in the source is an exact map update of a value
  known not to be a map (`beam_ssa_codegen.erl:2338-2349`, GH-7283: `call_ext_last` of `erlang:error/1`). A probe
  (12-25) compiled such updates inside `try` and `catch`, the issue's own example among them, under the
  default options and `+no_ssa_opt`, `+no_copt`, `+no_type_opt`: each became a plain `call_ext`. The
  compiler's own test suites (51 modules) have none either. This is evidence, not a proof: a module with
  one would be refused with the error above, not miscompiled.

The lifter refuses a `put_record` (189) whose record `Id` is neither an atom nor a literal
`{atom, atom}` pair (`ssa/lift.rs` `record_ref`, called by `lift_put_record` for creations and
updates alike: `invalid native record id literal` for another literal, `invalid native record id`
for another operand). OTP 29.1.2 never produces such a module, and its validator refuses one:

- `erlc` cannot emit it. The record id comes from the parser as an atom (`erl_parse.yrl:656-658`
  `record_name`) or an atom pair (`#M:N{...}`, `:465`, `:471`, `:477`); `v3_core` carries it as a
  literal (`v3_core.erl:1239-1251`, `:2847`) and `beam_core_to_ssa:ssa_native_record/5`
  (`:719-724`) accepts only a literal, turning `[]` into `'_'`. A probe (12-12) compiled every
  creation and update form (local, `#M:N{}`, `-import_record`, a variable-spelled name, quoted and
  reserved-word names, inside `try` and a fun) under the default options and `+no_ssa_opt`,
  `+no_copt`, `+no_type_opt`, `+no_module_opt`, `+no_bsm_opt +no_fun_opt`: every `put_record` had
  an `{atom, _}` or `{literal, {atom, atom}}` id.
- The validator rejects it: `put_record_type/4` (`beam_validator.erl:1458-1466`) has no clause for
  any other id, so assembling such a module fails with an internal error (`no case clause
  matching {integer,7}`; likewise `{literal,{a,b,c}}`, `{literal,{1,2}}`, `{literal,[a]}`,
  `{x,0}`, `nil`, `{float,1.0}`), for creations and updates alike. A creation with id `'_'` is
  refused too (`:1441-1442`, `invalid_underscore_name`).
- The loader alone does not check it: `emu/ops.tab:1643-1644` (`x86_ops.tab:1331-1332` for the
  JIT) passes any id to `i_create_native_record`, whose id operand is a constant (`c`,
  `x86_ops.tab:1346`). A `.beam` whose
  literal table was patched after assembly loads; creating the record raises
  `{badrecord, Id}` for a boxed id (`{a,b,c}`, `{1,2}`, `[a]`, `{a,1}`, `"str"`, `1.5`, `<<1>>`,
  `{}`), and for an immediate id stored as a literal (`7`, `-3`, `foo`, `[]`) the emulator
  (x86-64 JIT) crashes with a segmentation fault.

So this is one more shape of the next section: beamc takes the validator's word. The reference
semantics refuses the creation shape as well (`Top/LoaderShape.lean` `putRecordShape`) and ignores
the `Id` of an update, as the loader does.

## Modules the OTP validator rejects

The reference semantics treat as malformed every instruction shape that the OTP 29.1.2 loader refuses, and also the shapes that only the compiler's validator (`beam_validator.erl`) refuses (`Top/LoaderShape.lean`); the decoder refuses them at decode time (`beam::validate::check_loader_shape`). OTP's loader does not run the validator, so a hand-written `.beam` that `erlc` would never produce can load in OTP and still be refused by beamc:
- one of the 16 type tests of `SCOPE-FRAGMENT` row F2 (`is_integer`, `is_float`, `is_number`, `is_pid`, `is_reference`, `is_port`, `is_binary`, `is_list`, `is_function`, `is_boolean`, `is_function2`, `is_bitstr`, `is_tagged_tuple`, `is_any_native_record`, `is_native_record`, `is_record_accessible`) whose fail label is 0 (`beam_validator.erl:1917-1921`); the other test opcodes are not yet checked for this;
- `trim N Remaining` with `N + Remaining` beyond the frame (`:620-626`);
- `init_yregs` naming a register that is not a Y register (`:429-437`);
- a `select_val` / `select_tuple_arity` choice list with a trailing unpaired entry (`:2112-2125`, `:2205-2214`).

beamc compiles a closed world of modules ahead of time, so it takes the validator's word as the definition of a well-formed module.
