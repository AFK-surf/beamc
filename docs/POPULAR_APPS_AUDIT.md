# Popular Erlang & Elixir apps on beamc (Track 7E)

This audit runs beamc on real, widely used Erlang and Elixir projects: the full compiler on every
module, the projects' own upstream unit tests run natively, and real-library benchmarks timed
against BeamAsm and Go. Section 4 lists the defects found, in priority order. Every number below
comes from a run whose command is given. No subset was picked to look better; slow and failing
items are included.

- Compiler: `main` @ `d121a3b` (Track 7B part 2, includes #15 compile speed and #16 F2 `x_extra`).
  An earlier pass on `b24c5e9` is quoted only where noted.
  **Reconciled on `main` @ `46278e6` (PR #18/#19/#21):** PR #18 (`ac796f6`) added `[profile.dev]`
  `opt-level = 2` for `beamc-core`/`beamc-oracle` (cutting debug `popular_apps_tests` from 6–8 s to
  ~1–3 s, resolving P2-4); PR #19 (`30b7268`) fixed `gc.rs` old-heap fullsweep retry (resolving the
  `pa_gap_json_decode` P0-2 reproducer in both `opt` and `--no-opt`) and landed `group_leader/0` +
  `standard_io` (P1-4) and pure-Rust `re` (partial P1-3); PR #21 (`46278e6`) fixed P0-1 (`lower_rt.rs`
  `bs_webs` `uf_union`). Both P0 tests are now active (unignored) CI regression guards.
  **Reconciled on `main` @ `0ddc71d` + Track 11A (`feat/t11a-popular-apps-bifs`):** PR #23
  (`e5c1031`, Track 10A) resolved P1-5 (spill-slot reuse) and P2-3 (linear-time V3.finish/V4/V5);
  PR #24 (`0ddc71d`, Track 9C) made refc binary append in place; Track 11A resolved P1-1 (29/29
  `pa_gap_bifs` lines equal OTP 29), P1-2 (`system_info(os_type)`) and the rest of P2-1
  (allocation-free byte append: 64 KB in ~17 ms in a debug build). All four `gap_*` reproducers
  (P0-1, P0-2, P1-1, P2-1) are active CI tests.
- Host: `afk-ap-pool-m8vtd9`, 8 vCPU x86-64, 27 GB RAM, Debian 13. The machine is shared: load
  average was 6–12 during every run, so wall times are about 1.5–2× what an idle host gives.
  Ratios measured back to back (beamc / BeamAsm / Go) are the reliable figures.
- OTP 29.1.3 (`erts-17.1.2`, Hex `builds.hex.pm` ubuntu-24.04 build, BeamAsm `emu_flavor = jit`),
  Elixir 1.20.5 (compiled with OTP 29), Go 1.24.4.

## 0. Portfolio

All packages come from Hex (`mix deps.get`, one `mix.exs` that depends on all of them; Erlang
packages are built with rebar3 or erlang.mk through mix, `MIX_ENV=prod`):

| project | upstream | version | role |
|---|---|---|---|
| cowlib | `ninenines/cowlib` | 2.22.0 | HTTP/1.1, HTTP/2, HTTP/3, WebSocket, cookie, QS and URI parsers |
| cowboy | `ninenines/cowboy` | 2.21.0 | the most widely used Erlang HTTP server |
| ranch | `ninenines/ranch` | 2.4.0 | TCP acceptor pool |
| jsx | `talentdeficit/jsx` | 3.1.0 | the most widely used pure-Erlang JSON library |
| ra (+ aten 0.6.0, gen_batch_server 0.10.0, seshat 1.0.1) | `rabbitmq/ra` | 3.3.0 | RabbitMQ's Raft implementation |
| recon | `ferd/recon` | 2.5.6 | production diagnostics |
| telemetry | `beam-telemetry/telemetry` | 1.4.3 | metrics events |
| Elixir stdlib (`elixir`, `eex`, `logger`, `mix`, `ex_unit`, `iex`) | `elixir-lang/elixir` | 1.20.5 | |
| jason | `michalmuskala/jason` | 1.4.5 | the most widely used Elixir JSON library |
| decimal | `ericmj/decimal` | 3.2.0 | |
| plug (+ plug_crypto 2.2.1, mime 2.0.7) | `elixir-plug/plug` | 1.20.4 | Elixir HTTP pipeline |
| bandit (+ thousand_island 1.6.0, hpax 1.1.0, websock 0.5.3, websock_adapter 0.7.2) | `mtrudel/bandit` | 1.15.0 | pure-Elixir HTTP/1.1, HTTP/2 and WebSocket server |
| phoenix (+ phoenix_pubsub 2.4.1, phoenix_template 1.1.0) | `phoenixframework/phoenix` | 1.8.17 | the most widely used Elixir web framework |
| ecto | `elixir-ecto/ecto` | 3.14.3 | database wrapper and query DSL |

RabbitMQ itself (`rabbit_common`, `rabbit`) was not built: its erlang.mk monorepo needs a full
`make` of the umbrella. Ra is the RabbitMQ core library that was audited instead.

## 1. Compilation: every module, V1 → V7, all three targets

`beamc-corpus` with one unit per module: decode → lift → oracle → V3 → `lower_rt` → select +
regalloc validation → encode → ELF64 / Mach-O object, re-parsed, for linux-x86_64,
linux-aarch64 and macos-aarch64. A module passes only if every stage succeeds on all three targets.

```sh
cargo run -p beamc-bench --release --bin beamc-corpus -- --threads 4 --out <dir> \
    --dir cowlib=<_build>/prod/lib/cowlib/ebin ... \
    --dir elixir_elixir=<elixir>/lib/elixir/ebin ...      # 30 --dir arguments, one per row
```

| app | modules | functions | full pipeline, 3 targets | V3 fell back | input | wall (4 thr) | CPU | CPU / module | oracle share |
|---|---|---|---|---|---|---|---|---|---|
| cowlib | 25 | 869 | 25/25 (100.0%) | 0 | 1624 KB | 85.6 s | 141.7 s | 5667 ms | 68% |
| cowboy | 28 | 700 | 28/28 (100.0%) | 0 | 459 KB | 1.3 s | 3.6 s | 127 ms | 46% |
| ranch | 17 | 364 | 17/17 (100.0%) | 0 | 178 KB | 0.6 s | 1.3 s | 79 ms | 50% |
| jsx | 9 | 161 | 9/9 (100.0%) | 0 | 142 KB | 2.3 s | 4.1 s | 458 ms | 57% |
| ra | 51 | 1611 | 51/51 (100.0%) | 0 | 1146 KB | 2.1 s | 6.1 s | 119 ms | 40% |
| aten | 7 | 70 | 7/7 (100.0%) | 0 | 26 KB | 0.1 s | 0.3 s | 40 ms | 85% |
| gen_batch_server | 1 | 60 | 1/1 (100.0%) | 0 | 26 KB | 0.1 s | 0.1 s | 57 ms | 46% |
| seshat | 4 | 66 | 4/4 (100.0%) | 0 | 25 KB | 0.1 s | 0.1 s | 23 ms | 47% |
| recon | 6 | 265 | 6/6 (100.0%) | 0 | 105 KB | 0.2 s | 0.5 s | 83 ms | 48% |
| telemetry | 7 | 73 | 7/7 (100.0%) | 0 | 37 KB | 0.1 s | 0.2 s | 32 ms | 79% |
| jason | 28 | 357 | 28/28 (100.0%) | 0 | 326 KB | 1.7 s | 3.4 s | 122 ms | 33% |
| decimal | 7 | 212 | 7/7 (100.0%) | 0 | 244 KB | 1.3 s | 1.4 s | 206 ms | 28% |
| mime | 1 | 16 | 1/1 (100.0%) | 0 | 25 KB | 0.9 s | 0.9 s | 890 ms | 75% |
| plug_crypto | 5 | 81 | 5/5 (100.0%) | 0 | 51 KB | 0.1 s | 0.2 s | 31 ms | 57% |
| plug | 62 | 1097 | **61/62 (98.4%)** | 0 | 988 KB | 1.4 s | 3.6 s | 59 ms | 52% |
| hpax | 4 | 70 | 4/4 (100.0%) | 0 | 94 KB | 5.8 s | 6.7 s | 1672 ms | 74% |
| thousand_island | 18 | 284 | 18/18 (100.0%) | 0 | 229 KB | 0.2 s | 0.8 s | 47 ms | 62% |
| websock | 1 | 6 | 1/1 (100.0%) | 0 | 5 KB | 0.0 s | 0.0 s | 9 ms | 86% |
| websock_adapter | 4 | 37 | 4/4 (100.0%) | 0 | 21 KB | 0.0 s | 0.1 s | 25 ms | 79% |
| bandit | 77 | 1202 | 77/77 (100.0%) | 0 | 954 KB | 1.2 s | 4.7 s | 61 ms | 46% |
| phoenix_pubsub | 15 | 356 | 15/15 (100.0%) | 0 | 222 KB | 0.3 s | 0.7 s | 48 ms | 53% |
| phoenix_template | 4 | 65 | 4/4 (100.0%) | 0 | 37 KB | 0.1 s | 0.1 s | 23 ms | 60% |
| phoenix | 93 | 2006 | 93/93 (100.0%) | 0 | 1716 KB | 1.4 s | 5.3 s | 57 ms | 52% |
| ecto | 102 | 2531 | 102/102 (100.0%) | 0 | 1903 KB | 18.3 s | 23.5 s | 231 ms | 78% |
| Elixir `elixir` | 271 | 9919 | 271/271 (100.0%) | 0 | 7538 KB | 22.7 s | 56.7 s | 209 ms | 54% |
| Elixir `eex` | 5 | 100 | 5/5 (100.0%) | 0 | 73 KB | 0.3 s | 0.5 s | 104 ms | 52% |
| Elixir `logger` | 11 | 314 | 11/11 (100.0%) | 0 | 201 KB | 0.2 s | 0.6 s | 56 ms | 48% |
| Elixir `mix` | 102 | 2713 | 102/102 (100.0%) | 0 | 1521 KB | 1.2 s | 4.9 s | 48 ms | 51% |
| Elixir `ex_unit` | 27 | 861 | 27/27 (100.0%) | 0 | 524 KB | 0.6 s | 2.3 s | 84 ms | 45% |
| Elixir `iex` | 31 | 823 | 31/31 (100.0%) | 0 | 412 KB | 0.4 s | 1.3 s | 43 ms | 52% |
| **total** | **1,023** | **27,289** | **1,022/1,023 (99.9%)** | 0 | 20.4 MB | | 275.8 s | 270 ms | |

### Every failure, by stage

| stage | module | error | site | root cause |
|---|---|---|---|---|
| V5/V6 select (all 3 targets, also with `--no-opt`) | `Elixir.Plug.Debugger` | `[mach] regalloc witness: invalid spill frame size` | `crates/beamc-core/src/mach.rs:939` (`MAX_SPILL_BYTES = 16384`, `mach.rs:455`) | **new** (not F1/F2/F3): `template_html/1` is the EEx-compiled debugger page, 3,882 BEAM instructions with an 88-slot BEAM frame; beamc needs more than 2,048 spill slots (16 KB) for it. The baseline allocator's own result fails validation as well, so nothing falls back. The same shape appears in every Phoenix/EEx template (P1-5). |

No F1 (`>16` dynamic-call args) or F2 (`MakeFun` arity) failures remain on `d121a3b`. On
`b24c5e9`, the 203-module cowlib test closure (§2) failed closed-world with F2
`MakeFun arity mismatch` after 12 min 17 s of single-threaded compiling. Both problems are fixed
by #15 and #16.

Register allocation: the IRC witness was accepted for 99.2–99.4% of functions. All rejections
fell back to linear scan: cowlib 8 functions, Elixir stdlib 68 functions in 19 modules. The
reason is a **new** one, `regalloc witness: defined value without location` (the CORPUS_AUDIT
reasons were interference and FPR).

### Compile time: per-function super-linear cliffs

The slowest modules (single unit, all three targets; corpus run):

| module | functions | input | total | oracle | V3 | select |
|---|---|---|---|---|---|---|
| `cow_mimetypes` | 6 | 115 KB | **80.1 s** | 60.3 s | 19.6 s | 0.1 s |
| `cow_http_hd` | 207 | 434 KB | 29.5 s | 17.5 s | 3.9 s | 6.9 s |
| `Elixir.Ecto.UUID` | 28 | 45 KB | 16.9 s | 15.1 s | 0.4 s | 1.2 s |
| `Elixir.String.Unicode` | 14 | 148 KB | 15.7 s | 12.1 s | 3.0 s | 0.3 s |
| `Elixir.Base` | 105 | 210 KB | 7.9 s | 3.6 s | 1.4 s | 2.4 s |
| `cow_qpack` | 61 | 299 KB | 7.0 s | 3.2 s | 1.7 s | 1.9 s |
| `cow_date` | 16 | 76 KB | 6.6 s | 4.6 s | 1.7 s | 0.1 s |
| `Elixir.HPAX.Huffman` | 8 | 37 KB | 5.8 s | 4.4 s | 1.3 s | 0.0 s |

`cow_mimetypes:all_ext/1` is a single function: one binary `select_val` with about 1,500 file
extensions, 4,665 BEAM instructions. `erlc` compiles the whole module **from source** in 1.9 s.
`beamc --no-opt` (x86-64 only, one thread) takes 26.5 s: `V3.finish` 18.3 s + `V5.mach` 13.5 s.
That cost is in the verified core, not the oracle. A synthetic module isolates it: one
function `f(<<"extN">>) -> {...}` with N clauses (generator in §5):

| clauses | `erlc` (from source) | `beamc --no-opt`, 1 thread | of which V3.finish | V5.mach |
|---|---|---|---|---|
| 250 | 0.93 s | 0.31 s | 0.12 s | 0.14 s |
| 500 | 1.21 s | 1.20 s | 0.59 s | 0.53 s |
| 1,000 | 1.32 s | 5.58 s | 2.65 s | 2.81 s |
| 2,000 | 2.48 s | **43.9 s** | 22.8 s | 20.9 s |

Doubling the clause count multiplies the time by about 8×, i.e. cubic in the size of one
function. The cost is in `V3.finish` and `V5.mach` (P2-3).

Whole-app comparison with the BEAM compiler: `erlc` builds all of cowlib from source in 34.8 s on
one thread; beamc needs 141.7 s CPU (4.1×). jsx: 2.7 s vs 4.1 s (1.5×).

Closed world (the executables of §2–§3, `beamc --emit exe --cache-dir`, cold cache, 8 threads,
loaded host):

| program | modules | oracle on | `--no-opt` |
|---|---|---|---|
| cowlib test closure (cowlib + OTP stdlib/kernel/ssl/compiler) | 203 | 52.6 s | 33.4 s |
| cowboy test closure | 304 | 58.9 s | 38.5 s |
| ranch / ra / jsx test closures | 270 / 235 / 185 | 40.6 / 33.9 / 32.7 s | 18.7 / 14.8 / 13.5 s |
| Elixir check program (Elixir + Jason + Plug + Ecto + Decimal + MIME + consolidated protocols) | 531 | – | 26.7 s |
| Elixir benchmark program | 533 | 99.5 s | – |

On `b24c5e9` the same 203-module closure took 767 s on one thread.

## 2. Native execution of the upstream unit tests (`erl` vs beamc)

### Method

The Erlang projects keep their eunit tests inline under `-ifdef(TEST)`. Each `src/*.erl` was
recompiled with `erlc -DTEST +'{parse_transform, eunit_autoexport}'`. PropEr properties are
compiled against a stub `proper.hrl` that turns them into `proper_skipped`, so they count as passes
on both sides. `pa_eunit` (`crates/beamc-driver/tests/popular_apps_fixtures/eunit/pa_eunit.erl`)
is a small eunit runner with no `io`: it walks the eunit test representation (funs, `{Line, Fun}`,
lists, `{Desc, T}`, `setup`, `foreach`, `generator`, `timeout`, `inparallel`, ...), runs every
test in `try`, and prints `{Module, Passed, Failed}` and one `{fail, Module, TestFun, Index,
Class, Reason}` per failure with `erlang:display/1`. The same program runs under `erl -noshell`
(BeamAsm) and as a beamc executable, linked against `libbeamrt.a`, with every module of the
static remote-call closure (§1) compiled in. Each module runs as its own process (argv selects
it), so a crash only takes down that module's line. A module matches only if its lines are
byte-for-byte equal to `erl`'s.

On BeamAsm the runner passes **9,897** upstream tests (cowlib 1,318, jsx 8,324, ranch 19, ra 52,
cowboy 184). Two jsx tests fail on OTP 29 itself (`jsx_decoder:special_number_test_` #2 and #13,
float formatting); beamc must reproduce those failures too.

### Results (48 modules with tests)

`opt` = oracle on (default), `--no-opt` = without witnesses. `P/N` = passed out of the tests
that ran. A test generator that throws counts as one failure, which is why some N are below the
erl count.

| app | module | erl | beamc (opt) | beamc `--no-opt` | failures (opt) |
|---|---|---|---|---|---|
| cowlib | cow_base64url | 1/1 | MATCH | MATCH | |
| cowlib | cow_cookie | 157/157 | 120/148 | 120/148 | `badmatch` ×23 (P0-1), `parse_set_cookie_attr` ×2 / `io_lib:format` ×2 (P1-1) |
| cowlib | cow_date | 27/27 | MATCH | MATCH | |
| cowlib | cow_hpack | 74/74 | 72/74 | 72/74 | `binary:referenced_byte_size/1` (P1-1); `decode_reject_very_big_int_test`: `badarg` (bignum path, not root-caused) |
| cowlib | cow_http | 102/102 | 24/36 | 24/36 | `badmatch` ×10 (P0-1: `ensure_scheme/1`), `io_lib:format` ×2 |
| cowlib | cow_http1 | 39/39 | MATCH | MATCH | |
| cowlib | cow_http2 | 6/6 | MATCH | MATCH | |
| cowlib | cow_http2_machine | 36/36 | **CRASH** SIGABRT | **CRASH** SIGABRT | `malloc.c:2601 (sysmalloc): assertion failed` (P0-2) |
| cowlib | cow_http_hd | 405/405 | 373/396 | **CRASH** SIGABRT | `badmatch` ×22 (P0-1: etag, if-range, ...); `--no-opt`: `free(): invalid next size` (P0-2) |
| cowlib | cow_http_struct_hd | 143/143 | **CRASH** SIGSEGV | 104/147 | opt: segfault (P0-2); `--no-opt`: `erlang:convert_time_unit/3` (P1-1) + `badmatch` |
| cowlib | cow_http_te | 15/15 | 8/9 | 8/9 | `io_lib:format` (P1-1) |
| cowlib | cow_iolists | 12/12 | MATCH | MATCH | |
| cowlib | cow_link | 87/87 | 56/59 | 56/59 | `io_lib:format` ×3 (P1-1) |
| cowlib | cow_multipart | 42/42 | 41/42 | 41/42 | `nif_not_loaded` (`crypto` NIF, P1-3) |
| cowlib | cow_qpack | 6/6 | MATCH | MATCH | |
| cowlib | cow_qs | 72/72 | 51/53 | 51/53 | `io_lib:format` ×2 (P1-1) |
| cowlib | cow_sse | 31/31 | 13/14 | 13/14 | `io_lib:format` (P1-1) |
| cowlib | cow_uri | 24/24 | MATCH | MATCH | |
| cowlib | cow_uri_template | 0/0 | 0/1 | 0/1 | generator `badarg` (`filename`/`os:type`, P1-2) |
| cowlib | cow_ws | 39/39 | 21/26 | 21/26 | `zlib:open/0` ×5 (`zlib` NIF, P1-3) |
| jsx | jsx | 1769/1769 | 4/7 | 4/7 | `io_lib:format` ×3 (`float_to_list/2`, P1-1) |
| jsx | jsx_config | 16/16 | MATCH | MATCH | |
| jsx | jsx_decoder | 5242/5244 | **CRASH** SIGABRT | **CRASH** SIGABRT | `malloc(): invalid size (unsorted)` (P0-2) |
| jsx | jsx_encoder | 6/6 | MATCH | MATCH | |
| jsx | jsx_parser | 120/120 | MATCH | MATCH | |
| jsx | jsx_to_json | 410/410 | 37/55 | 37/55 | `io_lib:format` ×18 (floats, P1-1) |
| jsx | jsx_to_term | 398/398 | 45/46 | 45/46 | `io_lib:format` (P1-1) |
| jsx | jsx_verify | 363/363 | 7/8 | 7/8 | `io_lib:format` (P1-1) |
| ranch | ranch_crc32c | 5/5 | MATCH | MATCH | |
| ranch | ranch_proxy_header | 14/14 | 13/14 | 13/14 | `rand:default_seed/0` → missing BIFs (P1-1) |
| ra | ra_flru | 2/2 | 0/2 | 0/2 | `?debugFmt` → `io:format` (no `io` server, P1-4) |
| ra | ra_li | 10/10 | MATCH | MATCH | |
| ra | ra_lib | 11/11 | 6/11 | 6/11 | `badarg` ×3 (`filename` → `os:type`, P1-2), `rand` seed, one `partition_parallel` timeout `assert` |
| ra | ra_log_segment | 1/1 | MATCH | MATCH | |
| ra | ra_log_segments | 6/6 | 5/6 | 5/6 | `maps:from_keys/2` (P1-1) |
| ra | ra_log_snapshot_state | 1/1 | MATCH | MATCH | |
| ra | ra_lol | 6/6 | MATCH | MATCH | |
| ra | ra_monitors | 2/2 | 1/2 | 1/2 | `erlang:nodes/0` (P1-1) |
| ra | ra_range | 9/9 | MATCH | MATCH | |
| ra | ra_server | 4/4 | MATCH | MATCH | |
| cowboy | cowboy_clock | 68/68 | MATCH | MATCH | |
| cowboy | cowboy_constraints | 9/9 | 7/9 | 7/9 | `io_lib:format` ×2 (P1-1) |
| cowboy | cowboy_http | 3/3 | MATCH | MATCH | |
| cowboy | cowboy_req | 2/2 | MATCH | MATCH | |
| cowboy | cowboy_rest | 38/38 | 0/1 | 0/1 | generator: `io_lib:format` (P1-1) |
| cowboy | cowboy_router | 45/45 | 22/24 | 22/24 | `io_lib:format` ×2 (P1-1) |
| cowboy | cowboy_static | 18/18 | 0/20 | 0/20 | `badarg` ×20 (`filename:join` → `os:type`, P1-2) |
| cowboy | cowboy_stream | 1/1 | MATCH | MATCH | |

**21 of 48 modules match `erl` byte for byte in both modes; 367 of 9,897 tests are in those
modules.** Counting every test that passed anywhere, 1,293 of 9,897 (13.1%) pass natively.
`jsx_decoder` (crashes, 5,242 tests) and `jsx` (its generators fail, 1,769 tests) alone account
for 7,011 of the tests that did not pass. Of the 27 modules that do not match: 4 crash in at least
one mode (P0-2; `cow_http_hd` and `cow_http_struct_hd` also show P0-1), 2 give wrong values only
(P0-1: `cow_cookie`, `cow_http`), and 21 fail only on missing runtime features (P1).

"`io_lib:format` (P1-1)" means: `io_lib:format/2` raised inside `io_lib_format`. For floats the
cause is the missing `float_to_list/2` BIF; for `~w`/`~p` of atoms and terms it is
`init:get_arguments/0`, `erlang:dt_spread_tag/1` and `erlang:module_loaded/1`. `io_lib` then
calls `code:ensure_modules_loaded/1`, which also fails. As a result the test-assert macros
(`?assertEqual` builds its message with `io_lib`) and anything that prints a float are broken.

Undefined functions seen at run time across these runs (runtime `undef` log, occurrences):
`erlang:module_loaded/1` 43, `erlang:float_to_list/2` 23, `init:get_arguments/0` 19,
`erlang:convert_time_unit/3` 17, `erlang:is_integer/3` 6, `zlib:open/0` 5,
`erlang:universaltime/0` 3, `erlang:md5/1` 2, `erlang:ref_to_list/1` 1, `erlang:nodes/0` 1.
Stub modules that resolve to `nif_error(undef)`: `maps:from_keys/2`, `binary:referenced_byte_size/1`,
`calendar:system_time_to_universal_time/2` (via `convert_time_unit/3`), `rand:default_seed/0`.

### Elixir: stdlib, Jason, Plug, Ecto, Decimal, OTP behaviours (36 checks)

`PaEx` (Elixir, prints with `:erlang.display/1`) is compiled with `elixirc`, linked with the
consolidated protocols of the mix project, every protocol implementation, and the static closure
(531 modules). Each check runs as its own process. Results are against
`erl -noshell ... 'Elixir.PaEx':main()`:

| check | result | root cause |
|---|---|---|
| `Enum.map/filter/reduce/sort_by/group_by`, `Map.merge`, `Keyword.get`, `String.split/upcase/length/replace/trim` (Unicode graphemes), `Integer.to_string/2`, string interpolation, `URI.parse`, `URI.encode_www_form`, `Base.encode64`, `Base.decode16!`, `Date.add` + `to_iso8601`, `Jason.decode!`, `Jason.encode!` (no floats), `Plug.Conn.Query.decode`, `MIME.type`, `Plug.Conn.Utils.content_type`, `Decimal.add`, `Ecto.Changeset.cast` + `validate_required` (invalid input) | **25/36 MATCH** | |
| `URI.decode_query("b=caf%C3%A9")` | **wrong value, no error**: returns `"caf%C3%A9"` undecoded | P0-1 (`URI.decode/1` and `URI.decode_www_form/1` return their input) |
| `inspect(%{...})` | `MatchError` | P0-1 / P1-1 (Inspect algebra) |
| `Plug.Conn.Query.encode`, `Plug.Conn.Cookies.decode`, `Ecto.Changeset.cast` (valid input) | `MatchError` | same class as P0-1 |
| `DateTime.from_unix!` | `UndefinedFunctionError` | `erlang:convert_time_unit/3` (P1-1) |
| `Regex.run` | `UndefinedFunctionError` | `re` NIF BIFs (`re:run/3`, `re:import/1`, ...) not in beamrt (P1-3) |
| `Jason.encode!([1.5, 0.1])` | `UndefinedFunctionError` | `erlang:float_to_binary/2` (P1-1) |
| `Agent.start_link` + `update` / `get` | init process killed: `{badmatch,false}` in `proc_lib:my_info_1/3` | `erlang:make_fun/3` called through `apply` (P1-1); `make_fun/3` called directly works |
| `Task.async` / `await` | `UndefinedFunctionError` | `erlang:monitor/3` (`[{alias, demonitor}]`, P1-1) |
| `:ets.foldl/3` | `UndefinedFunctionError` | `ets:safe_fixtable/2` stub (P1-1) |

Concurrency, ETS and stateful workloads: ra's pure Raft state-machine tests (`ra_server`, 4/4) and
`ra_log_segment` match. Elixir's `Agent`/`GenServer` (`gen` + `proc_lib`), `Task` and
`:ets.foldl/3` do not start yet (`make_fun/3`, `monitor/3`, `safe_fixtable/2`). As a result
`GenServer`-based apps (Phoenix PubSub, Bandit/ThousandIsland acceptors, Ecto repos, ra servers)
cannot run yet.

## 3. Real-world benchmarks: beamc vs BeamAsm vs Go

`pa_bench.erl` (Erlang: OTP `json`, jsx, cowlib), `PaExBench` (Elixir: Jason, Plug, Enum,
String) and `go/main.go` (Go stdlib) use the same inputs. The JSON payload is a 234,904-byte
array of 1,000 objects: strings with `ü`, `東京` and escaped quotes, integers, floats, booleans,
`null`, nested objects and lists. The HTTP request has a request line and 11 headers (Host,
Chrome User-Agent, Accept, Cookie, ...). The query string has 10 percent-encoded parameters; the
cookie header has 7 cookies. Every operation repeats until 300 ms and reports ns/op. A
structural checksum (node count, binary bytes, integer sum) must be equal on both BEAM sides.
The three runtimes ran back to back on the same loaded host (load average 9–11); beamc used the
oracle (`opt`).

| benchmark | BeamAsm | beamc | beamc / BeamAsm | Go | beamc / Go | checksum |
|---|---|---|---|---|---|---|
| OTP `json:decode/1`, 235 KB | 12.95 ms | **crash (SIGSEGV)** | – | `encoding/json` Unmarshal 17.03 ms | – | – |
| OTP `json:encode/1`, 235 KB | 15.11 ms | `undef` `erts_internal:mc_iterator/1` | – | Marshal 12.92 ms | – | – |
| jsx `decode/1`, 235 KB | 21.81 ms | **crash (SIGSEGV)** | – | 17.03 ms | – | – |
| jsx `encode/1`, 235 KB | 100.7 ms | **crash** `malloc(): unaligned fastbin chunk` | – | 12.92 ms | – | – |
| Jason `decode!/1`, 235 KB | 8.10 ms | 188.8 ms | **23.3×** | 17.03 ms | 11.1× | equal |
| Jason `encode!/1`, 235 KB | 19.16 ms | `undef` `float_to_binary/2` | – | 12.92 ms | – | – |
| cowlib `parse_request_line` + `parse_headers` | 18.5 µs | 449.6 µs | **24.3×** | `http.ReadRequest` 37.2 µs | 12.1× | equal |
| cowlib `cow_qs:parse_qs/1` | 6.14 µs | 132.5 µs | **21.6×** | `url.ParseQuery` 5.36 µs | 24.7× | equal |
| cowlib `cow_cookie:parse_cookie/1` | 6.11 µs | 132.0 µs | **21.6×** | `http.ParseCookie` 4.19 µs | 31.5× | equal |
| cowlib `cow_uri:urldecode/1` | 1.67 µs | 70.2 µs | **42.1×** | `url.QueryUnescape` 2.01 µs | 34.9× | equal |
| Plug `Conn.Query.decode/1` (same QS) | 28.6 µs | 132.1 µs | 4.6× | – | – | equal |
| `Enum.map |> filter |> sum`, 10k range | 463 µs | 2,683 µs | **5.8×** | – | – | equal |
| `String.duplicate |> split |> join` | 19.2 µs | 42.1 µs | 2.2× | – | – | equal |
| `URI.parse/1` | 11 ns | 15 ns | 1.4× | – | – | equal (both sides return a literal-folded result: not a real workload) |

Not a single real-library benchmark reaches BeamAsm speed, let alone Go's. Kernels measured on an
earlier run of the same host (one scratch module, 20,000 iterations each, beamc `--no-opt` / opt):

| kernel (154-byte binary) | BeamAsm | beamc | ratio |
|---|---|---|---|
| byte-at-a-time append `<<Acc/binary, C>>` | 1.85 µs | 193.4 / 242.6 µs | **105–131×** |
| scan bytes with a guard | 0.48 µs | 0.29 µs | 0.6× (faster) |
| binary → list | 1.91 µs | 2.33 / 2.81 µs | 1.2–1.5× |
| 36 × `binary:part/3` | 1.19 µs | 4.36 / 4.64 µs | 3.7–3.9× |
| `binary:split(_, _, [global])` | 0.64 µs | 1.39 / 1.42 µs | 2.2× |
| 20 × map put | 1.51 µs | 3.85 / 4.18 µs | 2.6–2.8× |
| 20-tuple list comprehension | 0.33 µs | 0.92 / 0.89 µs | 2.7–2.8× |

Appending to a binary one byte at a time is quadratic on beamc: 1,000 bytes take 6.5 ms
(BeamAsm 19 µs), 10,000 bytes 257 ms (222 µs), and **100,000 bytes 19.3 s and about 5 GB RSS**
(BeamAsm 2.1 ms). Every cowlib parser and Jason build their output this way, which explains the
21–42× gap above (P2-1).

## 4. Prioritized defect and gap backlog

Reproducers live in `crates/beamc-driver/tests/popular_apps_fixtures/gaps/` (source, `.beam`,
`erl` output). `popular_apps_tests.rs` runs each one as a test that asserts the `erl` output; a
new gap starts as `#[ignore = "gap: ..."]` until it is fixed. All four (P0-1, P0-2, P1-1, P2-1)
are fixed and run in the default (debug) suite: `cargo test -p beamc-driver --test
popular_apps_tests gap_`.

| gap | status | evidence |
|---|---|---|
| P0-1 | fixed, PR #21 `46278e6` | `gap_p0_select_val_after_bs_match` |
| P0-2 | reproducer fixed, PR #19 `30b7268` | `gap_p0_json_decode_heap_corruption` |
| P1-1 | fixed, Track 11A | `gap_p1_missing_bifs` (29/29 lines), `runtime_tests.rs` `t11a_*` |
| P1-2 | fixed, Track 11A | `gap_p1_missing_bifs` line 9, `t11a_funs_modules_and_system_info` |
| P1-3 | open (`crypto`, `zlib`, `prim_file` NIFs) | – |
| P1-4 | fixed, PR #19 `30b7268` | – |
| P1-5 | fixed, PR #23 `e5c1031` | `Elixir.Plug.Debugger` frame 104,416 B → 712 B |
| P2-1 | fixed, PR #24 `0ddc71d` + Track 11A | `gap_p2_binary_append_quadratic` (debug and release) |
| P2-2 | open | – |
| P2-3 | fixed, PR #23 `e5c1031` | 2,000-clause match 48,983 ms → 120 ms; `cow_mimetypes` 37.2 s → 0.17 s |
| P2-4 | fixed, PR #18 `ac796f6` | – |

### P0: miscompilation and runtime memory corruption

**P0-1 [FIXED in PR #21 `46278e6`]. Escaping `BsWeb` match-context lost across `uf_union` after
`select_val` join blocks (silent wrong result / `{badmatch, #Immed<0x8>}`), with the oracle and
without (`--no-opt`).**
Reproducer `gaps/pa_gap_bs_select.erl` (now active CI test `gap_p0_select_val_after_bs_match`):

```erlang
v2(<<C,R/bits>>) when (C =:= $a) or (C =:= $b) or (C =:= $+) -> v2(R);
v2(<<>>) -> ok.
%% erl:   [v2(B) || B <- [<<>>, <<"a">>, <<"ab+">>]] = [ok, ok, ok]
%% beamc @ d121a3b: [ok, {error,{badmatch,#Immed<0x8>}}, {error,{badmatch,#Immed<0x8>}}]
```

Root cause (verified by disassembly of `v2/1` and `crates/beamc-core/src/lower_rt.rs:830-836, 958-973`):
`select_val` matched `'a'` (`0x61f`) correctly and jumped to join block `BlockId(3)`, which looped
back to `BlockId(2)` (`BsStartMatch`). In `lower_rt::bs_webs`, marking `bad[r] = true` (when a
candidate flowed into a non-candidate block param) ran in the same block loop as `uf_union`, and
`uf_union` set `parent[ra] = rb` without propagating `bad[ra]` to `bad[rb]`. Because `BlockId(3)`
marked `bad[v2] = true` before `BlockId(6)` unioned `v2` under `v7` (`bad[v7] == false`), `bad[v2]`
was erased; `v7`/`v2` stayed in an inline `BsWeb` (raw bit offset `0x8`/`0x0`) and passed that raw
offset as an `Eterm` to `BsStartMatch`. Fixed in PR #21 (`46278e6`, `uf_union` propagates `bad[ra]`).
Impact on `d121a3b`: cowlib `cow_http:ensure_scheme/1`, `cow_http_hd` (etag, if-range, …),
`cow_cookie` grammar checks, and Elixir `URI.decode/1` and `URI.decode_www_form/1`.

**P0-2 [REPRODUCER FIXED in PR #19 `30b7268`]. C-heap corruption (glibc abort or SIGSEGV) on real
workloads on `d121a3b`, opt and `--no-opt`.**
Reproducer `gaps/pa_gap_json_decode.erl` (now active CI test `gap_p0_json_decode_heap_corruption`),
OTP's own `json` only:

```erlang
B = iolist_to_binary([$[, lists:join($,, [obj(I) || I <- lists:seq(1, N)]), $]]),
length(json:decode(B))     %% obj(I) = {"id":I,"name":"user","tags":["a","b"]}
```

On `d121a3b`, it crashed at N = 700 (29 KB) when run alone, and at N = 2,000/5,000 inside the
fixture (`malloc(): unsorted double linked list corrupted`, `munmap_chunk(): invalid pointer`).
PR #19 (`30b7268`) fixed the `gc.rs` old-heap fullsweep retry bug, and `pa_gap_json_decode` now
passes in both `opt` and `--no-opt` on `main`. The other `d121a3b` crashes of the same family
(`jsx_decoder:comments_test_/0`, `cow_http2_machine`, `cow_http_hd --no-opt`, `cow_http_struct_hd`,
`jsx:decode/1`, `jsx:encode/1`, Elixir `Agent`) should be re-verified on `main@46278e6+` once the
P1 BIFs land.

### P1: missing BIFs and runtime features, ranked by how many apps they block

**P1-1 [FIXED in Track 11A]. Missing BIFs.** Reproducer `gaps/pa_gap_bifs.erl` (`gap_p1_missing_bifs`), one BIF per
line; 25 of 29 lines differ from OTP 29 on `main@46278e6` (26 of 29 on `d121a3b`; `group_leader/0`
landed in PR #19). Static count of call sites across the 1,023 app modules
(`beamc-corpus` `coverage.md`: 269 distinct BIFs called, 212 = 78.8% implemented; 865/1,023
modules have every BIF), plus the runtime `undef` log of §2:

| BIF | app modules calling it (static) | apps blocked at run time |
|---|---|---|
| `erlang:float_to_list/2`, `float_to_binary/2` | 3 + 10 | **all**: `io_lib:format("~p")` of any float, jsx, Jason, Decimal, `?assertEqual` messages |
| `init:get_arguments/0`, `erlang:dt_spread_tag/1`, `erlang:module_loaded/1` | 5 (`module_loaded`) | **all**: `io_lib:format` of atoms/terms and its error path (`code:ensure_modules_loaded/1`) |
| `erlang:convert_time_unit/3` | – (via `calendar`, `DateTime`) | cowlib dates, Elixir `DateTime`, `calendar:system_time_to_universal_time/2` |
| `erlang:monitor/3`, `erlang:make_fun/3` (via `apply`) | 3 + 8 | Elixir `Task`, `Agent`, `GenServer` (`gen`, `proc_lib`) |
| `ets:safe_fixtable/2` (stub) | – | `ets:foldl/3`, `:ets.foldl` |
| `erlang:system_info(os_type)` | – | see P1-2 |
| `erlang:is_integer/3` (OTP 29 guard BIF) | – (6 runtime hits) | OTP 29-compiled code using `is_integer(X, Lo, Hi)` |
| `maps:from_keys/2` | 9 | ra, Elixir `MapSet`/`Map.from_keys` |
| `erlang:md5/1`, `crc32/1,2`, `adler32/1` | 10 + 3 + 1 | cowboy/plug ETags, ra checksums |
| `erlang:nodes/0,1`, `monitor_node/2,3` | 10 + 3 | ra, phoenix_pubsub |
| `erlang:group_leader/0`, `fun_info/2`, `cancel_timer/2`, `term_to_iovec/1`, `universaltime/0`, `localtime/0`, `time_offset/0,1`, `system_flag/2`, `statistics/1`, `delete_element/2`, `insert_element/3`, `pid_to_list/1`, `ref_to_list/1`, `port_to_list/1`, `list_to_pid/1`, `bitstring_to_list/1`, `decode_packet/3`, `external_size/1`, `get_keys/1`, `hibernate/3`, `send_after/4`, `ets:select/1,3` | 1–10 each | ranch/cowboy/bandit sockets (`decode_packet/3`), Logger, GenServer timeouts |
| `binary:referenced_byte_size/1`, `erts_internal:mc_iterator/1` | – | cowlib hpack; OTP `json:encode/1` (ordered map iteration) |

**Track 11A status.** `pa_gap_bifs` prints all 29 lines exactly as OTP 29 (`gap_p1_missing_bifs`
is active). New in `crates/beamrt/src/bif_apps.rs`, `float_fmt.rs` and `packet.rs` (registered in
`bif.rs`), each with OTP 29.1.3's `badarg` cases and unit tests (`runtime_tests.rs` `t11a_*`,
`float_fmt::tests`, `bif_apps::tests`):

- `float_to_list/1,2`, `float_to_binary/1,2`: `short` (OTP's Ryu `to_chars` layout: `"0.1"`,
  `"1.0e20"`, `"1.0e-5"`, `"1.2345678901234568e16"`), `{decimals, N}` with ERTS's own rounding
  (`round((F - floor(F)) * 10^N)` for `|F| <= 2^53`, `N < 19`, else exact `%.*f`), `compact`,
  `{scientific, N}`, later options winning, the 255-character limit.
- `convert_time_unit/3` (floor division, bignums, `native`/`perf_counter`, plural units, integer
  units), `time_offset/0,1`, `universaltime/0`, `localtime/0`,
  `universaltime_to_localtime/1`, `localtime_to_universaltime/1,2`.
- `is_integer/3`, `delete_element/2`, `insert_element/3`, `maps:from_keys/2`,
  `bitstring_to_list/1`, `binary:referenced_byte_size/1`, `term_to_iovec/1,2`, `external_size/1,2`.
- `md5/1` (`dist::md5`), `crc32/1,2`, `adler32/1,2` (zlib-compatible, on iodata).
- `module_loaded/1` (compiled-in or runtime BIF module), `make_fun/3`, `fun_info/1,2`,
  `fun_info_mfa/1`, `pid_to_list/1`, `port_to_list/1`, `ref_to_list/1`, `fun_to_list/1`,
  `list_to_pid/1`.
- `monitor/3` with `{alias, explicit_unalias | demonitor | reply_demonitor}` and `{tag, Tag}`
  (`scheduler::monitor_tagged`, `Process::monitor_aliases`), `cancel_timer/2` and `read_timer/2`
  (`async` / `info`), `send_after/4` and `start_timer/4` (`abs`).
- `nodes/0,1`, `monitor_node/2,3` (a beamrt program is not distributed: `notalive` as in ERTS).
- `decode_packet/3`: `raw`/`0`, `1`, `2`, `4`, `sunrm`, `fcgi`, `tpkt`, `line` (`line_length`,
  `packet_size`, `line_delimiter`), `http`/`httph`/`http_bin`/`httph_bin` (ERTS's parser: method
  and header atoms, header-name case folding, `absoluteURI`/`abs_path`/`scheme`, `http_eoh`,
  `http_error`); `asn1`, `cdr` and `ssl_tls` are `badarg`.
- `ets:safe_fixtable/2`, `init:get_arguments/0`, `init:get_argument/1`, `dt_spread_tag/1`,
  `erts_internal:mc_iterator/1` and `mc_refill/1` (map comprehensions, used by OTP `json`),
  `statistics/1`, `system_flag/2` (`backtrace_depth`, `schedulers_online`), `get_keys/1`.
- `erlang:display/1` of binaries now follows ERTS (`<<97,98,10>>`, not `<<"ab\n">>`).

Still missing from the table above: `hibernate/3` and `ets:select/1,3` (continuations).

`erlang:apply/2,3` shows as "missing" in `coverage.md`, but `resolve_mfa_impl`
(`crates/beamrt/src/exports.rs:452`) handles it, and `pa_gap_bifs` line 1 works. A related
fidelity bug: for `undef`, beamrt puts the **caller** in the stack trace head, not the missing
MFA (`{undef, [{io_lib, test_modules_loaded, 3, _} | _]}` instead of
`[{code, ensure_modules_loaded, [...], _} | _]`, exports.rs:401). Any library that builds an
error message from the stack trace (eunit, Elixir `UndefinedFunctionError`) names the wrong
function. **Fixed on `main`:** `exports::undef` puts `{M, F, Args, []}` of the missing function
at the head (checked by `runtime_tests.rs` `t11a_undef_stacktrace_head_is_missing_mfa`).

**P1-2 [FIXED in Track 11A]. Closed-world calls bypass beamrt's BIF overrides.** `os:type/0` is in beamrt's BIF table
(`bif_ext::os_type`), but a program that compiles `os.beam` in calls the compiled
`os:type() -> erlang:system_info(os_type)`, and `b_system_info` does not know `os_type`
(`badarg`). So `filename:join/2`, `filename:rootname/1`, `basename/1` and `split/1` all raise
`badarg`. That breaks `cowboy_static` (20/20 tests), `ra_lib` and `cow_uri_template`, and anything
that handles paths. Either resolve module-level BIF overrides before static linking, or implement
`system_info(os_type)` (and audit the other `bif.rs` entries whose module is also compiled in).
Track 11A implements `system_info(os_type)` (`{unix, linux}` / `{unix, darwin}`, the value of
`bif_ext::os_type`), so compiled `os:type/0` and `filename:*` work, and adds the other
`system_info/1` items OTP library code asks for (`endian`, `smp_support`, `threads`,
`build_type`, `heap_type`, `nif_version`, `driver_version`, `*_limit`, `ets_count`, ...).

**P1-3. NIF-backed OTP modules.** No `crypto` (cowlib multipart boundaries, plug_crypto, Phoenix
tokens), no `zlib` (`cow_ws` permessage-deflate, 5 tests; Bandit/Cowboy WebSocket compression),
no `prim_file` (`file:native_name_encoding/0`, `file:*`). (Pure-Rust `re` BIFs landed in PR #19
`30b7268` after the `d121a3b` audit run; `re:import/1` coverage for Elixir `Regex` still needs
verification.) These need static NIF builds (the `erl_nif` path from AGENTS.md §1.1) or native
beamrt implementations.

**P1-4 [RESOLVED in PR #19 `30b7268`]. No `io` server or group leader.** On `d121a3b`,
`io:format`, `io:put_chars`, Elixir `IO.puts`, `Logger` and eunit's `?debugFmt` lacked a group
leader implementing the io protocol (`ra_flru` 0/2). Native `group_leader` + `standard_io` landed
in PR #19 (`30b7268`).

**P1-5 [RESOLVED in PR #23 `e5c1031`]. Spill frame cap.** `MAX_SPILL_BYTES = 16384` (`mach.rs:455`) rejects
`Elixir.Plug.Debugger.template_html/1` (§1). EEx and HEEx templates compile to single large
functions, so Phoenix views and components will hit this. Spill slots need to be shared or
colored, or the frame cap raised in step with the per-process stack growth. PR #23 colours
spilled values by exact interference: the `template_html/1` frame went from 104,416 B to 712 B
and `Elixir.Plug.Debugger` compiles with `--opt` and `--no-opt` (cap unchanged).

### P2: performance cliffs vs Go and BeamAsm

**P2-1 [RESOLVED in PR #24 `0ddc71d` + Track 11A]. Binary append is O(N²).** `crates/beamrt/src/prim.rs:419-430` (`bs_create`) maps
`BSK_APPEND` and `BSK_PRIVATE_APPEND` to a plain `BS_BINARY` segment of size `all`, so every
`<<Acc/binary, C>>` allocates a new binary and copies the whole accumulator. On top of that, the
segment descriptor is decoded from bytes on every call (`Rd`, `Vec` per call). BeamAsm grows a
writable binary in place (amortized O(1)). Reproducer `gaps/pa_gap_bin_append.erl`
(`gap_p2_binary_append_quadratic`): 64 KB must build in under 50 ms. Measured: 100 KB took 19.3 s
and about 5 GB RSS on beamc, 2.1 ms on BeamAsm. This one bug accounts for most of the 21–42× gap
on cowlib and the 23× gap on Jason decode. PR #24 appends in place into a refc buffer with
spare room (amortized O(1)); Track 11A removed the per-byte allocations that were left
(`bs_create_bin` segments on the stack, a `small_tail` stack buffer instead of a `BitWriter`,
and a direct `<<Acc/binary, Byte>>` path in `prim::bs_append_byte` that reads `x_regs` and
writes the byte through `binary::append_byte_in_place`). Whole `pa_gap_bin_append` process
(64 KB plus startup), `perf stat` task-clock, pinned, median of 7: debug 61 ms → 18 ms, release
12.5 ms → 5.2 ms. `gap_p2_binary_append_quadratic` is active in debug and release.

**P2-2. Generic term-building overhead, 2.2–5.8×.** `binary:part/3` 3.7×, map put 2.6×, small
tuples 2.7×, `Enum.map |> filter |> sum` over a range 5.8×, `Plug.Conn.Query.decode` 4.6×. No
host profiler was available (`perf` is not installed and `ptrace` is blocked). Likely causes:
closure calls (`CallFun` through `beamrt_apply_fun`) and heap allocation through the runtime for
small terms. This needs `perf` on another host.

**P2-3 [RESOLVED in PR #23 `e5c1031`]. Compile time is cubic in function size** (§1 table). A 2,000-clause binary match costs
43.9 s (erlc: 2.5 s). Real modules hit it: `cow_mimetypes` 80 s, `cow_http_hd` 29 s, `Ecto.UUID`
17 s, `String.Unicode` 16 s, `HPAX.Huffman` 6 s. Phases: `V3.finish` and `V5.mach` in the core,
and the oracle in the per-unit corpus mode. A Phoenix app with a few large lookup tables or
templates compiles slower than with `erlc`, and much slower than Go. PR #23 made
V3.finish/V4/V5/IRC linear (webs computed once per function, sparse liveness): 2,000 clauses
48,983 ms → 120 ms (`--no-opt`) and 32,525 ms → 143 ms (opt); `cow_mimetypes` 37.2 s → 0.17 s.

**P2-4 [RESOLVED in PR #18 `ac796f6`]. Debug-build test speed:** on `d121a3b`, linking and
compiling in debug mode took 6–8 s. PR #18 added `[profile.dev]` `opt-level = 2` for
`beamc-core`/`beamc-oracle`, bringing the default 8-module set to ~1 s (and ~2–3 s including both
active P0 regression tests).

## 5. Reproduce

Toolchain on this host: OTP from `builds.hex.pm/builds/otp/ubuntu-24.04/OTP-29.1.3.tar.gz`, Elixir
`elixir-otp-29.zip` v1.20.5, both under `~/.cache/shelf/`.

```sh
mix new popular && cd popular   # deps: cowboy cowlib ranch jsx ra recon jason plug bandit phoenix ecto telemetry
MIX_ENV=prod mix do deps.get, compile
# §1
cargo run -p beamc-bench --release --bin beamc-corpus -- --threads 4 --out out \
    --dir cowlib=_build/prod/lib/cowlib/ebin   # ... one --dir per app
# §2 upstream eunit: recompile with tests, run with pa_eunit on erl and natively
erlc -DTEST '+{parse_transform, eunit_autoexport}' -I deps/cowlib/include -o tb/cowlib deps/cowlib/src/*.erl
erl -noshell -pa tb/cowlib -pa <fixtures>/eunit -eval 'pa_eunit:run([{cow_uri, [...]}]), halt().'
beamc --emit exe --entry pa_ci:main/1 --runtime target/release/libbeamrt.a -o pa_ci <closure .beam files>
# §1 cubic compile time
python3 -c 'import sys; n=int(sys.argv[1]); print("-module(sc).\n-export([f/1]).\n" + ";\n".join(f"f(<<\"ext{i}\">>) -> {{<<\"a\">>, <<\"x-{i}\">>, []}}" for i in range(n)) + ";\nf(_) -> other.")' 2000 > sc.erl
erlc sc.erl && BEAMC_THREADS=1 beamc --no-opt --timings -o sc.o sc.beam
# CI subset
cargo test -p beamc-driver --test popular_apps_tests                       # 8 modules + 4 gaps
cargo test --release -p beamc-driver --test popular_apps_tests -- --ignored  # full 15-module set
```

`popular_apps_tests.rs` (default set, about 3.4–8 s): 8 upstream modules (cow_base64url,
cow_http1, cow_iolists, jsx_config, ra_li, ra_lol, cowboy_clock, cowboy_stream; 153 upstream
tests). Every one must equal `erl` byte for byte. `eunit_all_modules_match_erl` (ignored as slow
in debug builds) adds cow_http2, cow_uri, jsx_encoder, ra_server, ra_log_segment, cowboy_http and
cowboy_req, for 199 upstream tests in total. The 4 `gap_*` tests are the P0-1, P0-2, P1-1 and
P2-1 reproducers; all four run in the default set (debug: the whole default set takes ~2–3 s).
