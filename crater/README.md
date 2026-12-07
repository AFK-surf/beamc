# beamc crater

Runs real Erlang / Elixir / Gleam package test suites through beamc, with stock OTP 29 as
the truth baseline — the BEAM counterpart of `rust-lang/crater`.

```sh
python3 crater/run_crater.py validate
python3 crater/run_crater.py plan --tier smoke --shards 2 --output out/plan.json
python3 crater/run_crater.py run --plan out/plan.json --shard 0 \
  --beamc target/release/beamc --runtime target/release/libbeamrt.a \
  --work /tmp/crater-work --output out/shard-0.json [--baseline-beamc B --baseline-runtime R] \
  [--kernel otp|adapters]
python3 crater/report.py --plan out/plan.json --shard-dir out   # exit 3 = INCOMPLETE
#   --fail-on-regression (off by default): exit 4 when ab-compare has a regressed package
#   --target-rev/--baseline-rev SHA|file: printed in the report header
python3 -m unittest discover -s crater/tests -v
```

Needs `erl`/`erlc` (OTP 29), `rebar3`, `mix`/`elixir` and `gleam` on `PATH`. CI:
`.github/workflows/crater.yml`, manual `workflow_dispatch` only.

## How a package is judged

1. Fetch `repo@rev` (exact 40-hex SHA from `manifest.json`), host-compile once:
   - Erlang: `rebar3 as test compile` for deps, then the package's `src/` and `test/`
     recompiled with `-DTEST -DEUNIT` (what `rebar3 eunit` does), so inline tests exist.
   - Elixir: `MIX_ENV=test mix deps.get && mix compile`, then `support/prep_exunit.exs`
     evaluates `test/test_helper.exs` once (captures its ExUnit config and any files it
     `Code.require_file`s) and compiles every `test/**/*_test.exs` to `.beam`. The
     helper's other top-level expressions (`Logger.configure/1`, `Application.put_env/3`,
     handler levels, ...) are compiled into `BeamcCraterTestHelper.run/0`, which the entry
     calls before `ExUnit.run` on both engines, as `mix test` would evaluate them.
   - Gleam: `gleam build --target erlang`; test modules are every module under `test/`
     (Gleeunit semantics: any public `*_test/0` in a `test/` module, not only `*_test`
     files).
   - erlang.mk projects (an `erlang.mk` and no `rebar.config`: cowboy, gun, ranch) are
     built with `make test-build`, which also fetches their test deps (`ct_helper`, ...)
     into `deps/`; the rest is as for rebar3 projects. Their native fallback is `make ct` /
     `make eunit`.
   - Erlang with `runner: ct`: as for EUnit, plus the `test/*_SUITE.erl` Common Test
     suites, and `tools/otp_suites/beamc_ct_runner.erl` with its `ct`/`test_server`
     stand-ins as package inputs. Each suite is its own run of the runner on both engines
     (with the package ebins on the code path, so suites' `ensure_all_started` finds the
     `.app` files), data dir `test/<Suite>_data/`, a fresh priv dir and a 60 s per-case cap.
     The per-case results are folded into the same `CRATER_RESULT` counts; a suite that
     does not finish counts as one failure. The runner's events are read from stderr only,
     and a case that started without a result is a failure; `end_per_*` failures are
     kept as `cleanup_failures` (caveat `ct_cleanup_failed:<engine>`). CT hooks from an
     erlang.mk project's `CT_OPTS` (`-ct_hooks Mod []`) are initialised (`Mod:init/2`)
     before the suite on both engines; their pre/post callbacks are not run.
     `skip_tests` may name single cases as `Suite:group/case`.
   - The package's TEST build is laid out as `<work>/lib/<app>/{ebin,src,priv,...}`, so
     `code:lib_dir(App)` resolves on both engines as it does under rebar3/erlang.mk.
2. Generate `beamc_crater_entry:main/1` with the literal module list; it runs EUnit with
   `beamc_crater_eunit_listener` or ExUnit with `Elixir.BeamcCraterExUnitFormatter` and
   prints one `CRATER_RESULT {json}` line plus `CRATER_DONE`. Every failing test is
   recorded (up to 5000, 1000 characters each) and grouped into `failure_clusters` by
   normalised reason, so large suites can be attributed case by case. `input_sha256` covers every
   input `.beam` and the entry.
3. Run the entry on stock OTP. It must print the marker, have zero failures/cancellations
   and at least `expected_min_tests` passes. Otherwise the native runner (`rebar3 eunit`,
   `mix test`, `gleam test`) decides between `adapter_fail` (native passes) and
   `upstream_fail`; neither is comparable.
4. Compile the same inputs with `beamc --emit exe --tree-shake` (+ `--keep-module` test
   modules, `--keep-app` the package app) and run the executable from the package
   directory. Status: `pass`, `beamc_compile_error`, `link_error`, `undef`, `nif_error`,
   `runtime_crash`, `test_fail`, `zero_tests`, `missing_marker`, `timeout`.
   `--treeshake-diagnose` rebuilds `undef`/compile failures with `--no-tree-shake` and
   records `treeshake_suspect`; the main result stays the tree-shaken one. A beamc run
   that is otherwise green but whose passed/total counts differ from the OTP run (or
   that skips more tests) is `count_mismatch`, never `pass`.

The beamc executable boots as stock OTP does (`run --kernel otp`, the default): its
entry is `init:boot/1`, it carries OTP's own boot script (`--keep-boot
<root>/bin/no_dot_erlang.boot`) and every module of kernel, stdlib and erts, and the real
`init`, code server, application controller, kernel supervisor and logger are up before
the test entry runs. It is started as the truth run is, `-noshell -eval
"beamc_crater_entry:main([]), halt(3)."`, with `-boot /__beamrt__/bin/start` naming the
script inside the executable. `BEAMRT_RELEASE_ROOT` still names the host OTP root, which is
where OTP's priv directories (crypto's NIF library) are. Only `zstd` is not offered: its
`-on_load` needs a static ERTS NIF beamrt does not have.

`run --kernel adapters` is the mode from before beamc executables could boot OTP, kept to
compare the two: the entry is the test entry itself, OTP's `application`, `logger` and
`error_logger` are replaced by the stand-ins of `tools/otp_suites/native_adapters` (that
harness still uses them) and the boot-only modules (`application_controller`, `code`,
`kernel`, ...) are not offered. The stand-ins implement a part of those modules' API; a
package that needs the rest (`logger:add_handler_filter/3`, ...) fails there for a reason
that is not beamc's. Each result records its `kernel`.

The entry embeds every `.app` resource term the build saw and `application:load/1`s
them first, the same call on both engines (stock OTP already knows them from its code
path). It also starts the kernel services library code reaches by registered name
(`file_server_2`, `inet_db`, the `os:cmd` shell) when they are not running, which is
only ever the case under the adapters. Package-side modules and OTP behaviour plumbing
(`gen*`, `supervisor`, `proc_lib`, ...) are kept whole (`--keep-module`) because they
are entered through `proc_lib`/`apply`. Gleam suites run with Gleeunit's
`{scale_timeouts, 10}`.

Each stage has its own deadline; on timeout the whole process group is killed. Package
build hooks and generated executables run without `GITHUB_*` / `ACTIONS_*` / token
variables. Shard JSON is rewritten atomically after every package.

## Manifest fields

`id`, `ecosystem` (`erlang|elixir|gleam`), `tier` (`smoke|full`), `repo`, `rev` (40-hex),
`runner` (`eunit|exunit|gleeunit`, or `ct` for Erlang Common Test packages), `weight` (LPT sharding), `expected_min_tests` (>= 1;
smoke packages carry the exact OTP 29 pass count), `has_nif`, optional `subdir`,
`keep_apps`, `keep_modules`, `extra_env`, `skip_tests` (`{test, reason}`: a whole EUnit
module, or an ExUnit test's full name excluded via `exclude: [test: Name]`; applied to
the OTP run and the beamc run alike), `notes`.

`run --shard-budget-sec N` bounds a shard's wall time: packages that cannot start with
`--min-package-sec` (default 600) left are recorded as `timeout` (`shard_budget_exhausted`).
