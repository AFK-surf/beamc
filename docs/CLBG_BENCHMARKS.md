# The Computer Language Benchmarks Game on beamc (Track 7D)

All 10 programs of [The Computer Language Benchmarks Game](https://benchmarksgame-team.pages.debian.net/benchmarksgame/)
(CLBG), in their official Erlang versions, compiled by beamc into standalone native executables,
checked byte-for-byte against OTP 29.1.2 `erl`, and timed against the matching official Go
programs and OTP 29.1.2 BeamAsm.

- Programs: upstream `benchmarksgame` `master` @ `40296663ed350d5fe4a6ab5e367bab61cb77c219`
  (2025-03-07), unmodified; exact files, selection rule and license in
  [`crates/beamc-driver/tests/clbg_fixtures/README.md`](../crates/beamc-driver/tests/clbg_fixtures/README.md).
- Tests: [`crates/beamc-driver/tests/clbg_tests.rs`](../crates/beamc-driver/tests/clbg_tests.rs).
- Compiler: runs A/B on `main` @ `f91eca8` (Track 7B, PR #12), run C and all correctness
  results on `main` @ `b24c5e9` (Track 7A, PR #13); this branch adds tests and fixtures only.

```sh
cargo test -p beamc-driver --test clbg_tests                    # correctness, < 10 s
cargo test -p beamc-driver --test clbg_tests -- --ignored       # the tracked gaps (fail today)
BEAMC_CLBG_BENCH=1 cargo test --release -p beamc-driver --test clbg_tests -- --nocapture
#   optional: BEAMC_CLBG_ONLY=nbody,spectralnorm  BEAMC_CLBG_ERL=<erl>  BEAMC_CLBG_GO=<go>
```

## 1. How the programs are run

Each benchmark `.beam` is exactly what OTP 29.1.2 `erlc +deterministic` produced from the
upstream `.erl`. It is compiled together with OTP 29.1.2's own `lists`, `io_lib`,
`io_lib_format` (+ `io_lib_pretty`, `epp` for `~p`) into one closed world, with the oracle, and
started like `erl -noshell -run <task> main <N>`: the init process runs `<task>:main(["N"])`.

**Transparency: the `io` / `file` / `rpc` shims.** beamrt has no group leader and no
`standard_io` server yet, so OTP's real `io` module cannot reach stdout/stdin (see gap G1).
Four small modules in `clbg_fixtures/shim/` (not upstream code) replace OTP's `io`, `file`,
`rpc` in the closed world:

- `io:format/fwrite/put_chars` → OTP's real `io_lib:format/2` → `erlang:display_string/2`;
- `io:get_line`, `io:setopts([binary])`, `file:read(standard_io, N)` → `clbg_stdin`, a process
  owning a `/bin/cat /proc/<pid>/fd/0` port (Linux; OTP semantics: list mode by default,
  binary after `setopts`, lines keep `"\n"`, `eof`);
- `rpc:pmap/3` → one process per element, results in list order (OTP's goes through the kernel
  application's `rex` server / `erpc`, which a standalone executable does not start).

No benchmark algorithm, no compute kernel and no output formatting is replaced: only the
transport of bytes to and from the OS. The ignored test `clbg_all_with_real_otp_io` builds the
fully unmodified closed world (OTP's real `io`, no shims) and tracks G1.

## 2. Status of all 10 programs

Correctness sizes are the official CLBG test sizes; every `expected/<task>.out` (OTP 29.1.2
`erl` stdout) equals the official `<task>-output.txt` byte for byte.

| task | correctness input | beamc (oracle) vs `erl`, byte-for-byte | runs via | blocking gap |
|---|---|---|---|---|
| binarytrees | `10` | **pass** | shim `io`, shim `rpc:pmap/3` | (G1, G6) |
| fannkuchredux | `7` | **pass** | shim `io` | (G1) |
| fasta | `1000` | gap (`#[ignore]`) | — | **G2** `open_port({fd,0,1}, [out,binary])` → `badarg` |
| knucleotide | 10 KB official input | **pass** | shim `io` (stdin) | (G1); bench-size input hits **G3** |
| mandelbrot | `200` | gap (`#[ignore]`) | — | **G2**, then **G5** (exits when `main/1` returns) |
| nbody | `1000` | **pass** | shim `io` | (G1) |
| pidigits | `30` | gap (`#[ignore]`) | — | **G2** `open_port({fd,0,1}, [out])` → `badarg` |
| regexredux | 10 KB official input | gap (`#[ignore]`) | — | **G2** (`{fd,0,1}` in, `{line,256}`), then **G4** `re` |
| revcomp | 10 KB official input | **pass** | shim `io`, shim `file:read/2` | (G1); slow: **G3** |
| spectralnorm | `100` | **pass** | shim `io` | (G1) |

6 / 10 run today and match `erl` exactly; 0 / 10 run with OTP's real `io` (G1); 4 / 10 are
blocked by `{fd, In, Out}` ports (G2) before any of their compute runs.

Adapter wrappers around the compute kernels of the 4 blocked programs were considered and
rejected: in fasta, pidigits and mandelbrot the port writes are interleaved with the kernel
(every row / digit block / line goes straight to `port_command/2` from inside the loop), and
their kernel functions are not exported, so benchmarking them would require editing the
algorithm. They stay tracked as gaps.

## 3. Benchmarks: beamc vs official CLBG Go vs OTP 29 BeamAsm

Host: `pvg-office-2`, AMD Ryzen 7 PRO 8845HS (8 cores / 16 threads, 21 GiB), Debian 13,
Go 1.24.4 (`go build`, default flags), OTP 29.1.2 (`erl -noshell [-noinput] -pa clbg_fixtures
-run <task> main <N>`, BeamAsm, default schedulers), beamc = this branch, release build, oracle
on, each task in its own closed world. Wall-clock median of 5 runs of the whole process (as on
the CLBG site: BeamAsm includes `erl` start-up). Stdin tasks read the official Go fasta
program's output for `fasta <N>`. `stdout` compares the full output of the last run:
`beamc == erl` is asserted by the test; for gap tasks it shows Go vs erl.

**This host is shared with other agents' builds and was heavily loaded during every run
(load average 8–31 on 16 threads; `erl` start-up alone measured 185 ms in run A and 1021 ms in
run B).** All runs are shown in full, unedited; treat single numbers as ±50% and the ratios as
order-of-magnitude. Re-run on a quiet machine before quoting a number.

Run A (14:50–14:52 UTC, load 12→17; `erl` start-up 184.6 ms; regexredux's `stdout` cell is
`-` because this run still started `erl` without `-noinput`, which makes erl print a
"stealing control of fd=0" error report into stdout — fixed before run B):

| task | N | beamc compile (ms) | beamc (ms) | Go (ms) | BeamAsm (ms) | beamc/Go | beamc/BeamAsm | stdout |
|---|---|---|---|---|---|---|---|---|
| binarytrees | 18 | 607.2 | 186.4 | 864.0 | 378.5 | 0.22x | 0.49x | beamc == erl |
| fannkuchredux | 10 | 1140.1 | 580.6 | 117.6 | 338.3 | 4.94x | 1.72x | beamc == erl |
| fasta | 2500000 | - | gap | 119.6 | 1487.6 | - | - | Go == erl |
| knucleotide | 250000 | - | skipped (gap) | 154.3 | 666.5 | - | - | Go == erl |
| mandelbrot | 2000 | - | gap | 15.3 | 485.0 | - | - | Go == erl |
| nbody | 200000 | 541.8 | 2075.9 | 10.8 | 538.2 | 192.54x | 3.86x | beamc == erl |
| pidigits | 5000 | - | gap | 374.9 | 2503.5 | - | - | Go == erl |
| regexredux | 250000 | - | gap | 1409.8 | 2041.9 | - | - | - |
| revcomp | 50000 | 844.9 | 625.1 | 8.2 | 596.2 | 76.46x | 1.05x | beamc == erl |
| spectralnorm | 1000 | 591.0 | 1918.3 | 28.6 | 407.7 | 67.04x | 4.70x | beamc == erl |

Run B (14:53–14:55 UTC, load 8→22; `erl` start-up 1020.9 ms):

| task | N | beamc compile (ms) | beamc (ms) | Go (ms) | BeamAsm (ms) | beamc/Go | beamc/BeamAsm | stdout |
|---|---|---|---|---|---|---|---|---|
| binarytrees | 18 | 707.3 | 203.4 | 877.7 | 438.1 | 0.23x | 0.46x | beamc == erl |
| fannkuchredux | 10 | 1208.3 | 571.9 | 116.1 | 360.0 | 4.93x | 1.59x | beamc == erl |
| fasta | 2500000 | - | gap | 137.9 | 1481.0 | - | - | Go == erl |
| knucleotide | 250000 | - | skipped (gap) | 231.5 | 889.7 | - | - | Go == erl |
| mandelbrot | 2000 | - | gap | 49.9 | 459.2 | - | - | Go == erl |
| nbody | 200000 | 644.3 | 2176.9 | 13.5 | 878.1 | 161.11x | 2.48x | beamc == erl |
| pidigits | 5000 | - | gap | 464.4 | 1879.4 | - | - | Go == erl |
| regexredux | 250000 | - | gap | 858.0 | 1852.3 | - | - | Go == erl |
| revcomp | 50000 | 1386.0 | 1280.5 | 21.3 | 1393.3 | 60.03x | 0.92x | beamc == erl |
| spectralnorm | 1000 | 1314.2 | 4297.6 | 63.6 | 1984.8 | 67.61x | 2.17x | beamc == erl |

Run C, after rebasing onto `main` @ `b24c5e9` (Track 7A, PR #13) (15:02–15:05 UTC, load
18→25; `erl` start-up 244.3 ms):

| task | N | beamc compile (ms) | beamc (ms) | Go (ms) | BeamAsm (ms) | beamc/Go | beamc/BeamAsm | stdout |
|---|---|---|---|---|---|---|---|---|
| binarytrees | 18 | 1021.0 | 198.8 | 829.4 | 348.0 | 0.24x | 0.57x | beamc == erl |
| fannkuchredux | 10 | 972.0 | 570.6 | 118.9 | 356.8 | 4.80x | 1.60x | beamc == erl |
| fasta | 2500000 | - | gap | 128.3 | 2070.6 | - | - | Go == erl |
| knucleotide | 250000 | - | skipped (gap) | 218.9 | 1096.6 | - | - | Go == erl |
| mandelbrot | 2000 | - | gap | 96.5 | 594.2 | - | - | Go == erl |
| nbody | 200000 | 974.0 | 3422.4 | 12.9 | 629.1 | 264.77x | 5.44x | beamc == erl |
| pidigits | 5000 | - | gap | 493.5 | 1475.7 | - | - | Go == erl |
| regexredux | 250000 | - | gap | 980.8 | 2630.2 | - | - | Go == erl |
| revcomp | 50000 | 1127.4 | 1346.2 | 7.2 | 674.8 | 187.22x | 1.99x | beamc == erl |
| spectralnorm | 1000 | 964.8 | 5408.8 | 51.0 | 869.6 | 105.97x | 6.22x | beamc == erl |

Cross-check (on `f91eca8`) of the beamc and Go columns on `pvg-office-1` (same CPU model, load 8–14; no OTP
installed there, so no BeamAsm column):

| task | N | beamc compile (ms) | beamc (ms) | Go (ms) | BeamAsm (ms) | beamc/Go | beamc/BeamAsm | stdout |
|---|---|---|---|---|---|---|---|---|
| binarytrees | 18 | 589.3 | 205.5 | 864.2 | - | 0.24x | - | - |
| fannkuchredux | 10 | 1297.7 | 607.3 | 115.2 | - | 5.27x | - | - |
| fasta | 2500000 | - | gap | 124.9 | - | - | - | - |
| knucleotide | 250000 | - | skipped (gap) | 157.1 | - | - | - | - |
| mandelbrot | 2000 | - | gap | 25.2 | - | - | - | - |
| nbody | 200000 | 635.0 | 2802.3 | 13.4 | - | 208.63x | - | - |
| pidigits | 5000 | - | gap | 429.3 | - | - | - | - |
| regexredux | 250000 | - | gap | 606.1 | - | - | - | - |
| revcomp | 50000 | 548.8 | 603.5 | 5.8 | - | 104.63x | - | - |
| spectralnorm | 1000 | 574.7 | 2517.2 | 38.7 | - | 64.99x | - | - |

Reading the matrix (all 10, nothing omitted):

- **Faster than Go:** binarytrees (0.22–0.24× Go, 0.46–0.57× BeamAsm). The official Go #2 program
  is GC-bound at this size; it is not a statement about Go in general.
- **Slower than Go, near BeamAsm:** fannkuchredux 4.8–5.3× Go (1.6–1.7× BeamAsm), dominated by
  P0-c; revcomp 60–187× Go (0.92–2.0× BeamAsm), dominated by P0-a (quadratic, so the ratio
  grows with N: 22.6× BeamAsm at fasta 250000 in a first exploratory run).
- **Far slower than Go:** nbody 161–265× Go (2.5–5.4× BeamAsm), spectralnorm 65–106× Go
  (2.2–6.2× BeamAsm): float arithmetic through the generic primitive (P0-b).
- **Not runnable yet (Go and BeamAsm timed for reference):** fasta, mandelbrot, pidigits,
  regexredux (G2, G4, G5) and knucleotide at benchmark size (P0-a: it would need several GB).
- beamc compile time (whole closed world incl. OTP `lists`/`io_lib`/`io_lib_format`, release
  compiler, oracle on, plus link): 0.5–1.4 s per program (on this loaded host).
- Score today: **1 / 10 at ≤ 1.0× Go** (binarytrees); 5 more run correctly but slower; 4 do
  not run.

## 4. Gaps, prioritised (to run all 10 unmodified at ≤ 1.0× Go)

Root causes below were found by profiling the benchmark executables (`perf record`) and
reading the code they hit; the repro snippets are standalone and need nothing but `erlc`.

### Runtime / compiler bugs and performance gaps (ordered by impact)

**P0-a. G3: variable-size binary skip materialises a bignum** (knucleotide, revcomp).
`<<_:Dec/binary, Key:Len/binary, _/binary>>` lifts `bs_skip_bits2` to `PrimOp::BsSkip { kind:
Integer, .. }` (`beamc-core/src/ssa/lift.rs:2502`); with a non-constant size it is not inlined
(`lower_rt.rs:804` requires a constant size) and the generic primitive executes
`OP_BS_SKIP` as a full `bs_get` of kind *Integer* and discards the value
(`beamrt/src/prim.rs:896`): every skip of `Dec` bytes builds an `8·Dec`-bit bignum
(`bignum::from_twos_complement_le` + `bs_match` are 73% of revcomp's profile). The match is
O(Dec) time *and* process heap, so these loops are quadratic: revcomp ~1× BeamAsm at fasta 50000 but 22.6× at fasta 250000, and
knucleotide grows past 1.5 GB RSS on a 100 KB input and aborts with glibc heap corruption
(`malloc(): unsorted double linked list corrupted`, `corrupted double-linked list`) at 1 MB.
Fix: `OP_BS_SKIP` should only advance the position (as the inline `BSM_SKIP` path does), and
variable-size `BsSkip`/`BsGet` of binaries should take the inline path. The heap corruption
must be investigated separately: a huge transient bignum must never corrupt the allocator.
Repro (`80000` takes ~13× the time of `20000`):

```erlang
var(_, I, M) when I > M -> ok;
var(Seq, I, M) -> <<_:I/binary, _/binary>> = Seq, var(Seq, I + 1, M).
%% var(binary:copy(<<"ACGT">>, N div 4), 0, N - 2)
```

**P0-b. Float arithmetic goes through the generic primitive** (nbody, spectralnorm,
mandelbrot). In nbody and spectralnorm, 98–100% of 3,000 sampled `beamrt_prim` calls are `FLOAT_ARITH`,
`FLOAT_UNBOX`, `FLOAT_BOX`, `FLOAT_FROM_TERM` (sampled with gdb on `beamrt_prim`), and
`beamrt::prim::dispatch` heap-allocates a `Vec` of the arguments on every call
(`beamrt/src/prim.rs:536`): `prim_impl` + `malloc` + `free` are 55–60% of both profiles. Fix:
inline unboxed float add/sub/mul/div/compare, box/unbox and `float/1` in `mach` (xmm/`d`
registers, boxing only at escapes), and make the generic dispatch allocation-free.

**P0-c. Every BIF call resolves its MFA at run time** (fannkuchredux: `put/2`, `get/1` in
`next/3`). `CallBif` reaches `beamrt_apply_mfa` → `resolve_mfa_impl`, which probes the NIF
table and then the BIF table with SipHash under an `RwLock` on *every* call: `nif::lookup`
38%, `bif::lookup` 4%, hashing 8%, `resolve_mfa_impl` 4% of fannkuchredux. Fix: bind BIFs
statically at link time (closed world), or at least cache the resolved pointer per call site.

**P1. G2: `open_port({fd, In, Out}, Opts)`** (fasta, pidigits, mandelbrot, regexredux):
`beamrt/src/port.rs` `open_port/2` only knows `spawn` / `spawn_executable`; `{fd,0,1}` is
`badarg`. Needs: output to fd 1 (binary / iolist `port_command/2`), input from fd 0 with
`binary`, `{line, N}` (`{eol, L}` / `{noeol, L}`) and `eof` messages, as in ERTS's fd driver.

**P1. G1: group leader + `standard_io` server**. `erlang:group_leader/0,2` is not a BIF in
beamrt, so `io:default_output/0` fails (`undef` today), and there is no `user` I/O server
(OTP's `user_drv`/`prim_tty` stack or a minimal native equivalent answering `io_request`s:
`put_chars`, `get_line`, `get_chars`, `setopts`, `getopts`). With G1 the shims go away and all
of `io`, `io_lib`, `file:read(standard_io, N)` work unmodified.

**P1. G4: `re`** (regexredux): `re:compile/2`, `re:run/3`, `re:replace/4` (BIFs in OTP 29) are
not implemented in beamrt. Needs a PCRE2-compatible engine with `caseless`, `global`,
`{return, binary}`, `never_utf` (linking libpcre2 is the shortest path).

**P2. G5: the executable exits when the entry process returns.** OTP started with
`-noshell -run m main N` keeps running until something calls `halt/0,1`; mandelbrot's
`main/1` returns right after spawning its process chain, whose last process calls `halt(0)`.
Repro: `main(_) -> spawn(fun() -> receive after 100 -> ok end, erlang:display(late), halt(0) end), ok.`
prints nothing and exits 0 under beamc.

**P2. G6: `rpc:pmap/3`** (binarytrees) needs the kernel `rex` server / `erpc` in a standalone
executable (or a closed-world `rpc` that spawns locally, which is what the shim does).

**P3. Diagnostics: `undef` stack traces omit the missing MFA.** OTP's first frame of an
`undef` is the missing `{M, F, Args}`; beamrt reports the caller's frame instead
(`{undef,[{io_lib_pretty,print,2,...}]}` for a missing `epp:default_encoding/0`), which made
the missing modules of this suite hard to find.

### What each program needs to run unmodified (no shims) at ≤ 1.0× Go

| task | needs |
|---|---|
| binarytrees | G1, G6 (already 0.2–0.3× Go and faster than BeamAsm) |
| fannkuchredux | G1, P0-c |
| fasta | G2 |
| knucleotide | G1, P0-a (+ the heap-corruption fix) |
| mandelbrot | G2, G5, P0-b |
| nbody | G1, P0-b |
| pidigits | G2 (bignum speed unknown until it runs) |
| regexredux | G2, G4 |
| revcomp | G1, P0-a |
| spectralnorm | G1, P0-b |

## 5. Pre-commit budget

`cargo test -p beamc-driver --test clbg_tests` compiles each running program in its own closed
world (oracle on) in parallel test threads, links it and runs it. Almost all of the time is the
**debug-built compiler** compiling OTP's `lists` / `io_lib` / `io_lib_format` (+ `io_lib_pretty`
and `epp` for fannkuchredux's `~p`). Measured on `pvg-office-2` (16 threads, shared):

| load average | `check-aeneas-subset.sh` + `clbg_tests` + `clippy --test clbg_tests` (warm) |
|---|---|
| 10–11 | **6.25 s, 6.41 s** |
| 20–30 | 12–17 s (the test binary alone 11.5–16.8 s; CPU time 27–45 s) |

So the 10 s budget holds on a normally loaded machine, not on this host at load 20+. Two things
tried and **not** kept: one shared closed world for all six (less CPU, but a single serial
compile: 16.4–16.8 s at load 20) and the IRC witness CAS (`compile_beams_with_cache`: no
measurable gain, IRC is not where the debug time goes).

**Proposal (needs a workspace `Cargo.toml` change, outside this track's files):**

```toml
[profile.dev.package."*"]
opt-level = 1
[profile.dev.package.beamc-core]
opt-level = 2
[profile.dev.package.beamc-oracle]
opt-level = 2
```

Measured back-to-back at load 27 (`--config` overrides, separate target dir): `clbg_tests`
**5.2 s (CPU 20 s) instead of 14.1 s (CPU 43 s)**. It would speed up every compile-heavy debug
test of the workspace the same way (`e2e_beamrt_tests`, `corpus_tests`, `perf_tests`), at the
price of a slower first `cargo build` of the debug profile.
