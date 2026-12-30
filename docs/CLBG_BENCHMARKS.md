# The Computer Language Benchmarks Game on beamc (Track 7D, Track 8A, Track 9C)

All 10 programs of [The Computer Language Benchmarks Game](https://benchmarksgame-team.pages.debian.net/benchmarksgame/)
(CLBG), in their official Erlang versions, compiled by beamc into standalone native executables,
checked byte-for-byte against OTP 29.1.2 `erl`, and timed against the matching official Go
programs and OTP 29.1.2 BeamAsm.

- Programs: upstream `benchmarksgame` `master` @ `40296663ed350d5fe4a6ab5e367bab61cb77c219`
  (2025-03-07), unmodified; exact files, selection rule and license in
  [`crates/beamc-driver/tests/clbg_fixtures/README.md`](../crates/beamc-driver/tests/clbg_fixtures/README.md).
- Tests: [`crates/beamc-driver/tests/clbg_tests.rs`](../crates/beamc-driver/tests/clbg_tests.rs)
  (the 10 programs + `clbg_runtime_probe`) and
  [`crates/beamrt/tests/clbg_runtime_tests.rs`](../crates/beamrt/tests/clbg_runtime_tests.rs)
  (runtime unit tests).
- **Track 8A (this revision): 10 / 10 run and match `erl` byte for byte, at the test sizes and
  at the benchmark sizes, with OTP's real `io` / `file` modules** (only binarytrees keeps one
  shim, `rpc:pmap/3`, gap G6). Run E below is Track 8A on `main` @ `ac796f6` (PRs #16–#18,
  incl. Track 8C's float work), run D the same on `d121a3b`; runs A–C are Track 7D's
  (history, before this work).
- **Track 9C (runtime hot paths, `beamrt` only):** run F below, `main` @ `e5c1031` and the
  Track 9C branch alternated back to back on the same host: knucleotide 7.1× faster, pidigits
  2.2×, revcomp 9.8×, fasta 8%, every other program unchanged or faster; what changed and why
  in §3a.

```sh
cargo test -p beamc-driver --test clbg_tests                    # correctness, all 10 + probe
cargo test -p beamrt --test clbg_runtime_tests                  # fd ports, re, io server, GC
BEAMC_CLBG_BENCH=1 cargo test --release -p beamc-driver --test clbg_tests -- --nocapture
#   optional: BEAMC_CLBG_ONLY=nbody,spectralnorm  BEAMC_CLBG_ERL=<erl>  BEAMC_CLBG_GO=<go>
```

## 1. How the programs are run

Each benchmark `.beam` is exactly what OTP 29.1.2 `erlc +deterministic` produced from the
upstream `.erl`. It is compiled together with OTP 29.1.2's own `lists`, `io_lib`,
`io_lib_format`, `io` (+ `io_lib_pretty`, `epp` for `~p`; + kernel's `file` for revcomp's
`file:read(standard_io, N)`) into one closed world, with the oracle, and started like
`erl -noshell -run <task> main <N>`: the init process runs `<task>:main(["N"])`.

The runtime services the programs use, all in `beamrt` (Track 8A):

- **Group leader + `user` I/O server** (`beamrt/src/stdio.rs`, G1): `erlang:group_leader/0,2`
  (inherited on spawn; default `user`, a lazily started *system* process registered as `user`)
  answers OTP's I/O protocol (`{io_request, From, ReplyAs, Req}` → `{io_reply, ReplyAs, Reply}`):
  `put_chars` (incl. `{put_chars, Enc, io_lib, format, [F, A]}`, which it applies itself, as
  OTP's server does), `get_line`, `get_chars`, `setopts`, `getopts`, `requests`. Stdin is read
  through an `{fd, 0, 1}` port (a reader thread blocks, no scheduler does). Also the BIFs OTP's
  `io` needs: `net_kernel:dflag_unicode_io/1`, `io:printable_range/0`.
- **`open_port({fd, In, Out}, Opts)`** (`beamrt/src/port.rs`, G2): `port_command/2` and
  `Port ! {Pid, {command, Data}}` write the iolist to `Out` (blocking `write_all`, `EINTR`
  retried, `EPIPE` closes the port with reason `epipe`); with `in`, a reader thread delivers
  `{Port, {data, ...}}` framed as `binary` / `{line, N}` (`{eol, L}` / `{noeol, L}`, `\r\n`
  stripped, unterminated last line as `noeol`) / `{packet, N}`, then `{Port, eof}` (with `eof`)
  or closes the port: an owner that traps exits gets `{'EXIT', Port, normal}`, and so does the
  program's first process, which OTP runs trapping exits (regexredux waits for exactly that message).
- **Process lifetime** (`beamrt/src/scheduler.rs`, G5): after `main/1` returns, the executable
  keeps running while non-system processes work, like `erl -noshell -run`; `halt/0,1` exits
  at once. It exits when no non-system process is left, or when all are blocked in `receive`
  with no live timer, no message in flight and no port that could still deliver input (where
  `erl` would hang forever; confirmed on two looks 2 ms apart with no scheduling activity).
- **`re`** (`beamrt/src/re.rs`, G4): `re:compile/1,2`, `re:run/2,3`, `re:replace/3,4`,
  `re:split/2,3` on the pure-Rust `regex` crate (`regex::bytes`, no C library on any target).
- **Fast dynamic BIF calls** (P0-c) and **`undef` stack traces** (P3), see §4.

**Transparency: the one remaining shim.** `rpc:pmap/3` (binarytrees) goes through the kernel
application's `rex` server / `erpc` in OTP, which a standalone executable does not start (G6):
`clbg_fixtures/shim/rpc.erl` (not upstream) runs one process per element and collects the
results in list order. The former `io`, `file` and `clbg_stdin` shims are no longer used by
the CLBG tests (they stay in `shim/` for `float_opt_tests.rs`).

## 2. Status of all 10 programs

Correctness sizes are the official CLBG test sizes; every `expected/<task>.out` (OTP 29.1.2
`erl` stdout) equals the official `<task>-output.txt` byte for byte.

| task | correctness input | beamc (oracle) vs `erl`, byte-for-byte | runs via | at benchmark size (runs D, E) |
|---|---|---|---|---|
| binarytrees | `10` | **pass** | OTP `io`; shim `rpc:pmap/3` (G6) | `beamc == erl` |
| fannkuchredux | `7` | **pass** | OTP `io` | `beamc == erl` |
| fasta | `1000` | **pass** | `{fd,0,1}` port | `beamc == erl` |
| knucleotide | 10 KB official input | **pass** | OTP `io` (stdin) | `beamc == erl` |
| mandelbrot | `200` | **pass** | `{fd,0,1}` port, process chain outlives `main/1` | `beamc == erl` |
| nbody | `1000` | **pass** | OTP `io` | `beamc == erl` |
| pidigits | `30` | **pass** | `{fd,0,1}` port | `beamc == erl` |
| regexredux | 10 KB official input | **pass** | `{fd,0,1}` port (in, `{line,256}`), `re`, OTP `io` | `beamc == erl` |
| revcomp | 10 KB official input | **pass** | OTP `io` + OTP `file:read/2` (stdin) | `beamc == erl` |
| spectralnorm | `100` | **pass** | OTP `io` | `beamc == erl` |

**10 / 10 run and match `erl` exactly**, 9 / 10 with zero shims (binarytrees: `rpc` only).
`clbg_runtime_probe` checks the runtime semantics behind them against `erl` on a small probe
module (`clbg_fixtures/probe/rt_probe.erl`, not upstream): `late` / `chain` (G5), `stuck` (a
process blocked forever does not hang the executable), `undef` (P3), `gl` (G1, stdin+stdout).

## 3. Benchmarks: beamc vs official CLBG Go vs OTP 29 BeamAsm

Host: `pvg-office-2`, AMD Ryzen 7 PRO 8845HS (8 cores / 16 threads, 21 GiB), Debian 13,
Go 1.24.4 (`go build`, default flags), OTP 29.1.2 (`erl -noshell [-noinput] -pa clbg_fixtures
-run <task> main <N>`, BeamAsm, default schedulers), beamc release build, oracle on, each task
in its own closed world. Wall-clock median of 5 runs of the whole process (as on the CLBG
site: BeamAsm includes `erl` start-up). Stdin tasks read the official Go fasta program's output
for `fasta <N>`. `stdout` compares the full output of the last run (`beamc == erl` is asserted).

**This host is shared with other agents' builds and was heavily loaded during every run.**
All runs are shown in full, unedited; treat single numbers as ±50% and the ratios as
order-of-magnitude. Re-run on a quiet machine before quoting a number.

### Run F — Track 9C rebased on `main` @ `e5c1031`, back to back with `main`, all 10

`main` @ `e5c1031` already has Tracks 9B, 10A (inline `trunc`/`rem`/`div`, hardware float
compare) and 7E. 18:14–18:23 UTC, load 6.8–18.8 (column `load`: the 1-minute load average
seen during that task's rounds). Unlike runs A–E, the two beamc builds are **alternated** in
the same time window: for each task, 9 rounds of {main, branch, Go, BeamAsm} (order reversed
every other round), median wall time per column, each tree's executables built by the bench
mode above (`TMPDIR` kept). `stdout`: the full output of every round of both builds is
identical to `erl`'s.

| task | N | main e5c1031 (ms) | this branch (ms) | change | Go (ms) | BeamAsm (ms) | branch/Go | branch/BeamAsm | main/BeamAsm | stdout | load |
|---|---|---|---|---|---|---|---|---|---|---|---|
| binarytrees | 18 | 333.9 | 286.8 | -14.1% | 962.4 | 531.4 | 0.30x | 0.54x | 0.63x | new == base == erl | 17.4–18.8 |
| fannkuchredux | 10 | 383.5 | 380.8 | -0.7% | 120.1 | 424.9 | 3.17x | 0.90x | 0.90x | new == base == erl | 16.7–18.0 |
| fasta | 2500000 | 1047.8 | 966.1 | -7.8% | 119.5 | 1824.4 | 8.08x | 0.53x | 0.57x | new == base == erl | 12.4–16.7 |
| knucleotide | 250000 | 3601.1 | 509.7 | -85.8% | 136.3 | 547.3 | 3.74x | 0.93x | 6.58x | new == base == erl | 9.0–12.4 |
| mandelbrot | 2000 | 135.1 | 130.6 | -3.3% | 22.5 | 455.0 | 5.80x | 0.29x | 0.30x | new == base == erl | 8.6–10.6 |
| nbody | 200000 | 314.8 | 302.0 | -4.1% | 12.8 | 404.2 | 23.53x | 0.75x | 0.78x | new == base == erl | 9.9–10.6 |
| pidigits | 5000 | 936.4 | 420.0 | -55.1% | 314.6 | 832.0 | 1.33x | 0.50x | 1.13x | new == base == erl | 8.2–9.9 |
| regexredux | 250000 | 139.8 | 125.5 | -10.2% | 448.0 | 524.6 | 0.28x | 0.24x | 0.27x | new == base == erl | 7.2–7.8 |
| revcomp | 50000 | 211.0 | 21.5 | -89.8% | 4.9 | 160.8 | 4.42x | 0.13x | 1.31x | new == base == erl | 6.8–7.2 |
| spectralnorm | 1000 | 77.5 | 76.4 | -1.5% | 24.5 | 320.3 | 3.11x | 0.24x | 0.24x | new == base == erl | 6.8–7.2 |

The same comparison before the rebase, against `main` @ `30b7268` (18:00–18:08 UTC, load
5.8–11.6, 9 rounds):

| task | N | main 30b7268 (ms) | this branch (ms) | change | Go (ms) | BeamAsm (ms) | branch/Go | branch/BeamAsm | main/BeamAsm | stdout | load |
|---|---|---|---|---|---|---|---|---|---|---|---|
| binarytrees | 18 | 210.0 | 198.2 | -5.6% | 728.4 | 379.3 | 0.27x | 0.52x | 0.55x | new == base == erl | 10.6–10.9 |
| fannkuchredux | 10 | 270.9 | 264.1 | -2.5% | 120.4 | 279.6 | 2.19x | 0.94x | 0.97x | new == base == erl | 10.1–10.8 |
| fasta | 2500000 | 1753.0 | 1654.9 | -5.6% | 121.6 | 1333.8 | 13.61x | 1.24x | 1.31x | new == base == erl | 8.3–10.1 |
| knucleotide | 250000 | 4205.8 | 617.8 | -85.3% | 179.9 | 736.5 | 3.43x | 0.84x | 5.71x | new == base == erl | 7.8–10.7 |
| mandelbrot | 2000 | 707.1 | 678.1 | -4.1% | 16.1 | 378.6 | 42.18x | 1.79x | 1.87x | new == base == erl | 8.4–11.2 |
| nbody | 200000 | 558.7 | 556.9 | -0.3% | 10.8 | 361.7 | 51.80x | 1.54x | 1.54x | new == base == erl | 10.1–11.6 |
| pidigits | 5000 | 960.7 | 400.7 | -58.3% | 322.0 | 821.6 | 1.24x | 0.49x | 1.17x | new == base == erl | 7.9–10.1 |
| regexredux | 250000 | 140.5 | 131.8 | -6.2% | 459.6 | 526.2 | 0.29x | 0.25x | 0.27x | new == base == erl | 7.0–7.7 |
| revcomp | 50000 | 120.9 | 24.8 | -79.5% | 4.7 | 181.5 | 5.24x | 0.14x | 0.67x | new == base == erl | 6.6–7.0 |
| spectralnorm | 1000 | 385.4 | 406.5 | +5.5% | 25.5 | 313.6 | 15.94x | 1.30x | 1.23x | new == base == erl | 5.8–6.6 |

Re-run of two rows of that table with 21 rounds (18:10 UTC, load 4.0–10.1): nbody 574.5 →
567.0 ms (−1.3%), spectralnorm 624.9 → 600.2 ms (−3.9%; `perf stat -r 15`: 3814 → 3683 ms task
clock, ±0.8%): its +5.5% above is noise, not a regression.

Reading run F (all 10, nothing omitted):

- **Changed by this track:** knucleotide 3601 → 510 ms (**−86%**, 6.58× → **0.93× BeamAsm**,
  3.7× Go), pidigits 936 → 420 ms (**−55%**, 1.13× → **0.50× BeamAsm**, 1.33× Go), revcomp
  211 → 22 ms (**−90%**, 1.31× → 0.13× BeamAsm), fasta 1048 → 966 ms (−8%, 0.53× BeamAsm; most
  of fasta's gain since run E is Track 10A's inline `trunc`/`rem`).
- **Every other program unchanged within noise or faster** (shared paths: GC block pool,
  safepoint collection, cached atoms / code map): binarytrees −14%, fannkuchredux −0.7%,
  mandelbrot −3%, nbody −4%, regexredux −10%, spectralnorm −1.5%.
- **Targets not reached:** knucleotide ≤ 500 ms (510 ms here), pidigits ≤ 290 ms (420 ms; Go
  315 ms in this run). What is left is mostly compiler-side (§3a, follow-ups).
- Score with run F: **≤ 1.0× BeamAsm: 10 / 10**; ≤ 1.0× Go: 2 / 10 (binarytrees,
  regexredux).

### Run E — Track 8A rebased on `main` @ `ac796f6` (with Track 8C's float work), all 10

16:10–16:12 UTC, load 5.8 → 6.4 (the quietest run so far); `erl` start-up 142.4 ms:

| task | N | beamc compile (ms) | beamc (ms) | Go (ms) | BeamAsm (ms) | beamc/Go | beamc/BeamAsm | stdout |
|---|---|---|---|---|---|---|---|---|
| binarytrees | 18 | 377.5 | 154.2 | 609.8 | 386.8 | 0.25x | 0.40x | beamc == erl |
| fannkuchredux | 10 | 659.6 | 285.5 | 118.8 | 300.8 | 2.40x | 0.95x | beamc == erl |
| fasta | 2500000 | 601.6 | 1714.7 | 118.3 | 1204.5 | 14.50x | 1.42x | beamc == erl |
| knucleotide | 250000 | 479.4 | 3776.0 | 109.9 | 552.2 | 34.35x | 6.84x | beamc == erl |
| mandelbrot | 2000 | 443.9 | 706.1 | 14.2 | 403.9 | 49.76x | 1.75x | beamc == erl |
| nbody | 200000 | 540.9 | 570.0 | 10.2 | 371.2 | 55.64x | 1.54x | beamc == erl |
| pidigits | 5000 | 356.5 | 909.0 | 296.1 | 889.4 | 3.07x | 1.02x | beamc == erl |
| regexredux | 250000 | 648.2 | 119.9 | 460.1 | 643.9 | 0.26x | 0.19x | beamc == erl |
| revcomp | 50000 | 418.9 | 114.8 | 5.4 | 189.7 | 21.45x | 0.61x | beamc == erl |
| spectralnorm | 1000 | 407.0 | 390.9 | 23.9 | 288.3 | 16.37x | 1.36x | beamc == erl |

**fannkuchredux before / after P0-c**, the same two executables alternated 11 times each
(16:12:49–16:12:58 UTC, load 7.6–8.0): `main` @ `ac796f6` median **544.4 ms** (min 531.8) →
this branch median **261.7 ms** (min 252.6): **2.08× faster**, identical stdout. (On
`d121a3b` at load 26: 608.3 → 342.7 ms, 1.77×.) Track 7D had it at 4.8–5.3× Go, 1.6–2.1×
BeamAsm; run E: 2.40× Go, 0.95× BeamAsm.

Reading run E (all 10, nothing omitted):

- **Faster than Go (≤ 1.0×):** binarytrees 0.25× Go (0.40× BeamAsm), regexredux 0.26× Go
  (0.19× BeamAsm; the `regex` crate vs Go's `regexp` and OTP's PCRE). **2 / 10.**
- **At or faster than BeamAsm, slower than Go:** fannkuchredux 2.40× Go (0.95× BeamAsm),
  revcomp 21.5× Go (0.61× BeamAsm), pidigits 3.07× Go (1.02× BeamAsm; bignum).
- **Slower than BeamAsm:** spectralnorm 1.36×, fasta 1.42×, nbody 1.54×, mandelbrot 1.75×,
  knucleotide 6.84× BeamAsm. The float programs are 1.5–8× faster than in run D (Track 8C's
  zero-alloc `beamrt_prim` and unboxed floats, and a much quieter host) but still 14–56× Go
  (P0-b, rest); fasta also pays `trunc/1` through
  `beamrt_apply_mfa` per character (P0-c, rest; sampled with gdb on run D's executable);
  knucleotide: 7 processes hammering private ETS tables with `ets:update_counter/3` +
  `try ... catch` per k-mer (not profiled further here).
- Score: **2 / 10 at ≤ 1.0× Go, 4 / 10 at ≤ 1.02× BeamAsm**, 10 / 10 run correctly.

### Run D — Track 8A on `main` @ `d121a3b`, all 10

15:45–15:48 UTC, load 13.7 → 34.3; `erl` start-up 132.6 ms (taken before the registry fix
of §4, which does not touch any timed path):

| task | N | beamc compile (ms) | beamc (ms) | Go (ms) | BeamAsm (ms) | beamc/Go | beamc/BeamAsm | stdout |
|---|---|---|---|---|---|---|---|---|
| binarytrees | 18 | 603.8 | 205.2 | 806.9 | 349.6 | 0.25x | 0.59x | beamc == erl |
| fannkuchredux | 10 | 734.3 | 290.6 | 117.0 | 315.1 | 2.48x | 0.92x | beamc == erl |
| fasta | 2500000 | 541.7 | 2597.0 | 115.9 | 1448.7 | 22.41x | 1.79x | beamc == erl |
| knucleotide | 250000 | 924.5 | 4708.3 | 118.0 | 782.2 | 39.90x | 6.02x | beamc == erl |
| mandelbrot | 2000 | 886.5 | 5022.5 | 34.4 | 614.5 | 146.17x | 8.17x | beamc == erl |
| nbody | 200000 | 589.9 | 4679.6 | 14.5 | 545.5 | 323.37x | 8.58x | beamc == erl |
| pidigits | 5000 | 740.8 | 1279.1 | 372.1 | 1809.1 | 3.44x | 0.71x | beamc == erl |
| regexredux | 250000 | 760.7 | 401.4 | 1446.0 | 1277.5 | 0.28x | 0.31x | beamc == erl |
| revcomp | 50000 | 655.8 | 180.0 | 6.5 | 329.8 | 27.57x | 0.55x | beamc == erl |
| spectralnorm | 1000 | 731.6 | 1801.4 | 45.1 | 506.9 | 39.97x | 3.55x | beamc == erl |

An earlier full run of this branch (15:37–15:40 UTC, load 16, before the GC fix of §4, so
knucleotide still aborted) for comparison: binarytrees 196.0, fannkuchredux 292.9, fasta
3040.7, mandelbrot 4859.7, nbody 2831.7, pidigits 1205.4, regexredux 150.2, revcomp 205.4,
spectralnorm 2458.4 ms (BeamAsm 564.0 / 390.8 / 2077.7 / 693.2 / 703.7 / 710.2 / 691.5 / 432.7 /
891.2 ms); every stdout `beamc == erl`. The spread between the two runs (nbody 2.8 s vs 4.7 s,
regexredux 150 vs 401 ms) is the host load, not the code.

### History: Track 7D runs (before Track 8A)

Compiler `main` @ `f91eca8` (runs A/B) and `b24c5e9` (run C); `io` / `file` / `rpc` shims;
fasta, mandelbrot, pidigits, regexredux did not run, knucleotide was not benchmarked.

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

## 3a. Track 9C: runtime hot paths (profiles, causes, changes)

Profiles: `perf record --call-graph dwarf` of `main` @ `30b7268` executables at benchmark size, then of
the branch's (percentages are of all samples, children included unless marked *self*).

**knucleotide** (`main`: 3.8–4.9 s). 76% under `ets_update_counter` (via `beamrt_apply_mfa`):
`Table::modify` 57% — the `set` shard was a `BTreeMap` ordered by `compare_exact`, so every
lookup made ~20 full term comparisons (`compare_impl` 25%, `nif::heap::view` 19.5% *self*),
then cloned the `{Key, N}` object into a fresh `OwnedTerm` to bump the counter (`Heap::alloc`
15%); `to_nif` of the key into a fresh, zeroed 8 KiB arena per call (`calloc` 5%);
`atom::atom("all")` interned under the global atom `RwLock` in every `bs_get`/`bs_skip` (7%);
`whereis` through the global registry `RwLock` (2.6%); reading stdin a line at a time drained
the front of the 64 KiB buffer (`Vec::drain` 4.7%, serial before the workers start). After
those fixes the next profile showed the kernel: `osq_lock` / `rwsem_spin_on_owner` /
`smp_call_function_many_cond` (`mmap_lock` and TLB-shootdown IPIs, 15%): the counting loops'
compiled code never allocates, so it never reached a heap check, and the binary-matching
prims' sub-binaries piled up in the overflow fragment — 100+ MB of fresh pages per worker.

- `ets/hashed.rs` (new): each `set`/`bag`/`duplicate_bag` shard is an insertion-ordered
  open-addressing table: lookups are one `hash_exact` and normally one `=:=`; the index cell
  caches the object's root tuple, so a hit touches two cache lines (the 12/18-mer tables
  outgrow the L3). `first`/`next`/`tab2list` follow insertion order (ERTS: hash order; both
  unspecified); deleted keys stay as dead slots until an insert compacts them, so
  `next(T, DeletedKey)` keeps working while traversing and deleting; a key that was never
  there is `badarg`, as in ERTS on an unfixed table.
- `update_counter` with one operation on a small counter that stays small rewrites the word
  in place under the shard's write lock (no copy, no allocation); bignum counters/results,
  defaults and bags take the general path.
- Per-thread reusable ETS argument arena; `whereis` and the GC/stacktrace code map cached per
  thread (`Weak` / generation-checked snapshots); `crate::atom!` (cached) instead of
  `atom::atom` for literals in `prim`/`bif`/`exports`/`program`/`stdio`; `stdio` keeps a read
  cursor instead of draining the buffer.
- `gc::collect_at_call`: `beamrt_apply_mfa` collects when the heap asks for it. beamc records a
  safepoint (stack map) for the resolver call itself because the resolved callee may GC, so
  the call's arguments (`x0..`) and the caller's StackMap'd slots are all the roots. It
  declines while a trapped BIF, dirty or NIF call is being resumed (their continuations hold
  terms outside the roots; `clbg_mandelbrot_trapping_bifs_under_gc_pressure` fails without
  that guard), when the map has a register root, and for Rust re-dispatch.
- Caught exceptions keep the raw return addresses (a binary) in the
  `'$beamrt_raw_stacktrace'` tuple and symbolize only if the stacktrace is used
  (`rt_probe` `st` mode checks both a direct catch and `erlang:raise/3`).

Branch profile: the two large-table workers bound the wall time; per k-mer the rest is
`beamrt_apply_mfa` → `ets:update_counter/3` (dynamic BIF dispatch), the `bs_*` prims for
`<<_:Dec/binary, Key:Len/binary, _/binary>>`, and on each miss a `badarg` raise + catch +
`ets:insert/2`.

**pidigits** (`main`: 0.9–1.1 s). `Int::mul` 32% *self*, Knuth D (`divrem_mag` + `Int::divrem`)
22%, `make_bignum` 8%, `Int::add` 7%, GC 8.6%, page faults 4.5%: every operation copied both
operands into `Vec`s (`Int::from_term` → `payload().to_vec()`), computed into a third,
copied it to the heap, and every multiplication was the general schoolbook loop although
all of pidigits' products are bignum × small.

- `bignum::{add,mul,divrem}_terms`: operands read in place from the term (`IntRef`: payload
  slice, or a small held inline), results computed into per-thread scratch vectors and
  copied once onto the heap; one-limb multiplier = single pass; division whose quotient is
  below 2^62 (pidigits divides numbers of nearly equal size for one digit) estimates it from
  the top 64 bits of the divisor and fixes it against `q·b ≤ a < (q+1)·b`: one
  multiplication pass instead of two normalized copies + Knuth D. Tested against exact
  `i128` arithmetic on every small/bignum/limb boundary pair, ring identities on random
  multi-limb operands with all-ones / zero limbs, and the estimate against Knuth D (20 000
  cases).
- `heap::Block`: freed blocks of 128 KiB – 64 MiB go to a per-thread pool and are reused
  by exact size (the GC's Fibonacci heap sizes repeat), so a steady-state GC no longer
  page-faults fresh `mmap`s and `munmap`s the old ones.

Branch profile: `mul_small_into` 44% *self*, `add_mag_into` 26%, `sub_mag_into` 5% — the
arithmetic itself (Go: assembly `mulAddVWW`/`addVV`).

**fasta** (`main`: 1.6–1.9 s). `beamrt_apply_mfa` 43% (`trunc/1` 17% of it, of which
`Int::from_f64_trunc` building a one-limb `Vec` 8.4%; `rem/2` 6%), GC 20%, `beamrt_prim`
18% (float primitives), `port_command` + `flatten_iolist` 4.5%. Changed: `trunc`/`round`/
`floor`/`ceil` of a float in the small range return the small directly (on `e5c1031`
Track 10A inlines `trunc`/`rem` in compiled code, which removes most of the rest; fasta then
gains from the shared GC/dispatch changes).

**revcomp** (`main`: 115–150 ms). `bs_create` → `put_bitstring` → `realloc` 57%, page
faults 28%: `loop(<<Buf/binary, Line/binary>>)` copied the whole accumulated buffer into a
fresh one per line (quadratic). Changed: `bs_create` appends in place when the first
segment is a refc binary, the tail is byte-aligned, and the binary is the longest one over
its buffer (`RcBinary::used`, claimed with a CAS, so a shorter, older binary — or another
process holding the same buffer — can never see bytes appended after it); otherwise it
copies into a new buffer with as much room again (amortized O(1) per appended byte, as
ERTS's writable binaries). Test: `bs_append_in_place_keeps_every_binary_immutable`.

Also in this track: `math:*` on a bignum beyond `f64` range raises `badarith` (was `badarg`),
as OTP 29.

### Track 9C follow-ups (compiler side, `beamc-core` / `beamc-oracle`)

1. **Static BIF binding** (P0-c rest): `ets:update_counter/3` and `ets:insert/2` are
   resolved through `beamrt_apply_mfa` on every call (OS-stack switch + lookup; Track 10A
   already inlined `trunc`/`rem`/`div`). Calling the BIF entry directly per call site
   (closed world) is the largest item left in knucleotide.
2. **Catch without stacktrace:** `try ... catch error:badarg -> ...` (no `:St`) still calls
   `OP_GET_EXCEPTION`, which builds the raw-stacktrace tuple; it could skip it when the
   handler neither uses nor rethrows it.
3. **Inline binary matching** for `<<_:Dec/binary, Key:Len/binary, _/binary>>` (start_match +
   skip + get in prims per k-mer), and a heap check in loops whose only allocations are in
   runtime calls (the overflow fragment then needs no safepoint collection).
4. **Float arithmetic** (P0-b, unchanged): fasta, mandelbrot, nbody, spectralnorm.

## 4. Gaps: status after Track 8A, and what is left

| gap | status |
|---|---|
| P0-a / G3 variable-size `bs_skip` bignum | **fixed** by PR #16 (Track 7B-2): O(1) skip; knucleotide and revcomp run at benchmark size |
| knucleotide heap corruption at benchmark size | **fixed** here (GC, below) — it was not the bignum |
| revcomp intermittent hang (registry) | **fixed** here (below) |
| P0-c dynamic BIF/NIF dispatch | **lookup made lock-free** here (fannkuchredux 1.77×); static binding per call site is still open (compiler) |
| G1 group leader + `user` I/O server | **done** here (`stdio.rs`) |
| G2 `open_port({fd, In, Out}, _)` | **done** here (`port.rs`) |
| G4 `re` | **done** here (`re.rs`, pure-Rust `regex`) |
| G5 process lifetime after `main/1` | **done** here (`scheduler.rs`) |
| P3 `undef` stack trace | **done** here (`exports.rs`) |
| P0-b float arithmetic through the generic primitive | **partly** done by Track 8C (PR #17); still 14–56× Go in run E: fasta, mandelbrot, nbody, spectralnorm |
| G6 `rpc:pmap/3` | **open**: needs the kernel's `rex` / `erpc`; binarytrees keeps the `rpc` shim |

### Fixed in Track 8A

**GC left fewer free words than `beamrt_gc_alloc` asked for → heap overrun** (knucleotide at
fasta 50000 and 250000: `double free or corruption`, `malloc(): unaligned tcache chunk`; the
same abort on `main` @ `d121a3b` with the old shims). `gc::collect(p, need)` sizes the new
young block from the previous GC's live estimate; when the minor pass spills, it retried *one*
fullsweep sized from the minor pass's live count, which does not include the old heap. With a
large old heap (knucleotide's main process: the whole sequence) the fullsweep spilled too and
returned with `heap_free() < need`; compiled code then bump-allocated `need` words past the
young block (`heap_top` 2 words beyond the block end at the `beamrt_gc_alloc` call in
`knucleotide:to_upper/2`). Fix (`gc.rs`): a second fullsweep, sized from the first
fullsweep's complete live count; `beamrt_gc_alloc` now aborts with a message instead of ever
returning short. Test: `gc_collect_leaves_need_words_free_with_a_large_old_heap` (fails
without the fix: "GC left 1 free words, 2 needed").

**An exiting process unregistered a name it no longer owned** (revcomp hung in ~1–2% of
runs: 2 of 150 and 1 of 181 in loops of the test executable). `unregister/1` left the
process's own `name` field set, and process exit unregistered that name blindly; revcomp's
`flush` processes hand the name `collector` over (`unregister(collector)`, `reader ! go`,
exit; the next `flush` registers it), so the old process's exit could remove the *new*
registration and a job's `collector ! {N, Chunk}` failed with `badarg`, leaving the collector
waiting for ever. Fix (`scheduler.rs`): exit unregisters the name only if it is still
registered to the exiting process. Test: `exit_after_unregister_keeps_the_new_owners_name`
(fails without the fix); revcomp then passed 600 / 600 runs of the same loop.

**P0-c lookup cost.** `nif::lookup` returns `None` after one relaxed atomic load until a NIF
library is loaded (it took the registry `RwLock` and SipHashed on an empty table on every
call); `bif::lookup` is a frozen open-addressing table built once (multiply-shift hash,
no lock, no SipHash); `run_bif_xregs` passes up to 16 arguments from an on-stack array
instead of a heap `Vec`. `bif::lookup` + `nif::lookup`: **2.3 ns per pair** in a release
build, 109–177 ns in the debug test build (`bif_and_nif_lookup_are_fast`, load 42). What remains on the path is
`beamrt_apply_mfa` itself (OS-stack switch + resolve per call): binding BIF call sites
statically at link time (closed world) is a compiler change.

**P3.** `error:undef` from `beamrt_apply_mfa` (remote call / `apply`) now has the missing
function as its first frame, `{M, F, Args, []}`, as in OTP (`clbg_runtime_probe` `undef`):
during this work it named `{erl_scan,reserved_word,[...],[]}` and
`{code,ensure_modules_loaded,[...],[]}` immediately.

### Notes on the new runtime pieces

- `re` is the `regex` crate, not PCRE: backreferences, look-around and possessive
  quantifiers are rejected by `re:compile` (`{error, {Msg, 0}}`); without `unicode` subjects
  are matched byte-wise (latin-1). Unset trailing groups are left out with `capture` `all` /
  `all_but_first` and reported as `{-1,0}` / `[]` / `<<>>` when asked for explicitly, as in
  OTP. `re:replace` with `{return, iodata}` returns a binary. Global matching traps every
  2000 matches; a single search over a huge subject is not preemptible.
- `{fd, _, Out}` output is a blocking `write(2)` on the calling scheduler (same as
  `erlang:display_string/2` and the `user` server's stdout writes), so output order is the
  order of the calls and `halt/0,1` needs no flush.
- A beamc executable whose processes all block forever exits 0 (`erl` would hang); a
  process looping forever keeps it running (as `erl`).

### Still open (ordered by impact)

**P0-b. Float arithmetic goes through the generic primitive** (nbody, spectralnorm,
mandelbrot). In nbody and spectralnorm, 98–100% of 3,000 sampled `beamrt_prim` calls are `FLOAT_ARITH`,
`FLOAT_UNBOX`, `FLOAT_BOX`, `FLOAT_FROM_TERM` (sampled with gdb on `beamrt_prim`), and
`beamrt::prim::dispatch` heap-allocates a `Vec` of the arguments on every call
(`beamrt/src/prim.rs:536`): `prim_impl` + `malloc` + `free` are 55–60% of both profiles. Fix:
inline unboxed float add/sub/mul/div/compare, box/unbox and `float/1` in `mach` (xmm/`d`
registers, boxing only at escapes), and make the generic dispatch allocation-free.

**P0-c (rest). BIF call sites are resolved at run time.** See above; fasta's `trunc/1` and
fannkuchredux's `put/2`, `get/1` still go through `beamrt_apply_mfa`.

**P2. G6: `rpc:pmap/3`** (binarytrees) needs the kernel `rex` server / `erpc` in a standalone
executable (or a closed-world `rpc` that spawns locally, which is what the shim does).

**knucleotide**: profiled and fixed on the runtime side by Track 9C (§3a: 6.6× → 0.93×
BeamAsm); the rest is the compiler-side follow-ups listed there.

### History: the Track 7D gap list

#### Runtime / compiler bugs and performance gaps (ordered by impact)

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

#### What each program needed to run unmodified (no shims) at ≤ 1.0× Go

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

Track 8A's pre-commit check (warm build, `pvg-office-2`, 16 threads, shared):

```sh
bash scripts/check-aeneas-subset.sh
cargo test -p beamrt --test clbg_runtime_tests
cargo test -p beamc-driver --test clbg_tests      # 10 programs + clbg_runtime_probe
cargo clippy -p beamrt -- -D warnings
```

| load average | wall time |
|---|---|
| 5.1–5.8 | **6.39 s, 6.42 s, 6.85 s** |
| 37 | 12.57 s |

`clbg_tests` compiles each program in its own closed world (oracle on) in parallel test
threads; almost all of its time is the **debug-built compiler** compiling OTP's `lists`,
`io_lib`, `io_lib_format`, `io` (+ `io_lib_pretty`, `epp`, `file` where used). The 10 s
budget holds on a normally loaded host, not at load 30+.

### Track 7D's measurements and proposal (unchanged)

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
