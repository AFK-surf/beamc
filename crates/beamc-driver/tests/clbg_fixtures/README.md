# CLBG fixtures

The 10 programs of [The Computer Language Benchmarks Game](https://benchmarksgame-team.pages.debian.net/benchmarksgame/)
(CLBG), Erlang and Go, used by `crates/beamc-driver/tests/clbg_tests.rs`. Results and the gap
list: [`docs/CLBG_BENCHMARKS.md`](../../../../docs/CLBG_BENCHMARKS.md).

## Provenance

- Repository: <https://salsa.debian.org/benchmarksgame-team/benchmarksgame>, `master` at
  commit `40296663ed350d5fe4a6ab5e367bab61cb77c219` (2025-03-07).
- Sources: `public/download/benchmarksgame-sourcecode.zip` of that commit (sha256
  `aabcf6726cdc14f0f45b99e5daba48584f94bbb48883fd3711a1d040474d1cb4`); the program pages are
  `public/program/<task>-<lang>-<n>.html`.
- Correctness inputs `<task>-input.txt` and the expected outputs are the official
  `public/download/<task>-input.txt` / `<task>-output.txt` of that commit (every
  `expected/<task>.out` equals the official `<task>-output.txt` byte for byte).
- License: the upstream 3-Clause BSD license, verbatim in [`LICENSE`](LICENSE). The program
  files keep their upstream headers and are **unmodified** (copied from the zip, only renamed).

Selection: for each task the fastest Erlang and the fastest Go program by elapsed time in the
official `public/data/data.csv` of the same commit, except that Go programs needing cgo or a
third-party module (GMP `pidigits` #1–#4, PCRE `regexredux` #4/#5) are skipped for the fastest
pure-standard-library one, so `go build` works on any host with Go alone.

| task | Erlang file (zip path) | upstream page | Go file (zip path) | upstream page |
|---|---|---|---|---|
| binarytrees | `binarytrees/binarytrees.erlang-2.erlang` | `binarytrees-erlang-2.html` | `binarytrees/binarytrees.go-2.go` | `binarytrees-go-2.html` |
| fannkuchredux | `fannkuchredux/fannkuchredux.erlang` | `fannkuchredux-erlang-1.html` | `fannkuchredux/fannkuchredux.go-3.go` | `fannkuchredux-go-3.html` |
| fasta | `fasta/fasta.erlang-2.erlang` | `fasta-erlang-2.html` | `fasta/fasta.go-2.go` | `fasta-go-2.html` |
| knucleotide | `knucleotide/knucleotide.erlang-3.erlang` | `knucleotide-erlang-3.html` | `knucleotide/knucleotide.go-7.go` | `knucleotide-go-7.html` |
| mandelbrot | `mandelbrot/mandelbrot.erlang-4.erlang` | `mandelbrot-erlang-4.html` | `mandelbrot/mandelbrot.go-4.go` | `mandelbrot-go-4.html` |
| nbody | `nbody/nbody.erlang-3.erlang` | `nbody-erlang-3.html` | `nbody/nbody.go-3.go` | `nbody-go-3.html` |
| pidigits | `pidigits/pidigits.erlang-3.erlang` | `pidigits-erlang-3.html` | `pidigits/pidigits.go-6.go` (math/big) | `pidigits-go-6.html` |
| regexredux | `regexredux/regexredux.erlang-6.erlang` | `regexredux-erlang-6.html` | `regexredux/regexredux.go-3.go` (regexp) | `regexredux-go-3.html` |
| revcomp | `revcomp/revcomp.erlang` | `revcomp-erlang-1.html` | `revcomp/revcomp.go-6.go` | `revcomp-go-6.html` |
| spectralnorm | `spectralnorm/spectralnorm.erlang-2.erlang` | `spectralnorm-erlang-2.html` | `spectralnorm/spectralnorm.go-4.go` | `spectralnorm-go-4.html` |

## Layout

- `<task>.erl` → `<task>.beam`: `erlc +deterministic <task>.erl` with OTP 29.1.2.
- `go/<task>/main.go`: the Go program (`go build -o x go/<task>/main.go`, Go 1.24).
- `otp29/*.beam`: OTP 29.1.2 `ebin/` files, unchanged: `stdlib-8.1.1` `lists`, `io_lib`,
  `io_lib_format`, `io_lib_pretty`, `epp`, `io_real.beam` (= `io.beam`) and `kernel-11.0.4`
  `file_real.beam` (= `file.beam`). Every closed world uses OTP's real `io` (and `file` for
  revcomp), served by beamrt's group leader / `user` I/O server.
- `shim/*.erl` → `shim/*.beam` (**not upstream**, `erlc +deterministic`, OTP 29.1.2):
  `rpc` is the only shim `clbg_tests.rs` still uses — `rpc:pmap/3` for binarytrees, because
  OTP's goes through the kernel application's `rex` server / `erpc`, which a standalone
  executable does not start (gap G6). `io`, `file` and `clbg_stdin` (Track 7D's stand-ins
  for the I/O server beamrt did not have then) are only used by `float_opt_tests.rs` now.
- `probe/rt_probe.erl` → `probe/rt_probe.beam` (**not upstream**): runtime semantics the
  programs rely on (process lifetime after `main/1`, `undef` and caught-error stack traces,
  group leader and `io` on stdin/stdout); `probe/<mode>.out` is OTP 29.1.2 `erl -noshell -run rt_probe main
  <mode>` stdout (`gl` with `probe/gl-input.txt` on stdin; for `chain` and `stuck`, which
  `erl` never finishes, the stdout it printed before being killed).
- `expected/<task>.out`: `erl -noshell -run <task> main <N>` (OTP 29.1.2) stdout at the
  official CLBG test sizes (binarytrees 10, fannkuchredux 7, fasta 1000, mandelbrot 200,
  nbody 1000, pidigits 30, spectralnorm 100; knucleotide/regexredux/revcomp on the input file).

Regenerate the `.beam` files:

```sh
cd crates/beamc-driver/tests/clbg_fixtures
$OTP/bin/erlc +deterministic *.erl && (cd shim && $OTP/bin/erlc +deterministic *.erl) \
  && (cd probe && $OTP/bin/erlc +deterministic *.erl)
```
