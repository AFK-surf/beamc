# SpecFuzz: differential tests of the reference semantics

`SpecFuzz/Main.lean` evaluates primitive cases with `Spec.Prim.eval` and nothing else: it
parses cases, prints results and chains the primitives of one `bs_match`. The same cases
run on OTP 29.1.2 and on a beamc-compiled program, each through the Erlang source form that
compiles to the instruction the frontend lowers to that primitive.

| File | Content |
|---|---|
| `corpus/cases.txt` | Seeded corpus: `Id\tPrim\tArgs` (term syntax in `scripts/specfuzz/sfterm.py`). |
| `corpus/otp.txt` | OTP 29.1.2 results (the golden file). |
| `corpus/known_module.tsv` | Module-level spec mismatches accepted by `tools/diff-fuzz/diff_beam.py --known` (seed 20261201, 1080 modules): the executed/skipped counts and, per mismatch, id, OTP, Lean and beamc results, label. |
| `corpus/bif_answers.txt` | OTP 29.1.2's answers to the module-level corpus's BIF calls (`id k mod fun n args… \| outcome`, from `tools/diff-fuzz/bif_oracle.py`). Each answer names its request; the runner reports `ORACLE_DESYNC` when one no longer matches, and a grown corpus leaves `PEND` lines until the loop below extends the file. |
| `corpus/known_module_v1.tsv` | The v1 section (ids from 100000) for `--count 1080 --v1-count 240`, used together with `known_module.tsv` (`--known` twice): its `#SF v1=240` line holds the executed/skipped counts and the skipped ids. It also records OTP/beamc mismatches of programs the runner skips (Lean column `null`), and beamc-only ones (Lean agrees with OTP), labelled with the runtime owner. |
| `corpus/known.tsv` | Open spec discrepancies: id, prim, OTP / spec / beamc results, label. |

Prim keys `bif …` and `guard …` are BIFs the spec leaves to `Runtime.invokeBif`; they are
compared between OTP and beamc only.

```sh
# Regenerate the corpus and the golden file (needs OTP 29.1.2).
python3 scripts/specfuzz/gen.py -o proofs/SpecFuzz/corpus/cases.txt
python3 scripts/specfuzz/run_otp.py proofs/SpecFuzz/corpus/cases.txt -o proofs/SpecFuzz/corpus/otp.txt

# Spec side (from proofs/, with built BeamcProofs.Spec.FullPrim; no OTP needed).
lake env lean --run SpecFuzz/Main.lean SpecFuzz/corpus/cases.txt > SpecFuzz/corpus/spec.txt

# Runtime side: `cargo build --release -p beamc-driver -p beamrt-static` (libbeamrt.a comes from
# beamrt-static), and OTP for erlc and stdlib.
python3 scripts/specfuzz/run_beamc.py proofs/SpecFuzz/corpus/cases.txt -o proofs/SpecFuzz/corpus/beamc.txt --chunk 800

# Compare. With --known the exit status is 1 unless the spec disagreements are exactly the
# recorded (id, OTP result, spec result) triples: a new or changed result fails, and so does
# a listed case that now agrees (refresh the list with --write-known after a spec fix).
python3 scripts/specfuzz/compare.py proofs/SpecFuzz/corpus/{cases,otp,spec}.txt \
  --beamc proofs/SpecFuzz/corpus/beamc.txt --known proofs/SpecFuzz/corpus/known.tsv -o diff.tsv
```

**A PR that changes the spec so that recorded cases now agree with OTP removes them from
`known.tsv` / `known_module.tsv` in the same PR**; the lists only shrink. `compare.py --known`
prints the `grep -vP … && mv …` command for the FIXED ids, `diff_beam.py --known` the
`--write-known` rerun.

`python3 scripts/specfuzz/sfterm.py` runs the term codec self-test (every pair of term kinds
compares unequal; malformed maps, bitstrings and floats are rejected).

The station gate runs the spec side and the comparison against `otp.txt` with `--known`.
It does not run in GitHub Actions.

## Module level

`tools/diff-fuzz/diff_beam.py` compiles generated modules with OTP, runs them on OTP and as
beamc executables, and runs the same `.beam` bytes through the top-level theorem's source
program (`Top/Pipeline.lean` `SourceOfModules`: the extracted `decode_module` and
`lift_prepare`, `Frontend.literalValues`, `LiftSourceNames.projectModules` and
`canonicalModules`, stepped by `LiftGuard.sourceStep`; `DiffFuzz/BeamRunner.lean`). Each module
is a one-module program; the run is bounded `TracedStep.run`, where the theorem observes
`resumeStep`. `--known` fails on a new or changed mismatch, on a recorded one that is not
reproduced, and when the executed or skipped counts change. The Lean side can run on another
machine:

The runner takes OTP's answers to BIF calls (`SF_BIF_ANSWERS`, see v1 below), in v0 too:
`corpus/bif_answers.txt` holds them for the recorded corpus (v0 and v1 ids alike). Without
it every BIF-calling program ends `PEND`.

```sh
python3 tools/diff-fuzz/diff_beam.py --count 1080 ... --dump-decoded decoded.txt   # Linux
(cd proofs && SF_BIF_ANSWERS=SpecFuzz/corpus/bif_answers.txt \
   lake env lean --run DiffFuzzMain/BeamRunner.lean < ../decoded.txt > ../lean.txt)
python3 tools/diff-fuzz/diff_beam.py --count 1080 ... --lean-out lean.txt \
  --known proofs/SpecFuzz/corpus/known_module.tsv
```

### v1: arguments, send traces, stdlib, OTP as the BIF oracle

`--v1-count N` adds N programs (ids from 100000, their own random stream, so the v0 section
and its known entries do not move). Each entry is `run(Sink, Args…)`: the first argument is a
sink process, and the observed result is `{Result, Sends}` with `Sends` the messages sent to
the sink in order (OTP and beamc: a collector process; the runner: the trace's `evSend`
events to the sink pid). Categories: send loops, branches and sends around exceptions,
first-order `lists`/`maps` calls, a call into a second module, and a private native record of
another module (local and remote field access, update). A program may hold several modules
(`RAW id entry mod1,mod2 args…`; `P` is the sink pid). Fixed programs follow: cross-module native
records (ids from 101000) and receive shapes (ids from 102000: no clause / hit / miss with
`after 0`, `after 5`, a variable timeout, `infinity`; selective, guarded, nested, in a loop),
each with 0, 1 or 3 messages sent to self first, the mailbox drained and reported afterwards.
A timeout racing a message from another process needs the multi-process world and is not
covered.

Pure BIFs, and the stdlib functions of `stdlibPure` (`DiffFuzz/BeamRunner.lean`), which the
linkage makes builtins, are answered by OTP itself: the runner answers a call it has no OTP
answer for speculatively and prints a `REQ` line, `tools/diff-fuzz/bif_oracle.py` asks OTP
29.1.2 and appends the answers up to the first wrong speculation, and the runner is rerun
until no `PEND` line is left. A speculative exception halts the run, so a wrong guess never
steers control flow. beamc links the real stdlib (`--tree-shake`). Each answer line carries
the request it answers (`id k mod fun n args… | outcome`); an answer given for another request
(an answers file from another corpus, spec or runner) is reported as `ORACLE_DESYNC`.

What this checks and what it does not:

- The Lean column's BIF results are OTP's answers, for every pure BIF of `supportedBif` and the
  33 `lists`/`maps` functions of `stdlibPure`, in v0 and v1 alike. The spec is checked around
  them: control flow, exception propagation, the order of sends, term construction. Where the
  spec agrees with OTP, it agrees given OTP's BIF answers; the `v1_stdlib_*` programs agree on
  the Lean side by construction and test beamc against OTP.
- The linkage is a test linkage. The top-level theorem's `Linkage.builtin` is the runtime's
  builtin registry (`Top/F0/External.lean`), where `lists`/`maps` are not builtins: beamc
  compiles them from the stdlib. Running the stdlib modules as part of the source program
  is open (most stdlib modules do not project yet).
- `bif_oracle.py` cannot send operands without term syntax (pids, funs, references) to OTP;
  such a request keeps the runner's own answer and is counted as `unverified`.

```sh
python3 tools/diff-fuzz/diff_beam.py --count 1080 --v1-count 240 ... --dump-decoded decoded.txt
cp proofs/SpecFuzz/corpus/bif_answers.txt answers.txt   # extend it when the corpus grows
while (cd proofs && SF_BIF_ANSWERS=../answers.txt \
         lake env lean --run DiffFuzzMain/BeamRunner.lean < ../decoded.txt > ../lean.txt) &&
      grep -q '^PEND' lean.txt; do
  python3 tools/diff-fuzz/bif_oracle.py --lean-out lean.txt --answers answers.txt --otp-bin …
done
python3 tools/diff-fuzz/diff_beam.py --count 1080 --v1-count 240 ... --lean-out lean.txt \
  --known proofs/SpecFuzz/corpus/known_module.tsv --known proofs/SpecFuzz/corpus/known_module_v1.tsv
```

The OTP dispatcher loads a program's modules before calling it (OTP loads modules on first
call, and creating another module's native record needs that module loaded); map iteration
order is unspecified, so the generated programs sort `maps:keys`/`maps:to_list` results.
