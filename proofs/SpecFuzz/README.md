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

```sh
python3 tools/diff-fuzz/diff_beam.py --count 1080 ... --dump-decoded decoded.txt   # Linux
(cd proofs && lake env lean --run DiffFuzzMain/BeamRunner.lean < decoded.txt > lean.txt)
python3 tools/diff-fuzz/diff_beam.py --count 1080 ... --lean-out lean.txt \
  --known proofs/SpecFuzz/corpus/known_module.tsv
```
