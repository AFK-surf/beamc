# SpecFuzz: differential tests of the reference semantics

`SpecFuzz/Main.lean` evaluates primitive cases with `Spec.Prim.eval` and nothing else: it
parses cases, prints results and chains the primitives of one `bs_match`. The same cases
run on OTP 29.1.2 and on a beamc-compiled program, each through the Erlang source form that
compiles to the instruction the frontend lowers to that primitive.

| File | Content |
|---|---|
| `corpus/cases.txt` | Seeded corpus: `Id\tPrim\tArgs` (term syntax in `scripts/specfuzz/sfterm.py`). |
| `corpus/otp.txt` | OTP 29.1.2 results (the golden file). |
| `corpus/known.tsv` | Open spec discrepancies: id, prim, OTP / spec / beamc results, label. |

Prim keys `bif …` and `guard …` are BIFs the spec leaves to `Runtime.invokeBif`; they are
compared between OTP and beamc only.

```sh
# Regenerate the corpus and the golden file (needs OTP 29.1.2).
python3 scripts/specfuzz/gen.py -o proofs/SpecFuzz/corpus/cases.txt
python3 scripts/specfuzz/run_otp.py proofs/SpecFuzz/corpus/cases.txt -o proofs/SpecFuzz/corpus/otp.txt

# Spec side (from proofs/, with built BeamcProofs.Spec.FullPrim; no OTP needed).
lake env lean --run SpecFuzz/Main.lean SpecFuzz/corpus/cases.txt > SpecFuzz/corpus/spec.txt

# Runtime side (needs target/release/beamc and libbeamrt.a, and OTP for erlc and stdlib).
python3 scripts/specfuzz/run_beamc.py proofs/SpecFuzz/corpus/cases.txt -o proofs/SpecFuzz/corpus/beamc.txt --chunk 800

# Compare. With --known the exit status is 1 unless the spec disagreements are exactly the
# recorded (id, OTP result, spec result) triples: a new or changed result fails, and so does
# a listed case that now agrees (refresh the list with --write-known after a spec fix).
python3 scripts/specfuzz/compare.py proofs/SpecFuzz/corpus/{cases,otp,spec}.txt \
  --beamc proofs/SpecFuzz/corpus/beamc.txt --known proofs/SpecFuzz/corpus/known.tsv -o diff.tsv
```

`python3 scripts/specfuzz/sfterm.py` runs the term codec self-test (every pair of term kinds
compares unequal; malformed maps, bitstrings and floats are rejected).

The station gate runs the spec side and the comparison against `otp.txt` with `--known`.
It does not run in GitHub Actions.
