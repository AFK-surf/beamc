#!/usr/bin/env bash
# Inline-BIF outcome check: OTP's result for each inline BIF call (the bif_answers.txt answers of
# the 16 inline BIFs plus success and error edge cases, inlinebif_gen.py) against the reference
# outcome `inlineBifOutcome` (proofs/BeamcProofs/Opt/FullPassSound/Fold/InlineBifOutcome.lean),
# evaluated by `spec_fuzz` in `inlineBif` mode. Run from anywhere with BeamcProofs.Spec.FullPrim
# and BeamcProofs.Opt.FullPassSound.Fold.InlineBifOutcome built.
# usage: scripts/specfuzz/inlinebif.sh <OTP root, containing bin/erl>
# Exit status: 0 every case AGREE; 1 a MISMATCH (a missing or unevaluated result counts as one);
# 2 malformed input, or one of the 16 BIFs without an agreeing success case and an agreeing
# error case.
set -euo pipefail
root=$(cd "$(dirname "$0")/../.." && pwd)
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
python3 "$root/scripts/specfuzz/inlinebif_gen.py" "$root/proofs/SpecFuzz/corpus/bif_answers.txt" "$1" "$out"
(cd "$root/proofs" && lake env lean --run SpecFuzz/Main.lean "$out/cases.tsv") > "$out/spec.tsv"
python3 "$root/scripts/specfuzz/inlinebif_compare.py" "$out/cases.tsv" "$out/expect.tsv" "$out/spec.tsv"
