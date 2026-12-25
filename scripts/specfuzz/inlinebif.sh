#!/usr/bin/env bash
# Inline-BIF outcome check: OTP's result for each inline BIF call (the bif_answers.txt answers of
# the 16 inline BIFs plus success and error edge cases, inlinebif_gen.py) against the reference
# outcome `inlineBifOutcome` (proofs/BeamcProofs/Opt/FullPassSound/Fold/InlineBifOutcome.lean), and
# of erlang:'+'/2, '-'/2, '*'/2 against `arithBifOutcome` and of map_size, is_map_key, round, ceil,
# floor against `typedBifOutcome` (proofs/BeamcProofs/Spec/PureBif.lean),
# evaluated by `spec_fuzz` in `inlineBif` mode. Run from anywhere with BeamcProofs.Spec.FullPrim
# and BeamcProofs.Opt.FullPassSound.Fold.InlineBifOutcome built.
# With a beamc build directory (`--beamrt DIR`, holding beamc, and libbeamrt.a unless LIB names
# it) the same cases also run on beamrt (bifrt.py: a beamc-compiled program, with and without the
# optimizer, each case as a non-tail call, a tail call and through erlang:apply/3) and every outcome
# is compared with inlineBifOutcome's (bifrt_compare.py).
# usage: scripts/specfuzz/inlinebif.sh <OTP root, containing bin/erl> [--beamrt DIR [LIB]]
# Exit status: 0 every case AGREE; 1 a MISMATCH (a missing or unevaluated result counts as one);
# 2 malformed input, or one of the 24 BIFs without an agreeing success case and an agreeing
# error case.
set -euo pipefail
root=$(cd "$(dirname "$0")/../.." && pwd)
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
python3 "$root/scripts/specfuzz/inlinebif_gen.py" "$root/proofs/SpecFuzz/corpus/bif_answers.txt" "$1" "$out"
(cd "$root/proofs" && lake env lean --run SpecFuzz/Main.lean "$out/cases.tsv") > "$out/spec.tsv"
python3 "$root/scripts/specfuzz/inlinebif_compare.py" "$out/cases.tsv" "$out/expect.tsv" "$out/spec.tsv"
if [ "${2:-}" = --beamrt ]; then
  python3 "$root/scripts/specfuzz/bifrt_reqs.py" inline "$out/cases.tsv" "$out/spec.tsv" "$out/rt.reqs" "$out/rt.expect"
  python3 "$root/scripts/specfuzz/bifrt.py" "$out/rt.reqs" -o "$out/rt.tsv" --otp "$1" --build "$3" --runtime "${4:-$3/libbeamrt.a}"
  python3 "$root/scripts/specfuzz/bifrt_compare.py" "$out/rt.reqs" "$out/rt.expect" "$out/rt.tsv"
fi
