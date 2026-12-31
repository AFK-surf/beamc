#!/usr/bin/env bash
# Inline-BIF check (proofs/SpecFuzz/README.md, "Inline-BIF check"): OTP's answers for the BIFs
# beamc inlines against the Lean definitions the proofs assume. Run from the repository root
# with BeamcProofs.Spec.FullPrim and BeamcProofs.Opt.FullPassSound.Fold.BitwiseFacts built.
# usage: scripts/specfuzz/bifcheck.sh <OTP root, containing bin/erl>
# Exit status: 0 no MISMATCH, UNKNOWN or NOT-EVALUATED verdict; 1 one of those; 2 malformed input
# or no AGREE verdict.
set -euo pipefail
root=$(cd "$(dirname "$0")/../.." && pwd)
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
python3 "$root/scripts/specfuzz/bifcheck-gen.py" "$root/proofs/SpecFuzz/corpus/bif_answers.txt" "$1" "$out"
cd "$root/proofs"
lake env lean --run SpecFuzz/BifCheck.lean "$out/check.txt"
