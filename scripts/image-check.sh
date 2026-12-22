#!/usr/bin/env bash
# U-ENCODE-ENDS, the whole comparison (scripts/image-diff.py): the ends' output of image_read_tests'
# programs as the proofs read it (Image.ofProgram, run by Lean) against the objects the driver writes.
# usage: scripts/image-check.sh [dir]   (needs Rust and the built Lean project; under a minute once
# BeamcProofs.DiffFuzz.ImageRun is built; the files stay in dir when given)
# exit: 0 all as expected; 3 a difference; anything else: it could not run or measured nothing.
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
if [ $# -gt 0 ]; then
  mkdir -p "$1"; dir=$(cd "$1" && pwd)
else
  dir=$(mktemp -d); trap 'rm -rf "$dir"' EXIT
fi
rm -f "$dir/trace.txt" "$dir/cases.jsonl" "$dir/object.jsonl" "$dir/lean.jsonl"
cd "$root"
BEAMC_IMAGE_TRACE="$dir/trace.txt" cargo test -q -p beamc-driver --test image_read_tests
python3 scripts/image-diff.py --self-test
python3 scripts/image-diff.py cases --trace "$dir/trace.txt" --dir "$dir"
(cd proofs && lake build BeamcProofs.DiffFuzz.FromJson BeamcProofs.DiffFuzz.ImageRun &&
  lake env lean --run DiffFuzzMain/ImageRunner.lean "$dir/cases.jsonl" "$dir/lean.jsonl" > "$dir/run.log")
python3 scripts/image-diff.py compare --dir "$dir"
