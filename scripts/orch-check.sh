#!/usr/bin/env bash
# META-EXTRACT-ORCH, the whole comparison (scripts/orch-diff.py): the certified build's orchestration as Lean has
# it (DiffFuzzMain/OrchRunner.lean), run on the programs of scripts/orch-programs.txt, against the Rust one.
# usage: scripts/orch-check.sh [dir]   (needs Rust, `erl` of OTP 29.1.2 and the Lean project; over an hour,
# nearly all of it Lean; the files stay in dir when given)
# exit: 0 all the same; 3 a difference; 2 a step did not run, or nothing was compared.
set -uo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
if [ $# -gt 0 ]; then
  mkdir -p "$1" && dir=$(cd "$1" && pwd) || exit 2
else
  dir=$(mktemp -d) || exit 2; trap 'rm -rf "$dir"' EXIT
fi
rm -f "$dir/cases.jsonl" "$dir/rust.jsonl" "$dir/lean.jsonl"
cd "$root" || exit 2
helper=tools/diff-fuzz/beamc-fuzz-helper
step() { "$@" || { echo "orch-check.sh: failed: $*"; exit 2; }; }
lean() {
  (cd proofs && lake build BeamcProofs.DiffFuzz.F0Stages BeamcProofs.DiffFuzz.FromJson BeamcProofs.DiffFuzz.RunEncoder &&
    lake env lean --run DiffFuzzMain/OrchRunner.lean "$dir/cases.jsonl" "$dir/lean.jsonl")
}
step python3 scripts/orch-glue-check.py
step python3 scripts/orch-diff.py --self-test
step cargo build --locked --release -q --features stages --manifest-path "$helper/Cargo.toml"
step python3 scripts/orch-diff.py cases --helper "${CARGO_TARGET_DIR:-$helper/target}/release/beamc-fuzz-helper" --dir "$dir"
step lean
python3 scripts/orch-diff.py compare --dir "$dir"
status=$?
case "$status" in 0 | 3) exit "$status";; *) exit 2;; esac
