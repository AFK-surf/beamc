#!/usr/bin/env bash
# Every slice's `extract.sh --check` on this checkout, its outcome written to a result file for the
# headline (`scripts/headline/proved.py` reads it through HEADLINE_EXTRACT_CHECK; the status line
# says `thm proved` only with a passing result for the tree it measures).
#
# usage: bash proofs/scripts/extract-check.sh [--slice <s>]... <result.json>
#
# The result records what ran, not a judgment: the checkout's git tree, the slices (the given
# `--slice`s, else extract.sh's ALL_SLICES: every one), extract.sh's exit status, and whether the
# extraction inputs (beamc-core, the Cargo files, proofs/BeamcCore, proofs/scripts,
# check-verify-extractable.sh) had no uncommitted change before and after the run. proved.py
# decides: it takes several results of one tree (HEADLINE_EXTRACT_CHECK=<f1>:<f2>, e.g. the slices
# but mach on one machine and mach on another) and needs their slices to cover ALL_SLICES. The
# file is removed first, so a run that stops part-way leaves none.
#
# Not one of extract-inputs.py's TOOLING files: it only calls extract.sh and records its outcome,
# so changing it does not change any slice's input digest.
set -uo pipefail
args=()
while [ $# -gt 1 ]; do
  case "$1" in
    --slice) [ $# -gt 2 ] || { sed -n '6p' "$0" >&2; exit 2; }; args+=(--slice "$2"); shift 2 ;;
    *) sed -n '6p' "$0" >&2; exit 2 ;;
  esac
done
if [ $# -ne 1 ] || [ "${1#-}" != "$1" ]; then sed -n '6p' "$0" >&2; exit 2; fi
HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
REPO="$(cd "$HERE/.." && pwd)"
out=$1
rm -f "$out"
inputs=(crates/beamc-core Cargo.toml Cargo.lock proofs/BeamcCore proofs/scripts scripts/check-verify-extractable.sh)
dirty() { git -C "$REPO" status --porcelain --untracked-files=all -- "${inputs[@]}"; }
tree=$(git -C "$REPO" rev-parse 'HEAD^{tree}') || { echo "extract-check: $REPO is not a git work tree" >&2; exit 2; }
before=$(dirty) || exit 2
started=$(date -u +%Y-%m-%dT%H:%M:%SZ)
bash "$HERE/scripts/extract.sh" --check ${args[@]+"${args[@]}"}
rc=$?
after=$(dirty) || exit 2
if [ ${#args[@]} -gt 0 ]; then
  slices=$(printf '%s\n' "${args[@]}" | grep -vx -- --slice | tr '\n' ' ')
else
  slices=$(sed -n 's/^ALL_SLICES=(\(.*\))$/\1/p' "$HERE/scripts/extract.sh")
fi
python3 - "$out" "$tree" "$rc" "$slices" "$started" "$before" "$after" <<'PY'
import json, sys
out, tree, rc, slices, started, before, after = sys.argv[1:]
json.dump({
    "tool": "proofs/scripts/extract-check.sh",
    "tree": tree,
    "status": int(rc),
    "slices": slices.split(),
    "inputs_clean": before == "" and after == "",
    "uncommitted": sorted(set((before + "\n" + after).split("\n")) - {""})[:20],
    "started": started,
}, open(out, "w"), indent=1)
PY
echo "extract-check: status $rc on tree $tree -> $out"
exit $rc
