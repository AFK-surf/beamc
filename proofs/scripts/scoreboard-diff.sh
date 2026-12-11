#!/usr/bin/env bash
# The scoreboard of a change, computed by machine with one script and one reading for both sides:
# prints the headline lines (OPEN TOTAL, DEFAULT-BUILD, PREMISES, the witness lines) at the
# merge-base of BASE and HEAD and at HEAD, and the entries HEAD removes (scoreboard-removed.sh).
# PR descriptions cite this output instead of hand-written baselines.
#
#   bash proofs/scripts/scoreboard-diff.sh BASE [HEAD]     # HEAD defaults to HEAD
set -euo pipefail
base=$1; head=${2:-HEAD}
cd "$(git rev-parse --show-toplevel)"
mb=$(git merge-base "$base" "$head")
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
census() {
  local rev=$1 dir=$tmp/$2
  mkdir -p "$dir"
  git archive "$rev" | tar -x -C "$dir"
  (cd "$dir" && python3 proofs/scripts/top_obligations.py proofs/BeamcProofs/Top/Obligations.lean) > "$tmp/$2.out"
  grep -E '^(OPEN TOTAL|ASSUMED-DRIVER|PREMISES|PROVED ROWS|F0 END TO END)' "$tmp/$2.out" > "$tmp/$2.head" || true
}
census "$mb" base
census "$head" head
echo "scoreboard at merge-base $(git rev-parse --short "$mb"):"
sed 's/^/  /' "$tmp/base.head"
echo "scoreboard at $(git rev-parse --short "$head"):"
sed 's/^/  /' "$tmp/head.head"
echo "entries removed by this change (each needs a proof or a labelled move, R8):"
bash proofs/scripts/scoreboard-removed.sh "$mb" "$head" | sed 's/^/  /'
