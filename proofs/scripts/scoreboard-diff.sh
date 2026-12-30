#!/usr/bin/env bash
# The scoreboard of a change, computed by machine with one script for both sides: HEAD's
# top_obligations.py reads the merge-base of BASE and HEAD and HEAD itself, so a PR that changes the
# script is read the same way on both sides (if the merge-base predates the data files, its own
# script is used and the output says so). Prints the headline lines (OPEN TOTAL and
# OPEN TOTAL + DEFAULT-BUILD, ASSUMED-DRIVER / TCB, PREMISES, the witness and F0 lines, SCOPE, RUNTRACE FIELDS) and the
# entries HEAD removes (scoreboard-removed.sh).
# PR descriptions cite this output instead of hand-written baselines.
#
#   bash proofs/scripts/scoreboard-diff.sh BASE [HEAD]     # HEAD defaults to HEAD
set -euo pipefail
base=$1; head=${2:-HEAD}
cd "$(git rev-parse --show-toplevel)"
mb=$(git merge-base "$base" "$head")
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
git show "$head:proofs/scripts/top_obligations.py" > "$tmp/census.py"
census() {
  local rev=$1 dir=$tmp/$2 script=$tmp/census.py
  mkdir -p "$dir"
  git archive "$rev" | tar -x -C "$dir"
  if [ ! -d "$dir/proofs/scoreboard" ]; then
    script=$dir/proofs/scripts/top_obligations.py
    echo "(note: $(git rev-parse --short "$rev") predates proofs/scoreboard; read with its own script)"
  fi
  cp "$dir/proofs/scripts/top_obligations.py" "$tmp/$2.own.py" 2>/dev/null || true
  mkdir -p "$dir/proofs/scripts"
  [ "$script" = "$dir/proofs/scripts/top_obligations.py" ] || cp "$script" "$dir/proofs/scripts/top_obligations.py"
  if ! (cd "$dir" && python3 proofs/scripts/top_obligations.py proofs/BeamcProofs/Top/Obligations.lean) > "$tmp/$2.out" 2> "$tmp/$2.err"; then
    # HEAD's script may need files this side does not have yet (e.g. a module the PR adds):
    # read this side with its own script and say so.
    echo "(note: HEAD's script fails on $(git rev-parse --short "$rev"): $(tail -1 "$tmp/$2.err"); read with its own script)"
    cp "$tmp/$2.own.py" "$dir/proofs/scripts/top_obligations.py"
    (cd "$dir" && python3 proofs/scripts/top_obligations.py proofs/BeamcProofs/Top/Obligations.lean) > "$tmp/$2.out"
  fi
  grep -E '^(OPEN TOTAL|ASSUMED-DRIVER|TCB-UNTESTED|PREMISES|PROVED ROWS|F0 END TO END|SCOPE|HELLO-VACUOUS|RUNTRACE FIELDS)' "$tmp/$2.out" > "$tmp/$2.head" || true
}
census "$mb" base
census "$head" head
echo "scoreboard at merge-base $(git rev-parse --short "$mb"):"
sed 's/^/  /' "$tmp/base.head"
echo "scoreboard at $(git rev-parse --short "$head"):"
sed 's/^/  /' "$tmp/head.head"
echo "entries removed by this change (each needs a proof or a labelled move, R8):"
bash proofs/scripts/scoreboard-removed.sh "$mb" "$head" | sed 's/^/  /'
