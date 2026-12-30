#!/usr/bin/env bash
# Check one merge into main against the scoreboard ids (proofs/scoreboard/*.jsonl, proofs/F0/*.md).
# A union merge keeps both sides' lines: it cannot lose an addition, but where one side deleted a
# line next to the other side's addition it brings the deleted line back, and a careless conflict
# resolution can drop a line. Both show as a difference from
#   ids(MERGED) = ids(MERGED^) + added(PR) - removed(PR),
# with added / removed taken between the PR head and its merge-base with MERGED^.
#
#   bash proofs/scripts/scoreboard-merge-check.sh PR_HEAD MERGED [BEFORE]
# MERGED is main after the PR landed. BEFORE is main before it, by default MERGED^ (a merge or
# squash commit); after a rebase merge of several commits give it explicitly. Exit 1 and list the
# ids on any difference.
set -euo pipefail
head=$1; merged=$2; before_arg=${3:-}
cd "$(git rev-parse --show-toplevel)"
before=$(git rev-parse "${before_arg:-$merged^}")
base=$(git merge-base "$head" "$before")
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
ids() {
  local rev=$1 out=$tmp/$2
  if ! git cat-file -e "$rev:proofs/scoreboard" 2>/dev/null; then
    : > "$out.ids"   # before the scoreboard data existed: no ids
    return
  fi
  mkdir -p "$out/proofs/scripts"
  git archive "$rev" proofs/scoreboard proofs/F0 | tar -x -C "$out"
  git show "$rev:proofs/scripts/top_obligations.py" > "$out/proofs/scripts/top_obligations.py"
  python3 "$out/proofs/scripts/top_obligations.py" --ids | sort -u > "$out.ids"
}
ids "$base" base; ids "$head" head; ids "$before" before; ids "$merged" merged
comm -13 "$tmp/base.ids" "$tmp/head.ids" > "$tmp/added"
comm -23 "$tmp/base.ids" "$tmp/head.ids" > "$tmp/removed"
sort -u "$tmp/before.ids" "$tmp/added" | comm -23 - "$tmp/removed" > "$tmp/expected"
if cmp -s "$tmp/expected" "$tmp/merged.ids"; then
  echo "scoreboard-merge-check: $merged ok ($(wc -l < "$tmp/added") added, $(wc -l < "$tmp/removed") removed)"
  exit 0
fi
echo "scoreboard-merge-check: $merged differs from main before it plus the PR's changes"
comm -23 "$tmp/merged.ids" "$tmp/expected" | sed 's/^/  unexpected (revived or foreign): /'
comm -13 "$tmp/merged.ids" "$tmp/expected" | sed 's/^/  missing (dropped): /'
exit 1
