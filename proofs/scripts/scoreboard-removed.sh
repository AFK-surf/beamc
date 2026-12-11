#!/usr/bin/env bash
# List the scoreboard entries (proofs/scoreboard/*.jsonl, proofs/F0/*.md) present at OLD and gone at
# NEW, each with the commit that removed it. A union merge keeps both sides' additions but cannot
# notice a deleted line, so the health check reads this list: every removal must be a proof, or a
# move / scope change labelled in its PR (R8).
#
#   bash proofs/scripts/scoreboard-removed.sh OLD NEW
set -euo pipefail
old=$1; new=$2
cd "$(git rev-parse --show-toplevel)"
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
ids() {
  local rev=$1 out=$2
  git rev-parse --verify -q "$rev^{commit}" >/dev/null || { echo "scoreboard-removed: no commit $rev" >&2; exit 2; }
  git cat-file -e "$rev:proofs/scoreboard" 2>/dev/null || return 0   # before the data existed
  mkdir -p "$out/proofs/scripts"
  git archive "$rev" proofs/scoreboard proofs/F0 | tar -x -C "$out"
  git show "$rev:proofs/scripts/top_obligations.py" > "$out/proofs/scripts/top_obligations.py"
  python3 "$out/proofs/scripts/top_obligations.py" --ids
}
ids "$old" "$tmp/old" | sort > "$tmp/old.ids"
ids "$new" "$tmp/new" | sort > "$tmp/new.ids"
comm -23 "$tmp/old.ids" "$tmp/new.ids" | while IFS= read -r id; do
  file=${id%%:*}; key=${id#*:}
  case "$file" in F0/*) path="proofs/$file" ;; *) path="proofs/scoreboard/$file.jsonl" ;; esac
  rev=$(git log --format=%h -1 -S"$key" "$old..$new" -- "$path" 2>/dev/null || true)
  echo "removed $id ${rev:+(by $rev)}"
done
