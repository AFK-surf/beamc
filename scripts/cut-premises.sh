#!/usr/bin/env bash
# List the named premises of the cut hop (`CutPremises` in
# proofs/BeamcProofs/RouteB/Checker/CutCompose.lean) with their status and owner, read from the
# field docstrings' leading tag: `[open OWNER]` or `[proved LEMMA]`.
# Usage: scripts/cut-premises.sh [--check]   (--check: also `#check` each proved lemma with lake)
set -euo pipefail
root="$(cd "$(dirname "$0")/.." && pwd)"
file="$root/proofs/BeamcProofs/RouteB/Checker/CutCompose.lean"
python3 - "$file" "${1:-}" <<'PY'
import re, sys, subprocess, os
path, mode = sys.argv[1], sys.argv[2]
src = open(path).read()
m = re.search(r'structure CutPremises\b.*?where\n(.*?)\n\n', src, re.S)
if not m:
    sys.exit("CutPremises not found")
body = m.group(1)
rows = []
for doc, name in re.findall(r'/--\s*(.*?)-/\s*\n\s*(\w+)\s*:', body, re.S):
    t = re.match(r'\[(open|proved)\s+([^\]]+)\]', doc.strip())
    if not t:
        sys.exit(f"field {name}: docstring has no [open OWNER] / [proved LEMMA] tag")
    rows.append((name, t.group(1), t.group(2).strip()))
w = max(len(r[0]) for r in rows)
for name, st, who in rows:
    print(f"{name.ljust(w)}  {st:6}  {who}")
n_open = sum(1 for r in rows if r[1] == 'open')
print(f"-- {len(rows)} named premises: {len(rows) - n_open} proved, {n_open} open")
if mode == '--check':
    proved = [who for _, st, who in rows if st == 'proved']
    if proved:
        chk = os.path.join(os.path.dirname(path), '.cutPremisesCheck.lean')
        open(chk, 'w').write('import BeamcProofs\n' + ''.join(f'#check @{p}\n' for p in proved))
        r = subprocess.run(['lake', 'env', 'lean', chk], cwd=os.path.join(os.path.dirname(path), '../../../..'))
        os.remove(chk)
        sys.exit(r.returncode)
PY
