#!/usr/bin/env bash
# List the named premises of the cut hop (`CutPremises` in
# proofs/BeamcProofs/RouteB/Checker/CutCompose.lean) with their status and owner, read from the
# field docstrings' leading tag: `[open OWNER]`, `[proved LEMMA]`, or `[proved LEMMA | needs ROW, …]`
# (proved for the cut instance under the named rows of proofs/scoreboard/CUT_COMPOSE_PREMISES.jsonl).
# Usage: scripts/cut-premises.sh [--check]   (--check: every `needs` row exists, and each proved
# lemma `#check`s with lake, run in proofs/ against the modules that state them)
set -euo pipefail
root="$(cd "$(dirname "$0")/.." && pwd)"
file="$root/proofs/BeamcProofs/RouteB/Checker/CutCompose.lean"
python3 - "$file" "${1:-}" "$root/proofs" <<'PY'
import re, sys, subprocess, os, json
path, mode, proofs = sys.argv[1], sys.argv[2], sys.argv[3]
src = open(path).read()
m = re.search(r'structure CutPremises\b.*?where\n(.*?)\n\n', src, re.S)
if not m:
    sys.exit("CutPremises not found")
body = m.group(1)
rows = []
for doc, name in re.findall(r'/--\s*(.*?)-/\s*\n\s*(\w+)\s*:', body, re.S):
    t = re.match(r'\[(open|proved)\s+([^\]|]+?)\s*(?:\|\s*needs\s+([^\]]+))?\]', doc.strip())
    if not t:
        sys.exit(f"field {name}: docstring has no [open OWNER] / [proved LEMMA (| needs ROWS)] tag")
    needs = [x.strip() for x in (t.group(3) or '').split(',') if x.strip()]
    rows.append((name, t.group(1), t.group(2).strip(), needs))
w = max(len(r[0]) for r in rows)
for name, st, who, needs in rows:
    print(f"{name.ljust(w)}  {st:6}  {who}" + (f"  (needs {', '.join(needs)})" if needs else ""))
n_open = sum(1 for r in rows if r[1] == 'open')
print(f"-- {len(rows)} named premises: {len(rows) - n_open} proved, {n_open} open")
if mode == '--check':
    ids = set()
    for l in open(os.path.join(proofs, 'scoreboard', 'CUT_COMPOSE_PREMISES.jsonl'), encoding='utf-8'):
        if l.startswith('['):
            ids.add(json.loads(l)[0])
    # uncounted sub-items: `- **ID** (...; sub-item of **ROW**...` in RouteB/Checker/RULES.md, ROW a row above
    rules = open(os.path.join(proofs, 'BeamcProofs', 'RouteB', 'Checker', 'RULES.md'), encoding='utf-8').read()
    ids |= {a for a, b in re.findall(r'^- \*\*([A-Z0-9-]+)\*\* \([^\n]*?sub-item of \*\*([A-Z0-9-]+)\*\*', rules, re.M) if b in ids}
    missing = [(name, n) for name, _, _, needs in rows for n in needs if n not in ids]
    if missing:
        sys.exit("needs rows not in CUT_COMPOSE_PREMISES.jsonl: " + ", ".join(f"{a}: {b}" for a, b in missing))
    proved = [who for _, st, who, _ in rows if st == 'proved']
    if proved:
        mods = ['BeamcProofs.RouteB.Checker.CutCompose', 'BeamcProofs.RouteB.Checker.CutStepGlue',
                'BeamcProofs.RouteB.Checker.CutPathsOf', 'BeamcProofs.RouteB.Checker.CutWholeBoot']
        chk = os.path.join(proofs, '.cutPremisesCheck.lean')
        open(chk, 'w').write(''.join(f'import {m}\n' for m in mods) +
            'open BeamcProofs.RouteB.Checker\n' + ''.join(f'#check @{p}\n' for p in proved))
        try:
            r = subprocess.run(['lake', 'env', 'lean', chk], cwd=proofs)
        finally:
            os.remove(chk)
        sys.exit(r.returncode)
PY
