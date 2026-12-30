#!/usr/bin/env python3
"""List explicit `(funIndex := none)` in proofs/BeamcProofs/Top and classify (FUNINDEX-DEFAULT-DELETE, D P1).
usage: python3 proofs/scripts/funindex-none-sites.py .   (prints one line per site and a summary)"""
import re, sys, os, collections
repo = sys.argv[1]
root = os.path.join(repo, "proofs/BeamcProofs/Top")
pat = re.compile(r"(\w[\w.]*) \(funIndex := none\)\s*(\(?[\w.]+)")
rows = []
for d, _, fs in os.walk(root):
    for f in sorted(fs):
        if not f.endswith(".lean"): continue
        p = os.path.join(d, f); rel = os.path.relpath(p, os.path.join(repo, "proofs"))
        for i, l in enumerate(open(p, encoding="utf-8"), 1):
            for m in pat.finditer(l):
                fn, arg = m.group(1), m.group(2)
                tail = l[m.end():]
                if "/F0/" in rel or arg.startswith("stF0") or "F0" in os.path.basename(rel) and "stF0" in l:
                    c = "1-F0"          # F0 witness: stF0's FunT is empty, none is the run's table
                elif ").exportId" in l[m.start():m.start()+120] or tail.lstrip().startswith(").exportId") or ".exportId" in tail[:40]:
                    c = "1-exportId"    # exportId does not read the table (programLink_exportId_table)
                elif re.search(r"\)\.(callee|literal|exportId)\b", tail[:200]):
                    c = "1-projection"  # .callee / .literal / .exportId of programLink: do not read the table (programLink_*_table)
                elif arg in ("st.core",) or arg.startswith("st.core"):
                    c = "3-st.core"
                else:
                    c = "generic"       # a lemma over an arbitrary program (core / p / lowered), no run
                rows.append((c, rel, i, fn, arg, l.strip()[:110]))
for r in rows: print(" | ".join(map(str, r)))
print(collections.Counter(r[0] for r in rows))
