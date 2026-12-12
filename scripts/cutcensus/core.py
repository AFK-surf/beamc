#!/usr/bin/env python3
"""The common core of every module closure: function totals, all-stage passes (linear, cut),
cut reasons by function, and the cumulative curve "functions still failing after the top N
reason classes are filled in" (an upper bound for UNDEF functions: their word-level verdict
after the fill is unknown and counted as passing).
usage: core.py <whole-program tsv> <modclosure.units>"""
import collections, os, sys
tsv, units = sys.argv[1], sys.argv[2]
sets = [set(os.path.basename(f)[:-5] for f in l.rstrip('\n').split('\t')[1:]) for l in open(units)]
core = set.intersection(*sets)
rows = [l.rstrip('\n').split('\t') for l in open(tsv)]
rows = [r for r in rows if r[2] in core]
nmi = [r for r in rows if r[3] == '0']
acc = lambda v: v == 'accept'
def coarse(k):
    k = k.split('(')[0]
    return k
def blockers(r, col):
    b = set()
    if not acc(r[4]): b.add('lower_rt')
    if not acc(r[6]): b.add('encode')
    if not acc(r[7]): b.add('reflection')
    v = r[col]
    if not acc(v):
        if col == 8 and len(r) > 9 and r[9] != '-':
            b |= {coarse(k) for k in r[9].split(';')}
        else:
            b.add(v.replace('reject:', '').replace('check_mach:', ''))
    return b
print(f"core: {len(core)} modules, {len(rows)} functions ({len(nmi)} without module_info)")
for name, col in (('linear', 5), ('cut', 8)):
    bl = [blockers(r, col) for r in nmi]
    ok = sum(1 for b in bl if not b)
    print(f"\n[{name}] passing all stages: {ok} / {len(nmi)} ({100*ok/len(nmi):.1f}%)")
    first = collections.Counter()
    anyc = collections.Counter()
    for r, b in zip(nmi, bl):
        if b:
            v = r[col].replace('reject:', '').replace('check_mach:', '')
            first[coarse(v.replace('UNDEF:', 'UNDEF '))] += 1
            for k in b: anyc[k] += 1
    print(f"[{name}] reasons by functions (first blocker): " + "; ".join(f"{k} {n}" for k, n in first.most_common(10)))
    print(f"[{name}] reasons by functions (any blocker): " + "; ".join(f"{k} {n}" for k, n in anyc.most_common(10)))
    order = [k for k, _ in anyc.most_common()]
    print(f"[{name}] cumulative: fill the top N classes (by any-blocker count) -> functions still failing" + (" (upper bound on passes)" if col == 8 else ""))
    for n in range(1, 9):
        top = set(order[:n])
        left = sum(1 for b in bl if b and not b <= top)
        print(f"    N={n} (+{order[n-1]}): still failing {left}, passing {len(nmi)-left}")
