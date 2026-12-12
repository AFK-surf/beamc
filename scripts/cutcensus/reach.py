#!/usr/bin/env python3
"""Function-level reachable closure from entry functions (census only): static callees
(CallDirect / TailCallDirect / MakeFun) followed; BIF / unresolved remote calls are leaves;
dynamic calls (CallApply / TailCallApply / CallFun / TailCallFun) are listed apart, with the
conservative upper bound "every exported function of the program".
usage: reach.py <callgraph tsv> <whole-program census tsv> <entry name>..."""
import collections, sys
cg_path, tsv = sys.argv[1], sys.argv[2]
cg = {}; idx = {}
for l in open(cg_path):
    i, n, e, c, b, d = l.rstrip('\n').split('\t')
    cg[int(i)] = (n, e == '1', [int(x) for x in c.split(',') if x], [x for x in b.split(',') if x], [x for x in d.split(',') if x])
    idx[n] = int(i)
ver = {}
for l in open(tsv):
    r = l.rstrip('\n').split('\t')
    ver[r[1]] = r
acc = lambda v: v == 'accept'
def ok(r, col): return acc(r[4]) and acc(r[col]) and acc(r[6]) and acc(r[7])
exported = sum(1 for v in cg.values() if v[1])
for entry in sys.argv[3:]:
    if entry not in idx:
        print(f"== {entry}: not found"); continue
    seen = {idx[entry]}; work = [idx[entry]]
    while work:
        x = work.pop()
        for y in cg[x][2]:
            if y not in seen:
                seen.add(y); work.append(y)
    names = [cg[i][0] for i in seen]
    dyn = [(cg[i][0], ','.join(cg[i][4])) for i in seen if cg[i][4]]
    bifs = sorted({b for i in seen for b in cg[i][3]})
    mods = {n.split(':')[0] for n in names}
    lin = sum(ok(ver[n], 5) for n in names if n in ver); cut = sum(ok(ver[n], 8) for n in names if n in ver)
    reasons = collections.Counter(ver[n][8].replace('reject:', '').replace('check_mach:', '').split('(')[0] for n in names if n in ver and not ok(ver[n], 8))
    print(f"== {entry}: reachable {len(seen)} functions in {len(mods)} modules; pass linear {lin}, cut {cut}")
    print(f"   cut reasons: " + '; '.join(f"{k} {v}" for k, v in reasons.most_common(8)))
    print(f"   BIF / unresolved remote leaves: {len(bifs)}")
    print(f"   dynamic call sites in {len(dyn)} reachable functions (upper bound if followed: every exported function, {exported})" + (f": {dyn[:6]}" if dyn else ''))
