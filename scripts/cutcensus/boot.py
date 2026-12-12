#!/usr/bin/env python3
"""Census on a tree-shaken program (kept functions only): all-stage passes for linear,
check_func_cert and cut; the switch gate (c) (cut accept set vs check_func_cert accept set);
and the SSA-construct coverage order for cut (greedy, each step the construct that unlocks the
most functions; an upper bound: a function blocked only by rows without a rule is counted as
passing once they are filled, its word-level verdict then being unknown).
usage: boot.py <cutcensus tsv (unit first)> <unit> <kept tsv(.gz) from prune-census>"""
import collections, gzip, sys
tsv, unit, kept_path = sys.argv[1:4]
op = gzip.open if kept_path.endswith('.gz') else open
kept = set()
for l in op(kept_path, 'rt'):
    p = l.rstrip('\n').split('\t')
    if p[0] != 'name' and len(p) > 3 and p[3] == '0':
        kept.add(p[0])
rows = [l.rstrip('\n').split('\t') for l in open(tsv)]
rows = [r for r in rows if r[0] == unit and r[1] in kept and r[3] == '0']
acc = lambda v: v == 'accept'
other = lambda r: acc(r[4]) and acc(r[6]) and acc(r[7])
n = len(rows)
lin = [r for r in rows if other(r) and acc(r[5])]
cfc = [r for r in rows if other(r) and acc(r[11])]
cut = [r for r in rows if other(r) and acc(r[8])]
print(f"== {unit}: kept functions without module_info {n} (prune-census list {len(kept)}; missing from this compile {len(kept - {r[1] for r in rows})})")
print(f"   all stages pass: linear_check {len(lin)}, check_func_cert (certified gate) {len(cfc)}, cut {len(cut)}")
print(f"   other stages reject: lower_rt {sum(not acc(r[4]) for r in rows)}, encode {sum(not acc(r[6]) for r in rows)}, reflection {sum(not acc(r[7]) for r in rows)}")
cfc_s = {r[1] for r in cfc}; cut_s = {r[1] for r in cut}
lost = sorted(cfc_s - cut_s); gained = sorted(cut_s - cfc_s)
print(f"   gate (c): cfc-accepted but cut-rejected {len(lost)}; cut-accepted but cfc-rejected {len(gained)}")
why = collections.Counter(next(r[8] for r in rows if r[1] == x).replace('reject:', '') for x in lost)
print("     cfc-accepted / cut-rejected by cut class: " + '; '.join(f"{k} {v}" for k, v in why.most_common(10)))
print("     examples: " + ', '.join(lost[:8]))
def construct(k):
    k = k.split('(')[0]
    if k.startswith('term:'): return 'SsaTerm::' + k[5:]
    if k.startswith('Prim:'): return 'PrimOp::' + k[5:]
    return 'SsaInstr::' + k
blk = []
for r in rows:
    b = set()
    if not other(r): b.add('stage:other')
    if not acc(r[8]):
        if len(r) > 9 and r[9] != '-':
            b |= {construct(k) for k in r[9].split(';')}
        else:
            b.add('word:' + r[8].replace('reject:', '').replace('check_mach:', ''))
    blk.append(b)
done = sum(1 for b in blk if not b)
print(f"   coverage order (cut; greedy, upper bound): start {done}")
chosen = set()
for step in range(15):
    gain = collections.Counter()
    for b in blk:
        rest = b - chosen
        if rest:
            for k in rest:
                if rest <= chosen | {k}:
                    gain[k] += 1
    if not gain:
        # no single construct unlocks a function alone: take the most frequent remaining blocker
        freq = collections.Counter(k for b in blk for k in (b - chosen))
        if not freq: break
        k, g = freq.most_common(1)[0][0], 0
    else:
        k, g = gain.most_common(1)[0]
    chosen.add(k)
    done = sum(1 for b in blk if b <= chosen)
    print(f"     +{k}: +{g} -> {done} ({100*done/n:.1f}%)")
