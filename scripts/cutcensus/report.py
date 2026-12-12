#!/usr/bin/env python3
"""Cut-checker census report from scripts/cutcensus/run.sh output (columns: app name module
module_info lower_rt selection encode reflection cut ssa_uncovered features) and an optional
list of modules to exclude (lines `WIDE <app> <module> <n>`, e.g. the stage-101 wide modules)."""
import sys, collections
tsv = sys.argv[1]
excl = sys.argv[2] if len(sys.argv) > 2 else "/dev/null"
wide = set()
for l in open(excl):
    p = l.split()
    if len(p) >= 3 and p[0] == 'WIDE':
        wide.add(p[2])
rows = [l.rstrip('\n').split('\t') for l in open(tsv) if l.strip()]
acc = lambda v: v == 'accept'
def cls(v):
    return v[len('reject:'):] if v.startswith('reject:') else v
mods = collections.defaultdict(list)
for r in rows:
    mods[r[2]].append(r)
kept = {m: rs for m, rs in mods.items() if m not in wide}
allf = [r for rs in kept.values() for r in rs]
nmi = [r for r in allf if r[3] == '0']
print(f"modules {len(mods)} (excluded stage-101: {len([m for m in mods if m in wide])} of {len(wide)} listed), kept {len(kept)}")
print(f"functions kept {len(allf)}, without module_info {len(nmi)}")
cut_ok = [r for r in nmi if acc(r[8])]
lin_ok = [r for r in nmi if acc(r[5])]
print(f"\n[1] selection segment, per function (no module_info): cut+check_mach accepts {len(cut_ok)} / {len(nmi)} ({100*len(cut_ok)/max(1,len(nmi)):.2f}%); linear_check accepts {len(lin_ok)}; both {len([r for r in nmi if acc(r[8]) and acc(r[5])])}; cut-only {len([r for r in nmi if acc(r[8]) and not acc(r[5])])}; linear-only {len([r for r in nmi if acc(r[5]) and not acc(r[8])])}")
def allstage(r, sel_col=8):
    return acc(r[4]) and acc(r[sel_col]) and acc(r[6]) and acc(r[7])
fa = [r for r in nmi if allstage(r)]
print(f"\n[2] all stages (lower_rt, cut, encode, reflection), functions without module_info: {len(fa)} / {len(nmi)} ({100*len(fa)/max(1,len(nmi)):.2f}%)")
m_all = [m for m, rs in kept.items() if all(allstage(r) for r in rs if r[3] == '0') and any(r[3] == '0' for r in rs)]
m_all_mi = [m for m, rs in kept.items() if all(allstage(r) for r in rs)]
print(f"    modules whose every function (module_info excluded) passes all stages: {len(m_all)} / {len(kept)}; counting module_info too: {len(m_all_mi)}")
both = [r for r in nmi if acc(r[4]) and acc(r[5]) and acc(r[8]) and acc(r[6]) and acc(r[7])]
either_ok = lambda r: acc(r[4]) and (acc(r[5]) or acc(r[8])) and acc(r[6]) and acc(r[7])
fu = [r for r in nmi if either_ok(r)]
mu = [m for m, rs in kept.items() if all(either_ok(r) for r in rs if r[3] == '0') and any(r[3] == '0' for r in rs)]
mb = [m for m, rs in kept.items() if all(acc(r[4]) and acc(r[5]) and acc(r[8]) and acc(r[6]) and acc(r[7]) for r in rs if r[3] == '0') and any(r[3] == '0' for r in rs)]
print(f"    linear AND cut (same function, all stages): functions {len(both)}, modules {len(mb)}")
mod_all = lambda col: sorted(m for m, rs in kept.items() if all(acc(r[4]) and acc(r[col]) and acc(r[6]) and acc(r[7]) for r in rs))
mod_union = sorted(m for m, rs in kept.items() if all(acc(r[4]) and (acc(r[5]) or acc(r[8])) and acc(r[6]) and acc(r[7]) for r in rs))
print(f"    #1305 criterion (every function, module_info included): linear {len(mod_all(5))} {mod_all(5)}; cut {len(mod_all(8))}; linear OR cut {len(mod_union)}")
print(f"    linear OR cut (all stages): functions {len(fu)}, modules {len(mu)}")
fl = [r for r in nmi if allstage(r, 5)]
ml = [m for m, rs in kept.items() if all(allstage(r, 5) for r in rs if r[3] == '0') and any(r[3] == '0' for r in rs)]
print(f"    for comparison, with linear_check in place of cut: functions {len(fl)}, modules {len(ml)}")
print("\n[3] reasons the cut stage rejects (functions without module_info; modules = modules with >=1 such function)")
c = collections.Counter(); cm = collections.defaultdict(set)
for r in nmi:
    if not acc(r[8]):
        k = cls(r[8]); c[k] += 1; cm[k].add(r[2])
groups = collections.Counter(); gm = collections.defaultdict(set)
for k, n in c.items():
    g = 'checker: SSA row/terminator without a rule (UNDEF)' if k.startswith('check_mach:UNDEF:') else ('checker: ' + k if k.startswith('check_mach:') else ('emitter limitation' if k.startswith('emitter:') else 'no SSA path for a target path (mostly exception propagation)'))
    groups[g] += n; gm[g] |= cm[k]
for g, n in groups.most_common():
    print(f"  {n:7d} fns {len(gm[g]):5d} mods  {g}")
print("  -- detail")
for k, n in c.most_common(int(sys.argv[3]) if len(sys.argv) > 3 else 30):
    print(f"  {n:7d} fns {len(cm[k]):5d} mods  {k}")
print("\n[4] SSA kinds check_mach has no rule for: functions / modules mentioning each (all of a function's kinds, not only the first)")
u = collections.Counter(); um = collections.defaultdict(set)
for r in nmi:
    if len(r) > 9 and r[9] != '-':
        for k in r[9].split(';'):
            u[k] += 1; um[k].add(r[2])
for k, n in u.most_common(25):
    print(f"  {n:7d} fns {len(um[k]):5d} mods  {k}")
# greedy: functions blocked ONLY by one kind (unlock if that kind gets a rule)
solo = collections.Counter()
for r in nmi:
    if len(r) > 9 and r[9] != '-' and ';' not in r[9]:
        solo[r[9]] += 1
print("\n[5] functions whose only SSA blocker is one kind (a rule for it alone lets the emitter + checker try them)")
for k, n in solo.most_common(15):
    print(f"  {n:7d}  {k}")
print("\n[6] word-level checker rejections by function features (alloc / heapread / boxtest / call; a function can have several)")
for code in ['check_mach:END', 'check_mach:SYNC', 'check_mach:DECIDE', 'check_mach:ALIAS']:
    fs = [r for r in nmi if cls(r[8]) == code]
    fc = collections.Counter()
    for r in fs:
        feats = r[10].split(';') if len(r) > 10 and r[10] != '-' else []
        key = '+'.join(sorted(feats)) or 'none'
        fc[key] += 1
    print(f"  {code}: {len(fs)} fns; " + ", ".join(f"{k} {n}" for k, n in fc.most_common(6)))
