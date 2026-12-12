#!/usr/bin/env python3
"""Census by unit: per-function verdicts (cutcensus TSV with a unit column first) grouped into
units. A unit passes when every function in it passes every stage (lower_rt, the selection
column, encode, reflection); module_info counted (the #1305 criterion) and not counted.

usage: units.py <label> <tsv> [<units file>]
  <tsv>:   rows `unit name module module_info lower_rt selection encode reflection cut unc feats`
  <units>: optional `name<TAB>file...` lines: units derived by set arithmetic from the TSV's
           verdicts (module closures, app + dependency closure); a module's functions come from
           the TSV rows of that module (whole-program verdicts)
Prints, for the linear and the cut column: units passing, functions passing, and the reasons
ranked by the number of units they block (a function's first blocker).
"""
import collections, os, sys
label, tsv = sys.argv[1], sys.argv[2]
derived = sys.argv[3] if len(sys.argv) > 3 else None
rows = [l.rstrip('\n').split('\t') for l in open(tsv) if l.strip()]
acc = lambda v: v == 'accept'
def coarse(c):
    c = c[len('reject:'):] if c.startswith('reject:') else c
    for k in ('term:Raise', 'ConstLiteral', 'term:TailCallBif', 'CallBif', 'term:TailCallApply', 'CallApply',
              'term:Switch', 'MakeFun', 'CallDirect', 'CallFun', 'term:TailCallFun'):
        if c.endswith(':' + k) or (':' + k + '(') in c or c.endswith(k):
            return 'UNDEF ' + k
    if c.startswith('check_mach:UNDEF:'):
        return 'UNDEF other (' + c.split(':', 2)[2].split('(')[0] + ')'
    return c
def verdict(r, col):
    if not acc(r[4]): return 'lower_rt'
    if not acc(r[col]): return coarse(r[col]) if col == 8 else 'linear:' + r[col][len('reject:'):]
    if not acc(r[6]): return 'encode'
    if not acc(r[7]): return 'reflection'
    return None
if derived:
    by_mod = collections.defaultdict(list)
    for r in rows: by_mod[r[2]].append(r)
    units = {}
    for l in open(derived):
        p = l.rstrip('\n').split('\t')
        units[p[0]] = [r for f in p[1:] for r in by_mod[os.path.basename(f)[:-5]]]
else:
    units = collections.defaultdict(list)
    for r in rows: units[r[0]].append(r)
print(f"== {label}: {len(units)} units, {sum(len(v) for v in units.values())} function rows")
for name, col in (('linear', 5), ('cut', 8)):
    for with_mi in (True, False):
        ok_units = [u for u, rs in units.items() if all(verdict(r, col) is None for r in rs if with_mi or r[3] == '0') and any(with_mi or r[3] == '0' for r in rs)]
        print(f"  [{name}] units all-pass ({'module_info counted' if with_mi else 'module_info not counted'}): {len(ok_units)}"
              + (f"  e.g. {sorted(ok_units)[:6]}" if ok_units and len(ok_units) <= 40 else ''))
    fns = {(r[2], r[1]): r for rs in units.values() for r in rs if r[3] == '0'}
    print(f"  [{name}] distinct functions (no module_info) passing all stages: {sum(verdict(r, col) is None for r in fns.values())} / {len(fns)}")
    blocks = collections.Counter(); fcount = collections.Counter()
    for u, rs in units.items():
        seen = set()
        for r in rs:
            if r[3] != '0': continue
            v = verdict(r, col)
            if v: seen.add(v)
        for v in seen: blocks[v] += 1
    for r in fns.values():
        v = verdict(r, col)
        if v: fcount[v] += 1
    print(f"  [{name}] reasons by units blocked (functions in brackets):")
    for v, n in blocks.most_common(12):
        print(f"      {n:6d} units  [{fcount[v]:6d} fns]  {v}")
