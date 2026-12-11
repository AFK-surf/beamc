#!/usr/bin/env python3
"""Report of the mutation test: each mutation's outputs against the unmutated baseline
(M00_base). A changed result fails the gate (a new or changed mismatch); a change visible only
before `diff_beam.py` normalisation is counted as hidden.

  python3 scripts/specfuzz/mutate-report.py proofs/.lake/mut
"""
import sys, os, collections, random
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.path.insert(0, os.path.join(ROOT, 'tools/diff-fuzz'))
import diff_beam as d
root = sys.argv[1]
def load_spec(p):
    out = {}
    for i, l in enumerate(open(p)):
        out[i] = l.rstrip('\n')
    return out
def load_lean(p):
    out = {}
    for l in open(p):
        parts = l.split()
        if len(parts) < 2 or l.startswith('#') or not parts[1].isdigit(): continue
        if parts[0] in ('RET', 'EXC'):
            o = d.norm_lean_outcome(parts) if parts[0] == 'RET' else ('EXC', parts[2], parts[3])
            out[int(parts[1])] = ('R', d.norm_term_for_compare(o), d.norm_term_for_compare(o) != o)
        else:
            out[int(parts[1])] = ('T', parts[0], False)
    return out
cats = {}
r = random.Random(20261201)
for i in range(1080): cats[i] = d.gen_module(i, r)[1]
r = random.Random(20261202)
for i in range(240): cats[100000 + i] = d.gen_v1_module(i, r)[1]
for t in d.gen_v1_record_cases() + d.gen_v1_receive_cases() + d.gen_v1_shape_cases(): cats[t[0]] = t[2]
cases = [l.split('\t')[1].split(' ')[0] for l in open(os.path.join(ROOT, 'proofs/SpecFuzz/corpus/cases.txt'))]
bs = load_spec(os.path.join(root, 'M00_base/spec.txt')); bl = load_lean(os.path.join(root, 'M00_base/lean.txt'))
for m in sorted(os.listdir(root)):
    if not m.startswith('M') or m == 'M00_base' or m == 'orig' or m == 'orig2': continue
    sp, lp = os.path.join(root, m, 'spec.txt'), os.path.join(root, m, 'lean.txt')
    if not os.path.exists(lp):
        print(m, 'NO OUTPUT'); continue
    s = load_spec(sp); l = load_lean(lp)
    sdiff = collections.Counter(cases[i] for i in bs if s.get(i) != bs[i])
    raw = [i for i in bl if l.get(i, ('?',))[0:2] != bl[i][0:2]]
    # changes hidden only by normalization: raw text differs but normalized equal
    rawtext = {}
    for f, dst in ((os.path.join(root, 'M00_base/lean.txt'), 'b'), (lp, 'm')):
        for line in open(f):
            p = line.split()
            if len(p) > 2 and p[1].isdigit(): rawtext[(dst, int(p[1]))] = ' '.join(p[:4])
    hidden = [i for i in bl if i not in raw and rawtext.get(('b', i)) != rawtext.get(('m', i))]
    mc = collections.Counter(cats[i] for i in raw)
    print(f"{m}: prim changed {sum(sdiff.values())} {dict(sdiff.most_common(4))}; module changed {len(raw)} {dict(mc.most_common(5))}; hidden by normalisation {len(hidden)}")
