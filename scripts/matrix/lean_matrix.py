#!/usr/bin/env python3
"""Lean "proved" columns of the construct x stage matrix (P1 part; SF merges with the Rust
allowlists). One row per (construct, layer): construct `SsaInstr::X` / `SsaTerm::X` /
`PrimOp::X` (enum-variant level, names from crates/beamc-core/src/ssa/mod.rs), layer
`ssasym` / `lower` / `selection`, status `proved` / `premise` / `open` / `none`, evidence.

Extraction rules (mechanical over a checkout; the status of a row is the weakest over its
sub-variants, the evidence lists what is covered):
* ssasym: the constructors `SsaSym.instrSym_sound` (SsaSym/Instr.lean) proves by a `case X =>`
  line, and the `termSym` constructors other than `.unsupported` (SsaSym/Mirror.lean; covered by
  `termSym_sound`, SsaSym/Term.lean). These theorems are about the Lean mirror of `ssa_sym`
  (Mirror.lean, scaffolding), not yet about the extracted `BeamcCore.Opt.ssa_sym.*`: status
  `premise` (bridge `extracted = ok mirror` owed) until Mirror.lean is gone. Everything else
  (including every `PrimOp`: the mirror has no `Prim` case) is `none`.
* selection: the constructors named by `RowCert` (Sim/F0/HopRows.lean, `InstrAt` / `TermAt`)
  and `TailRowCert` (Sim/F0/TailDirectRow.lean). The hop over them is proved for every checked
  program by `machSim_run` (feat/p1-machsim-narrow, not on main yet) modulo its named premises,
  and the stage row `machSim_all` (Top/General.stages.tsv) is reserved: status `premise` while
  that row is open, `proved` once it is. A constructor whose row admits only a sub-case
  (`Return` of one value, `TailCallBif` of an F0 builtin) is weakest `none`, sub-case listed.
* lower: `lowHop_all` (stage `lower`, Top/General.stages.tsv; P-LOWSEM) is one statement for
  the whole lowered program, with no per-construct lemma: status `open` for every construct
  `CoreToFullSsa.instr` / `term` / `prim` lowers (Opt/Extracted/CoreToFullSsa.lean; a `PrimOp`
  lowered for some sub-variants only is `none`, its covered sub-variants listed); a terminator only
  `CoreToFullSsaExt.termExt` lowers (`Raise`) is `open` too, since `lowHop_all` is stated over
  `programExt`; `none` for the rest (extended instruction rows, whose lowering is not stated per
  construct).

usage: lean_matrix.py <checkout> [stages.tsv]  (prints the TSV)
"""
import os, re, sys

root = sys.argv[1]
stages = sys.argv[2] if len(sys.argv) > 2 else os.path.join(root, 'proofs/BeamcProofs/Top/General.stages.tsv')
rd = lambda p: open(os.path.join(root, p)).read()

mod = rd('crates/beamc-core/src/ssa/mod.rs')
def variants(enum):
    i = mod.index('pub enum ' + enum + ' {')
    j = mod.index('{', i)
    k, depth = j + 1, 1
    while depth:
        depth += {'{': 1, '}': -1}.get(mod[k], 0)
        k += 1
    names, d = [], 0
    for line in mod[j + 1:k - 1].split('\n'):
        if d == 0:
            m = re.match(r'    ([A-Z][A-Za-z0-9]*)\b', line)
            if m:
                names.append(m.group(1))
        d += line.count('{') + line.count('(') - line.count('}') - line.count(')')
    return names
rows = [('SsaInstr', v) for v in variants('SsaInstr')] + [('SsaTerm', v) for v in variants('SsaTerm')] + \
       [('PrimOp', v) for v in variants('PrimOp')]

instr = rd('proofs/BeamcProofs/SsaSym/Instr.lean')
body = instr[instr.index('theorem instrSym_sound'):]
ssasym_instr = set(re.findall(r'  case ([A-Za-z0-9]+) =>', body))
mirror = rd('proofs/BeamcProofs/SsaSym/Mirror.lean')
tbody = mirror[mirror.index('def termSym'):]
tbody = tbody[:tbody.index('\n\n')]
ssasym_term = set(re.findall(r'\| \.([A-Za-z]+)', tbody))
mirror_live = 'scaffolding' in mirror

hop = rd('proofs/BeamcProofs/Sim/F0/HopRows.lean')
rc = hop[hop.index('def RowCert'):]
rc = rc[:rc.index('\n\n')]
sel_instr = set(re.findall(r'InstrAt pc \(\.([A-Za-z]+)', rc)) | set(re.findall(r'ins = \.([A-Za-z]+)', rc))
sel_term = set(re.findall(r'TermAt pc \(\.([A-Za-z]+)', rc))
tdr = rd('proofs/BeamcProofs/Sim/F0/TailDirectRow.lean')
sel_term |= set(re.findall(r'TermAt pc \(\.([A-Za-z]+)', tdr))
partial = {'Return': 'Return of exactly one value (`vs.val = [v]`)',
           'TailCallBif': 'TailCallBif of an F0 builtin with a builtin export (`F0Builtin`, `code.exports = .builtin`)',
           'Raise': 'Raise with a known exception class (`exceptionClass tag = some cls`)'}

def stage_status(lemma):
    try:
        for line in open(stages):
            if line.startswith('#'):
                continue
            p = line.rstrip('\n').split('\t')
            if len(p) > 1 and p[1].endswith('.' + lemma):
                return 'reserved'
    except FileNotFoundError:
        return 'missing'
    return 'missing'
machsim = stage_status('machSim_all')
lowhop = stage_status('lowHop_all')

c2f = rd('proofs/BeamcProofs/Opt/Extracted/CoreToFullSsa.lean')
ib = c2f[c2f.index('\ndef instr '):]
ib = ib[:ib.index('\n\n')]
lower_instr = set(re.findall(r'\| \.([A-Za-z0-9]+) ', ib))
tb = c2f[c2f.index('\ndef term '):] if '\ndef term ' in c2f else ''
tb = tb[:tb.index('\n\n')] if tb else ''
lower_term = set(re.findall(r'\| \.([A-Za-z0-9]+)', tb))
# terminators only the extended translation lowers (`termExt`, `programExt`): `lowHop_all` is
# stated over `programExt`, so they are covered by it like the reference ones
c2fe = rd('proofs/BeamcProofs/Opt/Extracted/CoreToFullSsaExt.lean')
teb = c2fe[c2fe.index('\ndef termExt '):] if '\ndef termExt ' in c2fe else ''
teb = teb[:teb.index('\n\n')] if teb else ''
lower_term_ext = set(re.findall(r'\| \.([A-Za-z0-9]+)', teb)) - lower_term
pb = c2f[c2f.index('\ndef prim '):]
pb = pb[:pb.index('\n\n')]
prim_lowered = set(re.findall(r'\| \.([A-Za-z0-9]+)', pb)) | {'Bif'}
# sub-cases: a PrimOp listed with an argument pattern (e.g. `.TypeTest .Float`) is partial
prim_subs = {}
for m, sub in re.findall(r'\| \.([A-Za-z0-9]+) \.([A-Za-z0-9]+)', pb):
    prim_subs.setdefault(m, []).append(sub)
prim_partial = set(prim_subs)

out = ['construct\tlayer\tstatus\tevidence']
for kind, v in rows:
    name = f'{kind}::{v}'
    # ssasym
    if kind == 'SsaInstr' and v in ssasym_instr or kind == 'SsaTerm' and v in ssasym_term:
        st = 'premise' if mirror_live else 'proved'
        ev = ('SsaSym/Instr.lean:instrSym_sound' if kind == 'SsaInstr' else 'SsaSym/Term.lean:termSym_sound') + \
             ('; about the Lean mirror (SsaSym/Mirror.lean), bridge to extracted ssa_sym owed' if mirror_live else '')
    else:
        st, ev = 'none', ('instrSym mirror has no Prim case' if kind == 'PrimOp' else 'mirror gives .unsupported (InstrSound = True)')
    out.append(f'{name}\tssasym\t{st}\t{ev}')
    # selection
    covered = (kind == 'SsaInstr' and v in sel_instr) or (kind == 'SsaTerm' and v in sel_term)
    if covered:
        base = 'Sim/F0/HopRows.lean:RowCert' if v != 'TailCallDirect' else 'Sim/F0/TailDirectRow.lean:TailRowCert'
        if v in partial:
            st, ev = 'none', f'only {partial[v]}: {base}; general hop machSim_run (feat/p1-machsim-narrow) modulo named premises'
        else:
            st = 'proved' if machsim == 'proved' else 'premise'
            ev = f'{base}; machSim_run (feat/p1-machsim-narrow) modulo StrictMirror, selHeader/fnsSmall, hexp; stage row machSim_all {machsim}'
    else:
        st, ev = 'none', 'no F0 row (RowCert / TailRowCert)'
    out.append(f'{name}\tselection\t{st}\t{ev}')
    # lower
    lowered = (kind == 'SsaInstr' and v in lower_instr) or (kind == 'SsaTerm' and v in lower_term) or \
              (kind == 'PrimOp' and v in prim_lowered)
    if lowered and kind == 'PrimOp' and v in prim_partial:
        subs = ', '.join(sorted(prim_subs.get(v, [])))
        st, ev = 'none', f'only sub-variants {subs} lowered by CoreToFullSsa.prim; lowHop_all {lowhop}'
    elif lowered:
        st, ev = 'open', f'CoreToFullSsa lowers it; lowHop_all {lowhop} (P-LOWSEM, one whole-program statement, no per-construct lemma)'
    elif kind == 'SsaTerm' and v in lower_term_ext:
        st, ev = 'open', f'CoreToFullSsaExt.termExt lowers it (programExt only); lowHop_all {lowhop} is stated over programExt (P-LOWSEM, one whole-program statement, no per-construct lemma)'
    else:
        st, ev = 'none', 'not in CoreToFullSsa.instr/term (extended row only, lowering not stated)'
    out.append(f'{name}\tlower\t{st}\t{ev}')
print('\n'.join(out))
