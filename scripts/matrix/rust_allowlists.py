#!/usr/bin/env python3
"""Rust columns of the construct x stage matrix: which SSA constructs each certified stage lets
through, read mechanically off the stage's own allowlist code in a checkout.

One row per (construct, stage): construct `SsaInstr::X` / `SsaTerm::X` / `PrimOp::X` (enum-variant
level, crates/beamc-core/src/ssa/mod.rs), stage, status, evidence. Status:
  yes      every instance of the construct is let through
  partial  only some (a condition in the allowlist arm; the evidence quotes it)
  no       none (no arm, or the arm returns `None` / rejects)
  unchecked  the stage does not decide per construct (the evidence says what it does decide)

Sources (each parsed, not hard-coded; the script fails if a source moved):
* selection (strict linear check, `mach_verify/linear/matcher.rs`): the match arms of
  `classify_instr` (instructions) and `classify_term` (terminators). An arm that returns `Some`
  unconditionally is `yes`, one that returns `Some` under a condition is `partial`, the rest
  (`_ => None` included) `no`. `Prim` has no arm, so every `PrimOp` is `no`.
* lower_rt (certified mode, `lower_rt.rs`): `lower_function_with_atom_mode` rejects a function
  with a wide operation (`instr_is_wide`); every construct `instr_is_wide` names is `partial`
  (its condition quoted), the rest `yes`.
* lift: no lift fragment check is wired into the certified build or the census (`headline.rs`
  records `program("lift", Accept)`): `unchecked`.

usage: rust_allowlists.py <checkout>  (prints the TSV)
"""
import os, re, sys

root = sys.argv[1]
rd = lambda p: open(os.path.join(root, p)).read()


def block_after(src, start):
    """The text of the `{ ... }` block whose `{` is the first one at or after `start`."""
    i = src.index('{', start)
    depth, k = 0, i
    while True:
        c = src[k]
        if c == '{':
            depth += 1
        elif c == '}':
            depth -= 1
            if depth == 0:
                return src[i + 1:k]
        k += 1


def variants(mod, enum):
    body = block_after(mod, mod.index('pub enum ' + enum + ' {'))
    out, depth = [], 0
    for line in body.split('\n'):
        s = line.strip()
        if depth == 0:
            m = re.match(r'([A-Z][A-Za-z0-9]*)\b', s)
            if m and not s.startswith('//'):
                out.append(m.group(1))
        depth += line.count('{') + line.count('(') - line.count('}') - line.count(')')
    return out


def arms(fn_src, enum):
    """(variants, body) for each top-level arm of the first `match` in a function body."""
    body = block_after(fn_src, fn_src.index('match '))
    out, k, n = [], 0, len(body)
    while True:
        # the pattern: up to `=>` at depth 0
        depth, start = 0, k
        while k < n and not (depth == 0 and body.startswith('=>', k)):
            depth += body[k] in '({[' 
            depth -= body[k] in ')}]'
            k += 1
        if k >= n:
            break
        pat = body[start:k]
        k += 2
        while k < n and body[k].isspace():
            k += 1
        if body[k] == '{':
            depth, b0 = 0, k
            while True:
                depth += body[k] in '({['
                depth -= body[k] in ')}]'
                k += 1
                if depth == 0:
                    break
            arm = body[b0:k]
            if k < n and body[k] == ',':
                k += 1
        else:
            depth, b0 = 0, k
            while k < n and not (depth == 0 and body[k] == ','):
                depth += body[k] in '({['
                depth -= body[k] in ')}]'
                k += 1
            arm = body[b0:k]
            k += 1
        names = re.findall(enum + r'::([A-Z][A-Za-z0-9]*)', pat)
        if pat.strip().startswith('_'):
            names = ['_']
        g = guard(pat)
        out.append((names, arm if g is None else 'GUARD(' + g + ')' + arm))
    return out


def guard(pat):
    """The `if` guard of an arm pattern at depth 0, or None."""
    depth = 0
    for i, c in enumerate(pat):
        depth += c in '({['
        depth -= c in ')}]'
        if depth == 0 and pat.startswith(' if ', i):
            return ' '.join(pat[i + 4:].split())
    return None


def classify(body):
    b = ' '.join(body.split())
    if b.startswith('GUARD('):
        g, rest = b[len('GUARD('):].split(')', 1) if ')' in b else (b, '')
        st, why = classify(rest)
        return ('no', '') if st == 'no' else ('partial', 'guarded arm: ' + g)
    m = re.fullmatch(r'\{?\s*(classify_[a-z_]+)\(.*\)\s*\}?', b.strip())
    if m:
        return 'partial', 'when ' + m.group(1) + ' returns Some (its conditions)'
    m = re.search(r'match ([^{]+)\{ Some\(_\) => Some\(Form::[A-Za-z]+\), None => None', b)
    if m:
        return 'partial', 'when ' + m.group(1).strip() + ' is Some'
    if 'Some(' not in b:
        return 'no', ''
    if re.fullmatch(r'\{?\s*Some\(Form::[A-Za-z]+\)\s*,?\s*\}?\s*,?', b.strip()):
        return 'yes', ''
    cond = re.findall(r'if ([^{]+)\{', b)
    return 'partial', ('conditions in the arm: ' + ' / '.join(c.strip() for c in cond)) if cond else 'conditional arm'


def fn_src(src, name):
    i = src.index('fn ' + name + '(')
    return src[i:i + len(block_after(src, i)) + 400]


mod = rd('crates/beamc-core/src/ssa/mod.rs')
rows = {'SsaInstr': variants(mod, 'SsaInstr'), 'SsaTerm': variants(mod, 'SsaTerm'), 'PrimOp': variants(mod, 'PrimOp')}
matcher_p = 'crates/beamc-core/src/mach_verify/linear/matcher.rs'
matcher = rd(matcher_p)
lower_p = 'crates/beamc-core/src/lower_rt.rs'
lower = rd(lower_p)

sel = {}
for enum, fname in (('SsaInstr', 'classify_instr'), ('SsaTerm', 'classify_term')):
    for names, body in arms(fn_src(matcher, fname), enum):
        st, why = classify(body)
        for n in names:
            if (enum, n) in sel and n != '_':
                sys.exit(f'rust_allowlists: {enum}::{n} has more than one arm in {fname}; read it by hand')
            sel[(enum, n)] = (st, f'{matcher_p}:{fname} {"arm " + n if n != "_" else "default arm"}' + (f' ({why})' if why else ''))
low = {}
for names, body in arms(fn_src(lower, 'instr_is_wide'), 'SsaInstr'):
    if names != ['_']:
        cond = ' '.join(body.split()).strip(' ,{}')
        for n in names:
            low[('SsaInstr', n)] = ('partial', f'{lower_p}:instr_is_wide rejects in certified mode when {cond}')
assert 'certified build: wide operations are not lowered' in lower, 'lower_rt certified rejection moved'

print('construct\tstage\tstatus\tevidence')
for enum in ('SsaInstr', 'SsaTerm', 'PrimOp'):
    for v in rows[enum]:
        c = f'{enum}::{v}'
        # selection
        if enum == 'PrimOp':
            st, ev = sel.get(('SsaInstr', 'Prim'), sel.get(('SsaInstr', '_')))
            ev = ev.replace('default arm', 'default arm (SsaInstr::Prim has no arm)')
        else:
            st, ev = sel.get((enum, v)) or sel.get((enum, '_'), ('no', f'{matcher_p}: no arm'))
        print(f'{c}\tselection\t{st}\t{ev}')
        # lower_rt
        if enum == 'PrimOp':
            st, ev = low.get(('SsaInstr', 'Prim'), ('yes', ''))
        elif enum == 'SsaInstr':
            st, ev = low.get((enum, v), ('yes', f'{lower_p}:instr_is_wide does not name it'))
        else:
            st, ev = 'yes', f'{lower_p}: terminators are never wide'
        print(f'{c}\tlower_rt\t{st}\t{ev}')
        print(f'{c}\tlift\tunchecked\tno lift fragment check in the certified build or the census (headline.rs program("lift", Accept))')
