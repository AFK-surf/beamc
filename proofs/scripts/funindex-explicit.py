#!/usr/bin/env python3
"""FUNINDEX-TOP audit rule `funindex-explicit` (P1 ruling 12-15 18:50).

The reference translations `CoreToFullSsa.program` / `CoreToFullSsa.programExt` /
`LiftSsaExt.program` / `CoreToFullSsa.programLink` take the FunT index table as an argument whose
table is a required argument (the default `none` is deleted, FUNINDEX-DEFAULT-DELETE); `none` is
fail-closed: no closure translates. A closed statement (`def Stmt.*` in a
`BeamcProofs/Top/` file) that translates the lifter output `st.core` must pass the run's table
explicitly, `(some st.funIndex)`, on the same line. A statement that forgets it fails this check.
Passing `(funIndex := none)` for `st.core` fails it too. Translations of other programs (the lowered
or optimized program, a generic `p`) read the table through `StageResumable`.

  python3 proofs/scripts/funindex-explicit.py            # check BeamcProofs/Top/**/*.lean
  python3 proofs/scripts/funindex-explicit.py --selftest # the rule rejects a statement without it
"""
import pathlib
import re
import sys

CALL = re.compile(r'\b(?:CoreToFullSsa\.programExt|CoreToFullSsa\.program|LiftSsaExt\.program|'
                  r'CoreToFullSsa\.programLink|programLink|programExt)\s+(?:\(funIndex := [^)]*\)\s+)?st\.core\b')
EXPLICIT = '(some st.funIndex)'
DEF = re.compile(r'^def Stmt\.[A-Za-z0-9_.]+')
END = re.compile(r'^(?:/--|/-!|def |theorem |lemma |private |structure |instance |abbrev |section|end |namespace|@\[)')


def violations(text: str, name: str) -> list[str]:
    out, inside = [], None
    for number, line in enumerate(text.split('\n'), 1):
        start = DEF.match(line)
        if start:
            inside = start.group(0)[4:]
        elif inside and END.match(line):
            inside = None
        if not inside:
            continue
        for call in CALL.finditer(line):
            if EXPLICIT not in line[call.start():]:
                out.append(f'{name}:{number}: {inside} translates st.core without {EXPLICIT}: '
                           f'{line.strip()}')
    return out


def selftest() -> int:
    good = ('def Stmt.ok : Prop :=\n  ∀ st, ∃ input,\n'
            '    CoreToFullSsa.programExt st.core (linkExternal link) (some st.funIndex) = some input\n')
    bad = ('def Stmt.bad : Prop :=\n  ∀ st, ∃ input,\n'
           '    CoreToFullSsa.programExt st.core (linkExternal link) = some input\n')
    named = ('def Stmt.named : Prop :=\n  ∀ st, ∃ input,\n'
             '    CoreToFullSsa.programExt (funIndex := none) st.core (linkExternal link) = some input\n')
    lowered = ('def Stmt.low : Prop :=\n  ∀ st, ∃ lowered,\n'
               '    CoreToFullSsa.programExt (loweredProgram st.optimized st.low) ext = some lowered\n')
    helper = ('theorem reference_of_run : ∃ std, CoreToFullSsa.program st.core external = some std := by\n'
              '  exact foo\n')
    ok = (violations(good, 'good') == [] and len(violations(bad, 'bad')) == 1
          and len(violations(named, 'named')) == 1
          and violations(lowered, 'lowered') == [] and violations(helper, 'helper') == [])
    print(f'funindex-explicit: selftest {"OK" if ok else "FAILED"}')
    return 0 if ok else 1


def main() -> int:
    if sys.argv[1:] == ['--selftest']:
        return selftest()
    root = pathlib.Path(__file__).resolve().parent.parent / 'BeamcProofs' / 'Top'
    files = sorted(root.rglob('*.lean'))
    bad = []
    for path in files:
        bad += violations(path.read_text(), str(path.relative_to(root.parent.parent)))
    for line in bad:
        print(f'funindex-explicit: {line}')
    print(f'funindex-explicit: {len(files)} Top files: {"OK" if not bad else f"{len(bad)} violation(s)"}')
    return 1 if bad else 0


if __name__ == '__main__':
    sys.exit(main())
