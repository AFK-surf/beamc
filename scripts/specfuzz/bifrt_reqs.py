#!/usr/bin/env python3
"""Requests and expected outcomes for bifrt.py (`Key<TAB>ModHex<TAB>FunHex<TAB>Args` and
`Key<TAB>Outcome`).

  bifrt_reqs.py inline CASES SPEC REQS EXPECT
      the inlinebif.sh cases (`inlineBif <name>`, args) with spec_fuzz's results as the expected
      outcomes: inlineBifOutcome, the reference beamrt is compared with.
  bifrt_reqs.py answers ANSWERS... REQS EXPECT
      the BIF oracle's answers of the module-level differential (`corpus/bif_answers.txt` and the
      answers bif_oracle.py added in a run): each request `M:F(Args)` with the oracle's outcome,
      the one the Lean runner used (U-ORACLE-BEAMRT). A request with an operand without term
      syntax (`?`) is left out; a request repeated in the files is kept once.
"""
import sys

ERL, MATH = b"erlang".hex(), b"math".hex()


def inline(cases, spec, reqs, expect):
    got = {}
    for l in open(spec):
        k, _, v = l.rstrip("\n").partition("\t")
        got[k] = v
    with open(reqs, "w") as r, open(expect, "w") as e:
        for l in open(cases):
            k, prim, args = l.rstrip("\n").split("\t")
            name = prim.split()[1]
            r.write(f"{k}\t{MATH if name == 'sqrt' else ERL}\t{name.encode().hex()}\t{args}\n")
            e.write(f"{k}\t{got.get(k, 'MISSING')}\n")


def answers(files, reqs, expect):
    seen, keys = set(), set()
    with open(reqs, "w") as r, open(expect, "w") as e:
        for path in files:
            for l in open(path):
                if l.startswith("#") or not l.strip():
                    continue
                lhs, _, out = l.rstrip("\n").partition(" | ")
                mid, k, m, f, n, *args = lhs.split(" ")
                assert len(args) == int(n), l
                req = (m, f, tuple(args))
                if any("?" in a for a in args) or req in seen:
                    continue
                seen.add(req)
                key = f"{mid}:{k}"
                while key in keys:
                    key += "+"
                keys.add(key)
                r.write(f"{key}\t{m}\t{f}\t{' '.join(args)}\n")
                e.write(f"{key}\t{out}\n")


if __name__ == "__main__":
    if sys.argv[1:2] == ["inline"] and len(sys.argv) == 6:
        inline(*sys.argv[2:])
    elif sys.argv[1:2] == ["answers"] and len(sys.argv) >= 5:
        answers(sys.argv[2:-2], *sys.argv[-2:])
    else:
        sys.exit(__doc__)
