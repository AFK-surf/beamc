"""The clauses that turn a run red (check.py `is_gate`) hold every clause a `probe:` verdict cites, no gdb.
`python3 tools/machev-probe/test_gates.py` (run.sh runs it first)."""
import os, re, sys

here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, here)
import check, hv_probe  # noqa: E402,E401

CASES = [("C2 ctxReg", True), ("C5 ctxFrame", True), ("C5 ctxFrame-relocatable (stale)", True),
         ("C5 ctxFrame-relocatable (collects; Relocated is v2)", False), ("C3 csrs", False),
         ("C31 GATE overlap", True), ("C3 csr-moved (collects; needs --stackmap)", False), ("B1 result", True)]


def main():
    bad = ["%s: gate %s" % (c, check.is_gate(c)) for c, want in CASES if check.is_gate(c) != want]
    cited = {v[1][6:] for v in hv_probe.VERDICTS.values() if re.fullmatch(r"probe:[A-Z]\d+", v[1])}
    bad += ["%s is cited and no gate" % c for c in sorted(cited - check.GATED)]
    src = open(os.path.join(here, "check.py")).read()
    # every gated clause fails under its own name somewhere in check.py
    bad += ["%s: check.py has no such clause" % c for c in sorted(cited) if not re.search(r'"%s [^"]' % c, src)]
    if bad or not cited:
        print("\n".join(bad) or "no clause cited"); sys.exit(1)
    print("test_gates: %d cited clauses, each a gate" % len(cited))


if __name__ == "__main__":
    main()
