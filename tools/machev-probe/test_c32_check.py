"""C32 negative control (U-RT-MAP): the counting side of the clause, on synthetic terms. A term that was
not read in full is undecided even when no map was seen in it, a call whose arity is not known is
counted, and each of these, a missing control, or a run without both kinds of map keeps the run from
passing. The judge has its own controls (map_wf.rs). No gdb:
`python3 tools/machev-probe/test_c32_check.py` (run.sh runs it first)."""
import collections, os, sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from check import c32_arity, c32_missing, c32_term  # noqa: E402


def term(kinds=(), truncated=False):
    return {"kinds": [[k, False] for k in kinds], "truncated": truncated}


def main():
    def run(*terms, arity_unknown=0, maps=("flatmap", "hamtmap"), control=1, rows=1, noret=1):
        st = collections.Counter({("c32", "arg-%s-1" % k): 1 for k in maps})
        st[("c32", "arity-unknown")] = arity_unknown
        st[("c32", "of-CallRt Raise")] = st[("c32", "of-CallRt BifCmp")] = rows
        st[("c32", "no-return")] = noret
        for _ in range(control):
            assert not c32_term(st, "erlang:phash2/1", "arg0", False, term(truncated=True))
        for t in terms:
            c32_term(st, *t)
        return len(c32_missing(st))
    read, cut = term(["flatmap"]), term(truncated=True)
    cases = [
        ("all read", run(("erlang:display/1", "arg0", True, read)), 0),
        ("an admitted argument cut off before any map", run(("erlang:display/1", "arg0", True, cut)), 1),
        ("cut off after a map", run(("erlang:display/1", "arg0", True, term(["flatmap"], True))), 1),
        ("an admitted argument with no word", run(("erlang:display/1", "arg0", True, None)), 1),
        ("cut off at a row that is not admitted: counted, not red", run(("maps:put/3", "arg0", False, cut)), 0),
        ("a call of unknown arity", run(arity_unknown=1), 1),
        ("the undecidable map not reported", run(control=0), 1),
        ("another call undecided does not stand in for it", run(("maps:put/3", "arg0", False, cut), control=0), 1),
        ("no map in a Raise reason, none in a BifCmp operand", run(rows=0), 2),
        ("no map in a call that did not return", run(noret=0), 1),
        ("no HAMT map", run(maps=("flatmap",)), 1),
    ]
    bad = ["%s: %d complaints, expected %d" % c for c in cases if c[1] != c[2]]
    for sem, mfa, n, want in [("bifDirect", "bif#77", 0, None), ("bifDirect", "erlang:display/1", 0, 1), ("applyMfa", "maps:put/3", 3, 3)]:
        if c32_arity(sem, mfa, n) != want:
            bad.append("arity of %s: %r, expected %r" % (mfa, c32_arity(sem, mfa, n), want))
    for b in bad:
        print("FAIL " + b)
    if bad:
        sys.exit(1)
    print("test_c32_check: %d cases: terms cut off, unknown arities and a missing control all counted" % len(cases))


if __name__ == "__main__":
    main()
