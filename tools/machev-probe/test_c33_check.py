"""C33 negative control (`RowSat`'s stackTop / stackLo, part of U-RT-CALLS): a real run never turns
C33 red, so these synthetic calls check that `check.stack_check` does: either bound changed, or SP
outside the bounds at either end, is red in its own clause and nothing else; a bound that was not
read is undecided, not passed. No gdb: `python3 tools/machev-probe/test_c33_check.py`
(run.sh runs it first)."""
import collections, os, sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import check  # noqa: E402

LO, HI, SP = 0x100000, 0x140000, 0x13F000
FLOOR = LO + 8 * 240


OS = 0x700000  # the scheduler's stack


def side(lo=LO, hi=HI, sp=SP, switches=5, saved=0, **more):
    return {"stk": [lo, hi, saved], "regs": {"rsp": sp}, "rt": {"context_switches": switches}, **more}


CASES = [  # (name, entry, return, failing clauses, undecided?[, return site])
    ("kept", side(), side(sp=SP + 8), [], False),
    ("SP at the floor and just below the top", side(sp=FLOOR), side(sp=HI - 8), [], False),
    ("top moved", side(), side(hi=HI + 4096), ["C33 GATE RowSat stackTop"], False),
    ("low bound moved", side(), side(lo=LO - 4096), ["C33 GATE RowSat stackLo"], False),
    ("both moved, SP with them", side(), side(lo=LO + (1 << 20), hi=HI + (1 << 20), sp=SP + (1 << 20)),
     ["C33 GATE RowSat stackLo", "C33 GATE RowSat stackTop"], False),
    ("SP in the x_extra buffer at the entry", side(sp=FLOOR - 8), side(), ["C33 GATE SP in the stack"], False),
    ("SP at the top at the return", side(), side(sp=HI), ["C33 GATE SP in the stack"], False),
    ("on the scheduler's stack, from compiled code", side(sp=OS, saved=SP), side(), ["C33 GATE SP in the stack"], False),
    ("a helper's body under its thunk", side(sp=OS, saved=SP, thunk_ra=1), side(), [], False),
    ("the same, the saved SP outside", side(sp=OS, saved=OS, thunk_ra=1), side(), ["C33 GATE SP in the stack"], False),
    ("a helper's body returning to its thunk", side(sp=OS, saved=SP), side(sp=OS, saved=SP), [], False, "beamrt_x_thunk + 54"),
    ("the same, the saved SP outside at the return", side(sp=OS, saved=SP), side(sp=OS, saved=HI), ["C33 GATE SP in the stack"], False, "beamrt_x_thunk + 54"),
    ("no layout", {"regs": {"rsp": SP}}, {"regs": {"rsp": SP}}, [], True),
    ("top not read at the return", side(), side(hi=None), [], True),
]


def main():
    bad = 0
    for name, pre, post, want, und, *site in CASES:
        stats, fails = collections.Counter(), []
        check.stack_check({"callee": "rt.Test", "pre": pre, "post": post, "site": (site or ["beam_x + 4"])[0]}, stats, lambda cl, msg: fails.append(cl))
        if fails != want or bool(stats[("rt.Test", "c33-undecided")]) != und or bool(stats[("rt.Test", "c33")]) == und:
            print("FAIL %s: failures %r, counts %r" % (name, fails, dict(stats))); bad += 1
    stats = collections.Counter()
    check.stack_check({"callee": "rt.Test", "pre": side(), "post": side(switches=6)}, stats, lambda *a: None)
    check.stack_check({"callee": "rt.Kept", "pre": side(), "post": side()}, stats, lambda *a: None)
    if stats[("rt.Test", "c33-switched")] != 1 or stats[("rt.Kept", "c33-switched")]:
        print("FAIL switched-out calls miscounted"); bad += 1
    if bad:
        sys.exit(1)
    print("test_c33_check: %d cases, a moved bound and an SP outside them red, an unread bound undecided" % len(CASES))


if __name__ == "__main__":
    main()
