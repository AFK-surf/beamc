"""Negative control of the clauses for admitted builtins that yield part-way (F1 `f1_check`, C11 `yielding_missing`): no gdb.
`python3 tools/machev-probe/test_yield_check.py` (run.sh runs it first)."""
import os, sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import check  # noqa: E402

DEBT = [(7, n, n) for n in range(-39419, 4000, 4000)]
ZERO = [(8, 0, 0), (8, 4000, 4000)]
F1 = [  # name, the row's `suspends`, fetches, context switches, scheduler turns, red
    ("quiet", False, 0, 0, [], False),
    ("a fetch", False, 1, 0, [], True),
    ("a fetch and a switch, the row says no", False, 1, 1, [(0, 4000, 4000)], True),
    ("no yield", True, 0, 0, [], False),
    ("a fetch without a yield", True, 1, 0, [], True),
    ("a fetch per turn", True, 3, 3, [(i, 4000, 4000) for i in range(3)], False),
    ("turns without a fetch", True, 1, 3, [(0, 4000, 4000)], False),
    ("a fetch too many", True, 4, 3, [(i, 4000, 4000) for i in range(3)], True),
    ("debt-only turns", True, 11, 1, DEBT, False),
    ("builtin fetch among debt turns", True, 11, 1, DEBT[:-1], True),
    ("builtin fetch hidden by a switch", True, 1, 1, [], True),
    ("prepare_slice without a switch", True, 1, 0, [(0, 4000, 4000)], True),
    ("extra repayment", True, 12, 1, DEBT + [(7, 4000, 4000)], True),
    ("extra switch group", True, 2, 1, [(1, 4000, 4000), (2, 4000, 4000)], True),
    ("missing repayment", True, 10, 1, DEBT[:-1], True),
    ("exact multiple", True, 2, 1, ZERO, False),
    ("zero cannot resume", True, 1, 1, ZERO[:1], True),
    ("new signal cost", True, 2, 1, [(1, 2, -1), (1, 3999, 3999)], False),
]
ROWS = {"m:f/1": True, "m:g/1": True, "m:h/1": False}
SEEN = [  # name, calls seen, exits meanwhile, how much is missing
    ("all", {"m:f/1": [2, 1], "m:g/1": [1, 0]}, 1, 0),
    ("one never out", {"m:f/1": [2, 1]}, 1, 1),
    ("no fetch", {"m:f/1": [2, 0], "m:g/1": [1, 0]}, 1, 1),
    ("no exit", {"m:f/1": [2, 1], "m:g/1": [1, 0]}, 0, 1),
    ("nothing", {}, 0, 4),
]


def main():
    bad = 0
    for name, suspends, fetches, switches, scheduled, red in F1:
        if (check.f1_check(suspends, fetches, switches, scheduled) is not None) != red:
            print("FAIL F1 %s" % name); bad += 1
    for name, seen, killed, missing in SEEN:
        got = check.yielding_missing(ROWS, seen, killed)
        if len(got) != missing:
            print("FAIL C11 %s: %s" % (name, got)); bad += 1
    if check.yielding_missing({"m:h/1": False}, {}, 0):
        print("FAIL C11: a table without such a row asks for nothing"); bad += 1
    if bad:
        sys.exit(1)
    print("test_yield_check: %d calls, %d runs" % (len(F1), len(SEEN)))


if __name__ == "__main__":
    main()
