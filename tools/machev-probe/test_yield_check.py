"""Negative control of the clauses for admitted builtins that yield part-way (F1 `f1_check`, C11 `yielding_missing`): no gdb.
`python3 tools/machev-probe/test_yield_check.py` (run.sh runs it first)."""
import os, sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import check  # noqa: E402

F1 = [  # name, the row's `suspends`, fetches, context switches, red
    ("quiet", False, 0, 0, False),
    ("a fetch", False, 1, 0, True),
    ("a fetch and a switch, the row says no", False, 1, 1, True),
    ("no yield", True, 0, 0, False),
    ("a fetch without a yield", True, 1, 0, True),
    ("a fetch per turn", True, 3, 3, False),
    ("turns without a fetch", True, 1, 3, False),
    ("a fetch too many", True, 4, 3, True),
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
    for name, suspends, fetches, switches, red in F1:
        if (check.f1_check(suspends, fetches, switches) is not None) != red:
            print("FAIL F1 %s" % name); bad += 1
    for name, seen, killed, missing in SEEN:
        got = check.yielding_missing(ROWS, seen, killed)
        if len(got) != missing:
            print("FAIL C11 %s: %s" % (name, got)); bad += 1
    if check.yielding_missing({"m:h/1": False}, {}, 0):
        print("FAIL C11: a table without such a row asks for nothing"); bad += 1
    susp = check.suspend_keys()
    fetch_exit = check.c12b_fetch_exit_keys()
    for k in ("Yield", "RecvWait", "RecvPeek"):
        if not check.c12b_allows_entry(k, susp, fetch_exit):
            print("FAIL C12b positive: %s should be allowed" % k); bad += 1
    if "RecvPeek" in susp or "RecvPeek" not in fetch_exit:
        print("FAIL C12b: RecvPeek expected in fetch_exit only (susp=%s, fetch_exit=%s)" % (sorted(susp), sorted(fetch_exit))); bad += 1
    for k in ("Prim", "ApplyMfa", "CallBifDirect", "ApplyMfaPacked", "ApplyFun", "GcAlloc", "MakeFun", "Send", "Raise", "RecvNext", "RecvRemove", "GrowStack"):
        if k in fetch_exit or check.c12b_allows_entry(k, susp, fetch_exit):
            print("FAIL C12b negative: %s must not be allowed" % k); bad += 1
    if bad:
        sys.exit(1)
    print("test_yield_check: %d calls, %d runs, C12b OK" % (len(F1), len(SEEN)))


if __name__ == "__main__":
    main()
