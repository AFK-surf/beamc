"""B1 negative control (a receive's wait is a run of polls, each with one fetch): synthetic calls, no gdb.
`python3 tools/machev-probe/test_b1_check.py` (run.sh runs it first)."""
import collections, os, sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import check  # noqa: E402

B = check.RW_BLOCK
CASES = [  # name, polls [timeout, ignore, result, fetches], switches, the one red clause, polls undecided
    ("one poll", [[5, 0, 0, 1]], 0, None, 0),
    ("two blocked, then a message", [[5, 0, B, 1], [5, 0, B, 1], [5, 0, 0, 1]], 2, None, 0),
    ("a poll without a fetch", [[5, 0, B, 1], [5, 0, 0, 0]], 1, "B1 one fetch per poll", 0),
    ("a first poll without a fetch", [[5, 0, B, 0], [5, 0, 0, 1]], 1, "B1 one fetch per poll", 0),
    ("a poll that fetches twice", [[5, 0, 1, 2]], 0, "B1 one fetch per poll", 0),
    ("0 and 2, the sum right", [[5, 0, B, 0], [5, 0, 0, 2]], 1, "B1 one fetch per poll", 0),
    ("fetches not counted", [[5, 0, B, 1], [5, 0, 0, None]], 1, None, 1),
    ("a switch too many", [[5, 0, 0, 1]], 1, "B1 evYield per blocked poll", 0),
    ("another timeout", [[5, 0, B, 1], [6, 0, 0, 1]], 1, "B1 poll arguments kept", 0),
]


def main():
    bad = 0
    for name, polls, switches, red, undecided in CASES:
        regs = {"rax": polls[-1][2], "rsp": 0x1000, "r15": 0x2000}
        e = {"callee": "rt.RecvWait", "pre": {"regs": regs, "rt": {"context_switches": 7, "gc_count": 0}},
             "post": {"regs": dict(regs, rsp=0x1008), "rt": {"context_switches": 7 + switches, "gc_count": 0}, "rw": {"polls": polls}}}
        stats, fails = collections.Counter(), []
        check.recv_wait_check(e, stats, lambda cl, msg: fails.append(cl), {"csrs": []})
        if fails != ([red] if red else []) or stats[("rt.RecvWait", "b1-fetch-undecided")] != undecided:
            print("FAIL %s: %s %s" % (name, fails, dict(stats))); bad += 1
    if bad:
        sys.exit(1)
    print("test_b1_check: %d waits" % len(CASES))


if __name__ == "__main__":
    main()
