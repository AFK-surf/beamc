"""C30 negative control (U-RT-SEPARATED-LITERALS, `MachEv.OffSeparated` over the constant area): a
real run never turns C30 red, so these synthetic regions check that `check.c30_check` does: it
passes literal areas apart from everything and turns red when either area overlaps the young block
(up to heap_limit, also past the heap top), the stack, ctx, the old block or a fragment chunk of
`proc.off`, or wraps; missing regions or an unread `proc.off` are undecided, not passed. No gdb:
`python3 tools/machev-probe/test_c30_check.py` (run.sh runs it first)."""
import collections, os, sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import check  # noqa: E402

LIT = {"ro": [0x400000, 0x400100], "storage": [0x600000, 0x600040]}
REG = {"young": [0x10000, 0x10800], "young_limit": 0x11000, "stack": [0x20000, 0x22000], "ctx": [0x30000, 0x300e8]}
OFF = [["old", 0x40000, 0x48000], ["frags", 0x50018, 0x50418], ["message", 0x51018, 0x51118]]


def run(lit=LIT, reg=REG, off=OFF):
    stats, fails = collections.Counter(), []
    check.c30_check(lit, reg, off, stats, lambda cl, msg: fails.append((cl, msg)), "rt.Test")
    return stats, fails


def moved(k, lo, hi):
    d = dict(LIT)
    d[k] = [lo, hi]
    return d


CASES = [  # (name, kwargs, red?, undecided?)
    ("apart", {}, False, False),
    ("ro inside the young words", {"lit": moved("ro", 0x10100, 0x10200)}, True, False),
    ("storage between the heap top and heap_limit", {"lit": moved("storage", 0x10900, 0x10a00)}, True, False),
    ("ro over the stack", {"lit": moved("ro", 0x21ff8, 0x22008)}, True, False),
    ("storage over a ctx word", {"lit": moved("storage", 0x300e0, 0x300f0)}, True, False),
    ("ro inside the old block", {"lit": moved("ro", 0x47ff8, 0x48000)}, True, False),
    ("storage inside a fragment chunk", {"lit": moved("storage", 0x50100, 0x50108)}, True, False),
    ("ro inside a queued message's fragment", {"lit": moved("ro", 0x51000, 0x51020)}, True, False),
    ("storage wraps", {"lit": moved("storage", 0xFFFFFFFFFFFFFFF8, 0x10000000000000008)}, True, False),
    ("touching ends are apart", {"lit": moved("ro", 0x11000, 0x11100)}, False, False),
    ("no stack bounds", {"reg": {k: v for k, v in REG.items() if k != "stack"}}, False, True),
    ("proc.off not read", {"off": None}, False, True),
]


def main():
    bad = 0
    for name, kw, red, und in CASES:
        st, fl = run(**kw)
        if bool(fl) != red or bool(st[("rt.Test", "c30-undecided")]) != und:
            print("FAIL %s: failures %r, undecided %d" % (name, fl, st[("rt.Test", "c30-undecided")])); bad += 1
    # C20 (`Separated.limitRoom`): heap_limit + 2^31 <= 2^64, green at the bound and red one word above
    for hl, red in ((0x11000, False), (2 ** 64 - 2 ** 31, False), (2 ** 64 - 2 ** 31 + 8, True)):
        reg = dict(REG, young=[hl - 0x1000, hl - 0x800], young_limit=hl)
        fl = []
        check.sep_check({"callee": "rt.Test", "post": {"regions": reg}}, collections.Counter(), lambda cl, msg: fl.append((cl, msg)))
        if bool(fl) != red:
            print("FAIL C20 heap_limit %#x: failures %r" % (hl, fl)); bad += 1
    if bad:
        sys.exit(1)
    print("test_c30_check: %d cases, every overlap and wrap red, missing reads undecided" % len(CASES))


if __name__ == "__main__":
    main()
