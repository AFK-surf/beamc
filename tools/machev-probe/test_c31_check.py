"""C31 negative control (U-RT-SEPARATED, `RowSat`'s BinsInMem / BinsSeparated): a real run never
turns C31 red, so these synthetic binaries check that `check.c31_check` does: it passes binaries
apart from everything (a static one included, counted) and turns red when a binary's header or
payload overlaps the young block (up to heap_limit), the stack or ctx, wraps, or is unreadable;
missing regions or an unread walk are undecided, not passed. No gdb:
`python3 tools/machev-probe/test_c31_check.py` (run.sh runs it first)."""
import collections, os, sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import check  # noqa: E402

REG = {"young": [0x10000, 0x10800], "young_limit": 0x11000, "stack": [0x20000, 0x22000], "ctx": [0x30000, 0x300e8]}
OK = [0x700000, 0x710000, 4096, False, True, True]      # Rust heap header, payload
STATIC = [0x700100, 0x400000, 8192, True, True, True]   # payload in the executable's mapping


def run(bins, reg=REG):
    stats, fails = collections.Counter(), []
    check.c31_check(reg, bins, stats, lambda cl, msg: fails.append((cl, msg)), "rt.Test")
    return stats, fails


def b(rc=0x700200, data=0x720000, used=64, static=False, hdr=True, ok=True):
    return [rc, data, used, static, hdr, ok]


CASES = [  # (name, bins, regions, red?, undecided?)
    ("apart, one static", [OK, STATIC], REG, False, False),
    ("payload inside the young words", [b(data=0x10100)], REG, True, False),
    ("payload between the heap top and heap_limit", [b(data=0x10900)], REG, True, False),
    ("header on the stack", [b(rc=0x21fe0)], REG, True, False),
    ("payload over a ctx word", [b(data=0x300e0, used=16)], REG, True, False),
    ("payload wraps", [b(data=0xFFFFFFFFFFFFFFF0, used=32)], REG, True, False),
    ("header unreadable", [b(hdr=False)], REG, True, False),
    ("payload unreadable", [b(ok=False)], REG, True, False),
    ("empty payload at the young start is nothing", [b(data=0x10000, used=0)], REG, False, False),
    ("payload just below heap_limit", [b(data=0x11000 - 64, used=64)], REG, True, False),
    ("payload ending at the young start", [b(data=0x10000 - 64, used=64)], REG, False, False),
    ("no stack bounds", [OK], {k: v for k, v in REG.items() if k != "stack"}, False, True),
    ("walk not read", None, REG, False, True),
]


def main():
    bad = 0
    for name, bins, reg, red, und in CASES:
        st, fl = run(bins, reg)
        if bool(fl) != red or bool(st[("rt.Test", "c31-undecided")]) != und:
            print("FAIL %s: failures %r, undecided %d" % (name, fl, st[("rt.Test", "c31-undecided")])); bad += 1
    st, _ = run([OK, STATIC])
    if st[("rt.Test", "c31-static")] != 1 or st[("rt.Test", "c31-bins")] != 2:
        print("FAIL counts: %r" % st); bad += 1
    if bad:
        sys.exit(1)
    print("test_c31_check: %d cases, every overlap, wrap and unreadable binary red, missing reads undecided" % len(CASES))


if __name__ == "__main__":
    main()
