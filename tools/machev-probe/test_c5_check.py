"""C5 Relocated negative control: `check.c5_relocated_check` counts a ctx exception field a
collection moved with the same term, and turns red on a changed term, on a field readable before
the call and not after, and on an unmoved boxed field still pointing into the evacuated block. No
gdb: `python3 tools/machev-probe/test_c5_check.py` (run.sh runs it first)."""
import collections, os, sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import check  # noqa: E402

HEAP = ((0x10000, 0x20000), None)


def run(p, q, collected=True):
    stats, fails = collections.Counter(), []
    e = {"callee": "rt.GcAlloc",
         "pre": {"c5": {"excTrace": p}, "c5_heap": HEAP},
         "post": {"c5": {"excTrace": q}, "c5_collected": collected, "c5_heap": ((0x30000, 0x30000), None)}}
    check.c5_relocated_check(e, ["excTrace"], stats, lambda cl, msg: fails.append(cl))
    return stats, fails

k = lambda st, n: st[("rt.GcAlloc", "c5-%s:excTrace" % n)]

# moved, same term: counted, weak separately
st, f = run({"word": 0x10002, "fp": "aa"}, {"word": 0x30002, "fp": "aa"})
assert not f and k(st, "relocated") == 1 and k(st, "boxed-collected") == 1 and not k(st, "relocated-weak"), (st, f)
st, f = run({"word": 0x10002, "fp": "aa~"}, {"word": 0x30002, "fp": "aa~"})
assert not f and k(st, "relocated-weak") == 1, (st, f)
# changed term: red
st, f = run({"word": 0x10002, "fp": "aa"}, {"word": 0x30002, "fp": "bb"})
assert f == ["C5 ctxFrame-relocatable (term changed)"], f
# readable before, not after: red (as C21), not v2
st, f = run({"word": 0x10002, "fp": "aa"}, {"word": 0x30002, "fp": None})
assert f == ["C5 ctxFrame-relocatable (readable before, not after)"], f
# unmoved boxed word into the evacuated young block after a collection: red (stale)
st, f = run({"word": 0x10002, "fp": "aa"}, {"word": 0x10002, "fp": "aa"})
assert f == ["C5 ctxFrame-relocatable (stale)"], f
# the same word outside the evacuated block: kept; no collection: nothing to compare
st, f = run({"word": 0x50002, "fp": "aa"}, {"word": 0x50002, "fp": "aa"})
assert not f and k(st, "kept") == 1, (st, f)
st, f = run({"word": 0x10002, "fp": "aa"}, {"word": 0x10002, "fp": "aa"}, collected=False)
assert not f and not k(st, "kept"), (st, f)
# undecodable before: moved is v2 (listed), unmoved undecided
st, f = run({"word": 0x10002, "fp": None}, {"word": 0x30002, "fp": None})
assert f == ["C5 ctxFrame-relocatable (v2: collects; not fingerprinted)"], f
st, f = run({"word": 0x10002, "fp": None}, {"word": 0x10002, "fp": None})
assert not f and k(st, "undecided") == 1, (st, f)
print("test_c5_check: ok")
