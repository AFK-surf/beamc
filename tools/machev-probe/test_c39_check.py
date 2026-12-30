"""C39 negative control (U-RT-EXC-PRIMS): `mapprim.check` passes valid answers for the four
P3 map primitives (8/11/12/13) and turns red on each altered copy. No gdb:
`python3 tools/machev-probe/test_c39_check.py`."""
import collections, copy, os, sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import mapprim  # noqa: E402

EXC0 = {"class": 0, "reason": 0, "trace": 0}
EXC_ERR = {"class": 2, "reason": 0x2002, "trace": 0}
ATOMS = ["badmap", "badkey"]


def ev(op, nargs, rax, pre_map=True, post_map=True, pre_exc=EXC0, post_exc=EXC0, pre_gc=0, post_gc=0):
    return {
        "callee": "rt.Prim",
        "pre": {"map_prim": {"op": op, "nargs": nargs, "x0": 0x1002, "x1": 0x0B, "x0_is_map": pre_map, "gc": pre_gc, "exc": dict(pre_exc)}},
        "post": {"regs": {"rax": rax}, "map_prim": {"x0": 0x1002, "x1": 0x0B, "x0_is_map": post_map, "gc": post_gc, "exc": dict(post_exc)}},
    }


def run(*events):
    stats, fails = collections.Counter(), []
    for e in events:
        mapprim.check(e, ATOMS, stats, lambda cl, msg: fails.append(cl))
    return {k: v for (_, k), v in stats.items()}, sorted(set(fails))


def changed(e, path, value):
    e = copy.deepcopy(e)
    d = e
    for k in path[:-1]:
        d = d[k]
    d[path[-1]] = value
    return e


RED = [
    ("HasMapFields collects", ev(8, 2, 1, post_gc=1), "C39 collects"),
    ("HasMapFields writes exc", ev(8, 2, 1, post_exc=EXC_ERR), "C39 exc"),
    ("HasMapFields true on non-map", ev(8, 2, 1, pre_map=False), "C39 result"),
    ("MapGetElements collects", ev(11, 2, 1, post_gc=1), "C39 collects"),
    ("MapGetElements ok writes exc", ev(11, 2, 1, post_exc=EXC_ERR), "C39 exc"),
    ("MapGetElements branch_only writes exc", ev(11, 2 | mapprim.BRANCH_ONLY, 0, post_exc=EXC_ERR), "C39 exc"),
    ("MapGetElements non-branch_only missing error", ev(11, 2, 0, post_exc=EXC0), "C39 class"),
    ("MapGetElements bad nargs", ev(11, 1, 1), "C39 argument count"),
    ("MapPutAssoc ok writes exc", ev(12, 3, 1, post_exc=EXC_ERR), "C39 exc"),
    ("MapPutAssoc ok non-map", ev(12, 3, 1, post_map=False), "C39 result"),
    ("MapPutAssoc fail on map", ev(12, 3, 0, pre_map=True, post_exc=EXC_ERR), "C39 result"),
    ("MapPutAssoc fail missing error", ev(12, 3, 0, pre_map=False, post_exc=EXC0), "C39 class"),
    ("MapPutAssoc even nargs", ev(12, 4, 1), "C39 argument count"),
    ("MapPutExact ok non-map", ev(13, 3, 1, post_map=False), "C39 result"),
    ("MapPutExact fail missing error", ev(13, 3, 0, pre_map=True, post_exc=EXC0), "C39 class"),
    ("MapPutExact bad rax", ev(13, 3, 2), "C39 result"),
]


def main():
    bad = []
    ok_events = [
        ev(8, 2, 1, pre_map=True),
        ev(8, 2, 0, pre_map=False),
        ev(11, 2, 1),
        ev(11, 2 | mapprim.BRANCH_ONLY, 0),
        ev(11, 2, 0, post_exc=EXC_ERR),
        ev(12, 3, 1, post_gc=1),
        ev(12, 3, 0, pre_map=False, post_exc=EXC_ERR),
        ev(13, 3, 1, post_gc=1),
        ev(13, 3, 0, pre_map=True, post_exc=EXC_ERR),
    ]
    st, f = run(*ok_events)
    want = {
        "c39-has-map-fields": 2,
        "c39-map-get-ok": 1,
        "c39-map-get-branch-fail": 1,
        "c39-map-get-exc-fail": 1,
        "c39-map-put-assoc": 2,
        "c39-map-put-exact": 2,
    }
    if f or st != want:
        bad.append("valid answers failed: %s %s" % (st, f))
    for name, e, clause in RED:
        f = run(e)[1]
        if clause not in f:
            bad.append("%s: got %s, expected %s" % (name, f, clause))
    st, f = run(changed(ev(12, 3, 1), ("pre", "map_prim"), None))
    if f or not st.get("c39-undecided"):
        bad.append("missing snapshot not undecided: %s %s" % (st, f))
    # Verify HDR_MAP (0x0B << 2 = 0x2C) header decoding.
    import struct
    hdr_map = struct.pack("<Q", mapprim.HDR_MAP | (3 << 8))
    hdr_tup = struct.pack("<Q", 0 | (3 << 8))
    if mapprim.is_map_word(0x1002, lambda a, n: hdr_map if a == 0x1000 and n == 8 else None) is not True:
        bad.append("is_map_word rejected HDR_MAP")
    if mapprim.is_map_word(0x1002, lambda a, n: hdr_tup if a == 0x1000 and n == 8 else None) is not False:
        bad.append("is_map_word accepted tuple header")
    if mapprim.is_map_word(0x0B, lambda a, n: hdr_map) is not False:
        bad.append("is_map_word accepted immediate atom")
    if mapprim.is_map_word(0x1002, lambda a, n: None) is not None:
        bad.append("is_map_word did not return None on unreadable header")
    if bad:
        sys.exit("test_c39_check: " + "; ".join(bad))
    print("test_c39_check: valid answers pass, %d altered ones are red" % len(RED))


if __name__ == "__main__":
    main()
