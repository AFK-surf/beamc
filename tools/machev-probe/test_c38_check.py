"""C38 negative control (map primitives in ADMITTED_PRIMS): `mapprim.check` passes
valid HasMapFields/MapGetElements/MapPutAssoc/MapPutExact traces and fails on altered ones.
No gdb: `python3 tools/machev-probe/test_c38_check.py`."""
import collections, copy, os, sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import mapprim  # noqa: E402

MAP_BOX = 0x5002
imm = lambda w: [w, None]


def mk(op, nargs, rax, pre_cls=0, post_cls=0, pre_gc=0, post_gc=0, x0=None):
    at = {"class": pre_cls, "x0": imm(MAP_BOX if x0 is None else x0)}
    after = {"class": post_cls, "x0": imm(MAP_BOX if x0 is None else x0), "gc": post_gc}
    return {
        "callee": "rt.Prim",
        "pre": {"prim": {"op": op, "nargs": nargs, "gc": pre_gc, "at": at}},
        "post": {"regs": {"rax": rax}, "prim": after},
    }


def run(*events):
    stats, fails = collections.Counter(), []
    for e in events:
        mapprim.check(e, stats, lambda cl, msg: fails.append(cl))
    return {k: v for (_, k), v in stats.items()}, sorted(set(fails))


def main():
    bad = []
    ok_events = [
        mk(8, 2, 1),
        mk(8, 2, 0),
        mk(11, 2 | mapprim.BRANCH_ONLY, 1),
        mk(11, 2 | mapprim.BRANCH_ONLY, 0),
        mk(11, 2, 0, post_cls=2),
        mk(12, 3, 1, post_gc=1),
        mk(12, 3, 0, post_cls=2),
        mk(13, 3, 1),
        mk(13, 3, 0, post_cls=2),
    ]
    st, f = run(*ok_events)
    if f:
        bad.append("valid events failed: %s" % f)
    want = {
        "c38-has-fields": 2,
        "c38-get-elements": 3,
        "c38-get-miss-branch": 1,
        "c38-get-miss-exc": 1,
        "c38-put-assoc": 2,
        "c38-put-exact": 2,
        "c38-put-err": 2,
        "c38-collected": 1,
    }
    if st != want:
        bad.append("stats mismatch: got %s, want %s" % (st, want))

    reds = [
        ("HasMapFields bad rax", mk(8, 2, 2), "C38 result"),
        ("HasMapFields collected", mk(8, 2, 1, post_gc=1), "C38 collects"),
        ("HasMapFields changed class", mk(8, 2, 1, post_cls=2), "C38 exception"),
        ("HasMapFields 0 args", mk(8, 0, 1), "C38 argument count"),
        ("MapGetElements 1 arg", mk(11, 1, 1), "C38 argument count"),
        ("MapGetElements branch miss raised", mk(11, 2 | mapprim.BRANCH_ONLY, 0, post_cls=2), "C38 exception"),
        ("MapGetElements exc miss no class", mk(11, 2, 0, post_cls=0), "C38 class"),
        ("MapGetElements collected", mk(11, 2, 1, post_gc=1), "C38 collects"),
        ("MapPutAssoc even args", mk(12, 2, 1), "C38 argument count"),
        ("MapPutAssoc non-boxed x0", mk(12, 3, 1, x0=0x2F), "C38 result type"),
        ("MapPutAssoc err no class", mk(12, 3, 0, post_cls=0), "C38 class"),
        ("MapPutExact bad rax", mk(13, 3, 3), "C38 result"),
        ("MapPutExact err wrong class", mk(13, 3, 0, post_cls=3), "C38 class"),
    ]
    for name, ev, clause in reds:
        got = run(ev)[1]
        if clause not in got:
            bad.append("%s: got %s, want %s" % (name, got, clause))

    st_u, f_u = run({"callee": "rt.Prim", "pre": {"prim": None}, "post": None})
    if f_u or not st_u.get("c38-undecided"):
        bad.append("undecided event mishandled: %s %s" % (st_u, f_u))

    if bad:
        sys.exit("test_c38_check: " + "; ".join(bad))
    print("test_c38_check: valid map events pass, %d altered ones are red" % len(reds))


if __name__ == "__main__":
    main()
