"""C38 negative control (R-RT-ROW-DATA, bs_match): `bsmatch.check_thunk` and `bsmatch.check_prim`
pass clean events and turn red on altered copies (CTX_EXC write, pending_exit change, bad return,
offset drift on failure, collection on non-collecting row). No gdb:
`python3 tools/machev-probe/test_c38_check.py` (run.sh runs it first)."""
import collections, copy, os, struct, sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import bsmatch  # noqa: E402

EXC0 = {"class": 0, "reason": 0, "trace": 0}
EXC1 = {"class": 2, "reason": 0x100B, "trace": 0}
MS0 = {"bin": 0x2002, "base": 0x3000, "offset": 8, "end": 64}
MS1 = {"bin": 0x2002, "base": 0x3000, "offset": 16, "end": 64}


def start_ev(rax=bsmatch.ATOM_TRUE, ms_post=MS0, gc_post=0, exc_post=EXC0, pe_post="00"):
    return {
        "callee": "rt.BsStartMatch",
        "pre": {"bs": {"exc": dict(EXC0), "ms": dict(MS0), "gc": 0, "pending_exit": "00"}},
        "post": {"regs": {"rax": rax}, "bs": {"exc": dict(exc_post), "ms": dict(ms_post), "gc": gc_post, "pending_exit": pe_post}},
    }


def match_ev(rax=0x4B, ms_post=MS1, gc_post=0, exc_post=EXC0, pe_post="00"):
    return {
        "callee": "rt.BsMatch",
        "pre": {"bs": {"exc": dict(EXC0), "ms": dict(MS0), "gc": 0, "pending_exit": "00"}},
        "post": {"regs": {"rax": rax}, "bs": {"exc": dict(exc_post), "ms": dict(ms_post), "gc": gc_post, "pending_exit": pe_post}},
    }


def prim_ev(op, nargs=1, rax=1, gc_post=0, exc_post=EXC0, pe_post="00"):
    return {
        "callee": "rt.Prim",
        "pre": {"bs_prim": {"op": op, "nargs": nargs, "exc": dict(EXC0), "gc": 0, "pending_exit": "00"}},
        "post": {"regs": {"rax": rax}, "bs_prim": {"exc": dict(exc_post), "gc": gc_post, "pending_exit": pe_post}},
    }


def run_thunk(*events):
    stats, fails = collections.Counter(), []
    for e in events:
        bsmatch.check_thunk(e, stats, lambda cl, msg: fails.append(cl))
    return {k: v for (_, k), v in stats.items()}, sorted(set(fails))


def run_prim(*events):
    stats, fails = collections.Counter(), []
    for e in events:
        bsmatch.check_prim(e, stats, lambda cl, msg: fails.append(cl))
    return {k: v for (_, k), v in stats.items()}, sorted(set(fails))


def main():
    bad = []
    # read_ms round-trip
    raw = struct.pack("<QQQQ", 0x2002, 0x3000, 8, 64)
    got = bsmatch.read_ms(0x100, lambda a, n: raw if a == 0x100 and n == 32 else None)
    if got != MS0:
        bad.append("read_ms mismatch: %s" % got)
    if bsmatch.read_ms(0x100, lambda a, n: raw[:16]) is not None:
        bad.append("read_ms accepted truncated buffer")

    # Happy paths
    st, f = run_thunk(
        start_ev(bsmatch.ATOM_TRUE),
        start_ev(bsmatch.ATOM_FALSE),
        match_ev(0x4B, MS1, gc_post=1),
        match_ev(bsmatch.THE_NON_VALUE, MS0),
    )
    want = {
        "c38-start": 2, "c38-start-ok": 1, "c38-start-fail": 1,
        "c38-match": 2, "c38-match-ok": 1, "c38-match-fail": 1, "c38-match-collected": 1,
    }
    if f or st != want:
        bad.append("thunk happy path: %s %s" % (st, f))

    # Negative controls: thunks
    THUNK_RED = [
        ("BsStartMatch bad rax", start_ev(rax=1), "C38 result"),
        ("BsStartMatch collects", start_ev(gc_post=1), "C38 collects"),
        ("BsStartMatch writes exc", start_ev(exc_post=EXC1), "C38 exc"),
        ("BsStartMatch changes pending_exit", start_ev(pe_post="01"), "C38 pending_exit"),
        ("BsStartMatch offset > end", start_ev(ms_post={"bin": 1, "base": 2, "offset": 65, "end": 64}), "C38 ms"),
        ("BsMatch fail writes exc", match_ev(rax=bsmatch.THE_NON_VALUE, ms_post=MS0, exc_post=EXC1), "C38 exc"),
        ("BsMatch fail changes pending_exit", match_ev(rax=bsmatch.THE_NON_VALUE, ms_post=MS0, pe_post="01"), "C38 pending_exit"),
        ("BsMatch fail moves offset", match_ev(rax=bsmatch.THE_NON_VALUE, ms_post=MS1), "C38 ms"),
        ("BsMatch ok offset > end", match_ev(rax=0x4B, ms_post={"bin": 1, "base": 2, "offset": 65, "end": 64}), "C38 ms"),
    ]
    for name, ev, cl in THUNK_RED:
        _, f = run_thunk(ev)
        if cl not in f:
            bad.append("%s: expected %s, got %s" % (name, cl, f))

    # Happy paths: prims
    pst, pf = run_prim(
        prim_ev(35, 1, 1),
        prim_ev(37, 2, 1),
        prim_ev(38, 1, 1, gc_post=1),
        prim_ev(41, 1, 0),
        prim_ev(42, 1, 1),
        prim_ev(44, 1, 0),
        prim_ev(45, 2, 1),
        prim_ev(46, 2 | bsmatch.BRANCH_ONLY, 0),
    )
    if pf or pst.get("c38-prim-35-ok") != 1 or pst.get("c38-prim-38-collected") != 1 or pst.get("c38-prim-46-fail") != 1:
        bad.append("prim happy path: %s %s" % (pst, pf))

    # Negative controls: prims
    PRIM_RED = [
        ("query 41 writes exc", prim_ev(41, 1, 0, exc_post=EXC1), "C38 exc"),
        ("query 42 collects", prim_ev(42, 1, 1, gc_post=1), "C38 collects"),
        ("query 44 bad rax", prim_ev(44, 1, 2), "C38 result"),
        ("branch-only 46 writes exc on fail", prim_ev(46, 2 | bsmatch.BRANCH_ONLY, 0, exc_post=EXC1), "C38 exc"),
        ("prim 35 changes pending_exit", prim_ev(35, 1, 1, pe_post="01"), "C38 pending_exit"),
    ]
    for name, ev, cl in PRIM_RED:
        _, f = run_prim(ev)
        if cl not in f:
            bad.append("%s: expected %s, got %s" % (name, cl, f))

    if bad:
        for line in bad:
            print("FAIL:", line)
        sys.exit(1)
    print("test_c38_check.py: ok (%d thunk + %d prim negative controls)" % (len(THUNK_RED), len(PRIM_RED)))


if __name__ == "__main__":
    main()
