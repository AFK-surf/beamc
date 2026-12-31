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


def small(n):
    return ((n & ((1 << 60) - 1)) << bsmatch.SMALL_SHIFT) | bsmatch.TAG_SMALL


MC0 = {"size": 24, "offset": 8, "is_match_ctx": True, "orig": 0x4002}
MC_SET16 = {"size": 16, "offset": 16, "is_match_ctx": True, "orig": 0x4002}
TAIL24 = {"size": 24, "offset": 8, "is_match_ctx": False, "orig": 0x4002}


def prim_ev(
    op, nargs=1, rax=1, gc_post=0, exc_post=EXC0, pe_post="00",
    x0_pre=0x5002, x0_post=0x5002, x1_pre=0,
    x0_is_bs_pre=True, x0_is_bs_post=True,
    mc_pre=MC0, mc_post=MC0, x0_sub_post=MC0,
):
    return {
        "callee": "rt.Prim",
        "pre": {
            "bs_prim": {
                "op": op, "nargs": nargs, "exc": dict(EXC0), "gc": 0, "pending_exit": "00",
                "x0": x0_pre, "x1": x1_pre, "x0_is_bitstring": x0_is_bs_pre,
                "x0_sub": dict(mc_pre) if mc_pre is not None else None,
                "mc": dict(mc_pre) if mc_pre is not None else None,
            }
        },
        "post": {
            "regs": {"rax": rax},
            "bs_prim": {
                "exc": dict(exc_post), "gc": gc_post, "pending_exit": pe_post,
                "x0": x0_post, "x0_is_bitstring": x0_is_bs_post,
                "x0_sub": dict(x0_sub_post) if x0_sub_post is not None else None,
                "mc": dict(mc_post) if mc_post is not None else None,
            }
        },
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

    # read_sub_bin & as_small round-trip
    hdr_mc = bsmatch.HDR_SUB_BIN | (3 << 6)
    raw_mc = struct.pack("<QQQQ", hdr_mc, 24, 8 | bsmatch.MATCH_CTX_FLAG, 0x4002)
    got_mc = bsmatch.read_sub_bin(0x5002, lambda a, n: raw_mc if a == 0x5000 and n == 32 else None)
    if got_mc != MC0:
        bad.append("read_sub_bin mismatch: %s" % got_mc)
    if bsmatch.read_sub_bin(0x5002, lambda a, n: raw_mc[:16]) is not None:
        bad.append("read_sub_bin accepted truncated buffer")
    if bsmatch.as_small(small(16)) != 16 or bsmatch.as_small(0x4B) is not None:
        bad.append("as_small mismatch")

    # Happy paths: prims
    pst, pf = run_prim(
        prim_ev(35, 1, 1, mc_pre=None, x0_sub_post=MC0),
        prim_ev(37, 2, 1, x1_pre=small(16), mc_pre=MC0, mc_post=MC_SET16),
        prim_ev(38, 1, 1, gc_post=1, x0_post=0x6002, x0_sub_post=TAIL24, mc_post=None),
        prim_ev(38, 1, 1, x0_post=0x6002, x0_sub_post=TAIL24, mc_pre=MC0, mc_post=MC0),
        prim_ev(41, 1, 0),
        prim_ev(42, 1, 1),
        prim_ev(44, 1, 0),
        prim_ev(45, 2, 1, x0_post=0x4B, x0_sub_post=None, mc_pre=MC0, mc_post=MC_SET16),
        prim_ev(46, 2 | bsmatch.BRANCH_ONLY, 0, x1_pre=small(8), mc_pre=MC0, mc_post=MC0),
        prim_ev(46, 2, 1, x1_pre=small(8), mc_pre=MC0, mc_post=MC_SET16),
    )
    if pf or pst.get("c38-prim-35-ok") != 1 or pst.get("c38-prim-38-collected") != 1 or pst.get("c38-prim-46-fail") != 1 or pst.get("c38-prim-46-ok") != 1:
        bad.append("prim happy path: %s %s" % (pst, pf))

    # Negative controls: prims
    PRIM_RED = [
        ("query 41 writes exc", prim_ev(41, 1, 0, exc_post=EXC1), "C38 exc"),
        ("query 42 collects", prim_ev(42, 1, 1, gc_post=1), "C38 collects"),
        ("query 44 bad rax", prim_ev(44, 1, 2), "C38 result"),
        ("branch-only 46 writes exc on fail", prim_ev(46, 2 | bsmatch.BRANCH_ONLY, 0, exc_post=EXC1), "C38 exc"),
        ("prim 35 changes pending_exit", prim_ev(35, 1, 1, pe_post="01"), "C38 pending_exit"),
        ("prim 35 ok non-match-ctx", prim_ev(35, 1, 1, x0_sub_post=TAIL24), "C38 sem"),
        ("prim 35 fail on bitstring", prim_ev(35, 1, 0, x0_is_bs_pre=True), "C38 sem"),
        ("prim 37 wrong offset", prim_ev(37, 2, 1, x1_pre=small(16), mc_pre=MC0, mc_post={"size": 24, "offset": 8, "is_match_ctx": True, "orig": 0x4002}), "C38 sem"),
        ("prim 37 broke end", prim_ev(37, 2, 1, x1_pre=small(16), mc_pre=MC0, mc_post={"size": 20, "offset": 16, "is_match_ctx": True, "orig": 0x4002}), "C38 sem"),
        ("prim 38 mutated ctx", prim_ev(38, 1, 1, x0_post=0x6002, x0_sub_post=TAIL24, mc_pre=MC0, mc_post=MC_SET16), "C38 sem"),
        ("prim 38 tail wrong size", prim_ev(38, 1, 1, x0_post=0x6002, x0_sub_post={"size": 16, "offset": 8, "is_match_ctx": False, "orig": 0x4002}, mc_pre=MC0, mc_post=MC0), "C38 sem"),
        ("prim 38 tail has match_ctx flag", prim_ev(38, 1, 1, x0_post=0x6002, x0_sub_post=MC0, mc_pre=MC0, mc_post=MC0), "C38 sem"),
        ("prim 45 fail mutated offset", prim_ev(45, 2, 0, mc_pre=MC0, mc_post=MC_SET16), "C38 sem"),
        ("prim 45 ok broke end", prim_ev(45, 2, 1, mc_pre=MC0, mc_post={"size": 20, "offset": 16, "is_match_ctx": True, "orig": 0x4002}), "C38 sem"),
        ("prim 46 fail mutated offset", prim_ev(46, 2 | bsmatch.BRANCH_ONLY, 0, mc_pre=MC0, mc_post=MC_SET16), "C38 sem"),
        ("prim 46 ok positive size no advance", prim_ev(46, 2, 1, x1_pre=small(8), mc_pre=MC0, mc_post=MC0), "C38 sem"),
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
