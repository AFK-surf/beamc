"""C38 (R-RT-ROW-DATA, Front C bs_match): differential probe for `beamrt_bs_start_match_thunk`
(`rt.BsStartMatch`), `beamrt_bs_match_thunk` (`rt.BsMatch`), and the 8 `OP_BS_*` opcodes reached
through `beamrt_prim_thunk` (`rt.Prim`): 35, 37, 38, 41, 42, 44, 45, 46. No gdb: memory comes
from `rd`."""
import struct

ATOM_FALSE = 0x0B        # (abi::ATOM_FALSE << 6) | 0x0B
ATOM_TRUE = 0x4B         # (abi::ATOM_TRUE << 6) | 0x0B
THE_NON_VALUE = 0x13     # abi::TERM_THE_NON_VALUE
BRANCH_ONLY = 1 << 32    # abi_names PRIM_BRANCH_ONLY

# Exact 8 OP_BS_* primitive codes used by the 52 bs_match functions (Front C 15:58Z).
BS_START_MATCH = 35
BS_SET_POSITION = 37
BS_GET_TAIL = 38
BS_ENSURE_AT_LEAST = 41
BS_ENSURE_EXACTLY = 42
BS_MATCH_STRING = 43
BS_EQUAL = 44
BS_GET = 45
BS_SKIP = 46

# OP_BS_* opcodes that mutate a match_ctx in place via `mc_set` (crates/beamrt/src/prim.rs:541),
# updating only SUB_BIN_SIZE (word 1, p+8) and the low 62 bits of SUB_BIN_OFFSET (word 2, p+16).
BS_MUTATE_OPS = frozenset((BS_SET_POSITION, BS_MATCH_STRING, BS_EQUAL, BS_GET, BS_SKIP))

BS_NAMES = {
    BS_START_MATCH: "BsStartMatch",
    BS_SET_POSITION: "BsSetPosition",
    BS_GET_TAIL: "BsGetTail",
    BS_ENSURE_AT_LEAST: "BsEnsureAtLeast",
    BS_ENSURE_EXACTLY: "BsEnsureExactly",
    BS_EQUAL: "BsEqual",
    BS_GET: "BsGet",
    BS_SKIP: "BsSkip",
}
BS_OPS = frozenset(BS_NAMES)
BS_QUERY_OPS = frozenset((BS_ENSURE_AT_LEAST, BS_ENSURE_EXACTLY, BS_EQUAL))
BS_NO_RET_OPS = frozenset((BS_SET_POSITION, BS_SKIP))

MS_BYTES = 32  # sizeof(BsMatchState): bin@0, base@8, offset@16, end@24


def read_ms(addr, rd):
    """Read `BsMatchState` at `addr` (32 bytes), None when unreadable."""
    if not addr:
        return None
    raw = rd(addr, MS_BYTES)
    if raw is None or len(raw) != MS_BYTES:
        return None
    bin_w, base, offset, end = struct.unpack("<QQQQ", raw)
    return {"bin": bin_w, "base": base, "offset": offset, "end": end}


def read_exc(ctx_hex, off):
    """Extract exception words from serialized ProcessCtx hex."""
    ctx = bytes.fromhex(ctx_hex)
    at = lambda f: struct.unpack_from("<Q", ctx, off[f])[0]
    return {"class": at("excClass"), "reason": at("excReason"), "trace": at("excTrace")}


def thunk_side(ctx_hex, off, ms_addr, rd, gc, pending_exit=None):
    """Snapshot for `rt.BsStartMatch` / `rt.BsMatch` entry or return."""
    return {
        "exc": read_exc(ctx_hex, off),
        "ms": read_ms(ms_addr, rd),
        "gc": gc,
        "pending_exit": pending_exit,
    }


def prim_side(ctx_hex, off, gc, pending_exit=None):
    """Snapshot for `rt.Prim` `OP_BS_*` entry or return."""
    return {
        "exc": read_exc(ctx_hex, off),
        "gc": gc,
        "pending_exit": pending_exit,
    }


def check_thunk(e, stats, fail):
    """Check one call of `beamrt_bs_start_match_thunk` (`rt.BsStartMatch`) or
    `beamrt_bs_match_thunk` (`rt.BsMatch`)."""
    c = e["callee"]
    pre_bs = e["pre"].get("bs")
    post_ev = e.get("post")
    post_bs = (post_ev or {}).get("bs")
    if pre_bs is None or post_ev is None or post_bs is None:
        stats[(c, "c38-undecided")] += 1
        return

    rax = post_ev["regs"]["rax"]
    # Neither thunk may write CTX_EXC (excClass / excReason / excTrace) on success or failure.
    if post_bs["exc"] != pre_bs["exc"]:
        fail("C38 exc", "%s wrote CTX_EXC: %s -> %s" % (c, pre_bs["exc"], post_bs["exc"]))
    # Neither thunk may consume or set pending_exit (when layout provides it).
    if pre_bs.get("pending_exit") is not None and post_bs.get("pending_exit") is not None:
        if post_bs["pending_exit"] != pre_bs["pending_exit"]:
            fail("C38 pending_exit", "%s changed pending_exit: %s -> %s" % (c, pre_bs["pending_exit"], post_bs["pending_exit"]))
    else:
        stats[(c, "c38-exit-unchecked")] += 1

    if c == "rt.BsStartMatch":
        stats[(c, "c38-start")] += 1
        if post_bs["gc"] != pre_bs["gc"]:
            fail("C38 collects", "rt.BsStartMatch collected (%d -> %d)" % (pre_bs["gc"], post_bs["gc"]))
        if rax == ATOM_TRUE:
            stats[(c, "c38-start-ok")] += 1
            ms = post_bs.get("ms")
            if ms is None:
                stats[(c, "c38-undecided")] += 1
            elif ms["offset"] > ms["end"]:
                fail("C38 ms", "rt.BsStartMatch offset %d > end %d" % (ms["offset"], ms["end"]))
        elif rax == ATOM_FALSE:
            stats[(c, "c38-start-fail")] += 1
        else:
            fail("C38 result", "rt.BsStartMatch returned %#x (expected TRUE %#x or FALSE %#x)" % (rax, ATOM_TRUE, ATOM_FALSE))
        return

    # rt.BsMatch: returns extracted term or THE_NON_VALUE (0x13) on failure.
    stats[(c, "c38-match")] += 1
    if post_bs["gc"] != pre_bs["gc"]:
        stats[(c, "c38-match-collected")] += 1
    ms0, ms1 = pre_bs.get("ms"), post_bs.get("ms")
    if rax == THE_NON_VALUE:
        stats[(c, "c38-match-fail")] += 1
        if ms0 is not None and ms1 is not None and ms1["offset"] != ms0["offset"]:
            fail("C38 ms", "rt.BsMatch failed (THE_NON_VALUE) yet offset changed %d -> %d" % (ms0["offset"], ms1["offset"]))
    else:
        stats[(c, "c38-match-ok")] += 1
        if ms1 is not None and ms1["offset"] > ms1["end"]:
            fail("C38 ms", "rt.BsMatch offset %d > end %d" % (ms1["offset"], ms1["end"]))


def check_prim(e, stats, fail):
    """Check one call of `beamrt_prim_thunk` (`rt.Prim`) for an `OP_BS_*` opcode in `BS_OPS`."""
    c = e["callee"]
    p = e["pre"].get("bs_prim")
    post_ev = e.get("post")
    q = (post_ev or {}).get("bs_prim")
    if p is None or post_ev is None or q is None:
        stats[(c, "c38-undecided")] += 1
        return
    op = p["op"]
    if op not in BS_OPS:
        fail("C38 op", "unexpected OP_BS opcode %d" % op)
        return
    rax = post_ev["regs"]["rax"]
    branch_only = (p["nargs"] & BRANCH_ONLY) != 0
    tag = "c38-prim-%d" % op
    stats[(c, tag)] += 1
    if q["gc"] != p["gc"]:
        stats[(c, tag + "-collected")] += 1
    if rax not in (0, 1):
        fail("C38 result", "OP_BS %d (%s) returned %#x (expected 0 or 1)" % (op, BS_NAMES[op], rax))
    if p.get("pending_exit") is not None and q.get("pending_exit") is not None:
        if q["pending_exit"] != p["pending_exit"]:
            fail("C38 pending_exit", "OP_BS %d (%s) changed pending_exit" % (op, BS_NAMES[op]))
    if op in BS_QUERY_OPS:
        if q["exc"] != p["exc"]:
            fail("C38 exc", "query OP_BS %d (%s) wrote CTX_EXC: %s -> %s" % (op, BS_NAMES[op], p["exc"], q["exc"]))
        if q["gc"] != p["gc"]:
            fail("C38 collects", "query OP_BS %d (%s) collected" % (op, BS_NAMES[op]))
    if rax == 0:
        stats[(c, tag + "-fail")] += 1
        if op in (BS_START_MATCH, BS_GET, BS_SKIP) and branch_only and q["exc"] != p["exc"]:
            fail("C38 exc", "branch-only OP_BS %d (%s) wrote CTX_EXC on fail" % (op, BS_NAMES[op]))
    else:
        stats[(c, tag + "-ok")] += 1
