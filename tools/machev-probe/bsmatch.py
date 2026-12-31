"""C38 (R-RT-ROW-DATA, Front C bs_match): differential probe for `beamrt_bs_start_match_thunk`
(`rt.BsStartMatch`), `beamrt_bs_match_thunk` (`rt.BsMatch`), and the 8 `OP_BS_*` opcodes reached
through `beamrt_prim_thunk` (`rt.Prim`): 35, 37, 38, 41, 42, 44, 45, 46. No gdb: memory comes
from `rd`."""
import struct

ATOM_FALSE = 0x0B        # (abi::ATOM_FALSE << 6) | 0x0B
ATOM_TRUE = 0x4B         # (abi::ATOM_TRUE << 6) | 0x0B
THE_NON_VALUE = 0x13     # abi::TERM_THE_NON_VALUE
BRANCH_ONLY = 1 << 32    # abi_names PRIM_BRANCH_ONLY

# Tag and boxed sub-binary / match-context layout (abi.rs, abi_names/term_layout.rs).
TAG_PRIMARY_BOXED = 0x2
TAG_SMALL_MASK = 0xF
TAG_SMALL = 0xF
SMALL_SHIFT = 4
HDR_REFC_BIN = 0x08 << 2
HDR_HEAP_BIN = 0x09 << 2
HDR_SUB_BIN = 0x0A << 2
MATCH_CTX_FLAG = 1 << 62
SUB_BIN_BYTES = 32       # [hdr, size, offset|flag, orig]

# Exact 8 OP_BS_* primitive codes used by the 52 bs_match functions (Front C 15:58Z).
BS_START_MATCH = 35
BS_SET_POSITION = 37
BS_GET_TAIL = 38
BS_ENSURE_AT_LEAST = 41
BS_ENSURE_EXACTLY = 42
BS_EQUAL = 44
BS_GET = 45
BS_SKIP = 46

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


def as_small(w):
    """Decode a signed 60-bit small integer Eterm, or None if not a small int."""
    if w is None or (w & TAG_SMALL_MASK) != TAG_SMALL:
        return None
    v = w >> SMALL_SHIFT
    if v & (1 << 59):
        v -= 1 << 60
    return v


def read_sub_bin(w, rd):
    """Read a boxed `HDR_SUB_BIN` (`[hdr, size, offset|MATCH_CTX_FLAG, orig]`), or None."""
    if w is None or (w & 3) != TAG_PRIMARY_BOXED:
        return None
    raw = rd(w - TAG_PRIMARY_BOXED, SUB_BIN_BYTES)
    if raw is None or len(raw) != SUB_BIN_BYTES:
        return None
    hdr, size, offset_raw, orig = struct.unpack("<QQQQ", raw)
    if (hdr & 0x3F) != HDR_SUB_BIN:
        return None
    return {
        "size": size,
        "offset": offset_raw & ~MATCH_CTX_FLAG,
        "is_match_ctx": (offset_raw & MATCH_CTX_FLAG) != 0,
        "orig": orig,
    }


def is_bitstring_word(w, rd):
    """True when `w` is a boxed heap/refc/sub binary, False when not, None when unreadable."""
    if w is None or w == 0:
        return None
    if (w & 3) != TAG_PRIMARY_BOXED:
        return False
    raw = rd(w - TAG_PRIMARY_BOXED, 8)
    if raw is None or len(raw) != 8:
        return None
    hdr = struct.unpack("<Q", raw)[0]
    return (hdr & 0x3F) in (HDR_REFC_BIN, HDR_HEAP_BIN, HDR_SUB_BIN)


def prim_side(ctx_hex, off, rd, gc, pending_exit=None, mc_word=None):
    """Snapshot for `rt.Prim` `OP_BS_*` entry or return (including `x0`, `x1`, `SUB_BIN_*`)."""
    ctx = bytes.fromhex(ctx_hex)
    at = lambda f: struct.unpack_from("<Q", ctx, off[f])[0]
    x0 = at("x0")
    x1 = at("x1")
    target = x0 if mc_word is None else mc_word
    x0_sub = read_sub_bin(x0, rd)
    mc = x0_sub if target == x0 else read_sub_bin(target, rd)
    return {
        "exc": read_exc(ctx_hex, off),
        "gc": gc,
        "pending_exit": pending_exit,
        "x0": x0,
        "x1": x1,
        "x0_is_bitstring": is_bitstring_word(x0, rd),
        "x0_sub": x0_sub,
        "mc": mc,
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

    # Semantic consistency against Spec/FullPrim.lean:923-999 using x0/x1 and SUB_BIN_OFFSET/SIZE.
    no_gc = q["gc"] == p["gc"]
    mc0, mc1 = p.get("mc"), q.get("mc")
    x0_sub1 = q.get("x0_sub")
    if op == BS_START_MATCH:
        if rax == 1:
            if q["exc"] != p["exc"]:
                fail("C38 exc", "OP_BS 35 (BsStartMatch) ok wrote CTX_EXC")
            if x0_sub1 is None or not x0_sub1["is_match_ctx"]:
                fail("C38 sem", "OP_BS 35 (BsStartMatch) ok did not return a match context")
            elif no_gc and mc0 is not None and mc0["is_match_ctx"]:
                if q.get("x0") != p.get("x0") or x0_sub1["offset"] != mc0["offset"] or x0_sub1["size"] != mc0["size"]:
                    fail("C38 sem", "OP_BS 35 (BsStartMatch) resume altered existing match context")
        elif p.get("x0_is_bitstring") is True:
            fail("C38 sem", "OP_BS 35 (BsStartMatch) failed on a bitstring")
        return

    if op == BS_SET_POSITION:
        if rax == 1:
            if q["exc"] != p["exc"]:
                fail("C38 exc", "OP_BS 37 (BsSetPosition) ok wrote CTX_EXC")
            if no_gc and mc0 is not None and mc1 is not None:
                end0 = mc0["offset"] + mc0["size"]
                end1 = mc1["offset"] + mc1["size"]
                pos = as_small(p.get("x1"))
                if not mc1["is_match_ctx"] or end1 != end0:
                    fail("C38 sem", "OP_BS 37 (BsSetPosition) broke match context bounds (%s -> %s)" % (mc0, mc1))
                elif pos is not None and pos >= 0 and mc1["offset"] != min(pos, end0):
                    fail("C38 sem", "OP_BS 37 (BsSetPosition) offset %d != min(%d, %d)" % (mc1["offset"], pos, end0))
        return

    if op == BS_GET_TAIL:
        if rax == 1:
            if q["exc"] != p["exc"]:
                fail("C38 exc", "OP_BS 38 (BsGetTail) ok wrote CTX_EXC")
            if q.get("x0_is_bitstring") is False:
                fail("C38 sem", "OP_BS 38 (BsGetTail) ok returned non-bitstring x0=%#x" % (q.get("x0") or 0))
            if no_gc and mc0 is not None and mc1 is not None:
                if mc1["offset"] != mc0["offset"] or mc1["size"] != mc0["size"]:
                    fail("C38 sem", "OP_BS 38 (BsGetTail) mutated match context (%s -> %s)" % (mc0, mc1))
                if x0_sub1 is not None:
                    if x0_sub1["is_match_ctx"]:
                        fail("C38 sem", "OP_BS 38 (BsGetTail) returned term with MATCH_CTX_FLAG set")
                    if x0_sub1["size"] != mc0["size"]:
                        fail("C38 sem", "OP_BS 38 (BsGetTail) tail size %d != remaining %d" % (x0_sub1["size"], mc0["size"]))
        return

    if op in (BS_ENSURE_AT_LEAST, BS_ENSURE_EXACTLY):
        if no_gc and mc0 is not None and mc1 is not None:
            if not mc1["is_match_ctx"] or mc1["offset"] != mc0["offset"] or mc1["size"] != mc0["size"]:
                fail("C38 sem", "OP_BS %d (%s) mutated match context (%s -> %s)" % (op, BS_NAMES[op], mc0, mc1))
        return

    if op == BS_EQUAL:
        if no_gc and mc0 is not None and mc1 is not None:
            if rax == 0:
                if mc1["offset"] != mc0["offset"] or mc1["size"] != mc0["size"]:
                    fail("C38 sem", "OP_BS 44 (BsEqual) fail mutated match context (%s -> %s)" % (mc0, mc1))
            elif (
                not mc1["is_match_ctx"]
                or mc1["offset"] + mc1["size"] != mc0["offset"] + mc0["size"]
                or mc1["offset"] < mc0["offset"]
            ):
                fail("C38 sem", "OP_BS 44 (BsEqual) ok broke match context bounds (%s -> %s)" % (mc0, mc1))
        return

    if op in (BS_GET, BS_SKIP):
        if no_gc and mc0 is not None and mc1 is not None:
            if rax == 0:
                if mc1["offset"] != mc0["offset"] or mc1["size"] != mc0["size"]:
                    fail("C38 sem", "OP_BS %d (%s) fail mutated match context (%s -> %s)" % (op, BS_NAMES[op], mc0, mc1))
            elif (
                not mc1["is_match_ctx"]
                or mc1["offset"] + mc1["size"] != mc0["offset"] + mc0["size"]
                or mc1["offset"] < mc0["offset"]
            ):
                fail("C38 sem", "OP_BS %d (%s) ok broke match context bounds (%s -> %s)" % (op, BS_NAMES[op], mc0, mc1))
            elif op == BS_SKIP and (p["nargs"] & 0xFFFFFFFF) >= 2:
                sz = as_small(p.get("x1"))
                if sz is not None and sz > 0 and mc1["offset"] <= mc0["offset"]:
                    fail("C38 sem", "OP_BS 46 (BsSkip) ok with size %d did not advance offset (%d -> %d)" % (sz, mc0["offset"], mc1["offset"]))
