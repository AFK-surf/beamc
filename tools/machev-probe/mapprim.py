"""C39 (U-RT-EXC-PRIMS): `RowSem.prim`, the four P3 map primitives reached through
`beamrt_prim_thunk(ctx, desc, nargs)`:
  - `HasMapFields`   = 8  (query, non-collecting)
  - `MapGetElements` = 11 (xregs, non-collecting, honors `PRIM_BRANCH_ONLY` bit 32)
  - `MapPutAssoc`    = 12 (xregs, may collect)
  - `MapPutExact`    = 13 (xregs, may collect)
No gdb: memory comes from `rd`."""
import struct

HAS_MAP_FIELDS = 8
MAP_GET_ELEMENTS = 11
MAP_PUT_ASSOC = 12
MAP_PUT_EXACT = 13

MAP_NAMES = {
    HAS_MAP_FIELDS: "HasMapFields",
    MAP_GET_ELEMENTS: "MapGetElements",
    MAP_PUT_ASSOC: "MapPutAssoc",
    MAP_PUT_EXACT: "MapPutExact",
}
MAP_OPS = frozenset(MAP_NAMES)
BRANCH_ONLY = 1 << 32
EXC_ERROR = 2


def read_exc(ctx_hex, off):
    """Extract exception words from serialized ProcessCtx hex."""
    ctx = bytes.fromhex(ctx_hex)
    at = lambda f: struct.unpack_from("<Q", ctx, off[f])[0]
    return {"class": at("excClass"), "reason": at("excReason"), "trace": at("excTrace")}


HDR_MAP = 0x0B << 2  # abi.rs: pub const HDR_MAP: u64 = 0x0B << 2 (0x2C)


def is_map_word(w, rd):
    """True when `w` is a boxed map term (`primary = 2`, header subtag == `abi::HDR_MAP`)."""
    if w & 3 != 2:
        return None if w == 0 else False
    raw = rd(w - 2, 8)
    if raw is None or len(raw) != 8:
        return None
    hdr = struct.unpack("<Q", raw)[0]
    return (hdr & 0x3F) == HDR_MAP


def side(ctx_hex, off, rd, gc):
    """Snapshot for a P3 map primitive call entry or return."""
    ctx = bytes.fromhex(ctx_hex)
    at = lambda f: struct.unpack_from("<Q", ctx, off[f])[0]
    x0 = at("x0")
    x1 = at("x1")
    return {
        "exc": read_exc(ctx_hex, off),
        "x0": x0,
        "x1": x1,
        "x0_is_map": is_map_word(x0, rd),
        "gc": gc,
    }


def _reason_tag_name(w, rd, atoms):
    """If `w` is a 2-tuple `{TagAtom, _}`, return the atom name; else None."""
    if w & 3 != 2 or not atoms:
        return None
    raw = rd(w - 2, 8)
    if raw is None or len(raw) != 8:
        return None
    hdr = struct.unpack("<Q", raw)[0]
    if (hdr & 0x3F) != 0 or (hdr >> 6) != 2:
        return None
    e0 = rd(w + 6, 8)
    if e0 is None or len(e0) != 8:
        return None
    tw = struct.unpack("<Q", e0)[0]
    if (tw & 0x3F) != 0x0B:
        return None
    idx = tw >> 6
    return atoms[idx] if idx < len(atoms) else None


def check(e, atoms, stats, fail):
    """Check one call of `rt.Prim` whose opcode is in `MAP_OPS` (8/11/12/13)."""
    c = e["callee"]
    pre = e["pre"].get("map_prim")
    post_ev = e.get("post")
    post = (post_ev or {}).get("map_prim")
    if pre is None or post_ev is None or post is None:
        stats[(c, "c39-undecided")] += 1
        return

    op = pre["op"]
    raw_nargs = pre["nargs"]
    nargs = raw_nargs & 0xFFFFFFFF
    branch_only = bool(raw_nargs & BRANCH_ONLY)
    rax = post_ev["regs"]["rax"]
    name = MAP_NAMES.get(op, str(op))

    if rax not in (0, 1):
        fail("C39 result", "%s returned %#x (expected 0 or 1)" % (name, rax))
        return

    if op == HAS_MAP_FIELDS:
        stats[(c, "c39-has-map-fields")] += 1
        if post["gc"] != pre["gc"]:
            fail("C39 collects", "HasMapFields collected (%d -> %d)" % (pre["gc"], post["gc"]))
        if post["exc"] != pre["exc"]:
            fail("C39 exc", "HasMapFields wrote CTX_EXC: %s -> %s" % (pre["exc"], post["exc"]))
        if pre["x0_is_map"] is False and rax != 0:
            fail("C39 result", "HasMapFields returned 1 on non-map x0=%#x" % pre["x0"])
        return

    if op == MAP_GET_ELEMENTS:
        if nargs < 2:
            fail("C39 argument count", "MapGetElements nargs=%d < 2" % nargs)
        if post["gc"] != pre["gc"]:
            fail("C39 collects", "MapGetElements collected (%d -> %d)" % (pre["gc"], post["gc"]))
        if rax == 1:
            stats[(c, "c39-map-get-ok")] += 1
            if post["exc"] != pre["exc"]:
                fail("C39 exc", "MapGetElements ok wrote CTX_EXC: %s -> %s" % (pre["exc"], post["exc"]))
        elif branch_only:
            stats[(c, "c39-map-get-branch-fail")] += 1
            if post["exc"] != pre["exc"]:
                fail("C39 exc", "MapGetElements branch_only fail wrote CTX_EXC: %s -> %s" % (pre["exc"], post["exc"]))
        else:
            stats[(c, "c39-map-get-exc-fail")] += 1
            if post["exc"]["class"] != EXC_ERROR:
                fail("C39 class", "MapGetElements fail excClass=%d (expected %d)" % (post["exc"]["class"], EXC_ERROR))
        return

    if op in (MAP_PUT_ASSOC, MAP_PUT_EXACT):
        if nargs < 3 or (nargs % 2) != 1:
            fail("C39 argument count", "%s nargs=%d (expected odd >= 3)" % (name, nargs))
        stat = "c39-map-put-assoc" if op == MAP_PUT_ASSOC else "c39-map-put-exact"
        stats[(c, stat)] += 1
        if rax == 1:
            if post["exc"] != pre["exc"]:
                fail("C39 exc", "%s ok wrote CTX_EXC: %s -> %s" % (name, pre["exc"], post["exc"]))
            if post["x0_is_map"] is False:
                fail("C39 result", "%s ok returned non-map x0=%#x" % (name, post["x0"]))
        else:
            if post["exc"]["class"] != EXC_ERROR:
                fail("C39 class", "%s fail excClass=%d (expected %d)" % (name, post["exc"]["class"], EXC_ERROR))
            if op == MAP_PUT_ASSOC and pre["x0_is_map"] is True:
                fail("C39 result", "MapPutAssoc failed on a valid map x0=%#x" % pre["x0"])
        return

    stats[(c, "c39-undecided")] += 1
