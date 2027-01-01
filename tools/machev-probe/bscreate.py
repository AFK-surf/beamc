"""C40 (R-RT-ROW-DATA, P2 BsCreateBin): differential probe for `OP_BS_CREATE_BIN` (opcode 48)
reached through `beamrt_prim_thunk(ctx, desc, nargs)`.

Covers both the stack-buffered fast path (`bs_create_small_aligned`, <= 128 byte-aligned) and
the general slow path (`binary::bs_prepare`), including `SystemLimit` vs `BadArg` failure
reasons matching `proofs/BeamcProofs/Spec/FullPrim.lean` (`bsCreateBinFailure`).
No gdb: memory comes from `rd`."""
import struct

BS_CREATE_BIN = 48
EXC_ERROR = 2

TAG_PRIMARY_BOXED = 0x2
HDR_REFC_BIN = 0x08 << 2
HDR_HEAP_BIN = 0x09 << 2
HDR_SUB_BIN = 0x0A << 2
TAG_ATOM = 0x0B


def read_exc(ctx_hex, off):
    """Extract exception words from serialized ProcessCtx hex."""
    ctx = bytes.fromhex(ctx_hex)
    at = lambda f: struct.unpack_from("<Q", ctx, off[f])[0]
    return {"class": at("excClass"), "reason": at("excReason"), "trace": at("excTrace")}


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


def side(ctx_hex, off, rd, gc, pending_exit=None):
    """Snapshot for a `BsCreateBin` (opcode 48) call entry or return."""
    ctx = bytes.fromhex(ctx_hex)
    at = lambda f: struct.unpack_from("<Q", ctx, off[f])[0]
    x0 = at("x0")
    return {
        "exc": read_exc(ctx_hex, off),
        "x0": x0,
        "x0_is_bitstring": is_bitstring_word(x0, rd),
        "gc": gc,
        "pending_exit": pending_exit,
    }


def _atom_name(w, atoms):
    if w is None or not atoms or (w & 0x3F) != TAG_ATOM:
        return None
    idx = w >> 6
    return atoms[idx] if idx < len(atoms) else None


def check(e, atoms, stats, fail):
    """Check one call of `rt.Prim` whose opcode is `BS_CREATE_BIN` (48)."""
    c = e["callee"]
    pre = e["pre"].get("bs_create")
    post_ev = e.get("post")
    post = (post_ev or {}).get("bs_create")
    if pre is None or post_ev is None or post is None:
        stats[(c, "c40-undecided")] += 1
        return

    op = pre["op"]
    if op != BS_CREATE_BIN:
        fail("C40 op", "unexpected BsCreateBin opcode %d" % op)
        return

    rax = post_ev["regs"]["rax"]
    if rax not in (0, 1):
        fail("C40 result", "BsCreateBin returned %#x (expected 0 or 1)" % rax)
        return

    stats[(c, "c40-bs-create")] += 1
    if post["gc"] != pre["gc"]:
        stats[(c, "c40-bs-create-collected")] += 1

    if pre.get("pending_exit") is not None and post.get("pending_exit") is not None:
        if post["pending_exit"] != pre["pending_exit"]:
            fail("C40 pending_exit", "BsCreateBin changed pending_exit: %s -> %s"
                 % (pre["pending_exit"], post["pending_exit"]))

    if rax == 1:
        stats[(c, "c40-bs-create-ok")] += 1
        if post["exc"] != pre["exc"]:
            fail("C40 exc", "BsCreateBin ok wrote CTX_EXC: %s -> %s" % (pre["exc"], post["exc"]))
        if post["x0_is_bitstring"] is None:
            stats[(c, "c40-undecided")] += 1
        elif post["x0_is_bitstring"] is False:
            fail("C40 result", "BsCreateBin ok returned non-bitstring x0=%#x" % post["x0"])
        return

    # rax == 0: failure must be `error:system_limit` or `error:badarg` (bsCreateBinFailure).
    stats[(c, "c40-bs-create-fail")] += 1
    if post["exc"]["class"] != EXC_ERROR:
        fail("C40 class", "BsCreateBin fail excClass=%d (expected %d)"
             % (post["exc"]["class"], EXC_ERROR))
    reason = _atom_name(post["exc"]["reason"], atoms)
    if reason is None:
        stats[(c, "c40-undecided")] += 1
    elif reason == "system_limit":
        stats[(c, "c40-bs-create-fail-system-limit")] += 1
    elif reason == "badarg":
        stats[(c, "c40-bs-create-fail-badarg")] += 1
    else:
        fail("C40 reason", "BsCreateBin fail reason=%r (expected 'system_limit' or 'badarg')"
             % (reason,))
