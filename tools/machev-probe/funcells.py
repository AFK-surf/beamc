"""What C16, C17, C25 and C26 read at a call that makes or resolves a fun, as probe.py (x86-64) and aprobe.py (AArch64) read
it: terms as values, a fun's cell and its descriptor, the arguments in the x registers and `ctx.x_extra`, and the memory
a descriptor lies apart from. No gdb: the caller sets the memory readers, the layout and `where` (the symbol of an address);
`decode` (probe.py's kinds of a term, C9) may stay None."""
import struct

import frames
from termfp import fingerprint, term_reader

rd = rd64 = where = decode = LAYOUT = CTXOFF = None
DEC_LIMIT = 20000
# `ctx.x_extra` (CTX_OFF_X_EXTRA, abi.rs: the word after the x registers) and its buffer of CTX_X_EXTRA_COUNT words: the x
# registers from 16 on, as `Process::x` reads them (process.rs; MachEv `xWord` / `xExtraWord`); null until a process first
# needs them (`beamrt_ensure_x_extra`). The pin is read from the live ctx (never written again once set, XExtraSep).
CTX_BYTES = 0x68 + 8 * 16
CTX_OFF_X_EXTRA = CTX_BYTES
X_EXTRA_COUNT = 240
CTX_X_MAX_ARGS = 256
HDR = {0x00: "tuple", 0x04: "resourcebin", 0x08: "bignum", 0x0C: "bignum", 0x10: "ref", 0x14: "fun",
       0x18: "float", 0x1C: "export", 0x20: "refcbin", 0x24: "heapbin", 0x28: "subbin", 0x2C: "map",
       0x30: "nativerecord", 0x34: "extpid", 0x38: "extport", 0x3C: "extref"}  # abi.rs HDR_*


def value(w):
    """The value of term `w` as a JSON tree: ["int", n] (small or bignum), ["float", bits],
    ["atom", index], ["nil"], ["cons", h, t], ["tuple", [..]], ["other", kind] for every other node
    (binaries, maps, funs, pids, ...: an arithmetic operand of such a kind is a non-number, and
    `Prim.eval .add` raises `badarith` on any non-number whatever it holds,
    `mixedArithmetic_none_of_nonNumber`), None when truncated or unreadable. Iterative (explicit
    work stack, DEC_LIMIT nodes)."""
    word = term_reader()
    root = [None]
    work, n = [(w, root, 0)], 0
    while work:
        w, slot, i = work.pop()
        n += 1
        if n > DEC_LIMIT:
            return None
        t = w & 3
        if t == 3:
            if w & 0xF == 0xF:
                v = w if w < 1 << 63 else w - (1 << 64)
                slot[i] = ["int", v >> 4]
            elif w == 0x1B:
                slot[i] = ["nil"]
            elif w & 0x3F == 0x0B:
                slot[i] = ["atom", w >> 6]
            else:
                slot[i] = ["other", "immediate"]
            continue
        if t == 0:
            return None
        p = w - t
        if t == 1:
            hd, tl = word(p), word(p + 8)
            if hd is None or tl is None:
                return None
            node = ["cons", None, None]
            slot[i] = node
            work += [(tl, node, 2), (hd, node, 1)]
            continue
        hw = word(p)
        if hw is None:
            return None
        k = HDR.get(hw & 0x3F)
        ar = hw >> 6
        if k == "tuple":
            es = [None] * ar
            slot[i] = ["tuple", es]
            for j in range(ar - 1, -1, -1):
                e = word(p + 8 + 8 * j)
                if e is None:
                    return None
                work.append((e, es, j))
        elif k == "bignum":
            raw = rd(p + 8, 8 * ar) if ar else b""
            if raw is None:
                # Preserve the word-wise result if the bulk read failed.
                limbs = [word(p + 8 + 8 * j) for j in range(ar)]
                if any(limb is None for limb in limbs):
                    return None
                raw = struct.pack("<%dQ" % ar, *limbs)
            mag = int.from_bytes(raw, "little")
            slot[i] = ["int", -mag if hw & 0x3F == 0x0C else mag]
        elif k == "float":
            b = word(p + 8)
            if b is None:
                return None
            slot[i] = ["float", b]
        else:
            slot[i] = ["other", k or "header"]
    return root[0]


# C16 / C17: a fun term's cell (`heap::make_fun_from_x`): header `1 + nfree` with subtag
# HDR_FUN, the interned `FunEntry` pointer, the captures; the descriptor's words at the offsets
# `program.rs:209-217` asserts (code +0, module +8, name +16, arity u32 +24, num_free u32 +28,
# index u32 +32, uniq u32 +36: `FullRepr.closure` reads the index from the low half).
def fun_cell(w):
    t = w & 3
    if t != 2:
        return {"kind": "immediate" if t == 3 else "list" if t == 1 else "header-word"}
    p = w - 2
    hw = rd64(p)
    if hw is None:
        return {"kind": "unreadable"}
    sub = hw & 0x3F
    if sub == 0x1C:
        # HDR_EXPORT (`term.rs:17`, `heap.rs` `make_export`): header arity 3, the module atom, the
        # function atom, the arity as a small (FullRepr.exportFun)
        return {"kind": "export", "cell": p, "header_arity": hw >> 6, "m": rd64(p + 8),
                "f": rd64(p + 16), "arity_word": rd64(p + 24)}
    if sub != 0x14:
        return {"kind": HDR.get(sub, "header?%#x" % sub)}
    ar = hw >> 6
    e = rd64(p + 8)
    cw_ = [rd64(p + 16 + 8 * i) for i in range(max(ar - 1, 0))]
    caps = [value(w) for w in cw_]
    # ROW-REPR: each capture's node kinds (check.py judges them with fr_allows)
    caps_dec = [{"kinds": [], "truncated": True} if w is None else decode(w) for w in cw_] if decode else None
    fe = None
    if e is not None:
        raw = rd(e, 40)
        if raw is not None:
            code, module, name, arity, nfree, index, uniq = struct.unpack("<QQQIIII", raw)
            fe = {"addr": e, "code": code, "module": module, "name": name, "arity": arity,
                  "num_free": nfree, "index": index, "uniq": uniq, "code_sym": where(code) if code else None}
    return {"kind": "fun", "cell": p, "header_arity": ar, "entry": fe, "caps": caps, "caps_dec": caps_dec}


def tuple_elem(w, i, arity):
    """Word i of the boxed tuple w when w is a tuple of that arity, else None."""
    if w is None or w & 3 != 2:
        return None
    hw = rd64(w - 2)
    if hw is None or hw & 0x3F != 0x00 or hw >> 6 != arity:
        return None
    return rd64(w - 2 + 8 + 8 * i)


def fun_regions(ctx):
    """The allocations OffSeparated keeps a FunEntry apart from (R-RT-SEPARATED): `ctx` itself, the
    young block and the old block (layout.py offsets) and the process stack reservation
    `[Process.stack_lo, Process.stack_hi)`."""
    out = {"ctx": [ctx, ctx + CTX_BYTES]}
    hb = frames.heap_bounds(ctx)
    if hb is not None:
        yw = rd64(ctx + LAYOUT["young_words"])
        out["young"] = [hb[0][0], hb[0][0] + 8 * yw] if yw else list(hb[0])
        if hb[1] is not None:
            out["old"] = list(hb[1])
    if LAYOUT is not None and "stack_lo" in LAYOUT:
        lo, hi = rd64(ctx + LAYOUT["stack_lo"]), rd64(ctx + LAYOUT["stack_hi"])
        if lo is not None and hi is not None:
            out["stack"] = [lo, hi]
    return out


def x_values(ctx_hex, n, ctx_addr=None):
    ctx = bytes.fromhex(ctx_hex)
    extra = (rd64(ctx_addr + CTX_OFF_X_EXTRA) or 0) if n > 16 and ctx_addr is not None else 0
    def x(i):
        if i < 16:
            return value(struct.unpack_from("<Q", ctx, CTXOFF["x%d" % i])[0])
        if not extra:
            return None
        w = rd64(extra + 8 * (i - 16))
        return None if w is None else value(w)
    return [x(i) for i in range(n)]


# C25 (U-APPLY-MFA-XEXTRA): an ApplyMfaPacked call of packed arity past x15. RowSem.applyMfa
# (MachEv.lean `applyMfa`) reads argument j through `xWord` (j >= xRegs: `x_extra[j - 16]`) and the
# row roots `x_extra[0..arity-16)` (liveX = arity) and writes no buffer word (bufWrites false).
# The probe keeps the 240 buffer words, the terms of x0..arity-1 and a fingerprint of each rooted
# buffer word, at the call and at its return.
def xx_state(ctx_addr, arity, ctx_hex, word=None, fp_cache=None):
    xe = rd64(ctx_addr + CTX_OFF_X_EXTRA)
    raw = rd(xe, 8 * X_EXTRA_COUNT) if xe else None
    words = list(struct.unpack("<%dQ" % X_EXTRA_COUNT, raw)) if raw is not None else None
    n = max(0, min(arity, CTX_X_MAX_ARGS) - 16)
    fps = None if words is None else [fingerprint(w, word, fp_cache) if (w & 3) in (1, 2) else None for w in words[:n]]
    return {"arity": arity, "x_extra": xe, "words": words, "fp": fps,
            "x": x_values(ctx_hex, min(arity, CTX_X_MAX_ARGS), ctx_addr)}


FUN_ROWS = {"rt.MakeFun", "rt.ApplyFun", "rt.ApplyMfa"}

# The atom words of `erlang` and `apply` in the probed image (globals.json's "apply_atoms"), None when it has not both:
# only a call of `erlang:apply/2,3` is unwrapped, so only there `unwrapped` reads.
APPLY = None
# exports.rs `APPLY_MAX_REGS`: beamrt stops walking an argument list at this cell
APPLY_MAX_REGS = 1024
# levels of nested `erlang:apply` read at one call; sfrows has at most three
UNWRAP_DEPTH = 8


def apply_atoms(path):
    """APPLY from a globals.json (globals.py), None without one."""
    import json
    ids = (json.load(open(path)) if path else {}).get("apply_atoms")
    return ids and tuple(i << 6 | 0x0B for i in ids)


def x_words(ctx_hex, n):
    """The first n x registers as words (n <= 16)."""
    ctx = bytes.fromhex(ctx_hex)
    return [struct.unpack_from("<Q", ctx, CTXOFF["x%d" % i])[0] for i in range(n)]


def unwrapped(m, f, arity, xs):
    """C26: what a call of `erlang:apply/2,3` with the argument words `xs` is given, level by level, before the resolver
    writes over the x registers: [{"n": its argument count, "m", "f" (n = 3) or "fun", "fun_value" (n = 2), "cells": the
    cells of its argument list (at most APPLY_MAX_REGS), "nil": the list ends in `[]`, "x": its elements' values (None
    when it does not end in `[]`)}]. A level follows when the target is `erlang:apply/2,3` again. None: not such a call,
    or the image's atoms are not known. {"unread": True} for a word that could not be read or a level past UNWRAP_DEPTH."""
    if APPLY is None or (m, f) != APPLY or arity not in (2, 3):
        return None
    word, out = term_reader(), []
    while (m, f) == APPLY and arity in (2, 3):
        if len(out) == UNWRAP_DEPTH:
            return out + [{"unread": True}]
        if arity == 3:
            m, f, tail = xs
            step = {"n": 3, "m": m, "f": f}
        else:
            fun, tail = xs
            cell = fun_cell(fun)
            step = {"n": 2, "fun": cell, "fun_value": value(fun)}
            m, f = (cell["m"], cell["f"]) if cell["kind"] == "export" else (None, None)
        xs = []
        while tail & 3 == 1 and len(xs) < APPLY_MAX_REGS:
            head, tail = word(tail - 1), word(tail - 1 + 8)
            if head is None or tail is None:
                return out + [{"unread": True}]
            xs.append(head)
        nil = tail == 0x1B
        step.update(cells=len(xs), nil=nil, x=[value(w) for w in xs] if nil else None)
        out.append(step)
        if not nil or (step["n"] == 2 and cell.get("arity_word") != len(xs) << 4 | 0xF):
            break
        arity = len(xs)
    return out


def fun_in(callee, args, ctx, ctx_hex, heap_top, gc):
    """A call of FUN_ROWS. `args`: C arguments 1 to 3: MakeFun(ctx, xentry, arity, nfree), nfree captures; ApplyFun(ctx,
    Fun, Arity); ApplyMfa(ctx, M, F, Arity), x0..x(Arity-1), and
    of `erlang:apply/2,3` what it unwraps (`unwrapped`). `heap_top`: the heap register (`arch.heapReg`) at the call
    and at the return, as the row reads it: ctx.heapTop is only what the last runtime call stored back, so what compiled
    code allocated since then would read as the row's own. `gc`: how many collections the process has had."""
    a1, a2, a3 = args
    n = a2 if callee == "rt.ApplyFun" else a3
    out = {"a1": a1, "a2": a2, "a3": a3, "x": x_values(ctx_hex, min(n, CTX_X_MAX_ARGS), ctx), "n": n, "heap_top": heap_top,
           "gc": gc, "a1_sym": where(a1) if callee == "rt.MakeFun" else None}
    if callee == "rt.ApplyFun":
        fun = fun_cell(a1)
        out.update(fun=fun, fun_value=value(a1))
        if (APPLY is not None and fun.get("kind") == "export" and a2 in (2, 3)
                and (fun["m"], fun["f"]) == APPLY and fun["arity_word"] == (a2 << 4) | 0xF):
            out["uw"] = unwrapped(fun["m"], fun["f"], a2, x_words(ctx_hex, a2))
    if callee == "rt.ApplyMfa":
        out.update(m_value=value(a1), f_value=value(a2))
        if APPLY is not None and (a1, a2) == APPLY and a3 in (2, 3):
            out["uw"] = unwrapped(a1, a2, a3, x_words(ctx_hex, a3))
    return out


def fun_out(callee, before, ret, ctx, ctx_hex, heap_top, gc, lit=None):
    """Its return: `before` what fun_in read, `ret` the result register, `lit` the constant area (probe.py)."""
    words = bytes.fromhex(ctx_hex)
    exc = lambda f: struct.unpack_from("<Q", words, CTXOFF[f])[0]
    nx = before.get("n", 0)
    if callee == "rt.ApplyFun" and before.get("fun", {}).get("kind") == "fun":
        nx += max(before["fun"]["header_arity"] - 1, 0)
    if before.get("uw"):
        # the arguments of the call it unwraps to and, for a local fun, its captures
        last = before["uw"][-1]
        nx = last.get("cells", 0)
        if last.get("fun", {}).get("kind") == "fun":
            nx += max(last["fun"]["header_arity"] - 1, 0)
    out = {"rax": ret, "rax_sym": where(ret) if ret else None, "x": x_values(ctx_hex, min(nx, CTX_X_MAX_ARGS), ctx),
           "excClass": exc("excClass"), "excReason": value(exc("excReason")), "heap_top": heap_top, "gc": gc,
           "regions": fun_regions(ctx), "lit": lit}
    if callee == "rt.MakeFun":
        out["fun"] = fun_cell(ret)
    else:
        # {badarity, {Fun, Args}}: the Fun in the reason read as a cell (the decoder renders funs by kind only), compared
        # with the applied one by C17
        fw = tuple_elem(tuple_elem(exc("excReason"), 1, 2), 0, 2)
        out["reason_fun"] = fun_cell(fw) if fw is not None else None
    return out
