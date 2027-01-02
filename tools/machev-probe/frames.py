"""The compiled frames of a process at a runtime call, from the image's StackMap, and C18's comparison of the stack
under them: one copy for probe.py (x86-64) and aprobe.py (AArch64). No gdb: the probe sets `rd`, `rd64` (memory,
None where it is not readable), SM, CODE_START, LAYOUT, PUSH and HEAP_TOP.

Offsets are from SP at the thunk's first instruction. PUSH is what the call pushed there (rows.json `arch.raPush`: 8 for the
return address on x86-64, 0 on AArch64, which has it in x30), so the calling frame's own SP is at PUSH. A frame of
size F at SP has its return address at SP + F, above it, on x86-64, and at SP + F - 8, its top word, on AArch64;
the caller's SP is the word after it on both. The save slot of the i-th of n saved CSRs is 8 * (n - i) below the
return address on both (`Arch.csrSaveSlotOffset`, MachEv.lean; `csr_save_slot_offset`, gc.rs)."""
import os

from termfp import KINDS, altered, bulk_word_reader

rd = rd64 = LAYOUT = None
PUSH = 8
HEAP_TOP = None  # rows.json `ctxOff.heapTop`
# the StackMap: {return address from CODE_START: [it, frame size, [[location kind, root kind, slot], ..]]} (sm-dump)
SM = None
CODE_START = None
FRAME_CAP = 1 << 24  # frames whose roots C21 and C10 read: every one, as the collector; a longer chain is a probe error


def _csr_caller_roots_from_frames(frames):
    out = []
    latest = [None] * 8
    for j, (r, bsp, mask) in enumerate(frames):
        if j >= 1:
            for (lk, rk, k) in r[2]:
                if lk == 0 and 0 <= k < 8:
                    hit = latest[k]
                    if hit is not None:
                        out.append((k, hit[0][k], j, hit[1]))
        if mask:
            saved = [b for b in range(8) if mask >> b & 1]
            n_saved = len(saved)
            ra_off = bsp + r[1] + PUSH - 8
            offs = {}
            for i, b in enumerate(saved):
                offs[b] = ra_off - 8 * (n_saved - i)
            entry = (offs, ra_off)
            for b in saved:
                latest[b] = entry
    return out


def _csr_reg_roots_from_frames(frames):
    out = set()
    saved_mask = 0
    for r, _bsp, mask in frames:
        for (lk, rk, k) in r[2]:
            if lk == 0 and not (saved_mask >> k & 1):
                out.add((k, rk))
        saved_mask |= mask
    return sorted(out)


# A mark may have been installed during a call. Read the mode in the
# inferior, including when the probe is using a separate symbol file.
def mark_symbols(gdb):
    global certified, stub
    def address(name):
        return int(gdb.parse_and_eval("(unsigned long)&'%s'" % name))
    certified = address("beamrt::certified::ENABLED")
    stub = address("beamrt::asm_ctx::beamrt_return_mark")


def return_marks(ctx):
    if LAYOUT is None:
        return {}
    addr = rd64(ctx + LAYOUT["return_marks"])
    mode = rd(certified, 1)
    if mode not in (b"\0", b"\1") or addr is None:
        raise ValueError("unreadable certified flag or return_marks")
    if mode == b"\1" and addr:
        raise ValueError("certified image allocated return_marks")
    if not addr:
        return {}
    lo, hi = rd64(ctx + LAYOUT["stack_lo"]), rd64(ctx + LAYOUT["stack_hi"])
    data = rd64(addr + LAYOUT["marks_ptr"])
    n = rd64(addr + LAYOUT["marks_len"])
    if n > (hi - lo) // 8:
        raise ValueError("return_marks longer than stack")
    slots = {}
    for i in range(n):
        entry = data + i * LAYOUT["mark_size"]
        cfa, pc = rd64(entry + LAYOUT["mark_cfa"]), rd64(entry + LAYOUT["mark_pc"])
        if not lo + 8 <= cfa < hi or cfa % 8 or rd64(cfa - 8) != stub:
            raise ValueError("invalid return mark order, bounds or slot")
        if SM is None or pc - CODE_START not in SM:
            raise ValueError("return mark without a mapped original PC")
        slots[cfa - 8] = pc
        hi = cfa
    return slots


def logical_stack(raw, start, marks):
    if not marks or not raw:
        return raw
    out = bytearray(raw)
    for slot, pc in marks.items():
        off = slot - start
        if 0 <= off <= len(raw) - 8:
            out[off:off + 8] = pc.to_bytes(8, "little")
    return bytes(out)


def marked_walk(ra, sp, word, marks):
    """Only return address slots may carry a mark. Check both directions
    even on calls that never change a single word of the stack."""
    seen = set()
    def read(off):
        slot = sp + off
        pc = word(slot)
        if pc == stub:
            if slot not in marks:
                raise ValueError("unregistered return stub")
            seen.add(slot)
            return marks[slot]
        return pc
    walk = walk_frame_chain(ra, read, PUSH, max(FRAME_CAP + 1, C18_DEPTH))
    if seen != marks.keys():
        raise ValueError("return mark outside the frame chain")
    return walk


def walk_frame_chain(ra, stk_at, base, limit):
    """Walk compiled frames once with SM while stopped; covers C21, C10 and C18 boundaries."""
    if SM is None or CODE_START is None:
        return {"frames": None, "c21_truncated": False, "c18_stop": "no stack map", "c18_complete": False}
    frames, pc, sp = [], ra - CODE_START, base
    c21_truncated = False
    c18_stop = None
    c18_complete = False
    c18_decided = False
    for depth in range(limit):
        if depth == C18_DEPTH and not c18_decided:
            c18_stop = "deeper than %d frames (stopped at SP%+d)" % (C18_DEPTH, sp - PUSH)
            c18_complete = False
            c18_decided = True
        r = SM.get(pc)
        if r is None:
            if not c18_decided:
                c18_stop = None
                c18_complete = True
                c18_decided = True
            break
        if depth == FRAME_CAP:
            c21_truncated = True
            if C18_DEPTH <= FRAME_CAP:
                break
        mask = next((sl for (lk, rk, sl) in r[2] if lk == 2), 0)
        frames.append((r, sp, mask))
        ra_off = sp + r[1] + PUSH - 8
        nra = stk_at(ra_off)
        if nra is None:
            if not c18_decided:
                c18_stop = "return address unreadable at SP%+d" % (ra_off - PUSH)
                c18_complete = False
                c18_decided = True
            break
        pc, sp = nra - CODE_START, ra_off + 8
    else:
        if not c18_decided:
            c18_stop = "deeper than %d frames (stopped at SP%+d)" % (C18_DEPTH, sp - PUSH)
            c18_complete = False
    return {"frames": frames, "c21_truncated": c21_truncated, "c18_stop": c18_stop, "c18_complete": c18_complete}


def csr_caller_roots(ra, stk_at, base, depth=64, info=None):
    """Caller-frame CSR roots that a younger frame saved, at a call whose return address is `ra`
    (`stk_at(off)` reads the stack word at SP + off, SP the call's SP after the push): a list of
    (csr index, slot address, frame depth). The current activation's body SP is SP + PUSH."""
    if SM is None or CODE_START is None:
        return []
    frames, pc, sp = [], ra - CODE_START, base
    complete = False
    for _ in range(depth):
        r = SM.get(pc)
        if r is None:
            complete = True  # out of compiled code: the chain ends here
            break
        mask = next((sl for (lk, rk, sl) in r[2] if lk == 2), 0)
        frames.append((r, sp, mask))
        ra_off = sp + r[1] + PUSH - 8
        nra = stk_at(ra_off)
        if nra is None:
            break
        pc, sp = nra - CODE_START, ra_off + 8
    if info is not None:
        info["complete"] = complete
    return _csr_caller_roots_from_frames(frames)


def stack_root_slots(ra, stk_at, base):
    """(slot offsets from the entry RSP, chain complete) of the StackMap `StackSlot` roots of the
    frame at a call returning to `ra` and of every caller frame, walked as `csr_caller_roots`."""
    if SM is None or CODE_START is None:
        return None, "no stack map"
    out, pc, sp = set(), ra - CODE_START, base
    for _ in range(C18_DEPTH):
        r = SM.get(pc)
        if r is None:
            return out, None  # out of compiled code: the chain ends here (boot frame)
        for (lk, rk, sl) in r[2]:
            if lk == 1:
                out.add(sp + sl)
        ra_off = sp + r[1] + PUSH - 8
        nra = stk_at(ra_off)
        if nra is None:
            return out, "return address unreadable at SP%+d" % (ra_off - PUSH)
        pc, sp = nra - CODE_START, ra_off + 8
    return out, "deeper than %d frames (stopped at SP%+d)" % (C18_DEPTH, sp - PUSH)


# C18 (RT-COLLECT-DIFF, RT-COLLECT-CONTRACT (I), `RtWritable`): a collecting thunk writes the
# process stack only below the call's SP (a pushed return address, the suspend switch frame) or
# at a root location `machRoots` lists. At the entry the probe copies the process stack from the
# call's SP up to `Process.stack_hi` and lists the root slots: each frame's
# StackMap `StackSlot` roots (on that frame's SP: the call's SP, then each caller's) and
# the save slots of caller CSR roots a younger frame saved (`frameLoc`, `csr_caller_roots`). At the
# return it reads the same bytes again; a changed 8-byte word at another address is red. The
# other clauses of `RtWritable` (ctx words the row writes, memory outside the process stack and
# ctx) need nothing here: C5 is the ctx frame rule, the rest is unconstrained.
C18_MAX = int(os.environ.get("PROBE_C18_MAX", str(1 << 28)))
C18_DEPTH = int(os.environ.get("PROBE_C18_DEPTH", str(FRAME_CAP)))
# Negative control (MACHEV_PROBE_C18_DROP_ROOT=1): leave the first root slot a call's thunk
# writes out of the allowed set, so that write must turn C18 red (the clause can fail on a real run).
C18_DROP = os.environ.get("MACHEV_PROBE_C18_DROP_ROOT") == "1"
c18_pre = {}


def c18_enter(eid, sp0, ctx, walk, marks=None):
    """`sp0`: SP at the thunk's first instruction, which the offsets of `walk` are from."""
    if LAYOUT is None or "stack_hi" not in LAYOUT:
        return {"undecided": "no Process layout"}
    lo, hi = rd64(ctx + LAYOUT["stack_lo"]), rd64(ctx + LAYOUT["stack_hi"])
    base = sp0 + PUSH
    if lo is None or hi is None or not (lo <= base <= hi):
        return {"undecided": "call SP outside [stack_lo, stack_hi)"}
    n = min(hi - base, C18_MAX)
    raw = rd(base, n) if n else b""
    if raw is None:
        return {"undecided": "stack unreadable"}
    frames = walk["frames"]
    if frames is None:
        return {"undecided": walk["c18_stop"]}
    c18_frames = frames[:C18_DEPTH]
    roots = {sp + sl for r, sp, _mask in c18_frames for (lk, _rk, sl) in r[2] if lk == 1}
    stop = walk["c18_stop"]
    allowed = roots | {off for (_k, off, _j, _ra) in _csr_caller_roots_from_frames(c18_frames)}
    if stop is None and not walk["c18_complete"]:
        stop = "CSR save-slot walk incomplete"
    if marks:
        raw = logical_stack(raw, base, marks)
    c18_pre[eid] = (base, raw, allowed)
    out = {"base": base, "len": n, "truncated": n < hi - base, "chain": stop is None, "root_slots": len(allowed)}
    if stop is not None:
        out["chain_stop"] = stop
    return out


def c18_leave(eid, sp, marks=None):
    """`sp`: SP where the call returned. A changed word's offset is given from the call's SP, plus 8."""
    pre = c18_pre.pop(eid, None)
    if pre is None:
        return None
    base, raw, allowed = pre
    if sp != base:
        return {"undecided": "returned on another SP"}
    now = rd(base, len(raw))
    if now is None:
        return {"undecided": "stack unreadable after"}
    if marks:
        now = logical_stack(now, base, marks)
    n8 = len(raw) - len(raw) % 8
    if raw == now or (n8 != len(raw) and raw[:n8] == now[:n8]):
        return {"changed_roots": 0, "bad": [], "bad_count": 0}
    bad, at_roots = [], 0
    for c in range(0, n8, 4096):
        end = min(c + 4096, n8)
        if raw[c:end] == now[c:end]:
            continue
        for o in range(c, end, 8):
            if raw[o:o + 8] != now[o:o + 8]:
                if o + PUSH in allowed and not (C18_DROP and at_roots == 0 and not bad):
                    at_roots += 1
                else:
                    bad.append([o + 8, raw[o:o + 8].hex(), now[o:o + 8].hex()])
    return {"changed_roots": at_roots, "bad": bad[:16], "bad_count": len(bad)}


def heap_bounds(ctx):
    """((young lo, heap top), (old lo, old hi) or None), from the Process at `ctx` with the offsets
    layout.py read from the runtime's debug info; None without them."""
    if LAYOUT is None:
        return None
    try:
        yptr = rd64(ctx + LAYOUT["young_ptr"])
        htop = rd64(ctx + HEAP_TOP)
        tag, optr, owords = (rd64(ctx + LAYOUT[k]) for k in ("old_tag", "old_ptr", "old_words"))
        old = (optr, optr + 8 * owords) if tag != 0 and optr else None
        return ((yptr, htop), old)
    except Exception:
        return None


# C21, C10 (R-GC-1, R-GC-CSR): the roots of the frames at a collecting call, as words and as terms, at both ends.
# Negative control (MACHEV_PROBE_STALE_ROOT=1): the first root of each kind that a collection moved is recorded at the
# return as if the collector had not written it, so C21 and C10 must be red (the clauses can fail on a real run).
# Of each kind of content (termfp.py KINDS) the first moved root of a stack slot or a register that has it is recorded as the term it would be with
# one bit of that content another: C21 must be red there too.
STALE = os.environ.get("MACHEV_PROBE_STALE_ROOT") == "1"
ALTERED = set()


def roots_enter(walk, sp0, csr, fallback, term):
    """`csr(k)`: the word of the k-th callee-saved register; `fallback(addr)`: a word of memory; `term(w)`: the term as
    a hash. {} without a stack map. c21: tagged terms in stack slots of the first FRAME_CAP frames (raw heap pointers
    and match bases only counted: c21_other); c21r: in a register; c10: a caller's, in a younger frame's save slot."""
    frames = walk["frames"]
    if frames is None:
        return {}
    upto = frames[:FRAME_CAP]
    slots = [(d, sp + sl) for d, (r, sp, _mask) in enumerate(upto) for (lk, rk, sl) in r[2] if lk == 1 and rk == 0]
    regs = _csr_reg_roots_from_frames(upto)
    other = sum(1 for r, _sp, _mask in upto for (lk, rk, _sl) in r[2] if lk == 1 and rk > 0) + sum(1 for _k, rk in regs if rk != 0)
    saved = _csr_caller_roots_from_frames(upto)
    word = bulk_word_reader([sp0 + off for _d, off in slots] + [sp0 + s[1] for s in saved], fallback)
    entry = lambda w, **more: {**more, "word": w, "fp": term(w)}
    out = {}
    if slots or other or walk["c21_truncated"]:
        out.update(c21=[entry(word(sp0 + off), depth=d, off=off) for d, off in slots], c21_other=other, c21_truncated=walk["c21_truncated"])
    if any(rk == 0 for _k, rk in regs):
        out["c21r"] = [entry(csr(k), csr=k) for k, rk in regs if rk == 0]
    if saved:
        out["c10"] = [entry(word(sp0 + off), csr=k, off=off, depth=j, raoff=ra_off) for k, off, j, ra_off in saved]
    return out


def roots_leave(pre, sp0, csr, fallback, term):
    """The same places at the return. `pre`: what `roots_enter` gave, `sp0` the SP it was given."""
    slots, saved = pre.get("c21") or [], pre.get("c10") or []
    word = bulk_word_reader([sp0 + c["off"] for c in slots + saved], fallback)
    entry = lambda w: {"word": w, "fp": term(w)}
    out = {}
    if slots or pre.get("c21r"):
        out["c21"] = [entry(word(sp0 + c["off"])) for c in slots]
    if pre.get("c21r"):
        out["c21r"] = [entry(csr(c["csr"])) for c in pre["c21r"]]
    if saved:
        out["c10"] = [entry(word(sp0 + c["off"])) for c in saved]
    if STALE:
        # of each kind of content, once: the term as it would be had the collection changed it
        for p, q in zip(slots + (pre.get("c21r") or []), out.get("c21", []) + out.get("c21r", [])):
            for kind in KINDS:
                if kind not in ALTERED and p["word"] != q["word"] and kind in (q["fp"] or "")[16:]:
                    fp = altered(q["word"], kind)
                    if fp is not None:
                        ALTERED.add(kind)
                        q.update(fp=fp, altered=kind)
                        break
        # and the first other root of each place, as if not updated
        for kind, after in out.items():
            moved = next((i for i, (p, q) in enumerate(zip(pre[kind], after)) if p["word"] != q["word"] and "altered" not in q), None) if pre.get(kind) else None
            if moved is not None:
                after[moved] = {"word": pre[kind][moved]["word"], "fp": pre[kind][moved]["fp"]}
    return out


# C10, the restore: once the younger frame that saved the caller's CSR returns (its FrameExit reloaded the register
# from the save slot), the register holds the slot's current word, which stands for the same term as before the
# collection. Armed by the frame's return address, the SP the return lands on, the register and the ctx.
restores = {}
abandoned = [0]


def purge_restores(sp0, ctx):
    """Drop armed restores whose frame is already gone (an exception unwound it, or it left by another path): their
    landing SP is below the SP of a call made now."""
    for key in [k for k in restores if k[1] < sp0 + PUSH and k[3] == ctx]:
        restores.pop(key)
        abandoned[0] += 1


def arm_restore(eid, sp0, c, ctx, post_word, marks=None):
    """The return address to stop at; None when it is not readable or armed already."""
    ra_addr = sp0 + c["raoff"]
    ra = (marks or {}).get(ra_addr, rd64(ra_addr))
    key = (ra, (ra_addr + 8) & ((1 << 64) - 1), c["csr"], ctx)
    if ra is None or key in restores:
        return None
    restores[key] = (c["csr"], sp0 + c["off"], c["fp"], eid, c["word"], post_word)
    return ra


def restored(addr, sp, ctx, csr, term):
    """The records of the restores that end here."""
    for key in [k for k in restores if k[0] == addr and k[1] == sp and k[3] == ctx]:
        k, slot, fp, eid, w_pre, w_post = restores.pop(key)
        yield {"event": eid, "csr": k, "reg": csr(k), "slot": rd64(slot), "fp_before": fp, "fp_reg": term(csr(k)),
               "word_pre": w_pre, "word_post": w_post}
