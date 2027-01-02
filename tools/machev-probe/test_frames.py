"""The frame walk of frames.py, C18's comparison over it and the roots C21 and C10 read by it, on both architectures, on a stack laid out by the
formulas of `Arch.x86` and `Arch.a64` (MachEv.lean): the return address and the k-th of n saved CSRs of a frame of
size F are at F and F - 8 * (n - k) from its SP on x86-64, at F - 8 and F - 8 * (n + 1 - k) on AArch64. Every word of
the stack is changed in turn: only a root's may. No gdb: `python3 tools/machev-probe/test_frames.py` (run.sh and
linkrest-a64.sh run it first)."""
import json, os, struct, sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import frames  # noqa: E402

CODE, LOW, CTX = 0x400000, 0x7000, 0x100
# (frame size, saved CSRs, CSRs that hold a root at its call, stack slots that do), the innermost first. CSR 0 is a root
# of the second and third frame, saved by the first; CSR 1 is one of the second only and nobody below saves it; the
# first frame saves CSR 2 too, which is no caller's root.
FRAMES = [(64, [0, 2], [], [8]), (48, [1], [0, 1], [0, 16]), (80, [], [0], [24])]


def layout(arch):
    a64 = arch["raPush"] == 0
    ra = lambda f: f - 8 if a64 else f
    save = lambda f, n, k: f - 8 * (n + 1 - k) if a64 else f - 8 * (n - k)
    words, roots, sp = {}, set(), 0  # offsets from the calling frame's SP
    sm, latest, regs = {}, {}, set()
    for i, (size, saved, csrs, slots) in enumerate(FRAMES):
        at = 0x10 * (i + 1)
        sm[at] = [at, size, [[1, 0, s] for s in slots] + [[0, 0, k] for k in csrs] +
                  [[2, 0, sum(1 << k for k in saved)]]]
        roots |= {sp + s for s in slots} | {latest[k] for k in csrs if k in latest}
        regs |= {k for k in csrs if k not in latest}
        latest.update({c: sp + save(size, len(saved), k) for k, c in enumerate(saved)})
        words[sp + ra(size)] = CODE + 0x10 * (i + 2)  # the last one is no return address the map has
        sp += size + arch["raPush"]
    slots = {sum(f[0] + arch["raPush"] for f in FRAMES[:i]) + s for i, f in enumerate(FRAMES) for s in f[3]}
    return sm, words, roots, roots - slots, regs, sp


def roots_and_restores(arch, mem, sp0, walk, roots, saved, regs):
    """C21's and C10's roots are the ones of the layout, each is read again at the return, and the register a frame
    restores is recorded where that frame returns to, of that process, once."""
    csrs = {k: 0xC000 + k for k in range(7)}
    by = (csrs.get, mem.get, lambda w: "t%x" % w)
    at = lambda e: sp0 + e["off"] - (sp0 + arch["raPush"])  # from the calling frame's SP
    pre = frames.roots_enter(walk, sp0, *by)
    assert {at(e) for e in pre["c21"]} == roots - saved and {(e["csr"], at(e)) for e in pre["c10"]} == {(0, o) for o in saved}, pre
    assert {e["csr"] for e in pre["c21r"]} == regs and not pre["c21_other"] and not pre["c21_truncated"], pre
    n = 0
    for stale in (False, True):
        frames.STALE = stale
        for kind in ("c21", "c10", "c21r"):
            for i, e in enumerate(pre[kind]):
                place, key = (csrs, e["csr"]) if kind == "c21r" else (mem, sp0 + e["off"])
                place[key] ^= 1 << 40
                post = frames.roots_leave(pre, sp0, *by)
                now = place[key]
                place[key] ^= 1 << 40
                same = [j for j, o in enumerate(pre[kind]) if o.get("off") == e.get("off")]
                want = {j: now for j in same}
                if stale:
                    want.pop(same[0])
                for k in ("c21", "c10", "c21r"):
                    assert [p["word"] for p in post[k]] == [want.get(j, o["word"]) if k == kind else o["word"] for j, o in enumerate(pre[k])], (kind, i, post)
                    assert all(p["fp"] == "t%x" % p["word"] for p in post[k])
                n += 1
    frames.STALE = False
    # the first frame saved CSR 0; it returns into the second, whose SP is its own size (and what a call pushes) higher
    e, lands = pre["c10"][0], sp0 + arch["raPush"] + FRAMES[0][0] + arch["raPush"]
    ra = frames.arm_restore(7, sp0, e, CTX, 0xBEEF)
    assert ra == CODE + 0x20 and frames.arm_restore(8, sp0, e, CTX, 0xBEEF) is None, ra
    got = lambda *a: list(frames.restored(*a, csrs.get, by[2]))
    assert not got(ra, lands + 16, CTX) and not got(ra, lands, CTX + 8) and not got(ra + 4, lands, CTX)
    frames.purge_restores(sp0, CTX)  # another call of a frame below: the saving frame is still there
    assert got(ra, lands, CTX) == [{"event": 7, "csr": 0, "reg": csrs[0], "slot": e["word"], "fp_before": e["fp"], "fp_reg": "t%x" % csrs[0],
                                    "word_pre": e["word"], "word_post": 0xBEEF}] and not got(ra, lands, CTX)
    frames.arm_restore(9, sp0, e, CTX, 0xBEEF)
    was = frames.abandoned[0]
    frames.purge_restores(lands + 64, CTX)  # a call from above it: it is gone
    assert not frames.restores and frames.abandoned[0] == was + 1
    return n


def other_content():
    """The control of C21 by content: of each kind the first moved root of a slot or a register is recorded with other content,
    once in a run, and the first other one that moved as not updated."""
    frames.STALE, real = True, (frames.altered, frames.rd64)
    frames.altered = lambda w, kind: None if w == 0x91 else "o" * 16 + kind
    mem = {0x10: 0x91, 0x18: 0xA1, 0x20: 0xB1, 0x28: 0xC1}
    kinds = {0x91: "f", 0xA1: "m", 0xB1: "m", 0xC1: "", 0xD1: "fn", 0xE1: "n"}
    place = lambda words, key: [{"word": w - 0x90, "fp": "t" * 16 + kinds[w], key: at} for at, w in words]
    pre = {"c21": place([(o, mem[o]) for o in sorted(mem)], "off"), "c21r": place([(1, 0xD1), (2, 0xE1)], "csr")}
    try:
        leave = lambda: frames.roots_leave(pre, 0, {1: 0xD1, 2: 0xE1}.get, mem.get, lambda w: "t" * 16 + kinds[w])
        post = leave()
        assert [q.get("altered") for q in post["c21"] + post["c21r"]] == [None, "m", None, None, "f", "n"], post
        assert [q["word"] for q in post["c21"]] == [1, 0xA1, 0xB1, 0xC1] and [q["word"] for q in post["c21r"]] == [0xD1, 0xE1], post
        assert all(q["fp"][0] == ("o" if "altered" in q else "t") for q in post["c21"] + post["c21r"]), post
        assert not any("altered" in q for q in sum(leave().values(), [])), "once in a run"
    finally:
        frames.STALE, (frames.altered, frames.rd64) = False, real
        frames.ALTERED.clear()


def marks(mem, sp0, call, walk):
    """A marked caller still contributes its roots. Try a different mapped
    PC, a missing record and an extra stub in another return slot."""
    frames.certified, frames.stub = 0x300, 0x12345678
    frames.LAYOUT.update(return_marks=16, marks_ptr=0, marks_len=8, mark_size=16, mark_cfa=0, mark_pc=8)
    slots = [sp0 + off + r[1] + frames.PUSH - 8 for r, off, _ in walk["frames"]]
    slot, other = slots[:2]
    pc, other_pc = mem[slot], mem[other]
    rd = frames.rd
    mem[frames.certified] = 0
    frames.rd = lambda a, k: rd(a, k)[:k]
    mem.update({CTX + 16: 0x400, 0x400: 0x500, 0x408: 1, 0x500: slot + 8, 0x508: pc})
    def read():
        return frames.marked_walk(CODE + 0x10, sp0, mem.get, frames.return_marks(CTX))
    def reject():
        try:
            read()
        except ValueError:
            return
        raise AssertionError("bad mark was accepted")
    try:
        frames.c18_enter(2, sp0, CTX, walk)
        mem[slot] = frames.stub
        assert read() == walk
        assert not frames.c18_leave(2, call, frames.return_marks(CTX))["bad_count"]
        frames.c18_enter(3, sp0, CTX, read(), frames.return_marks(CTX))
        mem[0x508] = other_pc
        assert frames.c18_leave(3, call, frames.return_marks(CTX))["bad_count"] == 1
        mem[0x508], mem[0x408] = pc, 0
        reject()
        mem[0x408], mem[other] = 1, frames.stub
        reject()
        mem[other], mem[frames.certified] = other_pc, 1
        reject()
        mem[slot], mem[CTX + 16] = pc, 0
        assert read() == walk
    finally:
        frames.rd = rd


def main():
    other_content()
    n = m = 0
    for name in ("rows.json", "rows-a64.json"):
        arch = json.load(open(os.path.join(HERE, name)))["arch"]
        sm, words, roots, saved, regs, size = layout(arch)
        assert len(roots) == 5 and len(saved) == 1 and regs == {1}, (roots, regs)
        size += 64  # above the last compiled frame: the boot frame, no root
        call = LOW + 512
        mem = {call + o: words.get(o, 0xAA00 + o) for o in range(0, size, 8)}
        if arch["raPush"]:
            mem[call - 8] = CODE + 0x10
        mem.update({CTX: LOW, CTX + 8: call + size})
        frames.rd64 = mem.get
        frames.rd = lambda a, k: None if any(a + i not in mem for i in range(0, k, 8)) else b"".join(
            struct.pack("<Q", mem[a + i]) for i in range(0, k, 8))
        frames.LAYOUT, frames.SM, frames.CODE_START, frames.PUSH = {"stack_lo": 0, "stack_hi": 8}, sm, CODE, arch["raPush"]
        sp0 = call - arch["raPush"]

        def enter():
            walk = frames.walk_frame_chain(CODE + 0x10, lambda o: mem.get(sp0 + o), frames.PUSH, 4097)
            return walk, frames.c18_enter(1, sp0, CTX, walk)

        walk, pre = enter()
        assert [f[1] - frames.PUSH for f in walk["frames"]] == [0, *(sum(f[0] + arch["raPush"] for f in FRAMES[:i]) for i in (1, 2))], walk
        assert walk["c18_complete"] and pre["chain"] and pre["len"] == size and pre["root_slots"] == len(roots), pre
        assert {k for k, _ in frames._csr_reg_roots_from_frames(walk["frames"])} == regs
        assert frames.c18_leave(1, call) == {"changed_roots": 0, "bad": [], "bad_count": 0}
        marks(mem, sp0, call, walk)
        for o in range(0, size, 8):
            enter()
            mem[call + o] ^= 1 << 40
            post = frames.c18_leave(1, call)
            mem[call + o] ^= 1 << 40
            assert (post["changed_roots"], post["bad_count"]) == ((1, 0) if o in roots else (0, 1)), (name, o, post)
            assert o in roots or post["bad"][0][0] - 8 == o, (name, o, post)
            n += 1
        enter()
        assert frames.c18_leave(1, call + 16) == {"undecided": "returned on another SP"}
        frames.C18_DROP = True
        enter()
        mem[call + min(roots)] ^= 8
        assert frames.c18_leave(1, call)["bad_count"] == 1, "the negative control is not red"
        frames.C18_DROP = False
        m += roots_and_restores(arch, mem, sp0, walk, roots, saved, regs)
    print("test_frames: %d words changed, on x86-64's frames and AArch64's: a root's may, no other; %d roots of C21 and C10 moved, each seen" % (n, m))


if __name__ == "__main__":
    main()
