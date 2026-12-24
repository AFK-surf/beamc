"""The frame walk of frames.py and C18's comparison over it, on both architectures, on a stack laid out by the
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
    return sm, words, roots, regs, sp


def main():
    n = 0
    for name in ("rows.json", "rows-a64.json"):
        arch = json.load(open(os.path.join(HERE, name)))["arch"]
        sm, words, roots, regs, size = layout(arch)
        assert len(roots) == 5 and regs == {1}, (roots, regs)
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
    print("test_frames: %d words changed, on x86-64's frames and AArch64's: a root's may, no other" % n)


if __name__ == "__main__":
    main()
