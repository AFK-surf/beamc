"""linkimage.py negative control (U-IMAGE-LINKED): a real run never turns it red, so these synthetic
images check that `differ` reports every byte or bit that differs outside the relocation fields and
nothing inside them, that `misresolved` reports a field that does not hold its symbol's address, that
`fits` tells two thunks apart by what they call, that a relocation it does not know stops the probe, and that `map_faults`
reports code in a writable, foreign or missing mapping. No gdb:
`python3 tools/machev-probe/test_linkimage_check.py` (run.sh runs it first)."""
import contextlib, io, os, sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from linkimage import EM_AARCH64, EM_X86_64, FIELD, differ, field_value, fields, fits, map_faults, misresolved  # noqa: E402

OWN = bytes(range(64))


def flipped(at, bit=1, own=OWN):
    b = bytearray(own)
    b[at] ^= bit
    return bytes(b)


def main():
    bad = []

    def check(name, got, want):
        if got != want:
            bad.append(f"{name}: {got}, expected {want}")

    # x86-64: two 4-byte fields, one of them at the end of the code
    x86 = fields(EM_X86_64, [(9, 4, 1, -4), (60, 2, 2, -4)], 64)
    covered = set(range(9, 13)) | set(range(60, 64))
    check("x86 fields", set(x86), covered)
    check("equal", differ(OWN, OWN, x86), [])
    for at in range(64):
        for bit in (1, 0x80):
            check(f"x86 byte {at}", differ(OWN, flipped(at, bit), x86), [] if at in covered else [at])
    # AArch64 call26 at 4 (its 26 low bits), adrp at 8 (immlo and immhi), add at 12 (imm12)
    a64 = fields(EM_AARCH64, [(4, 283, 1, 0), (8, 275, 2, 0), (12, 277, 2, 0)], 64)
    imm = {4: range(26), 8: list(range(5, 24)) + [29, 30], 12: range(10, 22)}
    for at in range(16):
        for b in range(8):
            insn = at & ~3
            hidden = 8 * (at - insn) + b in imm.get(insn, ())
            check(f"a64 bit {at}.{b}", differ(OWN, flipped(at, 1 << b), a64), [] if hidden else [at])
    check("a shorter image", differ(OWN, OWN[:62], {}), [62, 63])
    for name, rel in [("unknown type", (0, 9, 1, 0)), ("past the end", (61, 4, 1, 0))]:
        try:
            with contextlib.redirect_stdout(io.StringIO()):
                fields(EM_X86_64, [rel], 64)
            bad.append(f"{name}: accepted")
        except SystemExit as e:
            check(name, e.code, 2)
    # `misresolved`: a field holding its symbol's address passes, one off by any bit it covers does
    # not; the values are the instructions' own (call +0x100; bl +0x100; adrp of the next page but
    # one, -1 page; add #0xabc)
    known = [  # (machine, type, place, symbol's address, addend, the field)
        (EM_X86_64, 4, 0x1001, 0x1105, -4, "00010000"),
        (EM_X86_64, 1, 0x1000, 0x123456789A, 0, "9a78563412000000"),
        (EM_AARCH64, 283, 0x1000, 0x1100, 0, "40000094"),
        (EM_AARCH64, 283, 0x1000, 0xFFC, 0, "ffffff97"),
        (EM_AARCH64, 275, 0x1000, 0x3ABC, 0, "020000d0"),
        (EM_AARCH64, 275, 0x1000, 0xABC, 0, "e2fffff0"),
        (EM_AARCH64, 277, 0x1000, 0x3ABC, 0, "42f02a91"),
    ]
    for machine, typ, place, sym, add, hexed in known:
        code, mask, rel = bytes.fromhex(hexed), FIELD[machine][typ], [(0, typ, 0, add)]
        check(f"field {machine}/{typ}", misresolved(machine, code, rel, place, lambda _: sym), [])
        for at in range(len(mask)):
            for b in range(8):
                check(f"field {machine}/{typ} bit {at}.{b}", misresolved(machine, flipped(at, 1 << b, code), rel, place, lambda _: sym),
                      [0] if mask[at] >> b & 1 else [])
    # `fits`: a thunk `push rbp; call f; ret`, told from one that calls g by the call's target alone
    at = {"f": 0x5000, "g": 0x6000}

    def thunk(name):
        return (b"\x55\xe8\0\0\0\0\xc3", {2, 3, 4, 5}, [(2, 4, name, -4)], 0)

    image = b"\x55\xe8" + field_value(EM_X86_64, 4, at["f"] - 4, 0x4002) + b"\xc3"
    check("the thunk of f", fits(thunk("f"), image, 0x4000, at.get), True)
    check("the thunk of g", fits(thunk("g"), image, 0x4000, at.get), False)
    check("cut short", fits(thunk("f"), image[:-1], 0x4000, at.get), False)
    for i in range(7):
        check(f"a changed byte {i} of the thunk", fits(thunk("f"), flipped(i, 1, image), 0x4000, at.get), False)

    exe = "/x/exe"
    ok = [[0x1000, 0x3000, "r-xp", exe], [0x3000, 0x4000, "rw-p", exe]]
    check("good mapping", map_faults(ok, 0x1800, 0x3000, exe), [])
    check("two adjoining mappings", map_faults([[0x1000, 0x2000, "r-xp", exe], [0x2000, 0x3000, "r-xp", exe]], 0x1000, 0x3000, exe), [])
    for name, maps, lo, hi in [
        ("writable", ok, 0x1800, 0x3001),
        ("not executable", [[0x1000, 0x3000, "r--p", exe]], 0x1000, 0x2000),
        ("another file", [[0x1000, 0x3000, "r-xp", "/x/other"]], 0x1000, 0x2000),
        ("a hole", [[0x1000, 0x2000, "r-xp", exe], [0x2800, 0x3000, "r-xp", exe]], 0x1000, 0x3000),
        ("cut short", [[0x1000, 0x2000, "r-xp", exe]], 0x1000, 0x2008),
        ("nothing", [], 0x1000, 0x2000),
    ]:
        check(name, len(map_faults(maps, lo, hi, exe)), 1)
    for b in bad:
        print("FAIL " + b)
    if bad:
        sys.exit(1)
    print("test_linkimage_check: every changed bit outside a relocation field reported, none inside; "
          "wrong targets, unknown relocations and bad mappings red")


if __name__ == "__main__":
    main()
