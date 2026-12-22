"""linkimage.py negative control (U-IMAGE-LINKED): a real run never turns it red, so these synthetic
images check that `differ` reports every byte or bit that differs outside the relocation fields and
nothing inside them, that `misresolved` reports a field that does not hold its symbol's address, that
`fits` tells two thunks apart by what they call, that a relocation it does not know stops the probe, and that `map_faults`
reports code in a writable, foreign or missing mapping. No gdb:
`python3 tools/machev-probe/test_linkimage_check.py` (run.sh runs it first)."""
import contextlib, io, os, struct, sys, tempfile

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from linkimage import (EM_AARCH64, EM_X86_64, FIELD, Elf, archive_functions, as_written, differ, field_value, fields, fits,  # noqa: E402
                       map_faults, misresolved, unlike_variables)

OWN = bytes(range(64))


def flipped(at, bit=1, own=OWN):
    b = bytearray(own)
    b[at] ^= bit
    return bytes(b)


def elf(symbols, relocs=()):
    """An x86-64 object with 8 bytes in each section of `SECTIONS` (.bss has no contents in the file),
    the given symbols (name, section, size, type[, place in the section]), global but for a section's own, and relocations of .text (offset, type, name, addend)"""
    parts = [("", 0, 0, b"", 0, 0)] + [(n, 8 if n == ".bss" else 1, flags, bytes([i]) * 8, 0, 0) for i, (n, flags) in enumerate(SECTIONS)]
    index = {n: i for i, (n, *_) in enumerate(parts)}
    strs = b"\0" + b"".join(n.encode() + b"\0" for n, *_ in symbols)
    table = bytes(24) + b"".join(struct.pack("<IBBHQQ", strs.index(b"\0" + n.encode() + b"\0") + 1, (kind != SECTION) << 4 | kind, 0, index[sec], *(at or [0]), size)
                                 for n, sec, size, kind, *at in symbols)
    parts += [(".symtab", 2, 0, table, len(parts) + 1, 1), (".strtab", 3, 0, strs, 0, 0)]
    order = [n for n, *_ in symbols]
    parts.append((".rela.text", 4, 0, b"".join(struct.pack("<QQq", off, (order.index(n) + 1) << 32 | typ, add) for off, typ, n, add in relocs),
                  len(parts) - 2, index[".text"]))
    names = b"\0".join(n.encode() for n, *_ in parts) + b"\0.shstrtab\0"
    parts.append((".shstrtab", 3, 0, names, 0, 0))
    body, heads = b"", b""
    for n, typ, flags, data, link, info in parts:
        heads += struct.pack("<IIQQQQIIQQ", names.index(b"\0" + n.encode() + b"\0") + 1 if n else 0, typ, flags, 0, 64 + len(body), len(data), link, info, 8, 0)
        body += b"" if typ == 8 else data + bytes(-len(data) % 8)
    return (b"\x7fELF\2\1\1" + bytes(9) + struct.pack("<HHIQQQIHHHHHH", 1, EM_X86_64, 1, 0, 0, 64 + len(body), 0, 64, 0, 0, 64, len(parts), len(parts) - 1)
            + body + heads)


SECTIONS = [(".text", 6), (".data", 3), (".bss", 3), (".rodata", 2), (".wx", 7), (".data.rel.ro", 3), (".data.rel.ro.t", 3), (".tdata", 0x403), (".rodata.str", 0x12)]
FUNC, OBJECT, NOTYPE, SECTION = 2, 1, 0, 3
# what stays compared byte for byte, and the two variables
COMPARED = [("f", ".text", 8, FUNC), ("const", ".rodata", 8, OBJECT), ("wx", ".wx", 8, OBJECT), ("relro", ".data.rel.ro", 8, OBJECT),
            ("vtable", ".data.rel.ro.t", 8, OBJECT), ("tls", ".tdata", 8, OBJECT), ("label", ".data", 0, NOTYPE), ("untyped", ".data", 8, NOTYPE)]
VARIABLES = [("v", ".data", 8, OBJECT), ("b", ".bss", 4, OBJECT)]


def archive(*objects):
    out = b"!<arch>\n"
    for o in [elf(*o) if isinstance(o, tuple) else elf(o) for o in objects]:
        out += b"o/".ljust(48) + str(len(o)).encode().ljust(10) + b"`\n" + o + b"\n" * (len(o) & 1)
    return out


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
    # AArch64: `nop; adr x3, S` for `adrp x3, S; add x3, x3, :lo12:S`, and what is not that pair
    pair, base, to = [(4, 275, 7, 8), (8, 277, 7, 8)], 0x10FF0, 0x10123
    was = bytes(4) + bytes(a | b for a, b in zip(struct.pack("<II", 0x90000003, 0x91000063),
                                                   field_value(EM_AARCH64, 275, to, base + 4) + field_value(EM_AARCH64, 277, to, base + 8)))
    imm21 = to - base - 8
    now = bytes(4) + struct.pack("<II", 0xD503201F, 0x10000003 | (imm21 & 3) << 29 | (imm21 >> 2 & 0x7FFFF) << 5)
    check("adr pair", as_written(EM_AARCH64, now, pair, base), (was, 1))
    check("adr pair as it was", as_written(EM_AARCH64, was, pair, base), (was, 0))
    check("no pair", as_written(EM_AARCH64, now, [pair[0], (8, 277, 7, 9)], base), (now, 0))
    check("no nop", as_written(EM_AARCH64, flipped(4, own=now), pair, base), (flipped(4, own=now), 0))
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
        return (b"\x55\xe8\0\0\0\0\xc3", {2, 3, 4, 5}, [(2, 4, name, -4)], [], 1)

    image = b"\x55\xe8" + field_value(EM_X86_64, 4, at["f"] - 4, 0x4002) + b"\xc3"
    check("the thunk of f", fits(thunk("f"), image, 0x4000, at.get), True)
    check("the thunk of g", fits(thunk("g"), image, 0x4000, at.get), False)
    check("cut short", fits(thunk("f"), image[:-1], 0x4000, at.get), False)
    for i in range(7):
        check(f"a changed byte {i} of the thunk", fits(thunk("f"), flipped(i, 1, image), 0x4000, at.get), False)

    # two fields swapped between two variables: each still names a variable, but not its own
    at.update(LITERAL_MAX=0x7000, LITERAL_MIN=0x7008)

    def bounds(first, second):
        body = b"\x48\x3b\x35" + field_value(EM_X86_64, 2, at[first] - 4, 0x4003) + b"\x48\x3b\x35" + field_value(EM_X86_64, 2, at[second] - 4, 0x400A)
        return (body, {*range(3, 7), *range(10, 14)}, [(3, 2, first, -4), (10, 2, second, -4)], [], 2)

    own, swapped = bounds("LITERAL_MAX", "LITERAL_MIN"), bounds("LITERAL_MIN", "LITERAL_MAX")
    check("the two bounds", fits(own, own[0], 0x4000, at.get), True)
    check("the two bounds swapped", fits(own, swapped[0], 0x4000, at.get), False)

    # `archive_functions`: only a variable is left to its address, and only where that is asked for
    def functions(objects, *variables):
        with tempfile.NamedTemporaryFile() as f:
            f.write(archive(*objects))
            f.flush()
            return sorted(archive_functions(f.name, {n for o in objects for n, *_ in o}, [], *variables))

    variables = {}
    check("compared", functions([COMPARED + VARIABLES], variables), sorted(n for n, *_ in COMPARED))
    check("variables", variables, {"v": 8, "b": 4})
    check("names the code itself calls", functions([COMPARED + VARIABLES]), sorted(n for n, *_ in COMPARED + VARIABLES))
    v, g = VARIABLES[:1], [("v", ".text", 8, FUNC)]
    for name, objects in [("a variable twice", [v, v]), ("a variable, then a function", [v, g]), ("a function, then a variable", [g, v])]:
        try:
            with contextlib.redirect_stdout(io.StringIO()):
                functions(objects, {})
            bad.append(f"{name}: accepted")
        except SystemExit as e:
            check(name, e.code, 2)
    # a function that names a variable of .bss, read from an archive: right by the variable's address alone
    # (.bss has no bytes in the archive: read as contents they would be the next section's)
    with tempfile.NamedTemporaryFile() as f:
        f.write(archive((COMPARED + VARIABLES, [(3, 2, "b", -4)])))
        f.flush()
        variables = {}
        body = archive_functions(f.name, {"f", "b"}, [], variables)["f"]
    check("the .bss variable", (variables, body[2]), ({"b": 4}, [(3, 2, "b", -4)]))
    for name, address, want in [("its address", 0x9000, True), ("one byte off", 0x9001, False), ("another variable's", 0x9008, False)]:
        image = body[0][:3] + field_value(EM_X86_64, 2, address - 4, 0x4003) + body[0][7:]
        check(f".bss: {name}", fits(body, image, 0x4000, {"b": 0x9000}.get), want)
    # a field that leads into a section is checked by a name the section has, one through the global
    # offset table by the word it reads or by the name itself; what has no name is counted
    symbols = COMPARED + VARIABLES + [("S.text", ".wx", 0, SECTION), ("S.bss", ".bss", 0, SECTION), ("S.tls", ".tdata", 0, SECTION)]
    with tempfile.NamedTemporaryFile() as f:
        def fourth(typ, name, add, at=3, more=(), names=symbols):
            f.seek(0)
            f.write(archive((names, [(at, typ, name, add), *more])))
            f.truncate()
            f.flush()
            return archive_functions(f.name, {"f"}, [])["f"]
        into, through, bare = fourth(2, "S.bss", 12), fourth(42, "const", -4), fourth(22, "tls", -4)
        # the only name of .wx is at 4 in it; the second field belongs to the rewritten thread-local call
        late = [s for s in symbols if s[0] != "wx"] + [("late", ".wx", 4, OBJECT, 4)]
        split = symbols + [("text", ".rodata.str", 8, OBJECT), ("S.str", ".rodata.str", 0, SECTION)]
        merged = fourth(2, "S.str", 0, names=split)
        shifted, tls_call = fourth(2, "S.text", 2, names=late), fourth(19, "tls", -4, 0, [(4, 41, "const", -4)])
    check("into a section", into[2:], ([], [(3, False, [("b", 12, 4)])], 1))
    check("through the table", through[2:], ([], [(3, True, [("const", -4, 0)])], 1))
    check("thread-local", bare[2:], ([], [], 1))
    check("into a section, past its name's place", shifted[2:], ([], [(3, False, [("late", -2, 0)])], 1))
    check("into a section the linker splits", merged[2:], ([], [], 1))
    check("a thread-local call", tls_call[2:], ([], [], 2))
    where, words = {"b": 0x9000, "const": 0xA000}.get, {0xB000: 0xA000, 0xB008: 0xA008}.get
    for name, value, want in [("into .bss", 0x9010, True), ("into .bss, past it", 0x9011, False)]:
        image = into[0][:3] + field_value(EM_X86_64, 2, value - 4, 0x4003) + into[0][7:]
        check(f"field {name}", fits(into, image, 0x4000, where, words), want)

    # through the table: the field at 3 of `op` reads it; `now` is what the image has there
    def reads(op, now, value, field=3, after=b"\xc3", words=words):
        code = op + bytes(4) + b"\xc3"
        body = (code, set(range(7)), [], [(3, True, [("const", -4, 0)])], 1)
        return fits(body, now + field_value(EM_X86_64, 2, value - 4, 0x4000 + field) + after, 0x4000, where, words)

    mov, lea, call, jmp = b"\x4c\x8b\x3d", b"\x4c\x8d\x3d", b"\x90\xff\x15", b"\x90\xff\x25"
    for name, got, want in [
        ("the word of const", reads(mov, mov, 0xB000), True), ("called through its word", reads(call, call, 0xB000), True),
        ("another word", reads(mov, mov, 0xB008), False), ("no word", reads(mov, mov, 0xC000), False),
        ("a changed word", reads(mov, mov, 0xB000, words={0xB000: 0xA001}.get), False),
        ("lea of the word", reads(mov, lea, 0xB000), False),
        ("after another field", reads(b"\0\xff\x15", b"\x12\xff\x15", 0xB000), True), ("the word, another prefix", reads(mov, b"\x48\x8b\x3d", 0xB000), False),
        ("lea", reads(mov, lea, 0xA000), True), ("lea, off", reads(mov, lea, 0xA001), False),
        ("lea of another register", reads(mov, b"\x4c\x8d\x35", 0xA000), False), ("lea, another prefix", reads(mov, b"\x48\x8d\x3d", 0xA000), False),
        ("mov kept, straight to const", reads(mov, mov, 0xA000), False),
        ("call", reads(call, b"\x90\x67\xe8", 0xA000), True), ("call, off", reads(call, b"\x90\x67\xe8", 0xA004), False),
        ("indirect call kept, straight to const", reads(call, call, 0xA000), False),
        ("jmp", reads(jmp, b"\x90\xe9", 0xA000, 2, b"\x90\xc3"), True), ("jmp, off", reads(jmp, b"\x90\xe9", 0xA001, 2, b"\x90\xc3"), False),
        ("jmp without its nop", reads(jmp, b"\x90\xe9", 0xA000, 2, b"\xcc\xc3"), False),
    ]:
        check(f"table: {name}", got, want)
    # the image's side
    for name, symbols, want in [
        ("the same", VARIABLES, []), ("another size", [("v", ".data", 4, OBJECT), VARIABLES[1]], ["v"]),
        ("a function", [("v", ".text", 8, FUNC), VARIABLES[1]], ["v"]), ("constant", [("v", ".data.rel.ro", 8, OBJECT), VARIABLES[1]], ["v"]),
        ("missing", VARIABLES[1:], ["v"]), ("two of the name", VARIABLES + v, ["v"]),
    ]:
        check(f"image: {name}", unlike_variables(Elf("image", elf(symbols)), {"v": 8, "b": 4}), want)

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
