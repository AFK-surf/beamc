#!/usr/bin/env python3
"""Linked-image probe: what a running process has against beamc's object, the one the linker read
(ld-map.sh / twin.sh keep a copy). The process is read at its first entry into compiled code and again
when it exits (imgread.py); every address is the link map's plus the load bias. Clauses:

  code     (META-IMAGE, U-IMAGE-LINKED) the `.text` bytes are the object's at every byte no relocation
           covers, in mappings of the executable that are not writable. The object's `.text` is the
           compiler's code (the Lean `Image.text`), then the driver's entry glue and padding; a
           certified build checks that it starts with that code (certified_code.rs, META-DRIVER);
  target   (TCB-LINK, U-LINK-RESOLVE) every relocation of the code holds the address of the symbol it
           names: in the object, its section's address plus its offset; otherwise the address the
           image's symbol table gives the name;
  extern   (TCB-LINK) the code at the address of each symbol the object does not define is the
           function libbeamrt.a defines under that name: its bytes where no relocation of the
           archive's covers them, and in each PC-relative field the address the archive's relocation
           asks for: of the global symbol it names, of a place in a section (taken from a name the
           section has), or of the global offset table's word for a name, which holds the name's
           address. Where the linker went round the table the field holds the name's address and the
           instruction is the one that takes it so (`round_the_table`).
           The functions a field names directly by a global symbol are checked the same way (most
           thunks differ only in the function they call); of the ones those name, and of all that is
           reached through a section or the table, the address is checked, not the content. Nor is
           the content of a variable (`is_variable`): the process changes it, and what it holds is
           META-RT's, not this probe's. Its kind and size are, but for one reached through the
           table; `function_variables` counts those checked so and the log lists them.
           `function_fields_unchecked` counts the other fields, mostly functions of the host's libc
           and constants without a name; also thread-local ones, places in a section the linker
           splits, and names the image has not exactly once. `alike` counts the called names
           whose definition another called name's function would pass for as well;
  table    (TCB-LINK, "tables by address") `.rodata` and `.data.rel.ro` (the program descriptor
           beamrt registers the tables from, and the compiled tables) hold the object's bytes, and
           every relocated word the address of the symbol it names;
  atom     (LoadsImage.loads) the names beamrt registered, in order, are the object's
           `beamc_atom_table`.

A relocation covers the bytes the linker writes: 4 for the PC-relative ones on x86-64, 8 for an
absolute word; on AArch64 the immediate bits of the instruction (`FIELD`), its other bits are compared; a
pair the linker made `nop; adr`, its address in reach, is read as the pair it was (`as_written`).
A relocation type not listed there stops the probe.

Negative control, on every run: one byte or word per clause is changed in the process's own memory and
read back the same way; each clause must report its own change and nothing else.

usage: linkimage.py --obj <beamc's object as linked> --map <link map> --exe <image>
                    --runtime <libbeamrt.a> --layout <layout.py's JSON>
                    [--symfile <symbols>] [--map-obj <regex>] [--object-only] [-o report.json]
--object-only leaves `extern` out: AArch64, where linkrest.py compares the whole runtime with the archive.
exit: 0 every clause holds; 3 a disagreement; 2 the probe could not run or measured nothing.
"""
import argparse, json, os, re, struct, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from check import atom_names  # noqa: E402

EM_X86_64, EM_AARCH64 = 62, 183
# relocation type -> the mask of the bits the linker writes, as the little-endian bytes at r_offset
FIELD = {
    EM_X86_64: {1: b"\xff" * 8, 2: b"\xff" * 4, 4: b"\xff" * 4},  # R_X86_64_64, PC32, PLT32
    EM_AARCH64: {
        257: b"\xff" * 8,  # R_AARCH64_ABS64
        282: struct.pack("<I", 0x03FFFFFF),  # R_AARCH64_JUMP26
        283: struct.pack("<I", 0x03FFFFFF),  # R_AARCH64_CALL26
        275: struct.pack("<I", 0x60FFFFE0),  # R_AARCH64_ADR_PREL_PG_HI21
        277: struct.pack("<I", 0x003FFC00),  # R_AARCH64_ADD_ABS_LO12_NC
    },
}
# The archive's own relocations, for `extern`: type -> (first byte, end) around r_offset the linker
# may write, instruction bytes it may rewrite included (the GOT and TLS relaxations of the x86-64 ABI).
ARCHIVE_SPAN = {
    1: (0, 8), 2: (0, 4), 4: (0, 4), 9: (-2, 4), 10: (0, 4), 11: (0, 4), 41: (-2, 4), 42: (-3, 4),
    19: (-4, 12), 20: (-3, 9), 21: (0, 4), 22: (-3, 4), 23: (0, 4),
}


def fail(msg):
    print(f"linkimage: {msg}")
    sys.exit(2)


class Elf:
    """An ELF64 little-endian file: sections, relocations of a section, symbols."""

    def __init__(self, path, data=None):
        self.data = open(path, "rb").read() if data is None else data
        d = self.data
        if d[:6] != b"\x7fELF\x02\x01":
            fail(f"{path}: not a little-endian ELF64 file")
        self.machine = struct.unpack_from("<H", d, 18)[0]
        shoff = struct.unpack_from("<Q", d, 40)[0]
        size, num, strndx = struct.unpack_from("<HHH", d, 58)
        if num == 0 and shoff:
            num = struct.unpack_from("<Q", d, shoff + 32)[0]
        raw = [struct.unpack_from("<IIQQQQIIQQ", d, shoff + size * i) for i in range(num)]
        names = raw[strndx][4] if num else 0
        self.sections = [(self.cstr(names + s[0]),) + s[1:] for s in raw]

    def cstr(self, at):
        return self.data[at:self.data.index(b"\0", at)].decode()

    def section(self, name):
        found = [(i, s) for i, s in enumerate(self.sections) if s[0] == name]
        if len(found) != 1:
            fail(f"{len(found)} sections named {name}, expected one")
        return found[0]

    def content(self, s):
        return self.data[s[4]:s[4] + s[5]]

    def symbols(self):
        """[(name, value, section index, size, binding, type)], of the one symbol table"""
        out = []
        for s in self.sections:
            if s[1] == 2:  # SHT_SYMTAB
                strs = self.sections[s[6]][4]
                for off in range(s[4], s[4] + s[5], 24):
                    name, info, _, shndx, value, size = struct.unpack_from("<IBBHQQ", self.data, off)
                    out.append((self.cstr(strs + name), value, shndx, size, info >> 4, info & 15))
        return out

    def relocs(self, index):
        """[(offset, type, symbol index, addend)] of the RELA sections that apply to section `index`"""
        out = []
        for s in self.sections:
            if s[1] == 4 and s[7] == index:  # SHT_RELA, sh_info
                for off, info, add in struct.iter_unpack("<QQq", self.content(s)):
                    out.append((off, info & 0xFFFFFFFF, info >> 32, add))
            elif s[1] == 9 and s[7] == index:
                fail("an SHT_REL section applies to the code: not read")
        return out


def fields(machine, relocs, size):
    """offset -> mask byte: the bits a relocation covers"""
    masks = {}
    for off, typ, _, _ in relocs:
        mask = FIELD.get(machine, {}).get(typ)
        if mask is None:
            fail(f"relocation type {typ} (machine {machine}) at {off:#x} of the code: its field is not known")
        if off + len(mask) > size:
            fail(f"the relocation at {off:#x} reaches past the code's end ({size:#x})")
        for i, m in enumerate(mask):
            masks[off + i] = masks.get(off + i, 0) | m
    return masks


def differ(own, image, masks):
    """The offsets at which `image` differs from `own` in a bit no relocation covers (every offset
    past the shorter one when the lengths differ)."""
    out = [i for i, m in masks.items() if i < min(len(own), len(image)) and (own[i] ^ image[i]) & ~m & 0xFF]
    cut = sorted(masks)
    at, n = 0, min(len(own), len(image))
    for stop in cut + [n]:
        stop = min(stop, n)
        if at < stop and own[at:stop] != image[at:stop]:
            out += [i for i in range(at, stop) if own[i] != image[i]]
        at = max(at, stop + 1)
    return sorted(out) + list(range(n, max(len(own), len(image))))


def field_value(machine, typ, value, place):
    """The bytes a relocation of type `typ` at address `place` writes for S + A = `value`
    (under the type's mask)."""
    if typ in (1, 257):
        return struct.pack("<Q", value % 2 ** 64)
    if machine == EM_X86_64:
        return struct.pack("<I", (value - place) % 2 ** 32)
    if typ in (282, 283):
        return struct.pack("<I", (value - place) >> 2 & 0x03FFFFFF)
    if typ == 275:
        pages = (value >> 12) - (place >> 12)
        return struct.pack("<I", (pages & 3) << 29 | (pages >> 2 & 0x7FFFF) << 5)
    return struct.pack("<I", (value & 0xFFF) << 10)


def misresolved(machine, image, relocs, base, value_of):
    """The offsets of the relocations whose field in `image` (at address `base`) is not what their
    symbol's address gives"""
    out = []
    for off, typ, sym, add in relocs:
        mask = FIELD[machine][typ]
        want = field_value(machine, typ, value_of(sym) + add, base + off)
        if any((a ^ b) & m for a, b, m in zip(image[off:off + len(mask)], want, mask)):
            out.append(off)
    return out


def as_written(machine, image, relocs, base):
    """`image`, the bytes of a section at address `base`, with each `nop; adr r, S` a linker makes of
    `adrp r, S; add r, r, :lo12:S` (AArch64, S in reach) put back: (the bytes, how many)"""
    if machine == EM_X86_64:
        return image, 0
    out, n, at = bytearray(image), 0, {r[0]: r for r in relocs if r[1] in (275, 277)}
    for off, typ, sym, add in relocs:
        rest = at.get(off + 4)
        if typ != 275 or rest is None or rest[1:] != (277, sym, add):
            continue
        nop, adr = struct.unpack_from("<II", image, off)
        if nop != 0xD503201F or adr & 0x9F000000 != 0x10000000:
            continue
        reg, imm = adr & 31, (adr >> 5 & 0x7FFFF) << 2 | adr >> 29 & 3
        to = base + off + 4 + imm - ((imm & 1 << 20) << 1)
        pages = (to >> 12) - (base + off >> 12)
        struct.pack_into("<II", out, off, 0x90000000 | reg | (pages & 3) << 29 | (pages >> 2 & 0x7FFFF) << 5,
                         0x91000000 | reg | reg << 5 | (to & 0xFFF) << 10)
        n += 1
    return bytes(out), n


def input_sections(path, obj_name):
    """section name -> (link-time address, size) of the beamc object's input sections, from the link
    map (empty ones left out)"""
    out = {}
    for line in open(path):
        m = re.match(r"\s*([0-9a-f]+)\s+[0-9a-f]+\s+([0-9a-f]+)\s+\d+\s+(" + obj_name + r"):\((\S+)\)\s*$", line)
        if m and int(m.group(2), 16):
            if m.group(4) in out:
                fail(f"the map has two {m.group(4)} input sections of the beamc object")
            out[m.group(4)] = (int(m.group(1), 16), int(m.group(2), 16))
    return out


def is_variable(sec, typ, size):
    """Whether a symbol of type `typ` and size `size` in the section `sec` is a variable the process may
    write: a sized object in a writable section that is neither code, thread-local nor constant once
    relocated (.data.rel.ro is writable in the file only)"""
    write, execute, tls = 1, 4, 0x400
    return (typ == 1 and size > 0 and sec[2] & (write | execute | tls) == write
            and not (sec[0] + ".").startswith(".data.rel.ro."))


def archive_functions(path, names, unsized, variables=None):
    """name -> (bytes, covered offsets, [(offset, type, symbol, addend)], [(offset, through, names)], the
    number of fields) of the functions `names` as the archive defines them. The third lists the
    PC-relative fields that name a global symbol. The fourth lists the others that say where they lead:
    one of `names`, [(symbol, addend, its size if it is a variable's)], each giving the same address;
    `through` the global offset table or not. TLS fields and constants without a name are in neither.
    `unsized` collects the names without a size, whose bytes are taken up to the next symbol;
    `variables`, when given, the variables (`is_variable`) among the names with their sizes, which are
    left out of the result"""
    data, out, at = open(path, "rb").read(), {}, 8
    if data[:8] != b"!<arch>\n":
        fail(f"{path}: not an archive")
    while at + 60 <= len(data):
        size = int(data[at + 48:at + 58])
        body = data[at + 60:at + 60 + size]
        at += 60 + size + (size & 1)
        if body[:4] != b"\x7fELF":
            continue
        elf = Elf(path, body)
        syms = elf.symbols()
        inside_of = {}  # section -> its named symbols
        for s in syms:
            if s[0] and s[5] in (0, 1, 2):
                inside_of.setdefault(s[2], []).append(s)
        for n, value, shndx, sz, bind, kind in syms:
            if n not in names or bind == 0 or not 0 < shndx < 0xFF00:
                continue
            sec = elf.sections[shndx]
            if n in out or variables and n in variables:
                fail(f"{path} defines {n} twice")
            if variables is not None and is_variable(sec, kind, sz):
                variables[n] = sz
                continue
            if not sz:  # an assembly label without a size: up to the next symbol of its section
                unsized.append(n)
                sz = min([v for _, v, x, *_ in syms if x == shndx and v > value] + [sec[5]]) - value
            hidden, refs, more, tls, inside = set(), [], [], set(), 0
            for off, typ, sym, add in elf.relocs(shndx):
                span = ARCHIVE_SPAN.get(typ) if elf.machine == EM_X86_64 else (0, 4)
                if value - 16 <= off < value + sz + 16:
                    if span is None:
                        fail(f"{n}: relocation type {typ} in the archive is not known")
                    hidden.update(range(off + span[0] - value, off + span[1] - value))
                    inside += value <= off < value + sz
                    if typ in (19, 20):  # its `call __tls_get_addr` is rewritten with it
                        tls.update(range(off + span[0] - value, off + span[1] - value))
                    if typ in (2, 4) and elf.machine == EM_X86_64 and syms[sym][4] and value <= off < value + sz:
                        refs.append((off - value, typ, syms[sym][0], add))
                    elif elf.machine == EM_X86_64 and value <= off < value + sz:
                        to, at_, x, _, bound, _ = syms[sym]
                        if typ in (9, 41, 42) and to and bound:
                            more.append((off - value, True, [(to, add, 0)]))
                        elif typ in (2, 4) and 0 < x < 0xFF00 and not elf.sections[x][2] & 0x10:  # SHF_MERGE: the linker splits it
                            more.append((off - value, False, [(s[0], at_ + add - s[1], s[3] if is_variable(elf.sections[x], s[5], s[3]) else 0)
                                                              for s in inside_of.get(x, [])]))
            refs, more = ([r for r in rs if r[0] not in tls] for rs in (refs, more))
            out[n] = (elf.content(sec)[value:value + sz], {h for h in hidden if 0 <= h < sz}, refs, more, inside)
    return out


def same_prefix(code, image, off):
    """Whether the instruction with two bytes before its field at `off` has in `image` the REX prefix it has
    in `code` (any other byte there is the previous instruction's, maybe of a field)"""
    return off < 3 or code[off - 3] >> 4 != 4 or image[off - 3] == code[off - 3]


def round_the_table(code, image, off, field):
    """Whether the instruction of `code` that reads the global offset table through the field at `off` is
    in `image` the one a linker makes of it (x86-64 psABI, B.2) to take the address itself; `field(at)`:
    the field at `at` leads there"""
    op, now = code[off - 2:off], image[off - 2:off]
    if not same_prefix(code, image, off):
        return False
    if op == b"\xff\x15":  # call *f(%rip) -> addr32 call f
        return now == b"\x67\xe8" and field(off)
    if op == b"\xff\x25":  # jmp *f(%rip) -> jmp f; nop
        return now[:1] == b"\xe9" and field(off - 1) and image[off + 3:off + 4] == b"\x90"
    # mov f(%rip), r -> lea f(%rip), r, with the same prefix and register
    return op[:1] == b"\x8b" and now == b"\x8d" + op[1:] and field(off)


def fits(body, image, place, address, held=lambda at: None):
    """Whether the bytes `image` at address `place` start with the function `body` of
    `archive_functions`; `address(name)` is where the image has a symbol, `held(at)` the address in the
    word of the global offset table at `at`. Of `body`'s fourth part, the names `address` knows count"""
    code, hidden, refs, more, _ = body

    def leads(off, typ, n, add):
        return image[off:off + 4] == field_value(EM_X86_64, typ, address(n) + add, place + off)

    def table(off, n, add):
        if held(place + off + struct.unpack("<i", image[off:off + 4])[0] - add) == address(n):
            return image[off - 2:off] == code[off - 2:off] and same_prefix(code, image, off)
        return round_the_table(code, image, off, lambda at: leads(at, 2, n, add))
    return (len(image) >= len(code) and all(a == b or i in hidden for i, (a, b) in enumerate(zip(code, image)))
            and all(leads(*r) for r in refs)
            and all(table(off, n, add) if through else leads(off, 2, n, add) for off, through, [(n, add, _)] in more))


def unlike_variables(image, variables):
    """The names of `variables` (name -> size) that are not, in the linked `image`, one variable of that size"""
    found = {}
    for n, _, x, size, _, kind in image.symbols():
        if n in variables and x:
            found.setdefault(n, []).append(x < len(image.sections) and is_variable(image.sections[x], kind, size) and size == variables[n])
    return sorted(n for n in variables if found.get(n) != [True])


def map_faults(maps, lo, hi, exe):
    """What is wrong with the mappings of [lo, hi): a hole, a writable or non-executable page, another file"""
    out, at = [], lo
    for s, e, perm, path in sorted(maps):
        if e <= at or s >= hi:
            continue
        if s > at:
            out.append(f"no mapping at {at:#x}")
        if "w" in perm or "x" not in perm:
            out.append(f"the code's mapping {s:#x}-{e:#x} is {perm}")
        if os.path.realpath(path) != os.path.realpath(exe):
            out.append(f"the code's mapping {s:#x}-{e:#x} is of {path or 'no file'}")
        at = e
    if at < hi:
        out.append(f"no mapping at {at:#x}")
    return out


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--obj", required=True)
    ap.add_argument("--map", required=True)
    ap.add_argument("--exe", required=True)
    ap.add_argument("--runtime", required=True)
    ap.add_argument("--layout", required=True)
    ap.add_argument("--symfile", help="read the symbols from this file instead of --exe (the twin image's, twin.sh)")
    ap.add_argument("--object-only", action="store_true", help="leave the runtime's functions to linkrest.py (AArch64)")
    ap.add_argument("--map-obj", default=r"\S+\.beamc\.o", help="regex for beamc's object as the map names it")
    ap.add_argument("-o", "--out")
    a = ap.parse_args()
    obj = Elf(a.obj)
    placed = input_sections(a.map, a.map_obj)
    symfile = a.symfile or a.exe
    linked, image = {}, Elf(symfile)
    for n, v, x, *_ in image.symbols():
        if x:
            linked.setdefault(n, set()).add(v)

    def image_symbol(n):
        if len(linked.get(n, ())) != 1:
            fail(f"{len(linked.get(n, ()))} addresses for `{n}` in the image's symbol table, expected one")
        return next(iter(linked[n]))

    # the object's loaded sections with contents: name -> (bytes, link address, relocations, mask)
    secs = {}
    for name in (".text", ".rodata", ".data.rel.ro"):
        index, sec = obj.section(name)
        own = obj.content(sec)
        if name not in placed or placed[name][1] != len(own):
            fail(f"the object's {name} has {len(own)} bytes, the linked one {placed.get(name)}: not the same object")
        relocs = obj.relocs(index)
        secs[name] = (own, placed[name][0], relocs, fields(obj.machine, relocs, len(own)))
    syms = obj.symbols()

    def value_of(i):
        """link-time address of the object's symbol `i`"""
        n, value, shndx, *_ = syms[i]
        if shndx == 0:
            return image_symbol(n)
        name = obj.sections[shndx][0] if shndx < len(obj.sections) else "?"
        if name not in placed:
            fail(f"`{n}` lies in {name}, which the map does not place")
        return placed[name][0] + value

    text, base, relocs, masks = secs[".text"]
    if not relocs or not secs[".data.rel.ro"][2]:
        fail("no relocation in the code or in the tables: nothing measured")
    externs = sorted({syms[r[2]][0] for _, _, rel, _ in secs.values() for r in rel if syms[r[2]][2] == 0})
    called = sorted({syms[r[2]][0] for r in relocs if syms[r[2]][2] == 0})
    unsized = []
    if obj.machine != EM_X86_64 and not a.object_only:
        fail("the runtime's functions are read on x86-64 only: --object-only")
    if a.object_only:
        called = []
    bodies = archive_functions(a.runtime, set(called), unsized)
    lost = [n for n in called if n not in bodies]
    # the functions those name in turn; one the archive does not define (libc) is counted
    inner = {n for b in bodies.values() for _, _, n, _ in b[2]} - set(called)
    variables = {}
    bodies.update(archive_functions(a.runtime, inner, unsized, variables))
    inner -= set(variables)
    # of the names a field may be checked by, one the image has once; a field with none is counted
    for n, (code, hidden, refs, more, fields_in) in bodies.items():
        known = [(off, through, next(([c] for c in named if len(linked.get(c[0], ())) == 1), None)) for off, through, named in more]
        bodies[n] = (code, hidden, refs, [k for k in known if k[2]], fields_in)
        variables.update((k[2][0][0], k[2][0][2]) for k in bodies[n][3] if k[2][0][2])
    other = unlike_variables(image, variables)
    if other:
        fail(f"variables of the archive the image does not have as such: {other[:5]}")
    checked = called + sorted(n for n in inner if n in bodies)
    blank = [n for n in checked if len(bodies[n][1]) == len(bodies[n][0]) and not bodies[n][2] + bodies[n][3]]
    if blank:
        fail(f"no byte and no reference to compare in {blank[:10]}")
    if lost or not called and not a.object_only:
        fail(f"{len(lost)} of the {len(called)} external symbols the code names have no definition in the archive: {lost[:5]}")
    table = [syms[i] for i in range(len(syms)) if syms[i][0] == "beamc_atom_table"]
    if len(table) != 1 or obj.sections[table[0][2]][0] != ".rodata":
        fail("no unique beamc_atom_table in the object's .rodata")
    layout = json.load(open(a.layout))
    if "atoms_program_ptr" not in layout:
        fail(f"the layout has no place for the registered names ({layout.get('atoms_error')})")
    static = image_symbol(next((n for n in linked if n == layout["atoms_table_sym"] or "6beamrt4atom5TABLE" in n), "beamrt::atom::TABLE"))

    # the words of the global offset table those functions read: address -> who reads it (the fields are
    # the executable's, a field the process has otherwise is not the address of one of them)
    exe, slots = Elf(a.exe), {}
    for n in checked:
        for off, through, [(to, add, _)] in bodies[n][3]:
            at = image_symbol(n) + off
            word = next((s for s in exe.sections if s[2] & 4 and s[3] <= at < s[3] + s[5]), None)
            if through and word:
                at += struct.unpack_from("<i", exe.data, word[4] + at - word[3])[0] - add
                if any(s[0].startswith(".got") and s[3] <= at <= s[3] + s[5] - 8 for s in exe.sections):
                    slots.setdefault(at, set()).add(n)
    ranges = ([[secs[n][1], len(secs[n][0])] for n in secs] + [[image_symbol(n), len(bodies[n][0])] for n in checked]
              + [[at, 8] for at in sorted(slots)])
    # the negative control: a code byte outside every field, a field of a call to the runtime, a byte of
    # an external function, a table byte, a relocated word of the descriptor's section, a name's length
    ro, ro_at, _, ro_masks = secs[".rodata"]
    rel, rel_at, rel_relocs, _ = secs[".data.rel.ro"]
    flip = next(i for i in range(len(text) // 2, len(text)) if i not in masks)
    site = next(r[0] for r in relocs if syms[r[2]][2] == 0)
    readers = set().union(*slots.values())
    tamper, noticed = [], []
    if not a.object_only:
        ext = max((i for i in range(len(called)) if called[i] not in readers), key=lambda i: len(bodies[called[i]][0]) - len(bodies[called[i]][1]))
        ext_at = next(i for i in range(len(bodies[called[ext]][0])) if i not in bodies[called[ext]][1])
        # the call inside a thunk: another function that has such a field
        thunk = next((i for i in range(len(called)) if i != ext and bodies[called[i]][2]), None)
        if thunk is None:
            fail("no external function but one names a symbol: the call inside a thunk is not measured")
        # a field that leads into a section, of a third function, and a word of the global offset table
        placed_in = next((i for i, n in enumerate(checked) if i not in (ext, thunk) and n not in readers and any(not r[1] for r in bodies[n][3])), None)
        if placed_in is None or not slots:
            fail(f"no field leads into a section ({placed_in}) or none through the global offset table ({len(slots)} words): not measured")
        slot = min(slots)
        noticed = [n for i, n in enumerate(checked) if i in (ext, thunk, placed_in) or n in slots[slot]]
        tamper = [[ranges[3 + ext][0] + ext_at, 1], [ranges[3 + thunk][0] + bodies[called[thunk]][2][0][0], 1],
                  [ranges[3 + placed_in][0] + next(r[0] for r in bodies[checked[placed_in]][3] if not r[1]), 1], [slot, 1]]
    word = rel_relocs[len(rel_relocs) // 2][0]
    with tempfile.TemporaryDirectory(prefix="linkimage-") as tmp:
        open(f"{tmp}/table", "wb").write(ro[table[0][1]:])
        atoms = atom_names(f"{tmp}/table")
        if not atoms:
            fail("the object's beamc_atom_table does not decode")
        # a byte that no name is read from: the runtime's names point into this table, and `atom` has its own change
        def names_with(i):
            open(f"{tmp}/table", "wb").write((ro[:i] + bytes([ro[i] ^ 1]) + ro[i + 1:])[table[0][1]:])
            return atom_names(f"{tmp}/table")
        ro_flip = next((i for i in [*range(len(ro) // 2, len(ro)), *range(len(ro) // 2)] if i not in ro_masks and names_with(i) == atoms), None)
        if ro_flip is None:
            fail("every byte of .rodata belongs to an atom's name: the control has none to change")
        control = {"code": [flip], "target": [site], "extern": noticed,
                   "table": [f".rodata+{ro_flip:#x}", f".data.rel.ro+{word:#x}"], "atom": [len(atoms) // 2]}
        json.dump({"main": image_symbol("main"), "ranges": ranges,
                   "atoms": [static + layout["atoms_program_ptr"], static + layout["atoms_program_len"]],
                   "tamper": [[base + flip, 1], [base + site, 1], *tamper, [ro_at + ro_flip, 1], [rel_at + word, 8]],
                   "atom": len(atoms) // 2}, open(f"{tmp}/plan.json", "w"))
        env = {**os.environ, "IMGREAD_PLAN": f"{tmp}/plan.json", "IMGREAD_OUT": tmp}
        g = subprocess.run(["gdb", "-q", "-batch", "-ex", f"exec-file {a.exe}", "-ex", f"symbol-file {symfile}",
                            "-x", os.path.join(HERE, "imgread.py")], env=env, capture_output=True, text=True, timeout=1800)
        if not os.path.exists(f"{tmp}/meta.json"):
            fail("gdb did not read the image:\n" + g.stdout[-2000:] + g.stderr[-2000:])
        meta = json.load(open(f"{tmp}/meta.json"))
        if not meta["exit"]:
            fail("the process did not reach exit_group under gdb: the image after the run was not read")
        read = {t: ([open(f"{tmp}/{t}-{i}.bin", "rb").read() for i in range(len(ranges))],
                    json.load(open(f"{tmp}/{t}-atoms.json"))) for t in ("entry", "tamper", "exit")}
    bias = meta["bias"]

    def extern_fits(m, n, im, images):
        """Whether the bytes `im` at the symbol `n` are the function the archive calls `m`"""
        words = {at: struct.unpack("<Q", w)[0] - bias for at, w in zip(sorted(slots), images[3 + len(checked):])}
        return fits(bodies[m], im, image_symbol(n), image_symbol, words.get)

    def judge(images, names):
        """clause -> what fails it"""
        got = dict(zip(secs, images))
        got[".text"], _ = as_written(obj.machine, got[".text"], relocs, base + bias)
        out = {"code": differ(text, got[".text"], masks),
               "target": misresolved(obj.machine, got[".text"], relocs, base + bias, lambda i: value_of(i) + bias),
               "extern": [n for n, im in zip(checked, images[3:]) if not extern_fits(n, n, im, images)], "table": []}
        for name in (".rodata", ".data.rel.ro"):
            own, at, rels, mask = secs[name]
            bad = differ(own, got[name], mask) + misresolved(obj.machine, got[name], rels, at + bias, lambda i: value_of(i) + bias)
            out["table"] += [f"{name}+{i:#x}" for i in bad]
        want = [n.encode() for n in atoms]
        have = [bytes.fromhex(h) for h in names]
        out["atom"] = [i for i in range(max(len(want), len(have))) if want[i:i + 1] != have[i:i + 1]]
        return out

    verdict = {t: judge(*read[t]) for t in read}
    if verdict["entry"] == {k: [] for k in control} and verdict["tamper"] != control:
        fail(f"negative control: changed {control}, reported { {k: v[:5] for k, v in verdict['tamper'].items()} }")
    bad = [f"{t}: {k}: {x if isinstance(x, str) else hex(x)}" for t in ("entry", "exit") for k, v in verdict[t].items() for x in v[:20]]
    for t in ("entry", "exit"):
        bad += [f"{t}: code: {m}" for m in map_faults(meta[t + "_maps"], base + bias, base + bias + len(text), a.exe)]
    # a gate too: names whose bytes do not single them out: another called name's function fits at the same place
    alike = [n for n, im in zip(called, read["entry"][0][3:]) if any(m != n and extern_fits(m, n, im, read["entry"][0]) for m in called)]
    bad += [f"entry: extern: another called name's function would pass for {n}" for n in alike]
    count = {"text": len(text), "code_compared": len(text) - sum(1 for m in masks.values() if m == 0xFF),
             "targets": len(relocs), "targets_in_reach": as_written(obj.machine, read["entry"][0][0], relocs, base + bias)[1], "targets_extern": sum(1 for r in relocs if syms[r[2]][2] == 0), "externs": len(called),
             "functions": len(checked), "function_bytes": sum(len(bodies[n][0]) - len(bodies[n][1]) for n in checked),
             "function_refs": sum(len(bodies[n][2]) + len(bodies[n][3]) for n in checked), "function_slots": len(slots), "function_variables": len(variables),
             "function_fields_unchecked": sum(bodies[n][4] - len(bodies[n][2]) - len(bodies[n][3]) for n in checked), "outside_archive": len(inner) - (len(checked) - len(called)), "alike": len(alike),
             "table_bytes": len(ro) + len(rel), "table_words": len(secs[".rodata"][2]) + len(rel_relocs), "atoms": len(atoms)}
    print("#LINKIMAGE " + " ".join(f"{k}={v}" for k, v in count.items()) + f" bias={bias:#x}")
    for t in ("entry", "exit"):
        print(f"#LINKIMAGE {t}: " + " ".join(f"{k}={len(v)}" for k, v in verdict[t].items()) + " (what fails each clause)")
    if not bad:
        print("#LINKIMAGE control: each clause reported its own change and nothing else")
    if variables:
        print("  extern: variables checked by address, not by content: " + " ".join(f"{n}={s}" for n, s in sorted(variables.items())))
    if unsized:
        print(f"  extern: no size in the archive, compared up to the next symbol: "
              + " ".join(f"{n}={len(bodies[n][0])}" for n in sorted(unsized)[:40]))
    for b in bad[:50]:
        print("  " + b)
    if a.out:
        json.dump({"count": count, "externs": called, "functions": checked, "outside_archive": sorted(n for n in inner if n not in checked), "variables": sorted(variables), "data_externs": [n for n in externs if n not in called], "alike": alike, "unsized": sorted(unsized),
                   "bias": bias, "failures": bad[:200]}, open(a.out, "w"), indent=1)
    sys.exit(3 if bad else 0)


if __name__ == "__main__":
    main()
