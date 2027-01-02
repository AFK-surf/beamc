#!/usr/bin/env python3
"""The link of libbeamrt.a, done again (TCB-LINK, `U-LINK-REST`): every input section the link map takes from the
archive is in the image as the archive has it, each field the linker writes holding what its relocation asks
for. linkimage.py follows calls from the compiled code and stops at the second function; this one starts
from the map, so what reaches a section does not matter.

For each section the map lists that is loaded (debug sections are only counted): its bytes are the archive's wherever no relocation covers them (.bss, .tbss:
its size), and each relocation's field is computed again from the archive's symbols, at the map's addresses:
  R_X86_64_64              the image's dynamic relocation at the word: relative, with that address, or, for a name
                           the archive does not define, against that name
  PC32, PLT32              the address; for a name another file defines, the image's symbol table's, or a PLT
                           entry whose slot the dynamic relocations give that name
  GOTPCREL and its X forms a word of the global offset table that holds the address, or is given the name; where the
                           linker went round the table, the instruction that takes the address so
  TLSGD, TLSLD, DTPOFF32   the local-exec sequences and offsets (an executable's own thread-local block)
Every global name the archive defines is in the image's symbol table at its section's place, and nowhere else.
A name another file defines has to be one the archive defines nowhere, and one that file lets others name. A word may
be left 0 for a weak name that nothing defines. A dynamic relocation that writes into a section of the archive must be
of a word its relocations name.
AArch64: the absolute and place-relative words, the 26-bit branches, the page of an address and its low 12 bits (scaled
by the access), the same of a global offset table's word, and the four instructions that ask for a thread-local offset.
The parts of one name's address that are given apart, wherever they are, are of one place. The linker takes an address in reach by `nop; adr`, and one through the table without it by `adrp; add` or the same `adr`.
A place in a section whose equal pieces the linker merges (SHF_MERGE) is compared by content: the bytes there are
the archive's piece. .eh_frame is put together again by the linker from the records of functions it kept (the map gives
the place of each run of them): a record's bytes are the archive's, its fields hold what their relocations ask for,
and the common entry a function's record points to is the one it has in the archive, and no function kept is without the
record it has there. .eh_frame_hdr, the table the
unwinder searches, lists every record of the image, in order, with its function.

With --run, the image is also run (imgread.py), and at its first entry into compiled code and at its exit every
segment that is not writable, and all that is read-only once relocated (PT_GNU_RELRO, but .dynamic, where the loader
writes for debuggers), holds the file's bytes, a relative relocation's word its address there. A word the loader fills
with a name's address is the host's. One byte of each is changed in the process as a control.

The map is compared with the image's sections: room between two inputs that no alignment explains is reported, and so is
a section that something refers to and the map does not have.

Trusted still: the map otherwise, the host's files, what the linker makes itself (.dynamic, the bounds of the init array,
program headers, the entry point, symbol versions), and what the dynamic loader does.

usage: linkrest.py --map <ld.lld map> --exe <image with its symbols> --runtime <libbeamrt.a> [--run <image>] [-o report.json]

Control, on every run: one place of the image per kind of comparison is changed in memory, and the section or
record it lies in, compared again, must report a difference; put back, none.

exit: 0 the same; 3 a difference; 2 not compared, or a change was not seen.
"""
import argparse, bisect, collections, json, os, re, struct, subprocess, sys, tempfile

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from linkimage import HERE, Elf  # noqa: E402

ALLOC, EXECINSTR, MERGE, STRINGS, TLS = 0x2, 0x4, 0x10, 0x20, 0x400
NOBITS = 8
R64, PC32, PLT32, GOTPCREL, TLSGD, TLSLD, DTPOFF32, GOTPCRELX, REX_GOTPCRELX = 1, 2, 4, 9, 19, 20, 21, 41, 42
GLOB_DAT, JUMP_SLOT, RELATIVE = 6, 7, 8
X86_64, AARCH64 = 62, 183
A_ABS64, A_PREL64, A_PREL32, A_PAGE, A_ADD, A_JUMP, A_CALL, A_GOT_PAGE, A_GOT_LO = 257, 260, 261, 275, 277, 282, 283, 311, 312
A_LDST = {278: 0, 284: 1, 285: 2, 286: 3, 299: 4}  # an access's low 12 bits -> the scale
A_TLS_PAGE, A_TLS_LD, A_TLS_ADD, A_TLS_CALL = 562, 563, 564, 569
NOP = 0xD503201F


def adr(x):
    """The signed 21-bit immediate of an `adr` / `adrp`"""
    v = (x >> 5 & 0x7FFFF) << 2 | x >> 29 & 3
    return v - ((v & 1 << 20) << 1)
INPUT = re.compile(r"\s*([0-9a-f]+)\s+[0-9a-f]+\s+([0-9a-f]+)\s+(\d+)\s+\S.*:\(.+\)$")
LINE = re.compile(r"\s*([0-9a-f]+)\s+[0-9a-f]+\s+([0-9a-f]+)\s+\d+\s+(\S.*)$")


class NotCompared(Exception):
    pass


def members(path):
    """[(member name, Elf)] of an archive; GNU long names"""
    data, at, long, out = open(path, "rb").read(), 8, b"", []
    if data[:8] != b"!<arch>\n":
        raise NotCompared(f"{path}: not an archive")
    while at + 60 <= len(data):
        name, size = data[at:at + 16].decode().rstrip(), int(data[at + 48:at + 58])
        body = data[at + 60:at + 60 + size]
        at += 60 + size + (size & 1)
        if name == "//":
            long = body
        elif re.fullmatch(r"/\d+", name):
            name = long[int(name[1:]):].split(b"/\n", 1)[0].decode()
        name = name.rstrip("/")
        if body[:4] == b"\x7fELF":
            out.append((name, Elf(name, body)))
    return out


def map_sections(path, archive):
    """[(address, size, member, section)] the map takes from the archive"""
    head = re.compile(r".*/?" + re.escape(os.path.basename(archive)) + r"\((.+?)\):\((.+)\)$")
    out = []
    for line in open(path):
        m = LINE.match(line)
        m = m and (m, head.match(m[3]))
        if m and m[1]:
            out.append((int(m[0][1], 16), int(m[0][2], 16), m[1][1], m[1][2]))
    return out


def merged_sections(path):
    """[(name, address, size)] of the sections the linker made of equal pieces"""
    out = []
    for line in open(path):
        m = LINE.match(line)
        if m and (n := re.fullmatch(r"<internal>:\((\.rodata.*)\)", m[3])):
            out.append((n[1], int(m[1], 16), int(m[2], 16)))
    return out


def gaps(path, elf):
    """What the map leaves unsaid of the image's loaded sections: more room between two inputs than the second one's
    alignment takes, or behind the last"""
    out = []
    # .tbss takes no addresses: its own are those of what follows it. An empty one aligns, too: those of one address stay
    # in the map's order, the first of them being what moved it there
    lines = sorted(((int(m[1], 16), int(m[2], 16), int(m[3])) for line in open(path) if ":(.tbss" not in line and (m := INPUT.match(line))),
                   key=lambda line: line[0])
    for sec in elf.sections:
        if not sec[2] & ALLOC or sec[2] & TLS and sec[1] == NOBITS or not sec[5] or sec[0] == ".relro_padding":
            continue  # the padding is the linker's, to the page's end
        at, end = sec[3], sec[3] + sec[5]
        if sec[0] == ".eh_frame" and elf.content(sec)[-4:] == bytes(4):
            end -= 4  # the zero that ends it
        for lo, size, align in lines[bisect.bisect_left(lines, (at,)):]:
            if lo >= end:
                break
            if lo - at >= max(align, 1):
                out.append(f"{sec[0]}: {lo - at:#x} bytes at {at:#x} that the map gives to no input")
            at = max(at, lo + size)
        if at < end:
            out.append(f"{sec[0]}: {end - at:#x} bytes at {at:#x}, its end, that the map gives to no input")
    return out


class Image:
    def __init__(self, path):
        self.elf = Elf(path, bytearray(open(path, "rb").read()))
        d = self.elf.data
        if self.elf.machine not in (X86_64, AARCH64):
            raise NotCompared(f"machine {self.elf.machine}")
        self.relative = RELATIVE if self.elf.machine == X86_64 else 1027
        self.by_name = {R64, GLOB_DAT, JUMP_SLOT} if self.elf.machine == X86_64 else {A_ABS64, 1025, 1026}
        phoff, = struct.unpack_from("<Q", d, 32)
        size, num = struct.unpack_from("<HH", d, 54)
        seg = [struct.unpack_from("<IIQQQQQQ", d, phoff + size * i) for i in range(num)]
        self.load = [(s[3], s[2], s[5], s[6]) for s in seg if s[0] == 1]
        # what nothing may write once the program runs: [(name, address, size)]
        self.fixed = [("segment " + ("r" + "-x"[s[1] & 1]), s[3], s[5]) for s in seg if s[0] == 1 and not s[1] & 2 and s[5]]
        self.fixed += [("relro", s[3], s[5]) for s in seg if s[0] == 0x6474E552]
        tls = [s for s in seg if s[0] == 7]
        # AArch64's thread pointer is 16 bytes, aligned, before the block; x86-64's at its end
        self.tls_at = tls[0][3] - (16 + tls[0][7] - 1) // tls[0][7] * tls[0][7] if tls else None
        self.tls_end = (tls[0][3] + tls[0][6] + tls[0][7] - 1) // tls[0][7] * tls[0][7] if tls else None
        self.dyn = {}
        dynsym = [s for s in self.elf.sections if s[1] == 11]
        strs = self.elf.sections[dynsym[0][6]][4] if dynsym else 0
        self.dynamic = {self.elf.cstr(strs + struct.unpack_from("<I", d, dynsym[0][4] + i)[0]) for i in range(24, dynsym[0][5], 24)} if dynsym else set()
        for s in self.elf.sections:
            if s[1] == 4 and s[2] & ALLOC:
                for off, info, add in struct.iter_unpack("<QQq", self.elf.content(s)):
                    name = None
                    if info >> 32:
                        n, = struct.unpack_from("<I", d, dynsym[0][4] + 24 * (info >> 32))
                        name = self.elf.cstr(strs + n)
                    if off in self.dyn:
                        raise NotCompared(f"two dynamic relocations at {off:#x}")
                    self.dyn[off] = (info & 0xFFFFFFFF, name, add)
        # packed relative relocations (SHT_RELR): an even entry is the address of one, an odd one a map of the 63
        # words after it; what is relocated is the word's own content
        for s in self.elf.sections:
            if s[1] == 19 and s[2] & ALLOC:
                at, places = 0, []
                for e, in struct.iter_unpack("<Q", self.elf.content(s)):
                    if e & 1:
                        places += [at + 8 * k for k in range(63) if e >> (k + 1) & 1]
                        at += 8 * 63
                    else:
                        places.append(e)
                        at = e + 8
                for at in places:
                    if at in self.dyn:
                        raise NotCompared(f"two dynamic relocations at {at:#x}")
                    self.dyn[at] = (self.relative, None, struct.unpack("<Q", self.read(at, 8))[0])
        self.tls_from = tls[0][3] if tls else 0
        self.names = collections.defaultdict(set)
        # local symbols are kept: LLD emits __CortexA53843419_* erratum trampolines as local
        self.a53_843419 = {}
        for n, value, shndx, sym_size, _, _ in self.elf.symbols():
            if n.startswith("__CortexA53843419_") and 0 < shndx < 0xFF00:
                self.a53_843419[value] = sym_size
        # of another file only what it lets others name: a hidden symbol is local in the image, with its visibility
        seen = [o for s in self.elf.sections if s[1] == 2 for o in d[s[4] + 5:s[4] + s[5]:24]]
        for (n, value, shndx, _, bind, kind), other in zip(self.elf.symbols(), seen):
            if n and (bind or other & 3) and (0 < shndx < 0xFF00 or shndx == 0xFFF1):
                self.names[n].add(value + (self.tls_from if kind == 6 else 0))  # a thread-local one's is its offset

    def read(self, addr, n):
        for lo, off, filesz, memsz in self.load:
            if lo <= addr and addr + n <= lo + memsz:
                got = self.elf.data[off + addr - lo:off + min(addr - lo + n, filesz)] if addr - lo < filesz else b""
                return got + b"\0" * (n - len(got))
        return None

    def offset(self, addr):
        """The file offset of the byte at `addr`"""
        return next(off + addr - lo for lo, off, filesz, _ in self.load if lo <= addr < lo + filesz)

    def s32(self, addr):
        b = self.read(addr, 4)
        return None if b is None else struct.unpack("<i", b)[0]

    def slot(self, addr):
        """What the loader puts in the word at `addr`: ("address", value), ("name", name, addend) or ("other", type, name)"""
        r = self.dyn.get(addr)
        if r is None:
            b = self.read(addr, 8)
            return ("word", None if b is None else struct.unpack("<Q", b)[0])
        if r[0] == self.relative:
            return ("address", r[2])
        if r[0] not in self.by_name:
            return ("other", r[0], r[1])
        return ("name", r[1], r[2])

    def plt_name(self, addr):
        """The name the PLT entry at `addr` jumps to, or None"""
        if self.elf.machine == AARCH64:
            at = addr + 4 * (self.read(addr, 4) == b"\x5f\x24\x03\xd5")  # bti c
            x = struct.unpack("<4I", self.read(at, 16) or bytes(16))
            # adrp x16, page; ldr x17, [x16, lo]; add x16, x16, lo; br x17
            if x[0] & 0x9F00001F != 0x90000010 or x[1] & 0xFFC003FF != 0xF9400211 or x[2] & 0xFFC003FF != 0x91000210 or x[3] != 0xD61F0220:
                return None
            s = self.slot((at & ~0xFFF) + (adr(x[0]) << 12) + (x[1] >> 10 & 0xFFF) * 8)
            return s[1] if s[0] == "name" and s[2] == 0 else None
        b = self.read(addr, 16) or b""
        for at in ((0, 4) if b[:4] == b"\xf3\x0f\x1e\xfa" else (0,)):  # endbr64
            if b[at:at + 2] == b"\xff\x25":
                s = self.slot(addr + at + 6 + struct.unpack_from("<i", b, at + 2)[0])
                return s[1] if s[0] == "name" and s[2] == 0 else None
        return None


class Link:
    def __init__(self, runtime, sections, image, merged):
        self.image, self.objs, self.merged = image, members(runtime), merged
        self.index = {}  # what `places` found; dropped when the control changes the image
        self.one = {}  # a name (with its addend) -> the places every part of its address read so far can be of
        self.at, self.where = {}, {}  # (object, section index) -> address; name -> (object, section, value)
        self.bad, self.n = [], collections.Counter()
        self.kinds = collections.Counter()
        self.first = {}  # kind of comparison -> (what to compare again, how to change the image and back)
        by_name = collections.defaultdict(list)
        for k, (name, elf) in enumerate(self.objs):
            by_name[name].append(k)
        self.syms = [elf.symbols() for _, elf in self.objs]
        self.kept, self.frames = [], []
        self.weak = 2  # the binding of a name that may be absent; the control takes another
        self.defines = {s[0] for syms in self.syms for s in syms if s[0] and s[4] and 0 < s[2] < 0xFF00}
        self.asked, self.unwound = set(), set()  # words the archive's relocations name; records of .eh_frame compared
        self.host = collections.Counter()  # names the image has from a file linked in that is not the archive
        used = set()
        for addr, size, member, sec in sections:
            if m := re.fullmatch(r"\.eh_frame\+0x([0-9a-f]+)", sec):
                found = [(k, i) for k in by_name[member] for i, s in enumerate(self.objs[k][1].sections) if s[0] == ".eh_frame"]
                if len(found) != 1:
                    raise NotCompared(f"{len(found)} .eh_frame sections named {member} in the archive")
                self.frames.append((addr, size, found[0], int(m[1], 16)))
                continue
            found = [(k, i) for k in by_name[member] for i, s in enumerate(self.objs[k][1].sections)
                     if s[0] == sec and s[2] & ALLOC and (k, i) not in used and s[5] == size]
            if not found and any(s[0] == sec and not s[2] & ALLOC for k in by_name[member] for s in self.objs[k][1].sections):
                self.n["sections never loaded (debug)"] += 1
                continue
            if not found:
                raise NotCompared(f"{member}:({sec}) of {size} bytes is in the map and not in the archive")
            if len(found) > 1:
                self.n["one of several with its name and size"] += 1
            used.add(found[0])
            self.at[found[0]] = addr
            self.kept.append((addr, size, found[0]))
        for k in range(len(self.objs)):
            for s in self.syms[k]:
                if s[0] and s[4] and 0 < s[2] < 0xFF00 and (k, s[2]) in self.at:
                    self.where.setdefault(s[0], []).append((k, s[2], s[1]))

    def fail(self, where, msg):
        self.bad.append(f"{where}: {msg}")

    def note(self, kind, addr):
        """The first place of a kind is where the control changes the image's byte at `addr`"""
        self.first.setdefault(kind, (self.now, "byte", addr))

    def controls(self):
        """The kinds whose change was not seen, or left a mark"""
        out, bad, n, kinds, one = [], self.bad, self.n.copy(), self.kinds.copy(), self.one
        d = self.image.elf.data
        for kind, (again, how, at) in list(self.first.items()):
            seen = []
            for change in (None, True, False):
                self.bad = []
                self.index, self.one = {}, dict(one)
                if change is None:
                    pass
                elif how == "byte":
                    d[self.image.offset(at)] ^= 1
                elif how == "lost" and change:
                    old = self.image.dyn.pop(at)
                elif how == "name":
                    if change:
                        old, self.image.names[at] = self.image.names[at], {v + 4 for v in self.image.names[at]}
                    else:
                        self.image.names[at] = old
                elif how == "forget":
                    self.unwound ^= {at}
                elif how == "added":
                    if change:
                        self.image.dyn[at] = (self.image.relative, None, at)
                    else:
                        del self.image.dyn[at]
                elif how == "weak":
                    self.weak ^= 1
                elif change:
                    old, self.image.dyn[at] = self.image.dyn[at], self.other(self.image.dyn[at])
                else:
                    self.image.dyn[at] = old
                again()
                seen.append(len(self.bad))
            if seen[1] <= seen[0] or seen[2] != seen[0]:
                out.append(f"{kind}: {seen[0]} differences, {seen[1]} with one change more, {seen[2]} once it was put back")
        self.bad, self.n, self.kinds, self.one = bad, n, kinds, one
        return out

    @staticmethod
    def other(r):
        """The dynamic relocation leading somewhere else"""
        return (r[0], r[1] and r[1] + "_", r[2] + (0 if r[1] else 8))

    def target(self, k, sym, add):
        """What the symbol and addend stand for: ("at", address), ("piece", bytes) in a merged section, or ("name", name)"""
        name, value, shndx, _, bind, kind = self.syms[k][sym]
        if 0 < shndx < 0xFF00:
            if (k, shndx) in self.at:
                return ("at", self.at[k, shndx] + value + add)
            sec = self.objs[k][1].sections[shndx]
            if sec[2] & MERGE:
                return ("piece", k, shndx, value, add, kind)
            if not (bind and name):
                return ("gone", f"{sec[0]}+{value + add:#x}")
        elif shndx == 0xFFF1:
            return ("at", value + add)
        here = self.where.get(name, [])
        if here:
            if len({self.at[o, s] + v for o, s, v in here}) > 1:
                return ("gone", f"{name}, defined in {len(here)} sections of the image")
            o, s, v = here[0]
            return ("at", self.at[o, s] + v + add)
        if name in self.defines:
            return ("gone", f"{name}, which the archive defines")
        return ("name", name, add, bind == self.weak)

    def piece(self, k, shndx, off):
        """The merged piece of a section that holds `off`: (its bytes, the offset in it)"""
        sec = self.objs[k][1].sections[shndx]
        body, ent = self.objs[k][1].content(sec), sec[9]
        if not 0 <= off < len(body):
            return None
        if sec[2] & STRINGS:
            if ent != 1:
                raise NotCompared(f"merged strings of {ent}-byte characters")
            lo, hi = body.rfind(b"\0", 0, off) + 1, body.index(b"\0", off) + 1
        else:
            lo = off // ent * ent
            hi = lo + ent
        return body[lo:hi], off - lo

    def leads(self, where, addr, to):
        """Is `addr` the place `to` stands for, its addend added?"""
        if to[0] == "at":
            if addr != to[1]:
                self.fail(where, f"leads to {addr:#x}, not {to[1]:#x}")
        elif to[0] == "piece":
            _, k, shndx, value, add, kind = to
            # the linker takes a section symbol's addend as part of the place in the section, a named symbol's not
            inside, add = (value + add, 0) if kind == 3 else (value, add)
            got = self.piece(k, shndx, inside)
            if got is None:
                return self.fail(where, f"names place {inside:#x} of a merged section")
            body, off = got
            place = addr - add - off
            self.note("merged piece", place)
            if self.image.read(place, len(body)) != body:
                self.fail(where, f"leads to {addr:#x}, which does not hold the archive's {body[:24]!r}")
            self.n["pieces"] += 1
        elif to[0] == "gone":
            self.fail(where, f"names {to[1]}, which the map does not have")
        else:
            _, name, add, _ = to
            if self.image.plt_name(addr - add) == name:
                self.n["plt"] += 1
            elif addr - add in self.image.names.get(name, ()):
                self.n["host, linked in"] += 1
                self.host[name] += 1
            else:
                self.fail(where, f"leads to {addr:#x}, which is not {name}")

    def word(self, where, addr, to):
        """The loaded word at `addr` stands for `to`"""
        s = self.image.slot(addr)
        self.asked.add(addr)
        if s[0] == "name":
            self.first.setdefault("dynamic relocation, lost", (self.now, "lost", addr))
        if s[0] != "word":
            self.first.setdefault(f"dynamic relocation, {to[0]}", (self.now, "dyn", addr))
        if to[0] == "name":
            _, name, add, weak = to
            if s == ("name", name, add):
                self.n["words by name"] += 1
            elif s[0] == "address" and s[1] - add in self.image.names.get(name, ()):
                self.n["words to the host's, linked in"] += 1
                self.host[name] += 1
            elif s == ("word", 0) and weak and name not in self.image.names and name not in self.image.dynamic:
                self.n["words of an absent weak name"] += 1
                self.first.setdefault("absent name", (self.now, "weak", addr))
            else:
                self.fail(where, f"holds {s}, not {name}+{add}")
        elif s[0] != "address":
            self.fail(where, f"holds {s}, not an address of the image")
        else:
            self.leads(where, s[1], to)

    def section(self, addr, size, key):
        self.now = lambda: self.section(addr, size, key)
        k, i = key
        name, elf = self.objs[k]
        if elf.machine != self.image.elf.machine:
            raise NotCompared(f"{name} is of machine {elf.machine}")
        sec = elf.sections[i]
        self.kinds[re.match(r"\.[a-z_]*(\.rel\.ro)?", sec[0])[0]] += 1
        self.n["sections"] += 1
        if sec[1] == NOBITS:
            self.n["bytes reserved"] += size
            return
        own, img = elf.content(sec), self.image.read(addr, size)
        if img is None:
            return self.fail(sec[0], f"{addr:#x} is not in the image")
        self.start = addr
        hidden, skip = bytearray(size), set()
        relocs = sorted(elf.relocs(i))
        a64, done = elf.machine == AARCH64, 0
        for i, (off, typ, sym, add) in enumerate(relocs):
            where, at = f"{sec[0]}+{off:#x} (type {typ})", addr + off
            if off in skip or i < done:
                continue
            self.n["fields"] += 1
            if a64:
                if typ == A_ABS64:
                    typ = R64
                elif typ == A_PREL32:
                    typ = PC32
                elif typ == A_PREL64:
                    self.note(f"field {typ}", at)
                    hidden[off:off + 8] = b"\1" * 8
                    self.leads(where, at + struct.unpack("<q", self.image.read(at, 8))[0], self.target(k, sym, add))
                    continue
                elif typ in (A_PAGE, A_ADD, A_JUMP, A_CALL, A_GOT_PAGE, A_GOT_LO, A_TLS_PAGE, A_TLS_LD, A_TLS_ADD, A_TLS_CALL, *A_LDST):
                    done = i + self.a64(where, k, addr, own, img, relocs, i, hidden)
                    self.n["fields"] += done - i - 1
                    continue
                else:
                    raise NotCompared(f"{where}: relocation type not known")
            if typ in (PC32, PLT32, DTPOFF32) or typ in (GOTPCREL, GOTPCRELX, REX_GOTPCRELX):
                self.note(f"field {typ}", at)
            if typ == R64:
                hidden[off:off + 8] = b"\1" * 8
                self.word(where, at, self.target(k, sym, add))
            elif typ in (PC32, PLT32):
                hidden[off:off + 4] = b"\1" * 4
                self.leads(where, at + self.image.s32(at), self.target(k, sym, add))
            elif typ in (GOTPCREL, GOTPCRELX, REX_GOTPCRELX):
                hidden[off:off + 4] = b"\1" * 4
                self.got(where, k, sym, add, own, img, off, at, typ, hidden)
            elif typ == TLSGD:
                self.tls(where, img, off - 4, b"\x64\x48\x8b\x04\x25\0\0\0\0\x48\x8d\x80", hidden, 16)
                self.tpoff(where, at + 8, self.target(k, sym, 0))
                skip.add(off + 8)
            elif typ == TLSLD:
                self.tls(where, img, off - 3, b"\x66\x66\x66\x64\x48\x8b\x04\x25\0\0\0\0", hidden, 12)
                skip.add(off + 5)
            elif typ == DTPOFF32:
                hidden[off:off + 4] = b"\1" * 4
                self.tpoff(where, at, self.target(k, sym, add))
            else:
                raise NotCompared(f"{where}: relocation type not known")
        if a64 and sec[2] & EXECINSTR:
            for off in range(0, size - 3, 4):
                if not any(hidden[off:off + 4]) and own[off:off + 4] != img[off:off + 4]:
                    if self.a53_843419_trampoline(addr + off, own, img, off):
                        hidden[off:off + 4] = b"\1" * 4
        self.n["bytes"] += size - sum(hidden)
        if 0 in hidden:
            self.note("bytes of " + re.match(r"\.[a-z_]*(\.rel\.ro)?", sec[0])[0], addr + hidden.index(0))
        if any(a != b and not h for a, b, h in zip(own, img, hidden)):
            at = next(j for j in range(size) if own[j] != img[j] and not hidden[j])
            self.fail(f"{name}:({sec[0]})", f"byte {at:#x} is {img[at]:#04x}, the archive's {own[at]:#04x}")

    def a53_843419_trampoline(self, at, own, img, off):
        """True only when an unrelocated AArch64 .text word is a strict Cortex-A53 843419 trampoline:
        1) unconditional B <target> to a __CortexA53843419_* symbol (size 0 or 8);
        2) preceding ADRP at page offset 0xff8 or 0xffc within the erratum window (8 or 12 bytes before);
        3) target holds strictly 2 instructions: the exact original 4B word, then B (at + 4)."""
        if at % 4 != 0 or off % 4 != 0 or off + 4 > len(own):
            return False
        x, y = struct.unpack_from("<I", img, off)[0], struct.unpack_from("<I", own, off)[0]
        if x >> 26 != 5:
            return False
        patch = at + ((x & 0x3FFFFFF) - ((x & 1 << 25) << 1)) * 4
        sym_size = self.image.a53_843419.get(patch)
        if sym_size is None or sym_size not in (0, 8):
            return False
        has_adrp = False
        for delta in (8, 12):
            prev_at = at - delta
            if prev_at & 0xFFF not in (0xFF8, 0xFFC):
                continue
            prev_b = img[off - delta:off - delta + 4] if off >= delta else self.image.read(prev_at, 4)
            if prev_b and len(prev_b) == 4 and (struct.unpack("<I", prev_b)[0] & 0x9F000000) == 0x90000000:
                has_adrp = True
                break
        if not has_adrp:
            return False
        tramp = self.image.read(patch, 8)
        if not tramp or len(tramp) != 8:
            return False
        moved, back = struct.unpack("<II", tramp)
        disp = at - patch
        if disp % 4 != 0 or not (-(1 << 25) <= disp // 4 < (1 << 25)):
            return False
        want_back = 0x14000000 | ((disp // 4) & 0x3FFFFFF)
        if moved != y or back != want_back:
            return False
        self.note("branch back from a moved access", patch + 4)
        self.note("moved access", patch)
        self.n["accesses moved (erratum 843419)"] += 1
        return True

    def places(self, to, through):
        """The addresses that stand for `to`; `through`: of the table's words that do"""
        if through:
            if "got" not in self.index:
                got = self.index["got"] = collections.defaultdict(set)
                for sec in self.image.elf.sections:
                    if sec[0] == ".got":  # .got.plt is the PLT's own, whatever name it holds
                        for at in range(sec[3], sec[3] + sec[5], 8):
                            got[self.image.slot(at)].add(at)
            got = self.index["got"]
            if to[0] == "at":
                return got.get(("address", to[1]), set())
            if to[0] == "name":
                here = got.get(("name", to[1], 0), set()) | {a for v in self.image.names.get(to[1], ()) for a in got.get(("address", v), ())}
                return here or (got.get(("word", 0), set()) if to[3] and to[1] not in self.image.names and to[1] not in self.image.dynamic else set())
            return set()
        if to[0] == "at":
            return {to[1]}
        if to[0] == "name":
            return {v + to[2] for v in self.image.names.get(to[1], ())}
        if to[0] == "piece":
            _, k, shndx, value, add, kind = to
            inside, add = (value + add, 0) if kind == 3 else (value, add)
            got, sec = self.piece(k, shndx, inside), self.objs[k][1].sections[shndx]
            if got is None:
                return set()
            if (sec[0], sec[9]) not in self.index:
                pieces = self.index[sec[0], sec[9]] = collections.defaultdict(set)
                for name, at, size in self.merged:
                    if name == sec[0]:
                        body, i = self.image.read(at, size), 0
                        while i < size:
                            n = body.index(b"\0", i) + 1 - i if sec[2] & STRINGS else sec[9]
                            pieces[bytes(body[i:i + n])].add(at + i)
                            i += n
            self.n["pieces"] += 1
            return {p + got[1] + add for p in self.index[sec[0], sec[9]].get(bytes(got[0]), ())}
        return set()

    def a64(self, where, k, addr, own, img, relocs, i, hidden):
        """One relocation of AArch64 code, or the two of a pair the linker rewrote; how many were read"""
        off, typ, sym, add = relocs[i]
        at = addr + off
        x, y = struct.unpack_from("<I", img, off)[0], struct.unpack_from("<I", own, off)[0]
        if x >> 26 == 5 and (typ in A_LDST or typ == A_GOT_LO):
            # the linker's way round Cortex-A53 erratum 843419, an access near the start of a page (or one that was
            # there before later passes moved the code): it is a branch to a copy of it, followed by the branch back
            patch = at + ((x & 0x3FFFFFF) - ((x & 1 << 25) << 1)) * 4
            moved, back = struct.unpack("<II", self.image.read(patch, 8) or bytes(8))
            if back != 0x14000000 | (at - patch) // 4 & 0x3FFFFFF:
                self.fail(where, f"a branch to {patch:#x}, which does not branch back")
            self.note("branch back from a moved access", patch + 4)
            self.note("moved access", patch)
            self.n["accesses moved (erratum 843419)"] += 1
            x = moved
        def fixed(mask):
            """Outside `mask` the instruction is the archive's"""
            hidden[off:off + 4] = b"\1" * 4
            if (x ^ y) & ~mask & 0xFFFFFFFF:
                self.fail(where, f"the instruction {y:#010x} became {x:#010x}")
        self.note(f"field {typ}", at)
        if typ in (A_CALL, A_JUMP):
            fixed(0x03FFFFFF)
            to = x & 0x3FFFFFF
            self.leads(where, at + (to - ((to & 1 << 25) << 1)) * 4, self.target(k, sym, add))
            return 1
        if typ in (A_TLS_PAGE, A_TLS_LD, A_TLS_ADD, A_TLS_CALL):
            hidden[off:off + 4] = b"\1" * 4
            to = self.target(k, sym, add)
            if to[0] != "at" or self.image.tls_at is None:
                self.fail(where, f"a thread-local name the archive does not define: {to}")
                return 1
            v = to[1] - self.image.tls_at
            want = {A_TLS_PAGE: 0xD2A00000 | (v >> 16 & 0xFFFF) << 5, A_TLS_LD: 0xF2800000 | (v & 0xFFFF) << 5}.get(typ, NOP)
            self.n["tls"] += 1
            if x != want or not 0 <= v < 1 << 32:
                self.fail(where, f"thread-local offset {v:#x}: {x:#010x}, not {want:#010x}")
            return 1
        through = typ in (A_GOT_PAGE, A_GOT_LO)
        to = self.target(k, sym, 0 if through else add)
        if through and add:
            raise NotCompared(f"{where}: an addend through the table")
        # a pair the linker may rewrite: the page, and right after it the rest, in the same register
        after = relocs[i + 1] if i + 1 < len(relocs) else None
        pair = (after and after[0] == off + 4 and after[2:] == (sym, add) and (typ, after[1]) in ((A_PAGE, A_ADD), (A_GOT_PAGE, A_GOT_LO)))
        if pair:
            x2, y2 = struct.unpack_from("<I", img, off + 4)[0], struct.unpack_from("<I", own, off + 4)[0]
            reg = y & 31
            same = y2 & 31 == reg and y2 >> 5 & 31 == reg
            by_adr = x == NOP and x2 & 0x9F00001F == 0x10000000 | reg
            by_add = through and x & 0x9F00001F == 0x90000000 | reg and x2 & 0xFFC003FF == 0x91000000 | reg << 5 | reg
            if same and (by_adr or by_add):
                hidden[off:off + 8] = b"\1" * 8
                self.n["round the table" if through else "pairs in reach"] += 1
                self.note("pair by " + ("adr" if by_adr else "adrp"), at + 4)
                self.leads(where, at + 4 + adr(x2) if by_adr else (at & ~0xFFF) + (adr(x) << 12) + (x2 >> 10 & 0xFFF), to)
                return 2
            # not rewritten: the two give the whole address
            by_page = x & 0x9F00001F == 0x90000000 | reg and x2 & 0xFFC003FF == (0xF9400000 if through else 0x91000000) | reg << 5 | reg
            if same and by_page:
                hidden[off:off + 8] = b"\1" * 8
                self.n["got" if through else "pairs"] += 1
                self.note("pair by page" + (" of the table" if through else ""), at + 4)
                to_at = (at & ~0xFFF) + (adr(x) << 12) + ((x2 >> 10 & 0xFFF) << (3 if through else 0))
                self.word(where, to_at, to) if through else self.leads(where, to_at, to)
                return 2
        # apart: each gives its part of the address. Several places may stand for the same (two names of one address
        # have two words of the table), but the linker gives a name one of them: all parts of that name's address, in
        # whatever section, are of one place, so any page and any low bits of it that the code puts together are too
        want = self.places(to, through)
        self.n["parts of an address, several places"] += len(want) > 1
        self.n["got"] += through
        if typ in (A_PAGE, A_GOT_PAGE):
            fixed(0x60FFFFE0)
            page = (at & ~0xFFF) + (adr(x) << 12)
            fit = {w for w in want if w & ~0xFFF == page}
        else:
            fixed(0x003FFC00)
            low = (x >> 10 & 0xFFF) << (3 if typ == A_GOT_LO else A_LDST.get(typ, 0))
            fit = {w for w in want if w & 0xFFF == low}
        if not fit:
            self.fail(where, f"{x:#010x} at {at:#x} does not lead to {[hex(w) for w in sorted(want)[:3]]}")
            return 1
        name, bind = self.syms[k][sym][0], self.syms[k][sym][4]
        key = (through, name if name and bind else (k, sym), add)
        one = fit & self.one.get(key, fit)
        if one:
            self.one[key] = one
        else:
            self.fail(where, f"{x:#010x} at {at:#x} is of {[hex(w) for w in sorted(fit)[:3]]}, the other parts of {to[:2]} of "
                             f"{[hex(w) for w in sorted(self.one[key])[:3]]}")
        return 1

    def got(self, where, k, sym, add, own, img, off, at, typ, hidden):
        to = self.target(k, sym, 0)
        field = self.image.s32(at)
        if own[off - 2:off] == img[off - 2:off]:
            self.n["got"] += 1
            return self.word(where, at + field - add, to)
        if typ == GOTPCREL:
            return self.fail(where, "the instruction before the field was changed")
        self.n["round the table"] += 1
        op, modrm = own[off - 2], own[off - 1]
        if op == 0x8B and img[off - 2] == 0x8D and img[off - 1] == modrm:  # mov foo@GOT, r -> lea foo, r
            hidden[off - 2] = 1
            self.leads(where, at + field - add, to)
        elif (op, modrm) == (0xFF, 0x15) and img[off - 2:off] == b"\x67\xe8":  # call *foo@GOT -> addr32 call foo
            hidden[off - 2:off] = b"\1\1"
            self.leads(where, at + field - add, to)
        elif (op, modrm) == (0xFF, 0x25) and img[off - 2] == 0xE9 and img[off + 3] == 0x90:  # jmp *foo@GOT -> jmp foo; nop
            hidden[off - 2:off] = b"\1\1"
            self.leads(where, at + 3 + struct.unpack("<i", self.image.read(at - 1, 4))[0], to)
        else:
            self.fail(where, f"{own[off - 3:off].hex()} became {img[off - 3:off].hex()}: not a known way round the table")

    def tls(self, where, img, lo, want, hidden, n):
        hidden[lo:lo + n] = b"\1" * n
        self.note(f"thread-local sequence of {n}", self.start + lo)
        self.n["tls"] += 1
        if img[lo:lo + len(want)] != want:
            self.fail(where, f"the thread-local sequence is {img[lo:lo + n].hex()}")

    def tpoff(self, where, at, to):
        if to[0] != "at" or self.image.tls_end is None:
            return self.fail(where, f"a thread-local name the archive does not define: {to}")
        if self.image.s32(at) != to[1] - self.image.tls_end:
            self.fail(where, f"thread-local offset {self.image.s32(at)}, not {to[1] - self.image.tls_end}")


    def record(self, where, addr, own, at, relocs, k, cie):
        """One record of .eh_frame, at `at` in the archive's section `own` and at `addr` in the image. `cie`: it is a
        common entry (its second word 0), else that word leads to one"""
        n = 4 + struct.unpack_from("<I", own, at)[0]
        img, hidden = self.image.read(addr, n), bytearray(n)
        if img is None:
            return self.fail(where, f"{addr:#x} is not in the image")
        if not cie:
            hidden[4:8] = b"\1" * 4
        for off, typ, sym, add in relocs:
            if not at <= off < at + n:
                continue
            wide = {(X86_64, PC32): 4, (X86_64, 24): 8, (AARCH64, A_PREL32): 4, (AARCH64, A_PREL64): 8}.get((self.image.elf.machine, typ))
            if not wide:
                raise NotCompared(f"{where}: relocation type {typ} in .eh_frame")
            hidden[off - at:off - at + wide] = b"\1" * wide
            self.n["fields"] += 1
            place = addr + off - at
            self.note(f"field of {wide} of " + ("a common entry" if cie else "an unwind record"), place)
            self.leads(where, place + int.from_bytes(self.image.read(place, wide), "little", signed=True), self.target(k, sym, add))
        self.n["bytes"] += n - sum(hidden)
        self.note("bytes of a common entry" if cie else "bytes of an unwind record", addr + n - 1)
        if any(a != b and not h for a, b, h in zip(own[at:at + n], img, hidden)):
            self.fail(where, f"the record at {addr:#x} is not the archive's")

    def frame(self, addr, size, key, at):
        self.now = lambda: self.frame(addr0, size, key, at0)
        addr0, at0 = addr, at
        k, i = key
        name, elf = self.objs[k]
        own, relocs = elf.content(elf.sections[i]), elf.relocs(i)
        self.n["runs of .eh_frame"] += 1
        end = addr + size
        while addr < end:
            n, back = struct.unpack_from("<II", own, at)
            where = f"{name}:(.eh_frame+{at:#x})"
            if n in (0, 0xFFFFFFFF) or addr + 4 + n > end:
                return self.fail(where, "the map's run does not end with a record")
            self.record(where, addr, own, at, relocs, k, back == 0)
            self.unwound.add((k, i, at))
            self.n["records"] += 1
            if back:
                to = addr + 4 - struct.unpack("<I", self.image.read(addr + 4, 4))[0]
                self.record(where + ", its common entry", to, own, at + 4 - back, relocs, k, True)
            addr, at = addr + 4 + n, at + 4 + n

    def stray(self):
        """A dynamic relocation that writes into a section of the archive's is one of a word its relocations name"""
        self.now = self.stray
        # (.tbss takes no addresses: what lies at its own is something else)
        spans = sorted([(a, a + n) for a, n, (k, i) in self.kept if n and not self.objs[k][1].sections[i][0].startswith(".tbss")] + [(a, a + n) for a, n, _, _ in self.frames] + [(a, a + n) for _, a, n in self.merged])
        for at in self.image.dyn:
            i = bisect.bisect_left(spans, (at + 8, 0)) - 1
            if i >= 0 and spans[i][1] > at and at not in self.asked:
                self.fail(f"the dynamic relocation at {at:#x}", "writes into a section of the archive that asks for none there")
        self.first.setdefault("dynamic relocation, added", (self.stray, "added", next(
            a for a, n, (k, i) in self.kept if n >= 8 and self.objs[k][1].sections[i][1] != NOBITS and all(a + d not in self.image.dyn for d in range(-7, 8)))))

    def naming(self):
        """Each global name the archive defines is, in the image, where the section that defines it lies: what
        linkimage.py takes for the address of a runtime function the compiled code or a table names"""
        self.now = self.naming
        merged = {}
        for k, syms in enumerate(self.syms):
            for name, value, shndx, _, bind, kind in syms:
                if name and bind and 0 < shndx < 0xFF00 and (k, shndx) not in self.at and self.objs[k][1].sections[shndx][2] & MERGE:
                    merged.setdefault(name, ("piece", k, shndx, value, 0, kind))
        self.n["names"] = 0
        for name in self.defines:
            have, want = self.image.names.get(name, set()), {self.at[o, s] + v for o, s, v in self.where.get(name, [])}
            if have and not want and name in merged and len(have) == 1:
                self.leads(f"the image's {name}", next(iter(have)), merged[name])
            elif have != want:
                self.fail(name, f"is at {sorted(map(hex, have))} in the image, and the archive's is at {sorted(map(hex, want))}")
            elif have:
                self.first.setdefault("name", (self.naming, "name", name))
            self.n["names"] += bool(have)

    def unwinding(self):
        """Every function kept that has a record in the archive's .eh_frame has it in the image"""
        self.now = self.unwinding
        for k, (name, elf) in enumerate(self.objs):
            for i, sec in enumerate(elf.sections):
                if sec[0] != ".eh_frame":
                    continue
                own, at, to = elf.content(sec), 0, {r[0]: r[2] for r in elf.relocs(i)}
                while at + 8 <= len(own):
                    n, back = struct.unpack_from("<II", own, at)
                    if not n:
                        break
                    if back and (k, self.syms[k][to[at + 8]][2]) in self.at:
                        if (k, i, at) not in self.unwound:
                            self.fail(f"{name}:(.eh_frame+{at:#x})", "a function the image has, whose record it has not")
                        self.first.setdefault("unwind record, lost", (self.unwinding, "forget", (k, i, at)))
                    at += 4 + n

    @staticmethod
    def pointer_size(body, at):
        """The bytes of the place-relative address in the records of the common entry at `at`: its `R` encoding"""
        end = body.index(b"\0", at + 9)
        letters, i = bytes(body[at + 9:end]), end + 1
        def leb():
            nonlocal i
            i += 1
            while body[i - 1] & 0x80:
                i += 1
        for _ in range(4):  # code and data alignment, return register, length of what follows
            leb()
        if not letters.startswith(b"z"):
            raise NotCompared(f"a common entry of augmentation {letters}")
        for c in letters[1:].decode():
            if c == "R":
                if body[i] not in (0x1B, 0x1C):
                    raise NotCompared(f"unwind records with addresses of encoding {body[i]:#x}")
                return {0x1B: 4, 0x1C: 8}[body[i]]
            elif c == "P":
                i += 1 + {0x3: 4, 0xB: 4, 0x4: 8, 0xC: 8, 0x0: 8}[body[i] & 0xF]
            elif c == "L":
                i += 1
            elif c not in "SB":
                raise NotCompared(f"a common entry of augmentation {letters}")
        raise NotCompared(f"a common entry of augmentation {letters}")

    def frame_table(self):
        """.eh_frame_hdr: version 1, encodings sdata4 pcrel / udata4 / sdata4 datarel"""
        im, self.now = self.image, self.frame_table
        _, hdr = im.elf.section(".eh_frame_hdr")
        _, eh = im.elf.section(".eh_frame")
        base, data = hdr[3], im.elf.content(hdr)
        self.note("row of .eh_frame_hdr", base + 12)
        self.note("last row of .eh_frame_hdr", base + 8 + 8 * struct.unpack_from("<I", data, 8)[0])
        if data[:4] != b"\x01\x1b\x03\x3b":
            raise NotCompared(f".eh_frame_hdr starts with {data[:4].hex()}")
        body, fdes, at = im.elf.content(eh), [], 0
        while at + 4 <= len(body):
            n = struct.unpack_from("<I", body, at)[0]
            if not n:
                break
            back = struct.unpack_from("<I", body, at + 4)[0]
            if back:
                wide = self.pointer_size(body, at + 4 - back)
                fdes.append((eh[3] + at + 8 + int.from_bytes(body[at + 8:at + 8 + wide], "little", signed=True), eh[3] + at))
            at += 4 + n
        to, count = struct.unpack_from("<iI", data, 4)
        rows = [(base + p, base + f) for p, f in struct.iter_unpack("<ii", data[12:12 + 8 * count])]
        self.n["rows of .eh_frame_hdr"] = count
        if base + 4 + to != eh[3] or rows != sorted(fdes):
            self.fail(".eh_frame_hdr", f"{count} rows do not list the {len(fdes)} records of .eh_frame in order")


def running(image, symfile, exe):
    """(what the process has otherwise than the file, bytes compared, words left to the loader)"""
    dynamic = [(s[3], s[3] + s[5]) for s in image.elf.sections if s[1] == 6]
    want, left = [], 0
    for _, at, size in image.fixed:
        loader, words = set(), []
        for a, (typ, _, add) in image.dyn.items():
            if at <= a and a + 8 <= at + size:
                if typ == image.relative:
                    words.append((a - at, add))
                else:
                    loader.update(range(a - at, a - at + 8))
        for lo, hi in dynamic:
            loader.update(range(max(lo, at) - at, max(0, min(hi, at + size) - at)))
        left += len(loader)
        want.append((bytearray(image.read(at, size)), loader, words))
    if [n for n, _, _ in image.fixed].count("relro") != 1 or not any(n.endswith("x") for n, _, _ in image.fixed):
        raise NotCompared(f"segments {image.fixed}")
    # the control changes the middle byte of each, or the next one that is compared
    flips = [next(i for i in range(size // 2, size) if i not in want[k][1]) for k, (_, _, size) in enumerate(image.fixed)]
    syms = image.names["main"] or Image(symfile).names["main"]
    if len(syms) != 1:
        raise NotCompared(f"{len(syms)} symbols named main")
    with tempfile.TemporaryDirectory(prefix="linkrest-") as tmp:
        json.dump({"main": next(iter(syms)), "ranges": [[at, size] for _, at, size in image.fixed], "atoms": [], "atom": 0,
                   "tamper": [[at + f, 1] for (_, at, _), f in zip(image.fixed, flips)]}, open(f"{tmp}/plan.json", "w"))
        env = {**os.environ, "IMGREAD_PLAN": f"{tmp}/plan.json", "IMGREAD_OUT": tmp}
        g = subprocess.run(["gdb", "-q", "-batch", "-ex", f"exec-file {exe}", "-ex", f"symbol-file {symfile}", "-x", os.path.join(HERE, "imgread.py")],
                           env=env, capture_output=True, text=True, timeout=1800)
        if not os.path.exists(f"{tmp}/meta.json"):
            raise NotCompared("gdb did not read the image:\n" + g.stdout[-1500:] + g.stderr[-1500:])
        meta = json.load(open(f"{tmp}/meta.json"))
        if not meta["exit"]:
            raise NotCompared("the process did not reach exit_group under gdb")
        read = {t: [open(f"{tmp}/{t}-{k}.bin", "rb").read() for k in range(len(want))] for t in ("entry", "tamper", "exit")}
    for body, _, words in want:
        for i, add in words:
            struct.pack_into("<Q", body, i, add + meta["bias"])
    bad = {t: [[i for i, (x, y) in enumerate(zip(body, got)) if x != y and i not in loader] for (body, loader, _), got in zip(want, read[t])]
           if all(len(w[0]) == len(got) for w, got in zip(want, read[t])) else None for t in read}
    if None in bad.values():
        raise NotCompared("a segment was not read in full")
    if not any(bad["entry"]) and bad["tamper"] != [[f] for f in flips]:
        raise NotCompared(f"the control in the process: changed {flips}, reported {[b[:5] for b in bad['tamper']]}")
    out = [f"{t}: {name} at {at + i:#x}" for t in ("entry", "exit") for (name, at, _), b in zip(image.fixed, bad[t]) for i in b[:20]]
    return out, sum(size for _, _, size in image.fixed) - left, left


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    for x in ("map", "exe", "runtime"):
        ap.add_argument("--" + x, required=True)
    ap.add_argument("--run")
    ap.add_argument("-o")
    a = ap.parse_args()
    try:
        image = Image(a.exe)
        link = Link(a.runtime, map_sections(a.map, a.runtime), image, merged_sections(a.map))
        for addr, size, key in link.kept:
            link.section(addr, size, key)
        for run in link.frames:
            link.frame(*run)
        link.frame_table()
        link.stray()
        link.naming()
        link.unwinding()
        link.bad += gaps(a.map, image.elf)
        if not link.kept or not link.n["fields"]:
            raise NotCompared("no section of the archive")
    except NotCompared as e:
        print(f"linkrest: {e}")
        sys.exit(2)
    print("#LINKREST " + ", ".join(f"{k} {v}" for k, v in link.n.items()) + f"; differences {len(link.bad)}")
    print("  sections: " + ", ".join(f"{k} {v}" for k, v in link.kinds.most_common()))
    print("  linked in, not the archive's: " + (", ".join(sorted(link.host)) or "none"))
    for b in link.bad[:40]:
        print("  " + b)
    blind = link.controls()
    if blind:
        print("linkrest: the control: " + "; ".join(blind))
        sys.exit(2)
    print(f"#LINKREST control: a change was seen, and gone when put back, for each of: {', '.join(link.first)}")
    if a.run:
        try:
            wrong, compared, left = running(image if a.run == a.exe else Image(a.run), a.exe, a.run)
        except NotCompared as e:
            print(f"linkrest: {e}")
            sys.exit(2)
        link.bad += wrong
        print(f"#LINKREST process: {compared} bytes that nothing may write, at the first entry and at the exit; left to the loader {left}; differences {len(wrong)}")
        for b in wrong[:40]:
            print("  " + b)
    if a.o:
        json.dump({"count": dict(link.n), "sections": dict(link.kinds), "failures": link.bad[:200]}, open(a.o, "w"), indent=1)
    sys.exit(3 if link.bad else 0)


if __name__ == "__main__":
    main()
