#!/usr/bin/env python3
"""Linked-image probe (META-IMAGE, U-IMAGE-LINKED): the code bytes a running process has are the
bytes of beamc's object, which the Lean `Image.text` is, at every byte no relocation covers.

  expected  the `.text` section of beamc's object as linked (ld-map.sh / twin.sh keep a copy);
  measured  the bytes of the running process at the address the link map gives that input section
            plus the load bias (imgread.py): at the first entry into compiled code, and again when
            the process exits.

A relocation covers the bytes the linker writes: 4 for the PC-relative ones on x86-64; on AArch64 the
immediate bits of the instruction (`FIELD`), its other bits are compared. A relocation type not
listed there stops the probe. What the linker wrote inside the fields is U-LINK-RESOLVE's question,
not this one's. The code must also lie in mappings of the executable that are not writable.

Negative control, on every run: one byte of the code (outside every field) is flipped in the
process's own memory and read back the same way; the comparison must report that byte alone.

usage: linkimage.py --obj <beamc's object as linked> --map <link map> --exe <image>
                    [--symfile <symbols>] [--map-obj <regex>] [-o report.json]
exit: 0 every byte agrees; 3 a disagreement; 2 the probe could not run or measured nothing.
"""
import argparse, json, os, re, struct, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
EM_X86_64, EM_AARCH64 = 62, 183
# relocation type -> the mask of the bits the linker writes, as the little-endian bytes at r_offset
FIELD = {
    EM_X86_64: {2: b"\xff" * 4, 4: b"\xff" * 4},  # R_X86_64_PC32, R_X86_64_PLT32
    EM_AARCH64: {
        282: struct.pack("<I", 0x03FFFFFF),  # R_AARCH64_JUMP26
        283: struct.pack("<I", 0x03FFFFFF),  # R_AARCH64_CALL26
        275: struct.pack("<I", 0x60FFFFE0),  # R_AARCH64_ADR_PREL_PG_HI21
        277: struct.pack("<I", 0x003FFC00),  # R_AARCH64_ADD_ABS_LO12_NC
    },
}


def fail(msg):
    print(f"linkimage: {msg}")
    sys.exit(2)


class Elf:
    """An ELF64 little-endian file: sections, relocations of a section, symbols."""

    def __init__(self, path):
        self.data = open(path, "rb").read()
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
        """[(name, value, section index)]"""
        out = []
        for s in self.sections:
            if s[1] == 2:  # SHT_SYMTAB
                strs = self.sections[s[6]][4]
                for off in range(s[4], s[4] + s[5], 24):
                    name, _, _, shndx, value, _ = struct.unpack_from("<IBBHQQ", self.data, off)
                    out.append((self.cstr(strs + name), value, shndx))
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


def input_section(path, obj_name, section):
    """(link-time address, size) of the beamc object's input section, from the link map"""
    found = []
    for line in open(path):
        m = re.match(r"\s*([0-9a-f]+)\s+[0-9a-f]+\s+([0-9a-f]+)\s+\d+\s+(" + obj_name + r"):\((\S+)\)\s*$", line)
        if m and m.group(4) == section and int(m.group(2), 16):
            found.append((int(m.group(1), 16), int(m.group(2), 16)))
    if len(found) != 1:
        fail(f"the map has {len(found)} {section} input sections of the beamc object, expected one")
    return found[0]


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
    ap.add_argument("--symfile", help="read the symbols from this file instead of --exe (the twin image's, twin.sh)")
    ap.add_argument("--map-obj", default=r"\S+\.beamc\.o", help="regex for beamc's object as the map names it")
    ap.add_argument("-o", "--out")
    a = ap.parse_args()
    obj = Elf(a.obj)
    index, sec = obj.section(".text")
    own = obj.content(sec)
    base, size = input_section(a.map, a.map_obj, ".text")
    if size != len(own):
        fail(f"the object's .text has {len(own)} bytes, the linked one {size}: not the same object")
    relocs = obj.relocs(index)
    masks = fields(obj.machine, relocs, size)
    if not relocs or len(own) == len(masks):
        fail("no relocation in the code, or nothing outside them: nothing measured")
    symfile = a.symfile or a.exe
    main_link = [v for n, v, s in Elf(symfile).symbols() if n == "main" and s]
    if len(main_link) != 1:
        fail("no unique `main` in the image's symbol table")
    # the byte the negative control flips: the middle of the code, outside every field
    flip = next(i for i in range(size // 2, size) if i not in masks)
    with tempfile.TemporaryDirectory(prefix="linkimage-") as tmp:
        open(f"{tmp}/ranges", "w").write(f"{base:#x} {size}\n")
        env = {**os.environ, "IMGREAD_RANGES": f"{tmp}/ranges", "IMGREAD_MAIN_LINK": "%x" % main_link[0],
               "IMGREAD_TAMPER": "%#x" % (base + flip), "IMGREAD_OUT": tmp}
        g = subprocess.run(["gdb", "-q", "-batch", "-ex", f"exec-file {a.exe}", "-ex", f"symbol-file {symfile}",
                            "-x", os.path.join(HERE, "imgread.py")], env=env, capture_output=True, text=True, timeout=1800)
        if not os.path.exists(f"{tmp}/meta.json"):
            fail("gdb did not read the image:\n" + g.stdout[-2000:] + g.stderr[-2000:])
        meta = json.load(open(f"{tmp}/meta.json"))
        if not meta["exit"]:
            fail("the process did not reach exit_group under gdb: the code after the run was not read")
        read = {t: open(f"{tmp}/{t}-0.bin", "rb").read() for t in ("entry", "tamper", "exit")}
    lo = base + meta["bias"]
    bad, counts = [], {}
    for t in ("entry", "exit"):
        d = differ(own, read[t], masks)
        counts[t] = len(d)
        bad += [f"{t}: .text+{i:#x}: object {own[i]:#04x}, process {read[t][i]:#04x}" for i in d[:20]]
        bad += [f"{t}: {m}" for m in map_faults(meta[t + "_maps"], lo, lo + size, a.exe)]
    if differ(read["entry"], read["tamper"], {}) != [flip] or flip not in differ(own, read["tamper"], masks):
        fail(f"negative control: the byte flipped in the process at .text+{flip:#x} was not reported")
    compared = size - sum(1 for m in masks.values() if m == 0xFF)
    print(f"#LINKIMAGE text={size} relocations={len(relocs)} compared={compared} differ_entry={counts['entry']} "
          f"differ_exit={counts['exit']} bias={meta['bias']:#x} control=.text+{flip:#x} reported")
    for b in bad[:50]:
        print("  " + b)
    if a.out:
        json.dump({"text": size, "relocations": len(relocs), "compared": compared, "differ": counts,
                   "bias": meta["bias"], "failures": bad[:200]}, open(a.out, "w"), indent=1)
    sys.exit(3 if bad else 0)


if __name__ == "__main__":
    main()
