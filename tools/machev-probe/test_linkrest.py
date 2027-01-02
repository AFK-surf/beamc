#!/usr/bin/env python3
"""linkrest.py on AArch64, on a program linked here: two names of one address have two words of the global offset table,
on two pages. Each name's page and low bits are of one word; a page of one with the low bits of the other is a difference.

usage: test_linkrest.py   (needs ld.lld and an assembler for AArch64: $AARCH64_CC, else cc)"""
import collections, os, shlex, struct, subprocess, sys, tempfile

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from linkrest import AARCH64, ALLOC, EXECINSTR, Image, Link, gaps, map_sections, merged_sections  # noqa: E402

FILL = 520  # words between the two: more than a page of them, and not a whole number of pages


def load(name, apart=False):
    """The address of `name` from the table, in two registers, so that the linker leaves the pair as it is"""
    return f"adrp x9, :got:{name}\n" + "nop\n" * apart + f"ldr x8, [x9, :got_lo12:{name}]\n"


# the linker gives the words in the order of the symbol table
SOURCE = (".globl _start, one\n.section .text._start,\"ax\"\n_start:\n" + load("one") + load("one", True)
          + "".join(f".globl fill{i}\n" + load(f"fill{i}") for i in range(FILL)) + ".globl two\n" + load("two")
          + ".section .text.other,\"ax\"\n.globl other\nother:\n" + load("two", True) + load("one")
          # .tbss lies over .data.rel.ro: its second where b is, 8 bytes behind a. Behind b, 8 more to two empty ones
          + "".join(f".section {name},{kind}\n.balign {align}\n" + f".zero {size}\n" * (size > 0) for name, kind, align, size in [
              (".tdata", '"awT"', 16, 8), (".tbss.a", '"awT",@nobits', 8, 24), (".tbss.b", '"awT",@nobits', 4, 4), (".data.rel.ro.a", '"aw"', 8, 8),
              (".data.rel.ro.b", '"aw"', 16, 8), (".data.rel.ro.c", '"aw"', 16, 0), (".data.rel.ro.d", '"aw"', 8, 0), (".data.rel.ro.e", '"aw"', 8, 8)])
          + ".data\n.balign 8\none:\ntwo: .quad 1\n" + "".join(f"fill{i}: .quad {i}\n" for i in range(FILL)))


def compared(link):
    link.bad, link.index, link.one = [], {}, {}
    for section in link.kept:
        link.section(*section)
    return link.bad


def main():
    with tempfile.TemporaryDirectory(prefix="linkrest-") as tmp:
        def run(*cmd):
            subprocess.run(cmd, cwd=tmp, check=True)
        open(f"{tmp}/t.s", "w").write(SOURCE)
        run(*shlex.split(os.environ.get("AARCH64_CC", "cc")), "-c", "t.s", "-o", "t.o")
        body = open(f"{tmp}/t.o", "rb").read()
        with open(f"{tmp}/libt.a", "wb") as f:  # an archive of the one member
            f.write(b"!<arch>\n" + f"{'t.o/':<16}{0:<12}{0:<6}{0:<6}{'644':<8}{len(body):<10}`\n".encode() + body + b"\n" * (len(body) & 1))
        run("ld.lld", "-pie", "--no-dynamic-linker", "-u", "other", "-Map", "t.map", "-o", "t.exe", "libt.a", "-e", "_start", "-u", "_start")
        image = Image(f"{tmp}/t.exe")
        link = Link(f"{tmp}/libt.a", map_sections(f"{tmp}/t.map", "libt.a"), image, merged_sections(f"{tmp}/t.map"))
        lines = open(f"{tmp}/t.map").read().splitlines(True)
        assert gaps(f"{tmp}/t.map", image.elf) == [], gaps(f"{tmp}/t.map", image.elf)
        over = {line.split()[0] for line in lines if line.endswith((":(.tbss.b)\n", ":(.data.rel.ro.b)\n"))}
        assert len(over) == 1, over
        for section, size in ("a", 0x10), ("b", 0x18), ("c", 8):  # the map without one of them: what it took is nobody's
            open(f"{tmp}/less.map", "w").writelines(line for line in lines if not line.endswith(f":(.data.rel.ro.{section})\n"))
            bad = gaps(f"{tmp}/less.map", image.elf)
            assert len(bad) == 1 and bad[0].startswith(f".data.rel.ro: {size:#x} bytes"), (section, bad)
    assert compared(link) == [], link.bad[:5]
    at, = image.names["one"]
    words = sorted(link.places(("at", at), True))
    assert at in image.names["two"] and len(words) == 2 and words[0] >> 12 != words[1] >> 12 and (words[1] - words[0]) & 0xFFF, words
    text, = [a for a, _, (k, i) in link.kept if link.objs[k][1].sections[i][0] == ".text._start"]
    other, = [a for a, _, (k, i) in link.kept if link.objs[k][1].sections[i][0] == ".text.other"]
    last = text + 4 * (2 + 3 + 2 * FILL)  # _start's load of `two`

    def swapped(pairs):
        """What is reported once each instruction of `pairs` [(to, from)] is given the field of the other"""
        d, was = image.elf.data, bytes(image.elf.data)
        for to, src in pairs:
            a, b = image.offset(to), image.offset(src)
            x, y = struct.unpack_from("<I", d, a)[0], struct.unpack_from("<I", d, b)[0]
            if x & 0x9F000000 == 0x90000000:  # adrp: the page, from where `to` is
                n = ((y >> 5 & 0x7FFFF) << 2 | y >> 29 & 3) + (src >> 12) - (to >> 12) & 0x1FFFFF
                y, mask = (n & 3) << 29 | (n >> 2) << 5, 0x60FFFFE0
            else:
                mask = 0x003FFC00
            struct.pack_into("<I", d, a, x & ~mask | y & mask)
        bad = list(compared(link))
        d[:] = was
        assert compared(link) == []
        return bad

    cases = {
        "the page of the other word, next to its low bits": [(text, last)],
        "the low bits of the other word, next to its page": [(text + 4, last + 4)],
        "the page of the other word, apart": [(text + 8, last)],
        "the low bits of the other word, apart": [(text + 16, last + 4)],
        "one section's parts all of the other word": [(other + 12, last), (other + 16, last + 4)],
    }
    for name, pairs in cases.items():
        bad = swapped(pairs)
        assert bad and all("the other parts of" in b for b in bad), (name, bad[:5])
    bad = swapped([(text + 4, text + 4 * (5 + 2 * 7) + 4)])  # a word of neither
    assert len(bad) == 1 and "does not lead to" in bad[0], bad
    print(f"test_linkrest: two words of one address on two pages; {len(cases)} mixtures of them and a word of neither are differences")
    test_a53_843419()


def _enc_b(src, dst):
    return 0x14000000 | (((dst - src) // 4) & 0x3FFFFFF)


def test_a53_843419():
    """Fail-closed Cortex-A53 843419 trampoline check for unrelocated AArch64 .text words."""
    class _FakeElf:
        def __init__(self, machine, sections, contents):
            self.machine = machine
            self.sections = sections
            self._contents = contents

        def content(self, sec):
            return self._contents[sec[0]]

        def relocs(self, _idx):
            return []

    def run_case(adrp_at, patch_at, orig_insn, tramp_words, sym_map, link_insn=None, flags=ALLOC | EXECINSTR):
        sec_addr = adrp_at & ~0xFFF
        site_at = adrp_at + 12
        size = site_at + 4 - sec_addr
        own = bytearray(size)
        img = bytearray(size)
        adrp = 0x90000008  # ADRP X8, ...
        struct.pack_into("<I", own, adrp_at - sec_addr, adrp)
        struct.pack_into("<I", img, adrp_at - sec_addr, adrp)
        struct.pack_into("<I", own, site_at - sec_addr, orig_insn)
        b_insn = _enc_b(site_at, patch_at) if link_insn is None else link_insn
        struct.pack_into("<I", img, site_at - sec_addr, b_insn)
        addr_map = {sec_addr + i: img[i] for i in range(len(img))}
        for j, w in enumerate(tramp_words):
            for k, b in enumerate(struct.pack("<I", w)):
                addr_map[patch_at + 4 * j + k] = b

        class _MapImage:
            def __init__(self):
                self.elf = _FakeElf(AARCH64, [], {})
                self.a53_843419 = sym_map

            def read(self, addr, n):
                if all(addr + k in addr_map for k in range(n)):
                    return bytes(addr_map[addr + k] for k in range(n))
                return None

        sec = (".text.port", 1, flags, 0, 0, size, 0, 0, 4, 0)
        obj_elf = _FakeElf(AARCH64, [sec], {".text.port": bytes(own)})
        link = object.__new__(Link)
        link.image = _MapImage()
        link.objs = [("port.o", obj_elf)]
        link.bad = []
        link.n = collections.Counter()
        link.kinds = collections.Counter()
        link.first = {}
        link.one = {}
        link.index = {}
        link.section(sec_addr, size, (0, 0))
        return link.bad

    # Real LLD 23.1.8 example (port::open_native_port +0xa9c, run 53310847174):
    # c40004: 1411d218 b 10b4864 <__CortexA53843419_C40004>
    # 10b4864: f9000900 str x0, [x8, #16]; 10b4868: 17ee2de8 b c40008
    orig = 0xF9000900
    patch = 0x10B4864
    site = 0xC3FFF8 + 12
    good_back = _enc_b(patch + 4, site + 4)
    assert _enc_b(site, patch) == 0x1411D218 and good_back == 0x17EE2DE8

    # Positive: ADRP at 0xff8, valid __CortexA53843419_* stub (size 0 and size 8).
    assert run_case(0xC3FFF8, patch, orig, (orig, good_back), {patch: 0}) == []
    assert run_case(0xC3FFF8, patch, orig, (orig, good_back), {patch: 8}) == []
    # Positive: ADRP at 0xffc.
    site_ffc = 0xC3FFFC + 12
    assert run_case(0xC3FFFC, patch, orig, (orig, _enc_b(patch + 4, site_ffc + 4)), {patch: 0}) == []

    # Negative: tampered original instruction in trampoline.
    assert run_case(0xC3FFF8, patch, orig, (orig ^ 0x400, good_back), {patch: 0}) != []
    # Negative: tampered return target in trampoline (jumps to site instead of site + 4).
    assert run_case(0xC3FFF8, patch, orig, (orig, _enc_b(patch + 4, site)), {patch: 0}) != []
    # Negative: non-page-boundary ADRP (0xff4).
    assert run_case(0xC3FFF4, patch, orig, (orig, _enc_b(patch + 4, 0xC3FFF4 + 16)), {patch: 0}) != []
    # Negative: target not a __CortexA53843419_* symbol.
    assert run_case(0xC3FFF8, patch, orig, (orig, good_back), {}) != []
    # Negative: trampoline symbol size != 0 and != 8 (extra instructions).
    assert run_case(0xC3FFF8, patch, orig, (orig, good_back), {patch: 12}) != []
    print("test_linkrest: AArch64 Cortex-A53 843419 trampoline positive and negative cases passed")


if __name__ == "__main__":
    main()
