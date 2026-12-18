#!/usr/bin/env python3
"""LINK-DATA probe (TCB-LINK-DATA, `NativeModel.LinkData`): every literal symbol `beamc_lit_<n>`
of beamc's object lands, in the running image, at the load address of its input section plus
the symbol's offset in that section.

  expected  the address the link map gives the object's input section (`.rodata`, or
            `.bss.beamc_literals` for the storage area) + the symbol's `st_value` in the object
            (the offset in its own input section; a literal's symbol carries its tag), + the load
            bias of the running process;
  measured  the address gdb resolves for the symbol in the running image (litaddr.py, stopped at
            `main`).

Also checks that the read-only literals are there: the bytes of the object's `.rodata` input
section, read from the running image at the map's address, equal the object's own bytes at every
8-byte word no relocation covers (the relocated words are the literal area's own pointers, which
LIT-AREA-LOADED compares). The two areas must each have a symbol (LINK-DATA-NONDEGENERATE); with
none in either, the probe has not measured anything.

With `--areas` (the driver's BEAMC_DUMP_LITERAL_AREAS JSON, the areas as the checker's
`lits::decode` reads them), also LIT-AREA-LOADED: once the runtime has started, the read-only
area's words at `&beamc_pure_literals + 8i` are `ro[i]`, and the storage area's words at
`&beamc_literal_storage + 8i` are `storage[i]`: an immediate as it is, a reference as the address
of its place (`&beamc_pure_literals` or `&beamc_literal_storage`, by `readonly`) plus its offset
(which carries the tag).

usage: linkdata.py --obj <beamc's object as linked (ld-map.sh $LITPROBE_OBJ)> --map <link map> --exe <image>
                   [--areas areas.json] [--symfile <symbols>] [--map-obj <regex>] [-o report.json]
exit: 0 every symbol agrees; 3 a disagreement; 2 the probe could not run or measured nothing.
"""
import argparse
import json
import os
import re
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
SECTIONS = {".rodata": "rodata", ".bss.beamc_literals": "bss"}


def run(*cmd):
    return subprocess.run(cmd, check=True, capture_output=True, text=True).stdout


def fail(msg):
    print(f"linkdata: {msg}")
    sys.exit(2)


def obj_sections(obj):
    """section index -> (name, file offset, size)"""
    out = {}
    for line in run("readelf", "-SW", obj).splitlines():
        m = re.match(r"\s*\[\s*(\d+)\]\s+(\S+)\s+\S+\s+[0-9a-f]+\s+([0-9a-f]+)\s+([0-9a-f]+)", line)
        if m:
            out[int(m.group(1))] = (m.group(2), int(m.group(3), 16), int(m.group(4), 16))
    return out


def obj_literals(obj, secs):
    """[(name, section, st_value)] of every beamc_lit_<n>"""
    lits = []
    for line in run("readelf", "-sW", obj).splitlines():
        f = line.split()
        if len(f) >= 8 and re.fullmatch(r"beamc_lit_\d+", f[7]) and f[6].isdigit():
            name = secs.get(int(f[6]), ("?",))[0]
            lits.append((f[7], name, int(f[1], 16)))
    return lits


def relocated_words(obj, section):
    """the offsets (in `section`) of the 8-byte words a relocation writes"""
    words, current = set(), None
    for line in run("readelf", "-rW", obj).splitlines():
        m = re.match(r"Relocation section '\.rela(\S+)'", line)
        if m:
            current = m.group(1)
            continue
        f = line.split()
        if current == section and len(f) >= 3 and re.fullmatch(r"[0-9a-f]+", f[0]):
            off = int(f[0], 16)
            words.update({off // 8, (off + 7) // 8})
    return words


def map_bases(path, obj_name):
    """input section name -> (address, size) of the beamc object's input sections in the map"""
    bases, objs = {}, set()
    for line in open(path):
        m = re.match(r"\s*([0-9a-f]+)\s+[0-9a-f]+\s+([0-9a-f]+)\s+\d+\s+(" + obj_name + r"):\((\S+)\)\s*$", line)
        if m and m.group(4) in SECTIONS:
            objs.add(m.group(3))
            bases[m.group(4)] = (int(m.group(1), 16), int(m.group(2), 16))
    if len(objs) != 1:
        fail(f"the map names {len(objs)} beamc objects ({sorted(objs)}), expected one")
    return bases


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--obj", required=True)
    ap.add_argument("--map", required=True)
    ap.add_argument("--exe", required=True)
    ap.add_argument("--areas")
    ap.add_argument("--symfile", help="read the symbols from this file instead of --exe (the twin image's "
                    "symbol file, twin.sh: the same link without --strip-all; twin_gate.py checks it)")
    ap.add_argument("--map-obj", default=r"\S+\.beamc\.o",
                    help="regex for beamc's object as the map names it (a certified link's is <private dir>/program.o)")
    ap.add_argument("-o", "--out")
    a = ap.parse_args()
    areas = json.load(open(a.areas)) if a.areas else None
    secs = obj_sections(a.obj)
    lits = obj_literals(a.obj, secs)
    bases = map_bases(a.map, a.map_obj)
    symfile = a.symfile or a.exe
    for s in SECTIONS:
        if s not in bases:
            fail(f"the map has no {s} input section of the beamc object")
    rodata = next((v for v in secs.values() if v[0] == ".rodata"), None)
    if rodata is None or rodata[2] != bases[".rodata"][1]:
        fail(f"the object's .rodata ({rodata}) is not the size the map gives the linked one ({bases['.rodata']}): "
             "not the same object")
    syms = {}
    for l in run("nm", symfile).splitlines():
        f = l.split()
        if len(f) == 3:
            syms.setdefault(f[2], []).append(int(f[0], 16))
    def link_addr(n):
        if len(syms.get(n, [])) != 1:
            fail(f"no unique `{n}` in the image's symbol table")
        return syms[n][0]
    main_link = ["%x" % link_addr("main")]
    pure, storage = link_addr("beamc_pure_literals"), link_addr("beamc_literal_storage")
    with tempfile.TemporaryDirectory(prefix="linkdata-") as tmp:
        open(f"{tmp}/names", "w").write("".join(n + "\n" for n, _, _ in lits))
        ranges = ["%#x %d" % bases[".rodata"]]
        if areas:
            ranges += ["%#x %d" % (pure, 8 * len(areas["ro"])), "%#x %d" % (storage, 8 * len(areas["storage"]))]
        open(f"{tmp}/ranges", "w").write("".join(r + "\n" for r in ranges))
        env = {**os.environ, "LITADDR_NAMES": f"{tmp}/names", "LITADDR_RANGES": f"{tmp}/ranges",
               "LITADDR_OUT": f"{tmp}/out.json", "LITADDR_MAIN_LINK": main_link[0]}
        g = subprocess.run(["gdb", "-q", "-batch", "-ex", f"exec-file {a.exe}", "-ex", f"symbol-file {symfile}",
                            "-x", os.path.join(HERE, "litaddr.py")],
                           env=env, capture_output=True, text=True, timeout=1800)
        if not os.path.exists(f"{tmp}/out.json"):
            fail("gdb did not record the addresses:\n" + g.stdout[-2000:] + g.stderr[-2000:])
        rt = json.load(open(f"{tmp}/out.json"))
    bias = rt["bias"]
    counts = {v: {"agree": 0, "disagree": 0} for v in SECTIONS.values()}
    other, bad = 0, []
    for name, sec, value in lits:
        if sec not in SECTIONS:
            other += 1
            bad.append(f"{name} in section {sec}")
            continue
        expected = bases[sec][0] + value + bias
        measured = rt["addrs"].get(name)
        ok = measured == expected
        counts[SECTIONS[sec]]["agree" if ok else "disagree"] += 1
        if not ok:
            bad.append(f"{name} {sec}+{value:#x}: expected {expected:#x}, measured "
                       + ("none" if measured is None else f"{measured:#x}"))
    # the read-only bytes at the map's address
    image = bytes.fromhex(rt["ranges"][0][2])
    own = open(a.obj, "rb").read()[rodata[1]:rodata[1] + rodata[2]]
    reloc = relocated_words(a.obj, ".rodata")
    words = (len(own) + 7) // 8
    differ = [i for i in range(words) if i not in reloc and image[8 * i:8 * i + 8] != own[8 * i:8 * i + 8]]
    for i in differ[:20]:
        bad.append(f".rodata word {i} (offset {8 * i:#x}) differs from the object's bytes")
    area = None
    if areas:
        ro_rt, st_rt = pure + bias, storage + bias
        def area_words(i):
            b = bytes.fromhex(rt["ranges"][i][2])
            return [int.from_bytes(b[8 * k:8 * k + 8], "little") for k in range(len(b) // 8)]
        ro_img, st_img = area_words(1), area_words(2)
        ro_bad = [k for k, w in enumerate(areas["ro"]) if ro_img[k] != w]
        def want(e):
            return e["imm"] if "imm" in e else (ro_rt if e["readonly"] else st_rt) + e["offset"]
        st_bad = [k for k, e in enumerate(areas["storage"]) if st_img[k] != want(e) % 2 ** 64]
        refs = sum(1 for e in areas["storage"] if "imm" not in e)
        for k in ro_bad[:10]:
            bad.append(f"ro[{k}]: image {ro_img[k]:#x}, decoded {areas['ro'][k]:#x}")
        for k in st_bad[:10]:
            bad.append(f"storage[{k}]: image {st_img[k]:#x}, decoded {areas['storage'][k]} -> {want(areas['storage'][k]):#x}")
        area = {"ro": len(areas["ro"]), "ro_differ": len(ro_bad), "storage": len(areas["storage"]),
                "storage_refs": refs, "storage_differ": len(st_bad)}
        print(f"#LITAREA ro={len(areas['ro'])} differ={len(ro_bad)} storage={len(areas['storage'])} "
              f"refs={refs} differ={len(st_bad)}")
        if not areas["ro"] or not areas["storage"]:
            bad.append("an empty literal area: LIT-AREA-LOADED measured nothing there")
    report = {"bias": bias, "areas": area, "symbols": len(lits), "counts": counts, "other_section": other,
              "rodata": {"base": bases[".rodata"][0], "size": len(own), "words": words,
                         "relocated": len(reloc), "compared": words - len(reloc), "differ": len(differ)},
              "bss_base": bases[".bss.beamc_literals"][0], "failures": bad[:200]}
    if a.out:
        json.dump(report, open(a.out, "w"), indent=1)
    print(f"#LINKDATA symbols={len(lits)} rodata={counts['rodata']} bss={counts['bss']} other={other} "
          f"rodata_words_compared={words - len(reloc)} differ={len(differ)} bias={bias:#x}")
    for b in bad[:50]:
        print("  " + b)
    if not counts["rodata"]["agree"] + counts["rodata"]["disagree"] or not counts["bss"]["agree"] + counts["bss"]["disagree"]:
        fail("no literal symbol in .rodata or in .bss: nothing measured (LINK-DATA-NONDEGENERATE)")
    sys.exit(3 if bad else 0)


if __name__ == "__main__":
    main()
