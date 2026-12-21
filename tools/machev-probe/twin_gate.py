#!/usr/bin/env python3
"""Twin-image gate (twin.sh): whether what is measured on the twin image is the certified image.

A certified build (CERTIFIED-CLOSED-INPUTS) keeps no symbols, writes no link map and refuses the
probes' dump variables, so the LINK-DATA / LIT-AREA-LOADED probes (linkdata.py) run on a twin:
the same object, linked by the same ld.lld with the certified link's own arguments plus `-Map`
(twin.sh's ld.lld wrapper). Three checks, all required; any failure means the probe has not
measured the certified image (exit 1), never a weaker reading:

  segments  the twin and the certified image have the same PT_LOAD program headers (count, and
            for each: p_vaddr, p_memsz, p_filesz, p_flags, p_align) and the same bytes in each;
  symfile   the symbol file (the same link without --strip-all, for the debugger only, never run)
            differs from the certified image's loaded bytes only in the ELF header's e_shoff,
            e_shnum and e_shstrndx (the section header table moves and grows with .symtab /
            .strtab; segment 0 maps the file header) and in the build-id note's descriptor (ld.lld
            hashes the whole output file, symbol table included); its PT_LOAD headers are the
            certified image's;
  symbols   every literal symbol the probe reads (beamc_lit_<n>, beamc_pure_literals,
            beamc_literal_storage) has, in the symbol file, an address inside a PT_LOAD segment
            whose bytes the twin and the certified image share (so the word read there is the
            certified image's word).

usage: twin_gate.py <cert.exe> <twin.exe> <symfile> [-o report.json]
"""
import hashlib
import json
import re
import struct
import subprocess
import sys

PT_LOAD, PT_NOTE = 1, 4
HDR_FIELDS = {0x28: 8, 0x3C: 2, 0x3E: 2}  # e_shoff, e_shnum, e_shstrndx


def phdrs(b):
    if b[:4] != b"\x7fELF" or b[4] != 2 or b[5] != 1:
        raise SystemExit("twin_gate: not an ELF64 little-endian file")
    phoff, = struct.unpack_from("<Q", b, 0x20)
    phentsize, phnum = struct.unpack_from("<HH", b, 0x36)
    out = []
    for i in range(phnum):
        t, fl, off, va, _pa, fs, ms, al = struct.unpack_from("<IIQQQQQQ", b, phoff + i * phentsize)
        out.append(dict(type=t, flags=fl, offset=off, vaddr=va, filesz=fs, memsz=ms, align=al))
    return out


def loads(b):
    return [p for p in phdrs(b) if p["type"] == PT_LOAD]


def seg_bytes(b, p):
    return b[p["offset"]:p["offset"] + p["filesz"]]


def build_id_desc(b):
    """file offsets [start, end) of the GNU build-id descriptor, or None"""
    for p in phdrs(b):
        if p["type"] != PT_NOTE:
            continue
        at, end = p["offset"], p["offset"] + p["filesz"]
        while at + 12 <= end:
            namesz, descsz, ntype = struct.unpack_from("<III", b, at)
            name_end = at + 12 + ((namesz + 3) & ~3)
            desc_end = name_end + ((descsz + 3) & ~3)
            if ntype == 3 and b[at + 12:at + 12 + namesz] == b"GNU\x00":
                return (name_end, name_end + descsz)
            at = desc_end
    return None


def header_shape(p):
    return {k: p[k] for k in ("vaddr", "memsz", "filesz", "flags", "align", "offset")}


def main():
    args = sys.argv[1:]
    out = None
    if "-o" in args:
        i = args.index("-o")
        out = args[i + 1]
        del args[i:i + 2]
    if len(args) != 3:
        raise SystemExit(__doc__)
    cert, twin, sym = (open(p, "rb").read() for p in args)
    report, bad = {}, []

    # segments
    lc, lt = loads(cert), loads(twin)
    segs = []
    if len(lc) != len(lt):
        bad.append(f"segments: {len(lc)} PT_LOAD in the certified image, {len(lt)} in the twin")
    for i, (c, t) in enumerate(zip(lc, lt)):
        same_hdr = header_shape(c) == header_shape(t)
        hc, ht = (hashlib.sha256(seg_bytes(x, p)).hexdigest() for x, p in ((cert, c), (twin, t)))
        segs.append({"vaddr": c["vaddr"], "memsz": c["memsz"], "filesz": c["filesz"], "flags": c["flags"],
                     "sha256": hc, "same": same_hdr and hc == ht})
        if not same_hdr:
            bad.append(f"segments: PT_LOAD {i} header {header_shape(c)} vs twin {header_shape(t)}")
        if hc != ht:
            bad.append(f"segments: PT_LOAD {i} (vaddr {c['vaddr']:#x}) bytes differ")
    report["segments"] = segs

    # symfile
    ls = loads(sym)
    if [header_shape(p) for p in ls] != [header_shape(p) for p in lc]:
        bad.append("symfile: its PT_LOAD headers are not the certified image's")
    allowed = set()
    for off, n in HDR_FIELDS.items():
        allowed.update(range(off, off + n))
    bid = build_id_desc(cert)
    if bid != build_id_desc(sym):
        bad.append(f"symfile: build-id note at {build_id_desc(sym)}, certified image's at {bid}")
    elif bid:
        allowed.update(range(*bid))
    differ, outside = 0, []
    for c, s in zip(lc, ls):
        bc, bs = seg_bytes(cert, c), seg_bytes(sym, s)
        if len(bc) != len(bs):
            outside.append(c["offset"])
            continue
        for k in range(len(bc)):
            if bc[k] != bs[k]:
                differ += 1
                if c["offset"] + k not in allowed:
                    outside.append(c["offset"] + k)
    report["symfile"] = {"differ_bytes": differ, "outside_allowed": len(outside)}
    if outside:
        bad.append(f"symfile: {len(outside)} loaded bytes differ outside the ELF header fields and the "
                   f"build-id (first at file offset {outside[0]:#x})")

    # symbols
    nm = subprocess.run(["nm", args[2]], check=True, capture_output=True, text=True).stdout
    want = {}
    for line in nm.splitlines():
        f = line.split()
        if len(f) == 3 and (re.fullmatch(r"beamc_lit_\d+", f[2])
                            or f[2] in ("beamc_pure_literals", "beamc_literal_storage")):
            want.setdefault(f[2], []).append(int(f[0], 16))
    shared = [(c["vaddr"], c["vaddr"] + c["memsz"]) for c, g in zip(lc, segs) if g["same"]]
    unplaced = [n for n, a in want.items() if len(a) != 1 or not any(lo <= a[0] < hi for lo, hi in shared)]
    report["symbols"] = {"literal_symbols": sum(1 for n in want if n.startswith("beamc_lit_")),
                         "area_symbols": sum(1 for n in want if not n.startswith("beamc_lit_")),
                         "outside_shared_segments": len(unplaced)}
    if unplaced:
        bad.append(f"symbols: {len(unplaced)} symbols not at one address inside a shared segment "
                   f"(e.g. {sorted(unplaced)[:5]})")

    report["gate"] = "pass" if not bad else "fail"
    report["failures"] = bad
    if out:
        json.dump(report, open(out, "w"), indent=1)
    for i, g in enumerate(segs):
        print(f"  PT_LOAD {i} vaddr={g['vaddr']:#x} memsz={g['memsz']} flags={g['flags']} "
              f"{'same' if g['same'] else 'DIFFERENT'}")
    print(f"#TWINGATE {report['gate']} segments={len(segs)} symfile_differ={differ} "
          f"symfile_outside={len(outside)} lit_symbols={report['symbols']['literal_symbols']} "
          f"area_symbols={report['symbols']['area_symbols']} unplaced={len(unplaced)}")
    for b in bad:
        print("  " + b)
    sys.exit(0 if not bad else 1)


if __name__ == "__main__":
    main()
