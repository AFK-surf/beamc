"""Read atom names from a beamc ELF image."""

import struct
import subprocess
import sys
import zlib


def atom_names(exe):
    """`beamc_atom_table` of the image, in the three layouts `beamrt::program::read_atoms` reads."""
    tab = None
    for l in subprocess.run(["nm", "-S", exe], capture_output=True, text=True).stdout.splitlines():
        p = l.split()
        if len(p) == 4 and p[3] == "beamc_atom_table":
            tab = (int(p[0], 16), int(p[1], 16))
    if tab is None:
        sys.exit("no beamc_atom_table in the image")
    t = None
    for l in subprocess.run(["readelf", "-lW", exe], capture_output=True, text=True).stdout.splitlines():
        p = l.split()
        if p[:1] == ["LOAD"]:
            o, va, fs = int(p[1], 16), int(p[2], 16), int(p[4], 16)
            if va <= tab[0] < va + fs:
                with open(exe, "rb") as f:
                    f.seek(o + tab[0] - va); t = f.read(tab[1])
    n, extra = struct.unpack_from("<II", t, 0)
    if extra == 0:
        blob = 8 + 8 * n
        return [t[blob + o:blob + o + ln].decode(errors="replace")
                for o, ln in (struct.unpack_from("<II", t, 8 + 8 * i) for i in range(n))]
    dlen, nb = struct.unpack_from("<II", t, 8)
    if extra == 2:
        d = zlib.decompress(t[20:20 + dlen]); pool = t[20 + dlen:20 + dlen + nb]
    else:
        d = t[16:16 + dlen]; pool = t[16 + dlen:16 + dlen + nb]
    names, i, nxt = [], [0], 0
    def uleb():
        v = s = 0
        while True:
            b = d[i[0]]; i[0] += 1; v |= (b & 127) << s; s += 7
            if b < 128:
                return v
    for _ in range(n):
        c = uleb(); ln = c >> 1
        if c & 1:
            st = uleb()
        else:
            st = nxt; nxt += ln
        names.append(pool[st:st + ln].decode(errors="replace"))
    return names
