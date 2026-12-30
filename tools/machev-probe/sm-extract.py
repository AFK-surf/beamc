"""Extract the `beamc_stackmap_table` bytes of an executable built with --keep-symbols.
usage: sm-extract.py <exe> <out.bin>"""
import subprocess, sys, json
exe, out = sys.argv[1], sys.argv[2]
def sym(name):
    for l in subprocess.run(["nm", "-S", exe], capture_output=True, text=True).stdout.splitlines():
        p = l.split()
        if len(p) == 4 and p[3] == name:
            return int(p[0], 16), int(p[1], 16)
    raise SystemExit("no symbol " + name)
addr, size = sym("beamc_stackmap_table")
# map vaddr -> file offset through program headers
hdr = subprocess.run(["readelf", "-lW", exe], capture_output=True, text=True).stdout.splitlines()
off = None
for l in hdr:
    p = l.split()
    if p and p[0] == "LOAD":
        o, va, fs = int(p[1], 16), int(p[2], 16), int(p[4], 16)
        if va <= addr < va + fs:
            off = o + (addr - va)
if off is None:
    raise SystemExit("table not in a LOAD segment")
with open(exe, "rb") as f:
    f.seek(off); open(out, "wb").write(f.read(size))
cs = [l.split() for l in subprocess.run(["nm", exe], capture_output=True, text=True).stdout.splitlines() if l.endswith(" beamc_code_start")][0]
print(json.dumps({"stackmap_vaddr": addr, "size": size, "code_start_vaddr": int(cs[0], 16)}))
