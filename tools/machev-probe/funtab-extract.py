"""Read the image's local fun table (`LocalFunEntry` rows) out of an executable built with
--keep-symbols, without the runtime: the image side of the C16 / C17 index clause.
usage: funtab-extract.py <exe> <out.json> [--packed]

The table is where `beamrt::program::register` finds it, read here from the file bytes: the
export table header (`beamc_export_table`, `TableHeader {count, extra}`) with
`CODE_EXPORT_REFLECTION` and `CODE_EXPORT_LOCAL_FUNS` set; the reflection table at
`export_table + (extra & !CODE_EXPORT_FLAGS)` (a header `{modules, len}`, `modules` 32-byte rows,
`len` blob bytes); then, 8-aligned, a header `{rows, 0}` and `rows` 28-byte rows `(xentry offset,
num_free, mod_atom, fun_atom, old_index, new_index, old_uniq)` (abi_names/tables.rs
`LocalFunEntry`). Writes `{"rows": [[xentry, num_free, mod_atom, fun_atom, new_index, arity, module], ...]}`,
`xentry` relative to `beamc_code_start`, `arity` the parameters the function's x-entry symbol gives
(`beamx__<mod>__<fun>__<parameters>[__f<id>]`, encode/mod.rs `xentry_symbol`) less `num_free`. A certified
image keeps no such symbol: `arity` and `module`, the atom of the function's module, then come from the function
the x-entry's code jumps to and the image's line table (linetab.py), and are null when that does not give them (a
reader has then not decided them). `module` is that reading on every x86-64 image whose line table is read; where
there is a symbol too, the two parameter counts have to agree, and the function's name is always the row's. Or `{"rows": null, "why": ...}` when Lean's reading
(`localFunRows`: `extra % 8 = 1`) finds no table. Exits non-zero when the rows are not one per
x-entry (strictly increasing) and one per (mod_atom, new_index)."""
import json, re, struct, subprocess, sys
import linetab

CODE_EXPORT_REFLECTION = 1 << 31
CODE_EXPORT_LOCAL_FUNS = 1 << 0
CODE_EXPORT_PACKED_REFLECTION = 1 << 1
CODE_EXPORT_COMPACT_ENTRIES = 1 << 2
CODE_EXPORT_FLAGS = CODE_EXPORT_REFLECTION | CODE_EXPORT_LOCAL_FUNS | CODE_EXPORT_PACKED_REFLECTION | CODE_EXPORT_COMPACT_ENTRIES
MODULE_ROW, FUN_ROW = 32, 28

exe, out = sys.argv[1], sys.argv[2]
syms = {}
pcln = None  # address and size of the line table
params = {}  # address -> the parameter counts its x-entry symbols give
for l in subprocess.run(["nm", "-S", exe], capture_output=True, text=True).stdout.splitlines():
    p = l.split()
    if len(p) >= 3 and p[-1] in ("beamc_export_table", "beamc_code_start"):
        syms[p[-1]] = int(p[0], 16)
    if len(p) == 4 and p[3] == "beamc_pcln_table":
        pcln = (int(p[0], 16), int(p[1], 16))
    m = re.fullmatch(r"beamx__.+__(\d+)(__f\d+)?", p[-1]) if len(p) >= 3 else None
    if m:
        params.setdefault(int(p[0], 16), set()).add(int(m.group(1)))
loads = []
for l in subprocess.run(["readelf", "-lW", exe], capture_output=True, text=True).stdout.splitlines():
    p = l.split()
    if p[:1] == ["LOAD"]:
        loads.append((int(p[1], 16), int(p[2], 16), int(p[4], 16)))
img = open(exe, "rb").read()

def rd(va, n):
    for o, v, fs in loads:
        if v <= va and va + n <= v + fs:
            return img[o + va - v:o + va - v + n]
    raise SystemExit("%#x+%d not in a LOAD segment" % (va, n))

def code_at(va):
    # an x-entry of 255 parameters is under 8 KB
    for o, v, fs in loads:
        if v <= va < v + fs:
            return img[o + va - v:o + min(va - v + 8192, fs)]
    raise SystemExit("%#x not in a LOAD segment" % va)

def u32s(va, n):
    return struct.unpack("<%dI" % n, rd(va, 4 * n))

def done(rows, why=None):
    json.dump({"rows": rows, "why": why}, open(out, "w"))
    print("funtab: %s" % (why or "%d rows" % len(rows)))
    sys.exit(0)

if "beamc_export_table" not in syms or "beamc_code_start" not in syms:
    raise SystemExit("no beamc_export_table / beamc_code_start symbol (build with --keep-symbols)")
et = syms["beamc_export_table"]
_, extra = u32s(et, 2)
# Lean's reading (`Top/OrchLocalFuns.lean` `localFunRows`): reflection bit set, and rows only when
# `extra % 8 = 1` (LOCAL_FUNS without PACKED / COMPACT); any other image has no table for it
# --packed (xrun.sh): also read the rows of an image whose driver packed the reflection blob or
# compacted the export entries afterwards (obj_startup.rs `pack_reflection` / `pack_exports`): they
# replace the blob and rewrite `len` / the flag bits, and move the rows after the blob unchanged, so
# the rows read here are the bytes of the program before packing, the one Lean's localFunRows reads
PACKED = "--packed" in sys.argv
if not extra & CODE_EXPORT_REFLECTION or not extra & CODE_EXPORT_LOCAL_FUNS or (extra % 8 != 1 and not PACKED):
    done(None, "export header extra %#x (extra %% 8 = %d): Lean's localFunRows reads no local fun table on this image" % (extra, extra % 8))
refl = et + (extra & ~CODE_EXPORT_FLAGS & 0xFFFFFFFF)
modules, blob = u32s(refl, 2)
start = refl + 8 + MODULE_ROW * modules + blob
start = (start + 7) & ~7
n, zero = u32s(start, 2)
if n == 0 or zero != 0:
    raise SystemExit("local fun table header (%d, %d) at %#x" % (n, zero, start))
X86_64 = struct.unpack_from("<H", img, 18)[0] == 62  # e_machine: linetab.py decodes no other x-entry
entries = linetab.function_entries(rd(*pcln)) if pcln and X86_64 else None
rows = []
for i in range(n):
    x, nf, m, f, _old, new, _uniq = u32s(start + 8 + FUN_ROW * i, 7)
    of = params.get(syms["beamc_code_start"] + x, set())
    if len(of) > 1 or any(k < nf for k in of):
        raise SystemExit("local fun row %d: x-entry %#x has %r parameters by its symbols, %d free variables" % (i, x, sorted(of), nf))
    at = linetab.xentry_function(code_at(syms["beamc_code_start"] + x), x, entries) if entries else None
    if at and (at[2] < nf or of and of != {at[2]}):
        raise SystemExit("local fun row %d: x-entry %#x has %r parameters by its symbols, %d by the line table, %d free variables" % (i, x, sorted(of), at[2], nf))
    if at and at[1] != f:
        raise SystemExit("local fun row %d: x-entry %#x is of the function of atom %d by the line table, of atom %d by the row" % (i, x, at[1], f))
    k = of.pop() if of else at[2] if at else None
    rows.append([x, nf, m, f, new, None if k is None else k - nf, at[0] if at else None])
# the runtime finds a row by its x-entry (binary search on (xentry, num_free)), Lean by identity
# (`programFuns` takes the first row of a (module, index); `RowLinked` needs x-entries strictly
# increasing): both are one row only when these hold
if any(a[0] >= b[0] for a, b in zip(rows, rows[1:])):
    raise SystemExit("local fun rows: x-entries not strictly increasing")
dup = len(rows) - len({(r[2], r[4]) for r in rows})
if dup and not PACKED:
    raise SystemExit("local fun rows: a (mod_atom, new_index) twice")
if dup:
    # reported, not fatal under --packed: the x-entry probe looks rows up by (x-entry, num_free)
    print("funtab: %d rows repeat a (mod_atom, new_index)" % dup)
print("funtab: %d rows with their function's arity, %d without; %d with its module by the line table" % (
    sum(r[5] is not None for r in rows), sum(r[5] is None for r in rows), sum(r[6] is not None for r in rows)))
print("funtab: export header extra %% 8 = %d" % (extra % 8))
done(rows)
