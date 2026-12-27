"""The probed executable's global counters (beamrt::atom::TABLE, pterm RETIRED_GEN, ets NEXT_TID;
addresses relative to beamc_code_start), its static atom table (MFA names), for C11 / rt-rows, and
the rows of its export table (`beamc_export_table`, encode/mod.rs: a u32 count, a u32 tag, then the
rows, plain or compact), as globals.json's "exports": [module atom, function atom, arity, x-entry
offset from `beamc_code_start`], and the ids of the atoms `erlang` and `apply` ("apply_atoms"). C17 / C26 decide `exportOf` with it, exporttab.py checks it.
usage: globals.py EXE GLOBALS_JSON ATOMS_BIN   (run.sh, xxrun.sh)"""
import json, subprocess, sys
exe, gout, aout = sys.argv[1:]
g, tab, etab = {}, None, None
for l in subprocess.run(["nm", "-S", exe], capture_output=True, text=True).stdout.splitlines():
    p = l.split()
    n = p[-1]
    if n == "beamc_code_start":
        g["beamc_code_start"] = int(p[0], 16)
    elif "6beamrt4atom5TABLE" in n:
        g["atoms_table"] = int(p[0], 16)
    elif "5pterm11RETIRED_GEN" in n:
        g["pterm_retired_gen"] = int(p[0], 16)
    elif "3ets8NEXT_TID" in n:
        g["ets_next_tid"] = int(p[0], 16)
    elif n == "beamc_atom_table" and len(p) == 4:
        tab = (int(p[0], 16), int(p[1], 16))
    elif n == "beamc_export_table":
        # the first one (encode/verify.rs `export_table_offset`); its size comes from its header
        etab = min(etab or int(p[0], 16), int(p[0], 16))
loads = [l.split() for l in subprocess.run(["readelf", "-lW", exe], capture_output=True, text=True).stdout.splitlines()
         if l.split()[:1] == ["LOAD"]]
def read(addr, size):
    with open(exe, "rb") as f:
        for p in loads:
            o, va, fs = int(p[1], 16), int(p[2], 16), int(p[4], 16)
            if va <= addr < va + fs:
                f.seek(o + addr - va)
                return f.read(size)
    return None
if etab:
    # the rows as beamrt reads them (program.rs `register` / `compact_export_rows`; the same parse
    # as beamc-driver/tests/f0_compiled_data.rs `export_rows`): plain 24-byte rows `CodeExportEntry`
    # {u32 mod_atom, fun_atom, arity, code, cabi, xentry}, or with
    # CODE_EXPORT_COMPACT_ENTRIES (extra bit 2) a CompactExportHeader {u32 module_count, u32
    # reserved}, the module directory {u32 mod_atom, u32 first}, then 8-byte rows
    # {u32 fun_atom << 8 | arity, u32 xentry}, module i owning rows first_i..first_{i+1}, stored
    # plain (reserved = 0) or block-deflated (reserved = 1).
    import struct
    h = read(etab, 16)
    count, extra = struct.unpack_from("<II", h, 0) if h and len(h) >= 8 else (None, None)
    rows, why = None, None
    if count is None:
        why = "header unreadable"
    elif extra != 1 and extra & (1 << 31) == 0:
        # neither CODE_OFFSET_TABLE nor CODE_EXPORT_REFLECTION: `register` reads rows of another
        # layout (`ExportTableEntry`, absolute addresses)
        why = "no code-offset table"
    elif extra & (1 << 2) == 0:
        t = read(etab, 8 + 24 * count)
        if t is not None and len(t) == 8 + 24 * count:
            rows = [[*struct.unpack_from("<III", t, 8 + 24 * k), struct.unpack_from("<I", t, 28 + 24 * k)[0]] for k in range(count)]
    else:
        nmod, reserved = struct.unpack_from("<II", h, 8)
        base = 16 + 8 * nmod
        t = read(etab, base)
        d = [struct.unpack_from("<II", t, 16 + 8 * i) for i in range(nmod)] if t and len(t) == base else None
        ent = None
        if d is None:
            why = "module directory unreadable"
        elif reserved == 0:
            ent = read(etab + base, 8 * count)
        elif reserved == 1:
            # COMPACT_EXPORT_DEFLATED_ENTRIES: the rows sit in lazy block-deflated chunks between the
            # directory and the reflection displacement (extra & !CODE_EXPORT_FLAGS): `u32
            # block_count`, `ReflectionBlock {u32 raw_len, u32 offset, u32 len}` per block (len bit
            # 31: stored raw), then the payload (beamrt lazy_blocks.rs `from_prefixed` / `block`)
            import zlib
            end = extra & ~((1 << 31) | 7)
            z = read(etab + base, end - base) if end > base else None
            if z is not None and len(z) >= 4:
                nb = struct.unpack_from("<I", z, 0)[0]
                pay, out = 4 + 12 * nb, b""
                for i in range(nb):
                    raw_len, off, ln = struct.unpack_from("<III", z, 4 + 12 * i)
                    chunk = z[pay + off:pay + off + (ln & ~(1 << 31))]
                    out += chunk if ln & (1 << 31) else zlib.decompress(chunk)
                ent = out
        else:
            why = "compact rows reserved %d" % reserved
        if ent is not None and len(ent) >= 8 * count:
            rows, mi = [], 0
            for k in range(count):
                while mi + 1 < nmod and d[mi + 1][1] <= k:
                    mi += 1
                key, xentry = struct.unpack_from("<II", ent, 8 * k)
                rows.append([d[mi][0], key >> 8, key & 0xFF, xentry])
    # fail closed: a table this parse does not read in full leaves "exports" out (undecided)
    if rows is not None:
        g["exports"] = rows
    else:
        print("globals.py: beamc_export_table at %#x not read (count %r, extra %r: %s)"
              % (etab, count, extra, why or "short read"), file=sys.stderr)
else:
    print("globals.py: no beamc_export_table symbol", file=sys.stderr)
if tab:
    open(aout, "wb").write(read(*tab))
    # `erlang` and `apply`: the calls funcells.py `unwrapped` reads (C26)
    from check import atom_names
    names = atom_names(aout) or []
    if "erlang" in names and "apply" in names:
        g["apply_atoms"] = [names.index("erlang"), names.index("apply")]
json.dump(g, open(gout, "w"))
