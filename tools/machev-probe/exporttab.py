"""The image's export table entry by entry (U-RT-FUN-ROWS), read from the executable's bytes, no
runtime: what `exportOf` of `RowSem.applyFun` / `applyMfa` answers (`resolveMfa`'s export and undef
arms; Lean `Image.entries`). globals.py reads the rows `{module atom, function atom, arity, x-entry}`
of `beamc_export_table`; the executable's symbols name every x-entry independently of the table
(encode/mod.rs `func_symbol`: `beamx__<mod>__<fun>__<arity>` for an exported function, `...__f<id>`
for every other). Red unless
  * the keys are strictly increasing: beamrt binary-searches them (`CodeExports::lookup`), and a key
    has one row;
  * every row's x-entry is not 0 (`lookup` reads 0 as no export) and is the address, from
    `beamc_code_start`, of the exported x-entry of the row's own module, function and arity;
  * every exported x-entry of the executable has its row (else the runtime answers `undef`).
usage: exporttab.py EXE GLOBALS_JSON ATOMS_BIN   (run.sh, xxrun.sh; needs --keep-symbols)
Exit: 0, 4 a row is wrong, 2 the table or the symbols were not read."""
import json, os, re, subprocess, sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import check  # noqa: E402

NAME = r"(?:[A-Za-z0-9]|_[0-9a-f]{2})*"
EXPORTED = re.compile(r"beamx__%s__%s__\d+" % (NAME, NAME))


def table_errors(rows, syms, atoms):
    """`rows`: [module atom, function atom, arity, x-entry offset]; `syms`: {offset from
    `beamc_code_start`: names there}; `atoms`: the atom table. The list of what is wrong."""
    bad, named = [], set()
    keys = [tuple(r[:3]) for r in rows]
    for a, b in zip(keys, keys[1:]):
        if a >= b:
            bad.append("rows %r, %r: keys not strictly increasing" % (a, b))
    for m, f, a, x in rows:
        if m >= len(atoms) or f >= len(atoms):
            bad.append("row (%d, %d, %d): no such atom" % (m, f, a))
            continue
        want = "beamx__%s__%s__%d" % (check.mangle(atoms[m]), check.mangle(atoms[f]), a)
        named.add(want)
        if x == 0:
            bad.append("%s:%s/%d: x-entry 0" % (atoms[m], atoms[f], a))
        elif want not in syms.get(x, ()):
            bad.append("%s:%s/%d: x-entry %#x is %s" % (atoms[m], atoms[f], a, x, ", ".join(sorted(syms.get(x, ()))) or "no symbol"))
    for x, names in sorted(syms.items()):
        for n in sorted(names):
            if EXPORTED.fullmatch(n) and n not in named:
                bad.append("%s at %#x: an exported x-entry without a row" % (n, x))
    return bad


def main():
    exe, gpath, apath = sys.argv[1:]
    g = json.load(open(gpath))
    rows, base = g.get("exports"), g.get("beamc_code_start")
    atoms = check.atom_names(apath) if os.path.exists(apath) else None
    syms = {}
    for l in subprocess.run(["nm", exe], capture_output=True, text=True, check=True).stdout.splitlines():
        p = l.split()
        if len(p) == 3 and p[2].startswith("beamx__") and base is not None:
            syms.setdefault(int(p[0], 16) - base, set()).add(p[2])
    if not rows or not atoms or not syms:
        print("exporttab: not decided (rows %s, atoms %s, x-entry symbols %d)" % (rows and len(rows), atoms and len(atoms), len(syms)))
        sys.exit(2)
    bad = table_errors(rows, syms, atoms)
    for b in bad[:20]:
        print("exporttab: " + b)
    print("exporttab: %d export rows against %d x-entry symbols: %s" % (len(rows), len(syms), "%d wrong" % len(bad) if bad else "every row its own function's x-entry, every exported x-entry a row"))
    sys.exit(4 if bad else 0)


if __name__ == "__main__":
    main()
