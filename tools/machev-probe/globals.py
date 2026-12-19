"""The probed executable's global counters (beamrt::atom::TABLE, pterm RETIRED_GEN, ets NEXT_TID;
addresses relative to beamc_code_start) and its static atom table (MFA names), for C11 / rt-rows.
usage: globals.py EXE GLOBALS_JSON ATOMS_BIN   (run.sh, xxrun.sh)"""
import json, subprocess, sys
exe, gout, aout = sys.argv[1:]
g, tab = {}, None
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
json.dump(g, open(gout, "w"))
if tab:
    loads = [l.split() for l in subprocess.run(["readelf", "-lW", exe], capture_output=True, text=True).stdout.splitlines()
             if l.split()[:1] == ["LOAD"]]
    with open(exe, "rb") as f:
        for p in loads:
            o, va, fs = int(p[1], 16), int(p[2], 16), int(p[4], 16)
            if va <= tab[0] < va + fs:
                f.seek(o + tab[0] - va); open(aout, "wb").write(f.read(tab[1]))
