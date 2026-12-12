#!/usr/bin/env python3
"""What the certified build really compiles: the driver's `beamc --certified --emit obj`, which
calls core `compile_program_certified`, on each compilation unit. Exit 0 when every unit ran
(accepted or rejected); non-zero only when the measurement itself could not run.

usage: truth.py <beamc> <otp-root> <functions.tsv> <out.json>

Units:
  otp      every module of OTP as one program (the headline's unit)
  app:<a>  the modules of one OTP application (lib/<a>-<vsn>/ebin) as one program
A unit counts as compiled only when the driver exits 0 and writes the object. A unit that is
rejected, crashes or runs out of time counts as not compiled, with the driver's message.
"""
import collections, concurrent.futures, glob, json, os, subprocess, sys, tempfile, time

beamc, otp, fns_path, out_path = sys.argv[1:5]
TIMEOUT = int(os.environ.get("HEADLINE_UNIT_TIMEOUT", "1800"))
JOBS = int(os.environ.get("HEADLINE_JOBS", "4"))

# Functions per module from the census (module_info/0,1 counted apart).
per_mod = collections.Counter()
per_mod_all = collections.Counter()
for line in open(fns_path):
    cols = line.rstrip("\n").split("\t")
    per_mod_all[cols[2]] += 1
    if cols[3] == "0":
        per_mod[cols[2]] += 1

units = []
beams = sorted(glob.glob(os.path.join(otp, "lib", "*", "ebin", "*.beam")))
units.append(("otp", beams))
apps = collections.defaultdict(list)
for b in beams:
    app = os.path.basename(os.path.dirname(os.path.dirname(b))).rsplit("-", 1)[0]
    apps[app].append(b)
for app in sorted(apps):
    units.append(("app:" + app, apps[app]))


def run(unit):
    name, files = unit
    mods = [os.path.basename(f)[:-5] for f in files]
    with tempfile.TemporaryDirectory() as d:
        obj = os.path.join(d, "out.o")
        t = time.time()
        try:
            p = subprocess.run([beamc, "--certified", "--target", "x86_64-linux", "--emit", "obj", "-o", obj] + files,
                               capture_output=True, text=True, timeout=TIMEOUT)
            rc, msg = p.returncode, (p.stderr.strip() or p.stdout.strip())
        except subprocess.TimeoutExpired:
            rc, msg = None, f"timeout after {TIMEOUT} s"
        ok = rc == 0 and os.path.exists(obj) and os.path.getsize(obj) > 0
    lines = [l for l in msg.splitlines() if l.strip()]
    return {
        "unit": name,
        "modules": len(files),
        "functions": sum(per_mod[m] for m in mods),
        "functions_with_module_info": sum(per_mod_all[m] for m in mods),
        "compiled": ok,
        "exit": rc,
        "message": "" if ok else (lines[-1][:300] if lines else f"exit {rc} without a message"),
        "seconds": round(time.time() - t, 1),
    }


missing = [m for m in {os.path.basename(f)[:-5] for f in beams} if m not in per_mod_all]
if missing:
    sys.exit(f"truth: modules without census rows: {sorted(missing)[:5]}")
with concurrent.futures.ThreadPoolExecutor(JOBS) as ex:
    results = list(ex.map(run, units))
whole = results[0]
apps_r = results[1:]
json.dump({
    "driver": "beamc --certified --emit obj (core compile_program_certified)",
    "otp": whole,
    "apps": {
        "total": len(apps_r),
        "compiled": sum(r["compiled"] for r in apps_r),
        "functions_compiled": sum(r["functions"] for r in apps_r if r["compiled"]),
        "units": apps_r,
    },
}, open(out_path, "w"), indent=1)
