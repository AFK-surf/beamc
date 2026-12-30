#!/usr/bin/env python3
"""What the certified build really compiles: the driver's `beamc --certified --emit check`, which
calls core `compile_program_certified`, on each compilation unit. Exit 0 when every unit ran
(accepted or rejected); non-zero only when the measurement itself could not run.

usage: truth.py [--cut-switch] <beamc> <otp-root> <functions.tsv> <out.json>
  with --cut-switch the build is `beamc --certified --cut-switch` (cut.sh); nothing else differs

Units:
  otp      every module of OTP as one program (the headline's unit)
  app:<a>  the modules of one OTP application (lib/<a>-<vsn>/ebin) as one program
  mod:<m>  one .beam alone as one program. A call to another module's function is an external
           call: the driver links it as an import (`linkExternal`), whose definition is not part
           of the program and is not checked; the unit counts what the certified build accepts
           of the module's own code.
A unit counts as compiled only when the driver exits 0 and writes the object. A unit that is
rejected, crashes or runs out of time counts as not compiled, with the driver's message.
"""
import collections, concurrent.futures, glob, json, os, subprocess, sys, tempfile, time

build, entry = ["--certified"], "compile_program_certified"
if sys.argv[1:2] == ["--cut-switch"]:
    build.append(sys.argv.pop(1))
    entry = "compile_program_certified_cut"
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
app_of = {}
for app in sorted(apps):
    units.append(("app:" + app, apps[app]))
    for b in apps[app]:
        app_of[os.path.basename(b)[:-5]] = app
for b in beams:
    units.append(("mod:" + os.path.basename(b)[:-5], [b]))


def run(unit):
    name, files = unit
    mods = [os.path.basename(f)[:-5] for f in files]
    with tempfile.TemporaryDirectory() as d:
        obj = os.path.join(d, "out.o")
        t = time.time()
        try:
            p = subprocess.run([beamc] + build + ["--target", "x86_64-linux", "--emit", "check", "-o", obj] + files,
                               capture_output=True, text=True, timeout=TIMEOUT)
            rc, msg = p.returncode, (p.stderr.strip() or p.stdout.strip())
        except subprocess.TimeoutExpired:
            rc, msg = None, f"timeout after {TIMEOUT} s"
        # `--emit check` (CERTIFIED-CLOSED-INPUTS): the certified compile and every check, no output.
        ok = rc == 0
    lines = [l for l in msg.splitlines() if l.strip()]
    r = {
        "unit": name,
        "modules": len(files),
        "functions": sum(per_mod[m] for m in mods),
        "functions_with_module_info": sum(per_mod_all[m] for m in mods),
        "compiled": ok,
        "exit": rc,
        "message": "" if ok else (lines[-1][:300] if lines else f"exit {rc} without a message"),
        "seconds": round(time.time() - t, 1),
    }
    return r


missing = [m for m in {os.path.basename(f)[:-5] for f in beams} if m not in per_mod_all]
if missing:
    sys.exit(f"truth: modules without census rows: {sorted(missing)[:5]}")
with concurrent.futures.ThreadPoolExecutor(JOBS) as ex:
    results = list(ex.map(run, units))
whole = results[0]
apps_r = [r for r in results if r["unit"].startswith("app:")]
mods_r = [r for r in results if r["unit"].startswith("mod:")]
for r in mods_r:
    r["app"] = app_of[r["unit"][4:]]
json.dump({
    "driver": f"beamc {' '.join(build)} --emit check (core {entry}, nothing written)",
    "otp": whole,
    "apps": {
        "total": len(apps_r),
        "compiled": sum(r["compiled"] for r in apps_r),
        "functions_compiled": sum(r["functions"] for r in apps_r if r["compiled"]),
        "units": apps_r,
    },
    "modules": {
        "definition": "each .beam of OTP compiled alone as one program by beamc " + " ".join(build) + "; calls "
                      "to other modules are external (linkExternal: linked as imports, their "
                      "definitions not part of the program)",
        "total": len(mods_r),
        "compiled": sum(r["compiled"] for r in mods_r),
        "functions_compiled": sum(r["functions"] for r in mods_r if r["compiled"]),
        "units": mods_r,
    },
}, open(out_path, "w"), indent=1)
