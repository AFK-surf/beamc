#!/bin/bash
# Count CallRt ApplyFun calls on an export fun of erlang:apply/2,3 in the OTP boot (xrun.sh's
# otpboot.exe: erts, kernel, stdlib, start.boot, -s xhello main -s init stop). Throwaway probe.
set -uo pipefail
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../.." && pwd)
out=${MACHEV_PROBE_OUT:-${CARGO_TARGET_DIR:-$root/target}/machev-probe}
exe="$out/otpboot.exe"
[ -f "$exe" ] || { echo "afcount: no $exe"; exit 0; }
(cd "$out/xwd" && AFPROBE_OUT="$out/afprobe.json" timeout 1200 gdb -q -batch -x "$here/afprobe.py" --args "$exe" > "$out/afgdb.log" 2>&1)
echo "afcount: gdb exit $?"
python3 - "$exe" "$out/afprobe.json" <<'PY'
import json, subprocess, sys
sys.path.insert(0, sys.argv[0] and __import__("os").path.dirname(__import__("os").path.abspath("tools/machev-probe/check.py")))
exe, js = sys.argv[1:]
d = json.load(open(js))
tab = None
for l in subprocess.run(["nm", "-S", exe], capture_output=True, text=True).stdout.splitlines():
    p = l.split()
    if len(p) == 4 and p[3] == "beamc_atom_table":
        tab = (int(p[0], 16), int(p[1], 16))
names = None
if tab:
    loads = [l.split() for l in subprocess.run(["readelf", "-lW", exe], capture_output=True, text=True).stdout.splitlines() if l.split()[:1] == ["LOAD"]]
    with open(exe, "rb") as f:
        for p in loads:
            o, va, fs = int(p[1], 16), int(p[2], 16), int(p[4], 16)
            if va <= tab[0] < va + fs:
                f.seek(o + tab[0] - va); open("/tmp/afatoms.bin", "wb").write(f.read(tab[1]))
    import importlib.util
    spec = importlib.util.spec_from_file_location("check", "tools/machev-probe/check.py")
    check = importlib.util.module_from_spec(spec); spec.loader.exec_module(check)
    names = check.atom_names("/tmp/afatoms.bin")
print("afcount stats:", json.dumps(d["stats"]))
apply_n = 0
for (m, f, a, ar), n in d["exports"]:
    mn = names[m] if names and 0 <= m < len(names) else m
    fn = names[f] if names and 0 <= f < len(names) else f
    if mn == "erlang" and fn == "apply" and a in (2, 3):
        apply_n += n
    print("afcount export: %s:%s/%s applied with arity %s: %d" % (mn, fn, a, ar, n))
print("afcount RESULT: ApplyFun on export erlang:apply/2,3 = %d (atom names %s)" % (apply_n, "resolved" if names else "UNRESOLVED"))
PY

# literal tables of hello88's modules (scripts/headline/hello88.txt) in the OTP install
otp=$(erl -noshell -eval 'io:format("~s", [code:root_dir()]), halt().')
files=()
for m in $(grep -v '^#' "$root/scripts/headline/hello88.txt"); do
  f=$(ls "$otp"/lib/*/ebin/$m.beam "$otp"/erts-*/ebin/$m.beam 2>/dev/null | head -1)
  [ -n "$f" ] && files+=("$f") || echo "litapply: no beam for $m"
done
mkdir -p "$out/hellowd" && erlc -o "$out/hellowd" "$root/scripts/headline/programs/hello.erl" && files+=("$out/hellowd/hello.beam")
escript "$here/litapply.escript" "${files[@]}"
