#!/bin/bash
# CUT-RT-EVIDENCE (SCOPE-CUTSWITCH, #1923): the MachEv row check on certified images (strict, and
# the CUT build), whose objects the certified driver produced. A certified executable is stripped
# (`--strip-all`) and the certified build refuses `--keep-symbols`, so the probe runs on the same
# object relinked with symbols, and only when the relinked `.text` is byte-identical to the
# certified executable's (sha256): the code probed is the code certified.
#
# usage: tools/machev-probe/cutrt.sh <in-dir>    (from the root of the tree that built the images;
#   needs gdb, clang with ld.lld, objcopy, nm)
#   <in-dir>/libbeamrt.a[.gz]   the runtime archive the certified driver linked
#   <in-dir>/<build>/           one per build (e.g. cut-hello, strict-sfcuty), each with
#       build.log               the driver's output (a refused build: its refusal, nothing else)
#       program.o               the object the driver handed the linker (not stripped)
#       text.sha256             sha256 of the certified executable's .text
# Per build it writes, beside the inputs: entries.txt (which `native_thunk.rs` entries the image
# links at all: `--gc-sections` drops every entry the program never calls), events.jsonl and
# check.txt (probe.py / check.py with this tree's rows.json; PROBE_ALLOW_ABSENT=1 records an entry
# missing from the image as absent), and <in-dir>/cutrt.tsv, one line per build and runtime entry:
#   build, entry, linked|absent, probed calls, returns, hard failures.
# An entry absent from an image, or linked and never called, is not reached there: untested, never
# passed. A program that does not end (a certified loop has no test to stop on) is stopped after
# CUTRT_TIMEOUT seconds (default 20) by SIGTERM to its exact pid; the calls it made are checked.
set -uo pipefail
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../.." && pwd)
in=$(cd "$1" && pwd)
target=${CARGO_TARGET_DIR:-$root/target}
timeout_s=${CUTRT_TIMEOUT:-20}
rt=$in/libbeamrt.a
[ -f "$rt" ] || gunzip -kf "$rt.gz" || { echo "cutrt: no $rt"; exit 2; }
echo "runtime sha256 $(sha256sum "$rt" | cut -d' ' -f1)"
(cd "$root" && cargo build --release -q -p beamc-bench --bin sm-dump) || exit 2
# the Process offsets (layout.py): the same runtime source built with debug info (type layout does
# not depend on debug info, LTO or codegen units)
(cd "$root" && CARGO_PROFILE_RUNTIME_DEBUG=2 CARGO_PROFILE_RUNTIME_LTO=off CARGO_PROFILE_RUNTIME_CODEGEN_UNITS=16 \
  cargo build --profile runtime -q -p beamrt-static --target-dir "$target/machev-dw") || exit 2
textsha() { objcopy -O binary --only-section=.text "$1" /dev/stdout | sha256sum | cut -d' ' -f1; }
link() {  # object, runtime, output, extra linker flags: the certified driver's link without --strip-all
  clang --target=x86_64-unknown-linux-gnu --ld-path="$(command -v ld.lld)" -o "$3" "$1" "$2" \
    -lpthread -ldl -lm -Wl,--gc-sections --no-default-config "${@:4}"
}
tsv=$in/cutrt.tsv; : > "$tsv"
status=0
for d in "$in"/*/; do
  d=${d%/}; b=$(basename "$d")
  echo "=== $b"
  if [ ! -f "$d/program.o" ]; then
    echo "refused: $(grep -m1 -E 'refuse|outside|error' "$d/build.log" 2>/dev/null)"
    printf '%s\t-\trefused\t-\t-\t-\n' "$b" >> "$tsv"; continue
  fi
  link "$d/program.o" "$rt" "$d/sym.exe" -Wl,-Map="$d/sym.map" || { echo "cutrt: relink failed"; status=2; continue; }
  link "$d/program.o" "$target/machev-dw/runtime/libbeamrt.a" "$d/dw.exe" || { echo "cutrt: debug-info link failed"; status=2; continue; }
  want=$(cut -d' ' -f1 "$d/text.sha256"); got=$(textsha "$d/sym.exe")
  echo ".text certified $want, relinked $got"
  if [ "$want" != "$got" ]; then
    echo "cutrt: .text differs from the certified executable: not probed"
    printf '%s\t-\ttext-mismatch\t-\t-\t-\n' "$b" >> "$tsv"; status=2; continue
  fi
  python3 - "$root/crates/beamc-core/src/abi_names/native_thunk.rs" "$d/sym.exe" > "$d/entries.txt" <<'PY'
import re, subprocess, sys
src, exe = sys.argv[1:]
names = {l.split()[-1] for l in subprocess.run(["nm", exe], capture_output=True, text=True).stdout.splitlines()}
for m in re.finditer(r"^\s*(\w+) => (beamrt_\w+)(?:, [\w:]*?(beamrt_\w+)|, [\w:]+)?;", open(src).read(), re.M):
    k, t, h = m.groups()
    print("%s\t%s\t%s" % (k, t, "linked" if t in names or (h and h in names) else "absent"))
PY
  LAYOUT_OUT="$d/layout.json" gdb -q -batch -x "$here/layout.py" "$d/dw.exe" > "$d/layout.log" 2>&1 || { tail "$d/layout.log"; status=2; continue; }
  python3 "$here/globals.py" "$d/sym.exe" "$d/globals.json" "$d/atoms.bin" 2>/dev/null || python3 - "$d/sym.exe" "$d/globals.json" <<'PY'
import json, subprocess, sys
g = {}
for l in subprocess.run(["nm", "-S", sys.argv[1]], capture_output=True, text=True).stdout.splitlines():
    p = l.split(); n = p[-1]
    if n == "beamc_code_start": g["beamc_code_start"] = int(p[0], 16)
    elif "6beamrt4atom5TABLE" in n: g["atoms_table"] = int(p[0], 16)
    elif "5pterm11RETIRED_GEN" in n: g["pterm_retired_gen"] = int(p[0], 16)
    elif "3ets8NEXT_TID" in n: g["ets_next_tid"] = int(p[0], 16)
json.dump(g, open(sys.argv[2], "w"))
PY
  python3 "$here/sm-extract.py" "$d/sym.exe" "$d/sm.bin" > /dev/null && "$target/release/sm-dump" "$d/sm.bin" > "$d/sm.json" || { status=2; continue; }
  (cd "$d" && PROBE_ALLOW_ABSENT=1 PROBE_OUT="$d/events.jsonl" PROBE_ERR="$d/probe.err" PROBE_SM="$d/sm.json" \
     PROBE_LAYOUT="$d/layout.json" PROBE_GLOBALS="$d/globals.json" PROBE_STACK=4096 \
     gdb -q -batch -x "$here/probe.py" --args "$d/sym.exe" > "$d/gdb.log" 2>&1) & sub=$!
  # stop a program that does not end: SIGTERM to the inferior, gdb's child, by its exact pid
  for ((s = 0; s < timeout_s * 10; s++)); do kill -0 $sub 2>/dev/null || break; sleep 0.1; done
  if kill -0 $sub 2>/dev/null; then
    for g in $(pgrep -P $sub); do for k in $(pgrep -P "$g"); do echo "stopped after ${timeout_s}s: pid $k"; kill -TERM "$k"; done; done
  fi
  wait $sub || { echo "cutrt: gdb failed"; status=2; continue; }
  if [ -s "$d/probe.err" ]; then cat "$d/probe.err"; status=2; continue; fi
  rc=0
  python3 "$here/check.py" "$here/rows.json" "$d/events.jsonl" --stackmap "$d/sm.json" \
    $( [ -s "$d/atoms.bin" ] && echo --atoms "$d/atoms.bin" ) > "$d/check.txt" || rc=$?
  [ "$rc" -eq 0 ] || [ "$rc" -eq 3 ] || [ "$rc" -eq 4 ] || { cat "$d/check.txt"; status=2; continue; }
  [ "$rc" -eq 0 ] || status=$rc
  python3 - "$d/entries.txt" "$d/events.jsonl" "$d/check.txt" "$b" "$here/probe.py" >> "$tsv" <<'PY'
import collections, json, re, sys
entries, evs, chk, b, probe = sys.argv[1:]
# probe.py's SYMS: entry symbol -> row callee
syms = dict(re.findall(r'^\s*"(beamrt_\w+)": "([\w.]+)",', open(probe).read(), re.M))
calls, rets = collections.Counter(), collections.Counter()
for l in open(evs):
    e = json.loads(l)
    if "callee" in e:
        calls[e["callee"]] += 1
        rets[e["callee"]] += e["post"] is not None
hard = {m.group(1): int(m.group(2)) for m in re.finditer(r"^- (\S+)\s+events\s+\d+.*?hard-failures (\d+)", open(chk).read(), re.M)}
for l in open(entries):
    k, t, st = l.split()
    # the thunk, or its helper by name (`beamrt_raise_thunk` -> `beamrt_raise`); never a prefix
    callee = syms.get(t) or (syms.get(t[:-len("_thunk")]) if t.endswith("_thunk") else None)
    n = calls.get(callee, 0) if callee else 0
    print("%s\t%s\t%s\t%s\t%s\t%s" % (b, k, st, n if callee else "not probed",
                                      rets.get(callee, 0) if callee else "-", hard.get(callee, "-") if n else "-"))
PY
  grep -P "\tlinked\t" "$tsv" | grep "^$b" || true
done
echo "=== cutrt.tsv (build, entry, linked|absent, probed calls, returns, hard failures)"
cat "$tsv"
exit $status
