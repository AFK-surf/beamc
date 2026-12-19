#!/bin/bash
# MachEv row check (report mode): build the corpus with the production pipeline (plus symbols),
# record every runtime-call transition of the five modelled rows under gdb, check each against
# its row (rows.json, exported from Lean by RowExport.lean).
# usage: tools/machev-probe/run.sh [--no-build | --build-only]   (from the repository root; needs gdb, erlc, nm)
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../.." && pwd)
target=${CARGO_TARGET_DIR:-$root/target}
out=${MACHEV_PROBE_OUT:-$target/machev-probe}
mkdir -p "$out"
# The runtime builds in a target directory of its own (MACHEV_RUNTIME_TARGET_DIR, default
# $target/machev-rt; xrun.sh and gcrun.sh read it from the same place), so the three builds below
# hold no common cargo lock and run in parallel.
rt_target=${MACHEV_RUNTIME_TARGET_DIR:-$target/machev-rt}
if [ "${1:-}" != "--no-build" ]; then
  (cd "$root" && cargo build --release -q -p beamc-driver --bin beamc -p beamc-bench --bin sm-dump) & b1=$!
  (cd "$root" && CARGO_TARGET_DIR="$rt_target" cargo build --profile runtime -q -p beamrt-static) & b2=$!
  # C10's Process offsets: the same runtime built with debug info, read by layout.py (type layout
  # does not depend on debug info, nor on LTO or codegen units, which only this build turns off to
  # build faster; the probed program links the build above, without it)
  (cd "$root" && CARGO_PROFILE_RUNTIME_DEBUG=2 CARGO_PROFILE_RUNTIME_LTO=off CARGO_PROFILE_RUNTIME_CODEGEN_UNITS=16 \
    cargo build --profile runtime -q -p beamrt-static --target-dir "$target/machev-dw") & b3=$!
  rc=0
  for p in $b1 $b2 $b3; do wait "$p" || rc=$?; done
  [ "$rc" -eq 0 ] || exit "$rc"
fi
[ "${1:-}" = "--build-only" ] && exit 0
# C16 / C17 negative control on recorded events (no gdb, seconds)
python3 "$here/test_fun_check.py"
python3 "$here/test_c18_check.py"
python3 "$here/test_c5_check.py"
python3 "$here/test_c24_check.py"
python3 "$here/test_c26_check.py"
# C26: every non-collecting checker barrier (certcheck_mach.rs barrier_collects) is probed
python3 "$here/nc_rows.py" || exit 2
beamc=$target/release/beamc
rt=$rt_target/runtime/libbeamrt.a
erlc -o "$out" "$here/sfrows.erl"
# U-MODULE-INFO-ETF: an Attr chunk with every tag of the reflection-ETF allowlist (exit 1 when one
# is missing from it)
cp "$out/sfrows.beam" "$out/sfrows-refused.beam"
python3 "$here/etf_attr.py" "$out/sfrows.beam"
# the allowlisted tags beamc's BEAM decoder refuses (legacy FLOAT_EXT) never reach the runtime:
# a module carrying one does not compile
python3 "$here/etf_attr.py" "$out/sfrows-refused.beam" --refused > /dev/null
if "$beamc" --target x86_64-linux --emit exe --entry sfrows:main/0 --runtime "$rt" -o "$out/sfrows-refused.exe" "$out/sfrows-refused.beam" > "$out/refused.log" 2>&1; then
  echo "run.sh: beamc compiled a module whose Attr holds a refused ETF tag"; exit 2
fi
grep -q "beam_etf" "$out/refused.log" || { echo "run.sh: beamc refused the module for another reason:"; cat "$out/refused.log"; exit 2; }
"$beamc" --target x86_64-linux --emit exe --keep-symbols --entry sfrows:main/0 --runtime "$rt" \
  -o "$out/sfrows.exe" "$out/sfrows.beam"
(cd "$out" && ./sfrows.exe) | tee "$out/sfrows.out"
# the attribute as beamrt decoded it against OTP's decoding of the same chunk (erlang:display on
# both sides): a decoder that yields another value for one of the tags is a finding (exit 4, as C11)
etf_rt=$(grep '^{sf_etf_tags' "$out/sfrows.out" || true)
etf_otp=$(erl -noshell -pa "$out" -eval 'sfrows:etf_tags(), halt().' 2>&1 | grep '^{sf_etf_tags' || true)
# OTP 29 erlang:display/1 can end in CRLF. Command substitution removed the LF.
etf_otp=${etf_otp%$'\r'}
[ -n "$etf_otp" ] || { echo "run.sh: OTP printed no sf_etf_tags attribute"; exit 2; }
"$beamc" --target x86_64-linux --emit exe --keep-symbols --entry sfrows:main/0 --runtime "$target/machev-dw/runtime/libbeamrt.a" \
  -o "$out/sfrows-dw.exe" "$out/sfrows.beam" > /dev/null
LAYOUT_OUT="$out/layout.json" gdb -q -batch -x "$here/layout.py" "$out/sfrows-dw.exe" > "$out/layout.log" 2>&1 || { cat "$out/layout.log"; exit 2; }
# C11 / rt-rows: the probed executable's global counters (beamrt::atom::TABLE, pterm RETIRED_GEN,
# ets NEXT_TID; addresses relative to beamc_code_start) and its static atom table (MFA names)
python3 - "$out/sfrows.exe" "$out/globals.json" "$out/atoms.bin" <<'PY'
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
PY
python3 "$here/sm-extract.py" "$out/sfrows.exe" "$out/sm.bin" > /dev/null
# C16 / C17 index clause: the image's local fun table, read from the executable (not the runtime)
python3 "$here/funtab-extract.py" "$out/sfrows.exe" "$out/funtab.json"
"$target/release/sm-dump" "$out/sm.bin" > "$out/sm.json"
(cd "$out" && PROBE_OUT="$out/events.jsonl" PROBE_ERR="$out/probe.err" PROBE_SM="$out/sm.json" PROBE_LAYOUT="$out/layout.json" PROBE_GLOBALS="$out/globals.json" PROBE_STACK=4096 \
  gdb -q -batch -x "$here/probe.py" --args "$out/sfrows.exe" > "$out/gdb.log" 2>&1)
if [ -s "$out/probe.err" ]; then cat "$out/probe.err"; exit 2; fi
status=0
python3 "$here/check.py" "$here/rows.json" "$out/events.jsonl" --stackmap "$out/sm.json" \
  --rt-rows "$out/rt-rows.tsv" --atoms "$out/atoms.bin" --funtab "$out/funtab.json" > "$out/check.txt" || status=$?
cat "$out/check.txt"
# the image index clause decided on every closure: sfrows' executable has a local fun table
if grep -q "funidx-undecided" "$out/check.txt"; then
  echo "::error title=MachEv row check::C16 / C17 funidx-undecided: the image's local fun table was not read (funtab.json)"
  # not decided, not a finding: the probe did not run this clause (red, unlike 3 / 4)
  exit 2
fi
# C18 must have compared calls: none compared is a probe failure, never an empty green
if grep -q "C18 compared no call" "$out/check.txt"; then
  echo "::error title=MachEv row check::C18 compared no collecting call (probe error)"
  # not decided, not a finding: the probe did not run this clause (red, as funidx-undecided)
  exit 2
fi
# C26 (R-RT-NC-VIEW): every non-collecting row reached and every call decided; a row with no
# call or an undecided call is the probe not running the clause, never an empty green
if ! awk '/^- C26 nc-view/ { n++; if ($8 + 0 == 0 || $10 + 0 != 0) bad = 1 } END { exit (n == 0 || bad) }' \
    FS='[ ,()]+' "$out/check.txt"; then
  grep '^- C26' "$out/check.txt" || true
  echo "::error title=MachEv row check::C26 (R-RT-NC-VIEW) checked no call of a non-collecting row, or left calls undecided (probe error)"
  exit 2
fi
# C15 (Spec rows): the operands and answers become sfterm cases; the specification side is
# `Prim.eval` through proofs/SpecFuzz/Main.lean (needs the Lean build). MACHEV_PROBE_SPEC names a
# command that reads the cases file and prints SpecFuzz's lines (e.g. `lake env lean --run
# SpecFuzz/Main.lean` run under proofs/); without it the cases are written and C15 is not decided.
python3 "$here/c15.py" cases "$out/events.jsonl" "$out/atoms.bin" "$out/c15"
grep -E '"(rt\.Bif|c15dbg)' "$out/events.jsonl" > "$out/c15-events.jsonl" || true
grep -E '"rt\.(MakeFun|ApplyFun)"' "$out/events.jsonl" > "$out/fun-events.jsonl" || true
if [ -n "${MACHEV_PROBE_SPEC:-}" ]; then
  $MACHEV_PROBE_SPEC "$out/c15-cases.txt" > "$out/c15-spec.txt"
  c15=0
  python3 "$here/c15.py" check "$out/c15-runtime.tsv" "$out/c15-spec.txt" | tee "$out/c15.txt" || c15=$?
  [ "$c15" -eq 0 ] || { echo "::error title=MachEv row check::C15 (Spec rows) red, see c15.txt"; exit 4; }
else
  echo "C15 undecided: $(wc -l < "$out/c15-cases.txt") Spec-row calls written to c15-cases.txt; MACHEV_PROBE_SPEC unset, the specification side (SpecFuzz/Main.lean) did not run" | tee "$out/c15.txt" >> "$out/check.txt"
  echo "::warning title=MachEv row check::C15 (Spec rows) undecided: MACHEV_PROBE_SPEC unset, run the specification side off GitHub Actions (tools/machev-probe/c15.py)"
fi
if [ "$etf_rt" != "$etf_otp" ]; then
  echo "::error title=MachEv row check::U-MODULE-INFO-ETF: beamrt decoded the reflection ETF attribute differently from OTP"
  echo "beamrt: $etf_rt"; echo "OTP:    $etf_otp"
  exit 4
fi
echo "U-MODULE-INFO-ETF: the attribute with every allowlisted ETF tag decodes as OTP does"
if [ "$status" -eq 3 ]; then
  # Report mode: failed clauses are a warning annotation, not a red check, until the job becomes
  # a gate (MACHEV_PROBE_STRICT=1). Any other non-zero status is the checker failing.
  n=$(awk '/hard-failures/ {for (i = 1; i < NF; i++) if ($i == "hard-failures") s += $(i + 1)} END {print s + 0}' "$out/check.txt")
  echo "::warning title=MachEv row check::$n clause failures, see check.txt"
  [ "${MACHEV_PROBE_STRICT:-0}" = 1 ] && exit 3
elif [ "$status" -eq 4 ]; then
  # an admitted builtin broke a clause every admitted builtin must hold (C11): red in report mode
  echo "::error title=MachEv row check::an admitted builtin fails C11, see check.txt"
  exit 4
elif [ "$status" -ne 0 ]; then
  exit "$status"
fi
exit 0
