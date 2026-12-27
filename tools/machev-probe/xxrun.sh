#!/bin/bash
# U-APPLY-MFA-XEXTRA (C25, report mode; machev-probe.yml runs it beside xrun.sh): the MachEv row check (probe.py,
# check.py) on an OTP boot of erts, kernel, stdlib and sfxx.erl / sfxx_t.erl (entry init:boot/1
# with OTP's start.boot, as xrun.sh), where sfxx calls the on_load module sfxx_t with 17 and 20
# arguments: ApplyMfaPacked calls of packed arity past x15, which only the OTP boot entry
# produces (`defer_on_load`; a single-module program such as sfrows calls them directly).
# usage: tools/machev-probe/xxrun.sh [--no-build]   (from the repository root; needs gdb, erl, nm)
# Exit: check.py's (0, 3 failed clauses, 4 gate), 2 when the probe did not run or no C25 call was
# decided.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../.." && pwd)
target=${CARGO_TARGET_DIR:-$root/target}
out=${MACHEV_PROBE_OUT:-$target/machev-probe}/xx
rt_target=${MACHEV_RUNTIME_TARGET_DIR:-$target/machev-rt}   # as run.sh
mkdir -p "$out"
if [ "${1:-}" != "--no-build" ]; then
  "$here/run.sh" --build-only
fi
otp=$(erl -noshell -eval 'io:format("~s", [code:root_dir()]), halt().' 2>/dev/null | tail -1)
erlc -o "$out" "$here/sfxx.erl" "$here/sfxx_t.erl" "$here/xhello.erl"
ins=("$out/sfxx.beam" "$out/sfxx_t.beam")
for app in erts kernel stdlib; do ins+=("$otp"/lib/$app-*/ebin/*.beam); done
"$target/release/beamc" --target x86_64-linux --emit exe --keep-symbols --entry init:boot/1 \
  --runtime "$rt_target/runtime/libbeamrt.a" -o "$out/sfxx.exe" --keep-boot "$otp/bin/start.boot" --keep-module sfxx --keep-module sfxx_t \
  --boot-arg -noshell --boot-arg -s --boot-arg sfxx --boot-arg main --boot-arg -s --boot-arg init --boot-arg stop \
  "${ins[@]}" > /dev/null
# As in xrun.sh, only the debug runtime contributes to layout.py. Keep the link
# local to this probe so it can run independently or alongside xrun.sh.
"$target/release/beamc" --target x86_64-linux --emit exe --keep-symbols --entry xhello:main/0 \
  --runtime "$target/machev-dw/runtime/libbeamrt.a" -o "$out/xhello-dw.exe" "$out/xhello.beam" > /dev/null
(cd "$out" && timeout 300 ./sfxx.exe) | tee "$out/sfxx.out"
grep -q '^{sfxx,40,' "$out/sfxx.out" || { echo "xxrun.sh: sfxx did not finish its 40 rounds"; exit 2; }
LAYOUT_OUT="$out/layout.json" gdb -q -batch -x "$here/layout.py" "$out/xhello-dw.exe" > "$out/layout.log" 2>&1 || { cat "$out/layout.log"; exit 2; }
python3 "$here/globals.py" "$out/sfxx.exe" "$out/globals.json" "$out/atoms.bin"
# as run.sh: the export table of an OTP boot image, entry by entry
python3 "$here/exporttab.py" "$out/sfxx.exe" "$out/globals.json" "$out/atoms.bin" | tee "$out/exporttab.txt" || {
  rc=$?; echo "::error title=MachEv row check::exporttab.py (sfxx): $(tail -1 "$out/exporttab.txt")"; exit "$rc"; }
python3 "$here/sm-extract.py" "$out/sfxx.exe" "$out/sm.bin" > /dev/null
python3 "$here/funtab-extract.py" "$out/sfxx.exe" "$out/funtab.json" --packed
"$target/release/sm-dump" "$out/sm.bin" > "$out/sm.json"
(cd "$out" && PROBE_OUT="$out/events.jsonl" PROBE_ERR="$out/probe.err" PROBE_SM="$out/sm.json" PROBE_LAYOUT="$out/layout.json" PROBE_GLOBALS="$out/globals.json" PROBE_STACK=4096 PROBE_DECODE_LIMIT=${PROBE_DECODE_LIMIT:-450000} \
  timeout 7200 gdb -q -batch -x "$here/probe.py" --args "$out/sfxx.exe" > "$out/gdb.log" 2>&1)
if [ -s "$out/probe.err" ]; then cat "$out/probe.err"; exit 2; fi
status=0
python3 "$here/check.py" "$here/rows.json" "$out/events.jsonl" --stackmap "$out/sm.json" \
  --atoms "$out/atoms.bin" --globals "$out/globals.json" --funtab "$out/funtab.json" --packed-args > "$out/check.txt" || status=$?
cat "$out/check.txt"
# C16 / C17 decide the descriptor against the image's local fun table: not read is a probe failure
if grep -q "funidx-undecided" "$out/check.txt"; then
  echo "::error title=MachEv row check::C16 / C17 funidx-undecided (sfxx): the image's local fun table was not read (funtab.json)"
  exit 2
fi
# C17 / C26 decide `exportOf = none` with the image's export table: not read is a probe failure
if grep -q "no export table: exportOf = none undecided" "$out/check.txt"; then
  echo "::error title=MachEv row check::C26 read no export table (globals.py, beamc_export_table)"; exit 2
fi
if grep -q "C25 not observed" "$out/check.txt"; then
  echo "::error title=MachEv row check::$(grep -o 'C25 not observed: .*' "$out/check.txt")"; exit 2
fi
# C25 must have decided calls of both arities: none is the probe not reaching the row, never green
c25=$(grep -o 'C25 applyMfaPacked past x15 (U-APPLY-MFA-XEXTRA): calls [0-9]*' "$out/check.txt" | awk '{print $NF}')
if [ "${c25:-0}" -eq 0 ] || grep -q 'arity 17 0,\|arity 20 0)' "$out/check.txt"; then
  echo "xxrun.sh: C25 decided no call of packed arity 17 or 20"; exit 2
fi
exit "$status"
