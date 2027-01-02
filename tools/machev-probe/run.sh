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
  # sm-dump only imports beamc-core. Link the driver's copy directly so Cargo
  # doesn't build beamc-bench's unused beamrt dependency a third time.
  (cd "$root" && CARGO_PROFILE_RELEASE_LTO=off CARGO_PROFILE_RELEASE_CODEGEN_UNITS=8 \
    cargo build --release -q -p beamc-driver -p beamc-core &&
    rustc --edition=2021 -O crates/beamc-bench/src/bin/sm-dump.rs \
      --extern beamc_core="$target/release/libbeamc_core.rlib" -o "$target/release/sm-dump") & b1=$!
  # Examples enable beamrt's dev-dependencies. A combined build would
  # unify test-process into the production archive being probed.
  (cd "$root" && export CARGO_TARGET_DIR="$rt_target" &&
    cargo build --profile runtime -q -p beamrt-static &&
    cargo build --profile runtime -q -p beamrt --example map_wf) & b2=$!
  # Only layout.py reads this image. Keep the runtime profile's cfg and panic
  # strategy but skip optimization for DWARF. All executions use the runtime above.
  (cd "$root" && CARGO_PROFILE_RUNTIME_DEBUG=2 CARGO_PROFILE_RUNTIME_OPT_LEVEL=0 CARGO_PROFILE_RUNTIME_LTO=off CARGO_PROFILE_RUNTIME_CODEGEN_UNITS=16 \
    cargo build --profile runtime -q -p beamrt-static --target-dir "$target/machev-dw") & b3=$!
  rc=0
  for p in $b1 $b2 $b3; do wait "$p" || rc=$?; done
  [ "$rc" -eq 0 ] || exit "$rc"
fi
symbols=$(nm -C --defined-only "$rt_target/runtime/libbeamrt.a" |
  awk '/beamrt::scheduler::(spawn_rust|rust_entry)/ {print}')
if [ -n "$symbols" ]; then
  echo "$symbols" >&2
  echo "test-only process entry in the production runtime" >&2
  exit 2
fi
[ "${1:-}" = "--build-only" ] && exit 0
beamc=$target/release/beamc
rt=$rt_target/runtime/libbeamrt.a
# The 22 self-tests (+ nc_rows.py) and orc/calltypes.sh (writing only under $out/calltypes)
# share no inputs or outputs with the sfrows / sfstatic / sfrecv probes below; start them once
# $beamc and $rt are built, keep their logs separate, and print/check them in order after wait.
pytests_pid=""
calltypes_pid=""
collect_tree() {
  local p=$1 kids c
  [[ "$p" =~ ^[1-9][0-9]*$ ]] || return 0
  printf '%s\n' "$p"
  kids=$(ps -o pid= --ppid "$p" 2>/dev/null || true)
  for c in $kids; do
    collect_tree "$c"
  done
}
kill_tree() {
  local p=$1 pids=() pid
  [[ "$p" =~ ^[1-9][0-9]*$ ]] || return 0
  mapfile -t pids < <(collect_tree "$p")
  # Signal parents before children so subshells cannot spawn a next step mid-teardown.
  for pid in "${pids[@]}"; do
    if [[ "$pid" =~ ^[1-9][0-9]*$ ]]; then
      kill -TERM "$pid" 2>/dev/null || true
    fi
  done
  wait "$p" 2>/dev/null || true
}
cleanup_bg() {
  local ec=$? p
  trap - EXIT INT TERM
  for p in "$pytests_pid" "$calltypes_pid"; do
    if [ -n "$p" ]; then
      kill_tree "$p"
    fi
  done
  pytests_pid=""
  calltypes_pid=""
  return "$ec"
}
trap 'exit 130' INT
trap 'exit 143' TERM
trap cleanup_bg EXIT
rm -f "$out/pytests.log" "$out/calltypes.txt"
(
  set -euo pipefail
  # C16 / C17 negative control on recorded events (no gdb, seconds)
  python3 "$here/test_fun_check.py"
  python3 "$here/test_cutrt.py"
  python3 "$here/test_exporttab.py"
  python3 "$here/test_c18_check.py"
  python3 "$here/test_frames.py"
  python3 "$here/test_c36_check.py"
  python3 "$here/test_c5_check.py"
  python3 "$here/test_c24_check.py"
  python3 "$here/test_c26_check.py"
  python3 "$here/test_map_nodup_check.py"
  python3 "$here/test_c28_check.py"
  python3 "$here/test_c29_check.py"
  python3 "$here/test_argrow_check.py"
  python3 "$here/test_c30_check.py"
  python3 "$here/test_c31_check.py"
  python3 "$here/test_linkimage_check.py"
  python3 "$here/test_c32_check.py"
  python3 "$here/test_c33_check.py"
  python3 "$here/test_c34_check.py"
  python3 "$here/test_c35_check.py"
  python3 "$here/test_c37_check.py"
  python3 "$here/test_c38_check.py"
  python3 "$here/test_c40_check.py"
  python3 "$here/test_gates.py"
  python3 "$here/test_frame_check.py"
  python3 "$here/test_b1_check.py"
  python3 "$here/test_yield_check.py"
  python3 "$here/test_hv_events.py"
  python3 "$here/test_probe_fastpath.py"
  # C28: every non-collecting checker barrier (certcheck_mach.rs barrier_collects) is probed
  python3 "$here/nc_rows.py" || exit 2
) > "$out/pytests.log" 2>&1 &
pytests_pid=$!
# U-ORACLE-CALLTYPES: every builtin / NIF result of sfrows and hello88 in beam_call_types' return type
bash "$here/orc/calltypes.sh" > "$out/calltypes.txt" 2>&1 &
calltypes_pid=$!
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
# C30 (U-RT-SEPARATED-LITERALS): the literal areas as the checker's decoder reads them
# (BEAMC_DUMP_LITERAL_AREAS, a production build's dump), for probe.py
rm -f "$out/litareas.json"
BEAMC_DUMP_LITERAL_AREAS="$out/litareas.json" "$beamc" --target x86_64-linux --emit exe --keep-symbols --entry sfrows:main/0 --runtime "$rt" \
  -o "$out/sfrows.exe" "$out/sfrows.beam"
[ -s "$out/litareas.json" ] || { echo "run.sh: beamc wrote no BEAMC_DUMP_LITERAL_AREAS for sfrows"; exit 2; }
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
python3 "$here/globals.py" "$out/sfrows.exe" "$out/globals.json" "$out/atoms.bin"
# C17 / C26 `exportOf`: every row of the image's export table is its own function's x-entry, and every
# exported x-entry of the executable has a row (4: a wrong row, 2: not read)
python3 "$here/exporttab.py" "$out/sfrows.exe" "$out/globals.json" "$out/atoms.bin" | tee "$out/exporttab.txt" || {
  rc=$?; echo "::error title=MachEv row check::exporttab.py: $(tail -1 "$out/exporttab.txt")"; exit "$rc"; }
python3 "$here/sm-extract.py" "$out/sfrows.exe" "$out/sm.bin" > /dev/null
# C16 / C17 index clause: the image's local fun table, read from the executable (not the runtime)
python3 "$here/funtab-extract.py" "$out/sfrows.exe" "$out/funtab.json"
"$target/release/sm-dump" "$out/sm.bin" > "$out/sm.json"
# PROBE_DECODE_LIMIT: sfrows passes a 200,000-element list to erlang:nif_error/1
# (ROW-UNPROBED-NIF-ERROR-1), whose C9 argument check needs the whole term decoded
(cd "$out" && PROBE_OUT="$out/events.jsonl" PROBE_ERR="$out/probe.err" PROBE_SM="$out/sm.json" PROBE_LAYOUT="$out/layout.json" PROBE_GLOBALS="$out/globals.json" PROBE_STACK=4096 \
  PROBE_LITAREAS="$out/litareas.json" PROBE_MAPS="$out/maps.jsonl" PROBE_DECODE_LIMIT=${PROBE_DECODE_LIMIT:-450000} gdb -q -batch -x "$here/probe.py" --args "$out/sfrows.exe" > "$out/gdb.log" 2>&1)
# Report self-test results before probe.err / check.py so their precedence matches serial order.
pt=0
wait "$pytests_pid" || pt=$?
pytests_pid=""
cat "$out/pytests.log"
[ "$pt" -eq 0 ] || exit "$pt"
if [ -s "$out/probe.err" ]; then cat "$out/probe.err"; exit 2; fi
grep "^probe: oob64 " "$out/gdb.log" || true
# sfrows' main must finish under the probe as it does without: a crash there skips every row after
# it, so the checks would read a shorter run than sfrows.out shows
if grep -q "^beamrt: init process exited" "$out/gdb.log"; then
  echo "::error title=MachEv row check::sfrows ended abnormally under the probe: $(grep -m1 '^beamrt: init process exited' "$out/gdb.log" | cut -c1-300)"
  exit 2
fi
status=0
python3 "$here/check.py" "$here/rows.json" "$out/events.jsonl" --stackmap "$out/sm.json" \
  --rt-rows "$out/rt-rows.tsv" --atoms "$out/atoms.bin" --globals "$out/globals.json" --funtab "$out/funtab.json" --entity-rows --litareas --map-sides "$out/map-sides.tsv" > "$out/check.txt" || status=$?
cat "$out/check.txt"
# C17 / C26 decide `exportOf = none` with the image's export table: not read is a probe failure
if grep -q "no export table: exportOf = none undecided" "$out/check.txt"; then
  echo "::error title=MachEv row check::C26 read no export table (globals.py, beamc_export_table)"; exit 2
fi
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
# C9 must have decoded and accepted a flat and a HAMT map result (sfrows' map_rows): none is a probe failure
if grep -q "C9 map not observed" "$out/check.txt"; then
  echo "::error title=MachEv row check::C9 accepted no flat or no HAMT map result (probe error)"
  exit 2
fi
# F1 (R-RT-FETCH-LOCAL) must have decided admitted calls with a live counter: else a probe failure
if grep -q "F1 not observed" "$out/check.txt"; then
  echo "::error title=MachEv row check::$(grep -o 'F1 not observed: [^(]*' "$out/check.txt")"
  exit 2
fi
# C7 must have checked a grow call that returned and one that exhausted the reservation
# (STACK-EXIT, sfrows:stack_exit_rows/0): none is a probe failure
if grep -q "C7 grow not observed" "$out/check.txt"; then
  echo "::error title=MachEv row check::C7 checked no returning or no exhausting grow call (probe error)"
  exit 2
fi
# C9 must have decoded a reference and a port result (U-RT-REF-PORT): none is a probe failure
if grep -q "C9 ref/port not observed" "$out/check.txt"; then
  echo "::error title=MachEv row check::C9 decoded no reference or no port result (probe error)"
  exit 2
fi
if grep -q "C9 entity kinds not observed" "$out/check.txt"; then
  echo "::error title=MachEv row check::C9 decoded no result of some EntityAt layout (probe error)"
  exit 2
fi
# C21 must have compared a moved root of every kind of term (termfp.py KINDS, sfrows:kind_rows/0): one missing is a probe failure
if grep -q "C21 kinds not observed" "$out/check.txt"; then
  echo "::error title=MachEv row check::$(grep -m1 "C21 kinds not observed" "$out/check.txt")"
  exit 2
fi
# C26 must have checked dynamic MFA calls (sfrows' mfa_rows): none is a probe failure
if grep -q "rt.ApplyMfa calls 0:" "$out/check.txt"; then
  echo "::error title=MachEv row check::C26 saw no rt.ApplyMfa call (probe error)"
  exit 2
fi
# B1 (RT-BLOCKING-THUNK) must have checked a RecvWait call that blocked, none undecided: else a probe failure
if grep -q "B1 not observed" "$out/check.txt"; then
  echo "::error title=MachEv row check::$(grep -o 'B1 not observed: .*' "$out/check.txt")"
  exit 2
fi
# C11: every admitted builtin that yields part-way seen switched out in a call, with signals and an exit meanwhile
if grep -q "C11 not observed" "$out/check.txt"; then
  echo "::error title=MachEv row check::$(grep -o 'C11 not observed: .*' "$out/check.txt" | paste -sd' ' -)"
  exit 2
fi
# C29 (U-RT-BIFCMP) must have decided BifCmp calls: every answer (lt / eq / gt, =:= / =/=) on
# both paths of the thunk, every operand, stack and ctx read; else a probe failure
if grep -q "C29 not observed" "$out/check.txt"; then
  echo "::error title=MachEv row check::$(grep -o 'C29 not observed: .*' "$out/check.txt")"
  exit 2
fi
# C32 (U-RT-MAP): the maps at runtime calls, well formed by beamrt's own functions (mapwf.py)
if grep -q "C32 not observed" "$out/check.txt"; then
  echo "::error title=MachEv row check::$(grep -o 'C32 not observed: .*' "$out/check.txt" | paste -sd' ' -)"
  exit 2
fi
mw=0; python3 "$here/mapwf.py" --maps "$out/maps.jsonl" --sides "$out/map-sides.tsv" --atoms "$out/atoms.bin" \
  --judge "$rt_target/runtime/examples/map_wf" --expect > "$out/mapwf.txt" 2>&1 || mw=$?
cat "$out/mapwf.txt"
case "$mw" in
  0) ;;
  4) echo "::error title=MachEv row check::C32: a map argument or result is not well formed (U-RT-MAP), see mapwf.txt"; exit 4;;
  *) echo "::error title=MachEv row check::C32 not decided (mapwf.py status $mw), see mapwf.txt"; exit 2;;
esac
# C33 (RowSat's stack bounds): a growth and a switched-out call checked, no return undecided
if grep -q "C33 not observed" "$out/check.txt"; then
  echo "::error title=MachEv row check::$(grep -o 'C33 not observed: .*' "$out/check.txt")"
  exit 2
fi
# C31 (U-RT-SEPARATED): off-heap binaries checked, no return undecided
if grep -q "C31 not observed" "$out/check.txt"; then
  echo "::error title=MachEv row check::$(grep -o 'C31 not observed: .*' "$out/check.txt")"
  exit 2
fi
# C31 with a BlobOwner::Static binary: sfstatic.erl, linked with OTP's prim_file.beam, reads a
# 4096-byte file embedded in its priv directory (`--embed sfstatic/priv=`) and keeps the binary
# reachable across probed calls; its run must check at least one static binary (--static-bins)
mkdir -p "$out/sfstatic/priv/static"
python3 -c 'import sys; open(sys.argv[1], "wb").write(bytes(i % 251 for i in range(4096)))' "$out/sfstatic/priv/static/big.bin"
otp_root=$(erl -noshell -eval 'io:format("~nOTPROOT=~s~n", [code:root_dir()]), halt().' | tr -d '\r' | sed -n 's/^OTPROOT=//p')
prim_file=$(ls "$otp_root"/lib/erts-*/ebin/prim_file.beam 2>/dev/null | head -1)
[ -n "$prim_file" ] || { echo "run.sh: no OTP prim_file.beam under $otp_root"; exit 2; }
erlc -o "$out/sfstatic" "$here/sfstatic.erl"
"$beamc" --target x86_64-linux --emit exe --keep-symbols --entry sfstatic:main/0 --runtime "$rt" \
  --embed "sfstatic/priv=$out/sfstatic/priv" -o "$out/sfstatic/sfstatic.exe" "$out/sfstatic/sfstatic.beam" "$prim_file"
(cd "$out/sfstatic" && ./sfstatic.exe) | tee "$out/sfstatic/out.txt"
(cd "$out/sfstatic" && PROBE_OUT="$out/sfstatic/events.jsonl" PROBE_ERR="$out/sfstatic/probe.err" PROBE_LAYOUT="$out/layout.json" PROBE_STACK=4096 \
  gdb -q -batch -x "$here/probe.py" --args "$out/sfstatic/sfstatic.exe" > "$out/sfstatic/gdb.log" 2>&1)
if [ -s "$out/sfstatic/probe.err" ]; then cat "$out/sfstatic/probe.err"; exit 2; fi
st=0; python3 "$here/check.py" "$here/rows.json" "$out/sfstatic/events.jsonl" --static-bins > "$out/sfstatic/check.txt" || st=$?
grep -E '^- C31|C31 not observed|C31 GATE' "$out/sfstatic/check.txt" | sed 's/^/sfstatic: /'
if grep -q "C31 not observed" "$out/sfstatic/check.txt"; then
  echo "::error title=MachEv row check::sfstatic $(grep -o 'C31 not observed: .*' "$out/sfstatic/check.txt")"
  exit 2
fi
[ "$st" -eq 4 ] && { echo "::error title=MachEv row check::sfstatic: a gate clause failed, see $out/sfstatic/check.txt"; exit 4; }
case "$st" in 0|3) ;; *) tail -5 "$out/sfstatic/check.txt"; echo "run.sh: check.py failed on sfstatic ($st)"; exit 2;; esac
# C34 (the receive rows): sfrecv.erl, a program of its own; every case that does not depend on the
# timing reached (--recv-rows), no call undecided
mkdir -p "$out/sfrecv"
erlc -o "$out/sfrecv" "$here/sfrecv.erl"
"$beamc" --target x86_64-linux --emit exe --keep-symbols --entry sfrecv:main/0 --runtime "$rt" \
  -o "$out/sfrecv/sfrecv.exe" "$out/sfrecv/sfrecv.beam"
(cd "$out/sfrecv" && ./sfrecv.exe) | tee "$out/sfrecv/out.txt"
python3 "$here/globals.py" "$out/sfrecv/sfrecv.exe" "$out/sfrecv/globals.json" "$out/sfrecv/atoms.bin"
python3 "$here/sm-extract.py" "$out/sfrecv/sfrecv.exe" "$out/sfrecv/sm.bin" > /dev/null
"$target/release/sm-dump" "$out/sfrecv/sm.bin" > "$out/sfrecv/sm.json"
(cd "$out/sfrecv" && PROBE_OUT="$out/sfrecv/events.jsonl" PROBE_ERR="$out/sfrecv/probe.err" PROBE_SM="$out/sfrecv/sm.json" PROBE_LAYOUT="$out/layout.json" PROBE_GLOBALS="$out/sfrecv/globals.json" PROBE_STACK=4096 PROBE_DECODE_LIMIT=${PROBE_DECODE_LIMIT:-450000} \
  gdb -q -batch -x "$here/probe.py" --args "$out/sfrecv/sfrecv.exe" > "$out/sfrecv/gdb.log" 2>&1)
if [ -s "$out/sfrecv/probe.err" ]; then cat "$out/sfrecv/probe.err"; exit 2; fi
st=0; python3 "$here/check.py" "$here/rows.json" "$out/sfrecv/events.jsonl" --stackmap "$out/sfrecv/sm.json" --atoms "$out/sfrecv/atoms.bin" --globals "$out/sfrecv/globals.json" --recv-rows > "$out/sfrecv/check.txt" || st=$?
grep -E '^- B1|^- C18|^- C21 roots|^- C34|^- C36|^- FRAME|^- exit clause|(A1|B1|C34|FRAME|GATED) not observed|GATE|^## ' "$out/sfrecv/check.txt" | sed 's/^/sfrecv: /'
if grep -Eq "(A1|B1|C34|FRAME|GATED) not observed" "$out/sfrecv/check.txt"; then
  echo "::error title=MachEv row check::sfrecv $(grep -Eo '(A1|B1|C34|FRAME|GATED) not observed: .*' "$out/sfrecv/check.txt")"
  exit 2
fi
[ "$st" -eq 4 ] && { echo "::error title=MachEv row check::sfrecv: a gate clause failed, see $out/sfrecv/check.txt"; exit 4; }
case "$st" in 0|3) ;; *) tail -5 "$out/sfrecv/check.txt"; echo "run.sh: check.py failed on sfrecv ($st)"; exit 2;; esac
# every row of rows.json held to its frame rule, every clause a verdict cites compared and decided
if grep -Eq "(A1|FRAME|GATED) not observed" "$out/check.txt"; then
  echo "::error title=MachEv row check::$(grep -Eo '(A1|FRAME|GATED) not observed: .*' "$out/check.txt")"
  exit 2
fi
# C30 (U-RT-SEPARATED-LITERALS): literal words measured, the entry and every return decided
if grep -q "C30 not observed" "$out/check.txt"; then
  echo "::error title=MachEv row check::$(grep -o 'C30 not observed: .*' "$out/check.txt")"
  exit 2
fi
# argument rows (K2 ARG_ADMITTED): sfrows must reach every row, every call decided; else a probe failure
if grep -q "ARG rows not observed" "$out/check.txt"; then
  echo "::error title=MachEv row check::$(grep -o 'ARG rows not observed: .*' "$out/check.txt")"
  exit 2
fi
# R-RT-BIF-APPLYFREE: C9 must have checked an admitted builtin's result
if grep -q "C9 admitted results not observed" "$out/check.txt"; then
  echo "::error title=MachEv row check::C9 checked no admitted builtin's result, or could not name an export in one (probe error)"
  exit 2
fi
# C28 (R-RT-NC-VIEW): every non-collecting row reached and every call decided; a row with no
# call or an undecided call is the probe not running the clause, never an empty green
if ! awk '/^- C28 nc-view/ { n++; if ($8 + 0 == 0 || $10 + 0 != 0) bad = 1 } END { exit (n == 0 || bad) }' \
    FS='[ ,()]+' "$out/check.txt"; then
  grep '^- C28' "$out/check.txt" || true
  echo "::error title=MachEv row check::C28 (R-RT-NC-VIEW) checked no call of a non-collecting row, or left calls undecided (probe error)"
  exit 2
fi
# U-ORACLE-CALLTYPES: every builtin / NIF result of sfrows, hello88 and sffloat in beam_call_types' return
# type; R-RT-FLOAT-FINITE: no float that is not finite in a result, an argument or a message
ct=0
wait "$calltypes_pid" || ct=$?
calltypes_pid=""
cat "$out/calltypes.txt"
case "$ct" in
  0) ;;
  4) echo "::error title=MachEv row check::a builtin's result lies outside its beam_call_types return type (U-ORACLE-CALLTYPES), or a float is not finite (R-RT-FLOAT-FINITE), see calltypes.txt"; exit 4;;
  *) echo "::error title=MachEv row check::U-ORACLE-CALLTYPES not decided: the oracle-answer probe did not run or left a result not judged (calltypes.txt)"; exit 2;;
esac
# C15 (Spec rows): the operands and answers become sfterm cases; the specification side is
# `Prim.eval` through proofs/SpecFuzz/Main.lean (needs the Lean build). MACHEV_PROBE_SPEC names a
# command that reads the cases file and prints SpecFuzz's lines (e.g. `lake env lean --run
# SpecFuzz/Main.lean` run under proofs/); without it the cases are written and C15 is not decided.
python3 "$here/c15.py" cases "$out/events.jsonl" "$out/atoms.bin" "$out/c15"
grep -E '"(rt\.Bif|c15dbg)' "$out/events.jsonl" > "$out/c15-events.jsonl" || true
grep -E '"rt\.(MakeFun|ApplyFun|ApplyMfa)"' "$out/events.jsonl" > "$out/fun-events.jsonl" || true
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
  # a gate clause failed (check.py is_gate): red in report mode
  echo "::error title=MachEv row check::a gate clause failed, see check.txt"
  exit 4
elif [ "$status" -ne 0 ]; then
  exit "$status"
fi
exit 0
