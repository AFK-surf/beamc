#!/bin/bash
# x-entry check (report mode): boot OTP (erts, kernel, stdlib and xhello.erl, entry init:boot/1
# with OTP's start.boot) as a production executable and stop at every entry beamrt makes into
# compiled code through beamrt_call_xentry (boot_entry: the on-load functions and init:boot;
# apply_entry: every spawn); check each entry state against the decidable clauses of
# BootEnteredCore / ExportBoot.entered_* (xprobe.py, xcheck.py).
# usage: tools/machev-probe/xrun.sh [--no-build]   (from the repository root; needs gdb, erl, nm)
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../.." && pwd)
target=${CARGO_TARGET_DIR:-$root/target}
out=${MACHEV_PROBE_OUT:-$target/machev-probe}
rt_target=${MACHEV_RUNTIME_TARGET_DIR:-$target/machev-rt}   # as run.sh
mkdir -p "$out/xwd"
python3 "$here/test_xcheck.py"
if [ "${1:-}" != "--no-build" ]; then
  (cd "$root" && cargo build --release -q -p beamc-driver --bin beamc &&
    CARGO_TARGET_DIR="$rt_target" cargo build --profile runtime -q -p beamrt-static &&
    CARGO_PROFILE_RUNTIME_DEBUG=2 CARGO_PROFILE_RUNTIME_LTO=off CARGO_PROFILE_RUNTIME_CODEGEN_UNITS=16 \
      cargo build --profile runtime -q -p beamrt-static --target-dir "$target/machev-dw")
fi
# (erl may print warnings, e.g. a missing libsctp, on stdout: take the marked line)
otp=$(erl -noshell -eval 'io:format("~nOTPROOT=~s~n", [code:root_dir()]), halt().' | tr -d '\r' | sed -n 's/^OTPROOT=//p')
[ -d "$otp/lib" ] || { echo "xrun.sh: no OTP root ($otp)"; exit 2; }
erlc -o "$out/xwd" "$here/xhello.erl"
ins=("$out/xwd/xhello.beam")
for app in erts kernel stdlib; do ins+=("$otp"/lib/$app-*/ebin/*.beam); done
# linked with ld-map.sh as `cc` first on PATH (beamc's own linker choice and arguments, plus the
# link map and a copy of the object for linkdata.py), with the literal areas as the checker
# decodes them (BEAMC_DUMP_LITERAL_AREAS)
mkdir -p "$out/ldmap" && ln -sf "$here/ld-map.sh" "$out/ldmap/cc"
ldmap=$(cd "$out/ldmap" && pwd)   # absolute, as the wrapper's own `pwd` (it drops this PATH entry)
PATH="$ldmap:$PATH" LITPROBE_MAP="$out/otpboot.map" LITPROBE_OBJ="$out/otpboot-linked.o" BEAMC_DUMP_LITERAL_AREAS="$out/otpboot-areas.json" \
"$target/release/beamc" --target x86_64-linux --emit exe --keep-symbols --entry init:boot/1 \
  --runtime "$rt_target/runtime/libbeamrt.a" -o "$out/otpboot.exe" \
  --keep-boot "$otp/bin/start.boot" --keep-module xhello \
  --boot-arg -noshell --boot-arg -s --boot-arg xhello --boot-arg main --boot-arg -s --boot-arg init --boot-arg stop \
  "${ins[@]}"
(cd "$out/xwd" && timeout 120 ../otpboot.exe)
# layout.py reads only beamrt types and beamrt::atom::TABLE. Link the debug runtime
# with xhello alone for the offsets, and probe the full production boot below.
"$target/release/beamc" --target x86_64-linux --emit exe --keep-symbols --entry xhello:main/0 \
  --runtime "$target/machev-dw/runtime/libbeamrt.a" -o "$out/xhello-dw.exe" "$out/xwd/xhello.beam" > /dev/null
LAYOUT_OUT="$out/xlayout.json" gdb -q -batch -x "$here/layout.py" "$out/xhello-dw.exe" > "$out/xlayout.log" 2>&1 || { cat "$out/xlayout.log"; exit 2; }
(cd "$out/xwd" && XPROBE_OUT="$out/xentry.jsonl" XPROBE_LAYOUT="$out/xlayout.json" timeout 1200 \
  gdb -q -batch -x "$here/xprobe.py" --args "$out/otpboot.exe" > "$out/xgdb.log" 2>&1)
# the image's local fun table (entered_valid on argument closures), read from the executable's bytes
python3 "$here/funtab-extract.py" "$out/otpboot.exe" "$out/xfuntab.json" --packed
status=0
python3 "$here/xcheck.py" "$out/xentry.jsonl" --expect boot_entry,beamrt_process_trampoline --expect-layout --expect-heap --expect-mbox --expect-tables-used --expect-starts \
  --funtab "$out/xfuntab.json" > "$out/xcheck.txt" || status=$?
cat "$out/xcheck.txt"
# U-LOAD-USER-ENTRY: a program without OTP's boot (entry xuser:main/0), whose group leader is
# beamrt's native I/O server; its {put_chars, unicode, xuser, chars, Args} request makes the server
# enter xuser:chars/1 through beamrt_call_xentry from stdio::user_entry. Same runtime, so the same
# Process layout (xlayout.json).
erlc -o "$out/xwd" "$here/xuser.erl"
"$target/release/beamc" --target x86_64-linux --emit exe --keep-symbols --entry xuser:main/0 \
  --runtime "$rt_target/runtime/libbeamrt.a" -o "$out/xuser.exe" "$out/xwd/xuser.beam"
(cd "$out/xwd" && timeout 60 ../xuser.exe) | tee "$out/xuser.out"
for k in 0 1 2 3 4 5; do grep -q "user_entry $k 3 bin" "$out/xuser.out" || { echo "xuser.exe: the I/O server did not print xuser:chars/1's result for request $k"; exit 2; }; done
(cd "$out/xwd" && XPROBE_OUT="$out/xuser.jsonl" XPROBE_LAYOUT="$out/xlayout.json" timeout 300 \
  gdb -q -batch -x "$here/xprobe.py" --args "$out/xuser.exe" > "$out/xugdb.log" 2>&1)
python3 "$here/funtab-extract.py" "$out/xuser.exe" "$out/xufuntab.json" --packed
ustatus=0
python3 "$here/xcheck.py" "$out/xuser.jsonl" --expect user_entry --expect-layout --expect-heap --expect-mbox --expect-mbox-order user_entry --expect-tables --expect-starts \
  --funtab "$out/xufuntab.json" > "$out/xucheck.txt" || ustatus=$?
cat "$out/xucheck.txt"
# ExportBoot.nonempty: a program that spawns a function of every arity 0..255 with every kind of
# argument BootArgs has (xspawn.py); each must be entered, once, in a state of `entered`, and each
# process sends back the arguments it got, which the program compares with those it gave
python3 "$here/xspawn.py" "$out/xwd"
erlc -o "$out/xwd" "$out/xwd/xspawn.erl"
"$target/release/beamc" --target x86_64-linux --emit exe --keep-symbols --entry xspawn:main/0 \
  --runtime "$rt_target/runtime/libbeamrt.a" -o "$out/xspawn.exe" "$out/xwd/xspawn.beam"
(cd "$out/xwd" && timeout 60 ../xspawn.exe) > "$out/xspawn.out" 2>&1 || true
grep -q "xspawn 256 calls came back as made" "$out/xspawn.out" || {
  tail -c 600 "$out/xspawn.out"; echo "::error title=x-entry check::a spawned function was not entered with the arguments it was given, see xspawn.out"; exit 4; }
(cd "$out/xwd" && XPROBE_OUT="$out/xspawn.jsonl" XPROBE_LAYOUT="$out/xlayout.json" timeout 600 \
  gdb -q -batch -x "$here/xprobe.py" --args "$out/xspawn.exe" > "$out/xsgdb.log" 2>&1)
cstatus=0
python3 "$here/xcheck.py" "$out/xspawn.jsonl" --expect beamrt_process_trampoline --expect-layout --expect-heap --expect-tables --expect-starts \
  --expect-calls xspawn > "$out/xscheck.txt" || cstatus=$?
cat "$out/xscheck.txt"
# LINK-DATA-PROBE and LIT-AREA-LOADED on the same image: every beamc_lit_<n> at its input
# section's mapped address plus its offset, the read-only bytes there, and both literal areas
# word for word against the decoded ones once the runtime has started
lstatus=0
(cd "$out/xwd" && timeout 1800 python3 "$here/linkdata.py" --obj "$out/otpboot-linked.o" --map "$out/otpboot.map" \
  --exe "$out/otpboot.exe" --areas "$out/otpboot-areas.json" -o "$out/linkdata.json") > "$out/linkdata.txt" || lstatus=$?
cat "$out/linkdata.txt"
# U-IMAGE-LINKED, U-LINK-RESOLVE (META-IMAGE, TCB-LINK, LoadsImage.loads): the code, the relocations'
# targets, the runtime functions, the tables and the registered atoms the process has at its first
# entry and at its exit, against beamc's object. A disagreement is a gate failure (exit 4).
istatus=0
(cd "$out/xwd" && timeout 1800 python3 "$here/linkimage.py" --obj "$out/otpboot-linked.o" --map "$out/otpboot.map" \
  --exe "$out/otpboot.exe" --runtime "$rt_target/runtime/libbeamrt.a" --layout "$out/xlayout.json" -o "$out/linkimage.json") > "$out/linkimage.txt" || istatus=$?
cat "$out/linkimage.txt"
# U-LINK-REST: every input section the link took from libbeamrt.a, whatever reaches it, each field
# recomputed from the archive's relocations; and what the process has of the file (linkrest.py)
rstatus=0
(cd "$out/xwd" && timeout 1800 python3 "$here/linkrest.py" --map "$out/otpboot.map" --exe "$out/otpboot.exe" --runtime "$rt_target/runtime/libbeamrt.a" \
  --run "$out/otpboot.exe" -o "$out/linkrest.json") > "$out/linkrest.txt" || rstatus=$?
cut -c1-1200 "$out/linkrest.txt"
case "$rstatus" in
  0) ;;
  3) echo "::error title=x-entry check::the image is not libbeamrt.a as linked, see linkrest.txt"; exit 4;;
  *) echo "xrun.sh: linkrest.py did not compare (status $rstatus)"; exit 2;;
esac
case "$lstatus" in
  0) ;;
  3) echo "::error title=x-entry check::a literal symbol or area of the running process differs from beamc's object, see linkdata.txt"; exit 4;;
  *) echo "xrun.sh: linkdata.py did not measure (status $lstatus)"; exit 2;;
esac
case "$istatus" in
  0) ;;
  3) echo "::error title=x-entry check::the running process differs from beamc's object, see linkimage.txt"; exit 4;;
  *) echo "xrun.sh: linkimage.py did not measure (status $istatus)"; exit 2;;
esac
[ "$status" -eq 0 ] || [ "$status" -eq 3 ] || exit "$status"
[ "$ustatus" -eq 0 ] || [ "$ustatus" -eq 3 ] || exit "$ustatus"
[ "$cstatus" -eq 0 ] || [ "$cstatus" -eq 3 ] || exit "$cstatus"
[ "$ustatus" -eq 3 ] || [ "$cstatus" -eq 3 ] && status=3
if [ "$status" -eq 3 ]; then
  echo "::warning title=x-entry check::clause failures at beamrt_call_xentry, see xcheck.txt (OTP boot), xucheck.txt (user entry) and xscheck.txt (spawns)"
  [ "${MACHEV_PROBE_STRICT:-0}" = 1 ] && exit 3
elif [ "$status" -ne 0 ]; then
  exit "$status"
fi
exit 0
