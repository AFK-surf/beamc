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
if [ "${1:-}" != "--no-build" ]; then
  (cd "$root" && cargo build --release -q -p beamc-driver --bin beamc &&
    CARGO_TARGET_DIR="$rt_target" cargo build --profile runtime -q -p beamrt-static &&
    CARGO_PROFILE_RUNTIME_DEBUG=2 CARGO_PROFILE_RUNTIME_LTO=off CARGO_PROFILE_RUNTIME_CODEGEN_UNITS=16 \
      cargo build --profile runtime -q -p beamrt-static --target-dir "$target/machev-dw")
fi
otp=$(erl -noshell -eval 'io:format("~s", [code:root_dir()]), halt().')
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
# Process field offsets (pending_exit, stack_lo, stack_hi) from the same program linked against the
# runtime built with debug info (run.sh's machev-dw build; type layout does not depend on it), so
# xprobe.py checks noExit and the exact stackLo / stackTop of G1
"$target/release/beamc" --target x86_64-linux --emit exe --keep-symbols --entry init:boot/1 \
  --runtime "$target/machev-dw/runtime/libbeamrt.a" -o "$out/otpboot-dw.exe" \
  --keep-boot "$otp/bin/start.boot" --keep-module xhello \
  --boot-arg -noshell --boot-arg -s --boot-arg xhello --boot-arg main --boot-arg -s --boot-arg init --boot-arg stop \
  "${ins[@]}" > /dev/null
LAYOUT_OUT="$out/xlayout.json" gdb -q -batch -x "$here/layout.py" "$out/otpboot-dw.exe" > "$out/xlayout.log" 2>&1 || { cat "$out/xlayout.log"; exit 2; }
(cd "$out/xwd" && XPROBE_OUT="$out/xentry.jsonl" XPROBE_LAYOUT="$out/xlayout.json" timeout 1200 \
  gdb -q -batch -x "$here/xprobe.py" --args "$out/otpboot.exe" > "$out/xgdb.log" 2>&1)
# the image's local fun table (entered_valid on argument closures), read from the executable's bytes
python3 "$here/funtab-extract.py" "$out/otpboot.exe" "$out/xfuntab.json" --packed
status=0
python3 "$here/xcheck.py" "$out/xentry.jsonl" --expect boot_entry,beamrt_process_trampoline --expect-layout --expect-heap \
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
grep -q "user_entry 3 bin" "$out/xuser.out" || { echo "xuser.exe: the I/O server did not print xuser:chars/1's result"; exit 2; }
(cd "$out/xwd" && XPROBE_OUT="$out/xuser.jsonl" XPROBE_LAYOUT="$out/xlayout.json" timeout 300 \
  gdb -q -batch -x "$here/xprobe.py" --args "$out/xuser.exe" > "$out/xugdb.log" 2>&1)
python3 "$here/funtab-extract.py" "$out/xuser.exe" "$out/xufuntab.json" --packed
ustatus=0
python3 "$here/xcheck.py" "$out/xuser.jsonl" --expect user_entry --expect-layout --expect-heap \
  --funtab "$out/xufuntab.json" > "$out/xucheck.txt" || ustatus=$?
cat "$out/xucheck.txt"
# LINK-DATA-PROBE and LIT-AREA-LOADED on the same image: every beamc_lit_<n> at its input
# section's mapped address plus its offset, the read-only bytes there, and both literal areas
# word for word against the decoded ones once the runtime has started
lstatus=0
(cd "$out/xwd" && timeout 1800 python3 "$here/linkdata.py" --obj "$out/otpboot-linked.o" --map "$out/otpboot.map" \
  --exe "$out/otpboot.exe" --areas "$out/otpboot-areas.json" -o "$out/linkdata.json") > "$out/linkdata.txt" || lstatus=$?
cat "$out/linkdata.txt"
[ "$status" -eq 0 ] || [ "$status" -eq 3 ] || exit "$status"
[ "$ustatus" -eq 0 ] || [ "$ustatus" -eq 3 ] || exit "$ustatus"
[ "$lstatus" -eq 0 ] || [ "$lstatus" -eq 3 ] || exit "$lstatus"
[ "$ustatus" -eq 3 ] && status=3
[ "$lstatus" -eq 3 ] && status=3
if [ "$status" -eq 3 ]; then
  echo "::warning title=x-entry check::clause failures at beamrt_call_xentry or in the literal data, see xcheck.txt (OTP boot), xucheck.txt (user entry) and linkdata.txt"
  [ "${MACHEV_PROBE_STRICT:-0}" = 1 ] && exit 3
elif [ "$status" -ne 0 ]; then
  exit "$status"
fi
exit 0
