#!/bin/bash
# TCB-LINK on AArch64: OTP's boot as xrun.sh builds it, linked on an AArch64 host. beamc's object against the
# running process (linkimage.py), every input section the link took from libbeamrt.a against the archive, and the
# process against the file (linkrest.py), and the literal areas beamrt restored against the decoded ones
# (linkdata.py). The rest of the probe is x86-64's.
# usage: tools/machev-probe/linkrest-a64.sh   (from the repository root, on Linux AArch64; needs ld.lld, gdb, erl)
# exit: 0 the same; 3 a difference; 2 not compared.
set -uo pipefail
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../.." && pwd)
target=${CARGO_TARGET_DIR:-$root/target}
rt_target=${MACHEV_RUNTIME_TARGET_DIR:-$target}
out=${MACHEV_PROBE_OUT:-$target/machev-probe}/a64
die() { echo "linkrest-a64.sh: $*"; exit 2; }
[ "$(uname -sm)" = "Linux aarch64" ] || die "the host is $(uname -sm)"
command -v ld.lld > /dev/null || die "no ld.lld"
rm -rf "$out" && mkdir -p "$out/wd" "$out/ldmap"
(cd "$root" && cargo build --release -q -p beamc-driver --bin beamc &&
  CARGO_TARGET_DIR="$rt_target" cargo build --profile runtime -q -p beamrt-static &&
  CARGO_PROFILE_RUNTIME_DEBUG=2 CARGO_PROFILE_RUNTIME_LTO=off CARGO_PROFILE_RUNTIME_CODEGEN_UNITS=16 \
    cargo build --profile runtime -q -p beamrt-static --target-dir "$target/machev-dw") || die "the build failed"
otp=$(erl -noshell -eval 'io:format("~nOTPROOT=~s~n", [code:root_dir()]), halt().' | tr -d '\r' | sed -n 's/^OTPROOT=//p')
[ -d "$otp/lib" ] || die "no OTP root ($otp)"
erlc -o "$out/wd" "$here/xhello.erl" || die "erlc"
ins=("$out/wd/xhello.beam")
for app in erts kernel stdlib; do ins+=("$otp"/lib/$app-*/ebin/*.beam); done
ln -sf "$here/ld-map.sh" "$out/ldmap/cc"
PATH="$out/ldmap:$PATH" LITPROBE_MAP="$out/boot.map" LITPROBE_OBJ="$out/boot.o" BEAMC_DUMP_LITERAL_AREAS="$out/areas.json" \
  "$target/release/beamc" --target aarch64-linux --emit exe --keep-symbols --entry init:boot/1 \
  --runtime "$rt_target/runtime/libbeamrt.a" -o "$out/boot.exe" \
  --keep-boot "$otp/bin/start.boot" --keep-module xhello \
  --boot-arg -noshell --boot-arg -s --boot-arg xhello --boot-arg main --boot-arg -s --boot-arg init --boot-arg stop \
  "${ins[@]}" || die "beamc failed"
cd "$out/wd" || exit 2
timeout 120 ../boot.exe || die "the program failed"
# the place of beamrt's atom table, from the same runtime with debug information (as xrun.sh)
"$target/release/beamc" --target aarch64-linux --emit exe --keep-symbols --entry xhello:main/0 \
  --runtime "$target/machev-dw/runtime/libbeamrt.a" -o "$out/dw.exe" "$out/wd/xhello.beam" > /dev/null || die "the debug-info build failed"
LAYOUT_OUT="$out/layout.json" gdb -q -batch -x "$here/layout.py" "$out/dw.exe" > "$out/layout.log" 2>&1 || { cat "$out/layout.log"; die "layout.py failed"; }
timeout 1800 python3 "$here/linkimage.py" --object-only --obj "$out/boot.o" --map "$out/boot.map" --exe "$out/boot.exe" \
  --runtime "$rt_target/runtime/libbeamrt.a" --layout "$out/layout.json" -o "$out/linkimage.json" > "$out/linkimage.txt" 2>&1
istatus=$?
cut -c1-1200 "$out/linkimage.txt"
case "$istatus" in 0 | 3) ;; *) die "linkimage.py did not measure (status $istatus)";; esac
timeout 1800 python3 "$here/linkdata.py" --obj "$out/boot.o" --map "$out/boot.map" --exe "$out/boot.exe" --areas "$out/areas.json" \
  -o "$out/linkdata.json" > "$out/linkdata.txt" 2>&1
dstatus=$?
cut -c1-1200 "$out/linkdata.txt"
case "$dstatus" in 0) ;; 3) istatus=3;; *) die "linkdata.py did not measure (status $dstatus)";; esac
timeout 1800 python3 "$here/linkrest.py" --map "$out/boot.map" --exe "$out/boot.exe" --runtime "$rt_target/runtime/libbeamrt.a" \
  --run "$out/boot.exe" -o "$out/linkrest.json" > "$out/linkrest.txt" 2>&1
status=$?
cut -c1-1200 "$out/linkrest.txt"
case "$status" in 0) exit "$istatus";; 3) exit 3;; *) die "linkrest.py did not compare (status $status)";; esac
