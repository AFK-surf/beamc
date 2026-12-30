#!/bin/bash
# TCB-LINK on AArch64: OTP's boot as xrun.sh builds it, linked on an AArch64 host. beamc's object against the
# running process (linkimage.py), every input section the link took from libbeamrt.a against the archive, and the
# process against the file (linkrest.py), and the literal areas beamrt restored against the decoded ones
# (linkdata.py); and the state at every entry into compiled code (xprobe.py, xcheck.py), on the three programs
# xrun.sh has: OTP's boot, xuser.erl, xspawn.py; and C1 to C5, C8, C10, C16 to C18, C21, C22, C25, C26 and C33 to C36 at the runtime thunks
# compiled code calls (aprobe.py, acheck.py), on run.sh's sfrows.erl and sfrecv.erl and, in that boot, xxrun.sh's sfxx.erl. The rest of the probe is x86-64's.
# usage: tools/machev-probe/linkrest-a64.sh   (from the repository root, on Linux AArch64; needs ld.lld, gdb, erl)
# exit: 0 the same; 3 a difference; 2 not compared.
set -uo pipefail
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../.." && pwd)
target=${CARGO_TARGET_DIR:-$root/target}
rt_target=${MACHEV_RUNTIME_TARGET_DIR:-$target}
out=${MACHEV_PROBE_OUT:-$target/machev-probe}/a64
die() { echo "linkrest-a64.sh: $*"; echo "::error title=linkrest-a64.sh::${*//$'\n'/; }"; exit 2; }
[ "$(uname -sm)" = "Linux aarch64" ] || die "the host is $(uname -sm)"
command -v ld.lld > /dev/null || die "no ld.lld"
rm -rf "$out" && mkdir -p "$out/wd" "$out/ldmap"
(cd "$root" && cargo build --release -q -p beamc-driver --bin beamc -p beamc-core --lib &&
  rustc --edition=2021 -O -C lto=thin crates/beamc-bench/src/bin/sm-dump.rs \
    --extern beamc_core="$target/release/libbeamc_core.rlib" -o "$target/release/sm-dump") & b1=$!
(cd "$root" && CARGO_TARGET_DIR="$rt_target" cargo build --profile runtime -q -p beamrt-static) & b2=$!
(cd "$root" && CARGO_PROFILE_RUNTIME_DEBUG=2 CARGO_PROFILE_RUNTIME_OPT_LEVEL=0 CARGO_PROFILE_RUNTIME_LTO=off CARGO_PROFILE_RUNTIME_CODEGEN_UNITS=16 \
  cargo build --profile runtime -q -p beamrt-static --target-dir "$target/machev-dw") & b3=$!
rc=0
for p in $b1 $b2 $b3; do wait "$p" || rc=$?; done
[ "$rc" -eq 0 ] || die "the build failed"
otp=$(erl -noshell -eval 'io:format("~nOTPROOT=~s~n", [code:root_dir()]), halt().' | tr -d '\r' | sed -n 's/^OTPROOT=//p')
[ -d "$otp/lib" ] || die "no OTP root ($otp)"
erlc -o "$out/wd" "$here/xhello.erl" "$here/sfxx.erl" "$here/sfxx_t.erl" || die "erlc"
ins=("$out/wd/xhello.beam" "$out/wd/sfxx.beam" "$out/wd/sfxx_t.beam")
for app in erts kernel stdlib; do ins+=("$otp"/lib/$app-*/ebin/*.beam); done
ln -sf "$here/ld-map.sh" "$out/ldmap/cc"
PATH="$out/ldmap:$PATH" LITPROBE_MAP="$out/boot.map" LITPROBE_OBJ="$out/boot.o" BEAMC_DUMP_LITERAL_AREAS="$out/areas.json" \
  "$target/release/beamc" --target aarch64-linux --emit exe --keep-symbols --entry init:boot/1 \
  --runtime "$rt_target/runtime/libbeamrt.a" -o "$out/boot.exe" \
  --keep-boot "$otp/bin/start.boot" --keep-module xhello --keep-module sfxx --keep-module sfxx_t \
  --boot-arg -noshell --boot-arg -s --boot-arg xhello --boot-arg main --boot-arg -s --boot-arg sfxx --boot-arg main --boot-arg -s --boot-arg init --boot-arg stop \
  "${ins[@]}" || die "beamc failed"
cd "$out/wd" || exit 2
timeout 120 ../boot.exe | tee ../boot.out || die "the program failed"
grep -q '^{sfxx,40,' ../boot.out || die "sfxx did not finish its 40 rounds"
# the place of beamrt's atom table, from the same runtime with debug information (as xrun.sh)
"$target/release/beamc" --target aarch64-linux --emit exe --keep-symbols --entry xhello:main/0 \
  --runtime "$target/machev-dw/runtime/libbeamrt.a" -o "$out/dw.exe" "$out/wd/xhello.beam" > /dev/null || die "the debug-info build failed"
LAYOUT_OUT="$out/layout.json" gdb -q -batch -x "$here/layout.py" "$out/dw.exe" > "$out/layout.log" 2>&1 || { cat "$out/layout.log"; die "layout.py failed"; }
# the entries (xrun.sh says what each program is for); here a clause that failed is a difference too
python3 "$here/test_xcheck.py" || die "test_xcheck.py failed"
python3 "$here/test_linkrest.py" || die "test_linkrest.py failed"
python3 "$here/test_acheck.py" || die "test_acheck.py failed"
python3 "$here/test_frames.py" || die "test_frames.py failed"
python3 "$here/test_c36_check.py" || die "test_c36_check.py failed"
python3 "$here/xspawn.py" "$out/wd" && erlc -o "$out/wd" "$here/xuser.erl" "$out/wd/xspawn.erl" || die "erlc"
for m in xuser xspawn; do
  "$target/release/beamc" --target aarch64-linux --emit exe --keep-symbols --entry $m:main/0 \
    --runtime "$rt_target/runtime/libbeamrt.a" -o "$out/$m.exe" "$out/wd/$m.beam" > /dev/null || die "beamc failed on $m"
done
timeout 60 ../xspawn.exe > "$out/xspawn.out" 2>&1
grep -q "xspawn 256 calls came back as made" "$out/xspawn.out" || {
  tail -c 600 "$out/xspawn.out"; echo "a spawned function was not entered with the arguments it was given"; exit 3; }
entries() { # program, xcheck.py's options for it
  local m=$1 rc=0; shift
  XPROBE_OUT="$out/$m.jsonl" XPROBE_LAYOUT="$out/layout.json" timeout 1200 gdb -q -batch -x "$here/xprobe.py" --args "$out/$m.exe" > "$out/$m.gdb" 2>&1 || return 2  # half a record is none
  python3 "$here/funtab-extract.py" "$out/$m.exe" "$out/$m-funtab.json" --packed > "$out/$m-funtab.log" 2>&1 || { cat "$out/$m-funtab.log"; return 2; }
  python3 "$here/xcheck.py" "$out/$m.jsonl" --expect-layout --expect-heap --expect-starts --funtab "$out/$m-funtab.json" "$@" > "$out/$m-xcheck.txt" 2>&1 || rc=$?
  return $rc
}
aprobe() { # program, the record's name
  APROBE_OUT="$out/$2.jsonl" APROBE_LAYOUT="$out/layout.json" APROBE_SM="$out/$1-sm.json" APROBE_GLOBALS="$out/$1-globals.json" APROBE_DECODE_LIMIT=450000 \
    timeout 1200 gdb -q -batch -x "$here/aprobe.py" --args "$out/$1.exe" > "$out/$2.gdb" 2>&1
}
tables() { # program: what the image has, its atoms and exports, its stack maps, its local funs
  python3 "$here/globals.py" "$out/$1.exe" "$out/$1-globals.json" "$out/$1-atoms.bin" &&
    python3 "$here/sm-extract.py" "$out/$1.exe" "$out/$1-sm.bin" > /dev/null && "$target/release/sm-dump" "$out/$1-sm.bin" > "$out/$1-sm.json" &&
    python3 "$here/funtab-extract.py" "$out/$1.exe" "$out/$1-calls-funtab.json" --packed > "$out/$1-calls-funtab.log" 2>&1 || { cat "$out/$1-calls-funtab.log"; return 2; }
}
judge() { # program, the record's name, acheck.py's options
  local m=$1 r=$2; shift 2
  python3 "$here/acheck.py" "$out/$r.jsonl" --atoms "$out/$m-atoms.bin" --globals "$out/$m-globals.json" --funtab "$out/$m-calls-funtab.json" "$@" > "$out/$r-acheck.txt" 2>&1
}
boot_calls() { # sfxx.erl, in OTP's boot: calls of 17 and 20 arguments (C25), at the thunks that may collect
  tables boot && APROBE_COLLECTING=1 aprobe boot boot-calls || return 2
  judge boot boot-calls --boot || return $?
  rm "$out/boot-calls.jsonl"
}
thunks() { # program, acheck.py's option for it
  local m=$1; shift
  erlc -o "$out/wd" "$here/$m.erl" && "$target/release/beamc" --target aarch64-linux --emit exe --keep-symbols --entry $m:main/0 \
    --runtime "$rt_target/runtime/libbeamrt.a" -o "$out/$m.exe" "$out/wd/$m.beam" > "$out/$m.build" 2>&1 || { tail -5 "$out/$m.build"; return 2; }
  tables "$m" || return 2
  timeout 120 "$out/$m.exe" > "$out/$m.out" 2>&1 || { tail -c 600 "$out/$m.out"; return 2; }
  if [ "$m" = sfrows ]; then
    # the negative control: one root slot of each call is not allowed, so a collection's write there must be red (C18); and
    # of each kind of root the first one moved is recorded as the word it was, as if not updated (C21, C10; C36 for each of its lists), and of each
    # kind of term (termfp.py KINDS) the first one moved as one with other content (C21)
    MACHEV_PROBE_C18_DROP_ROOT=1 MACHEV_PROBE_STALE_ROOT=1 aprobe sfrows sfrows-drop & local dp=$!
  fi
  aprobe "$m" "$m" || return 2
  if [ "$m" = sfrows ]; then
    wait "$dp" || return 2
    judge sfrows sfrows-drop
    [ $? -eq 3 ] && [ "$(sed -n 's/^FAIL \(C[0-9]*\).*/\1/p' "$out/sfrows-drop-acheck.txt" | sort -u | tr '\n' ' ')" = "C10 C18 C21 C36 " ] && [ "$(sed -n 's/^FAIL C36 \([a-z]*\).*/\1/p' "$out/sfrows-drop-acheck.txt" | sort -u | tr '\n' ' ')" = "dictionary links mailbox monitors " ] && grep -q "^C21 the control read another content of: .*; not red: none$" "$out/sfrows-drop-acheck.txt" || {
      echo "the negative control: a root's slot left out must turn C18 red, a root not updated C21, C10 and C36 (each of its four lists), another content of each kind of term C21, and nothing else"
      cut -c1-1200 "$out/sfrows-drop-acheck.txt"; return 2; }
    grep "^FAIL" "$out/sfrows-drop-acheck.txt" | sed 's/^FAIL/negative control, red as it must be:/' | cut -c1-400
    rm "$out/sfrows-drop.jsonl"  # every root of a deep stack, too large an artifact
  fi
  judge "$m" "$m" "$@" || return $?
  [ "$m" != sfrows ] || rm "$out/sfrows.jsonl"  # kept for the artifact when it is not green
}
thunks sfrows --rows & tp1=$!
thunks sfrecv --recv-rows & tp2=$!
boot_calls & tp3=$!
pids=()
entries boot --expect boot_entry,beamrt_process_trampoline --expect-mbox --expect-tables-used & pids+=($!)
entries xuser --expect user_entry --expect-mbox --expect-mbox-order user_entry --expect-tables & pids+=($!)
entries xspawn --expect beamrt_process_trampoline --expect-tables --expect-calls xspawn & pids+=($!)
estatus=0
for m in boot xuser xspawn; do
  wait "${pids[0]}"; rc=$?; pids=("${pids[@]:1}")
  echo "== the entries of $m: status $rc"; cut -c1-400 "$out/$m-xcheck.txt"
  case "$rc" in 0) ;; 3 | 4) estatus=3;; *) tail -5 "$out/$m.gdb"; die "the entries of $m were not checked (status $rc)";; esac
done
for m in sfrows:$tp1 sfrecv:$tp2 boot-calls:$tp3; do
  wait "${m#*:}"; rc=$?; m=${m%:*}
  echo "== the runtime calls of $m: status $rc"; cut -c1-1200 "$out/$m-acheck.txt"
  grep "^FAIL" "$out/$m-acheck.txt" | head -5 | cut -c1-400 | sed "s/^/::error title=$m::/"
  case "$rc" in 0) ;; 3) estatus=3;; *) tail -5 "$out/$m.gdb"; die "the runtime calls of $m were not checked (status $rc): $(grep "^not measured" "$out/$m-acheck.txt" | head -5 | cut -c1-300)";; esac
done
timeout 1800 python3 "$here/linkimage.py" --object-only --obj "$out/boot.o" --map "$out/boot.map" --exe "$out/boot.exe" \
  --runtime "$rt_target/runtime/libbeamrt.a" --layout "$out/layout.json" -o "$out/linkimage.json" > "$out/linkimage.txt" 2>&1 &
ipid=$!
timeout 1800 python3 "$here/linkdata.py" --obj "$out/boot.o" --map "$out/boot.map" --exe "$out/boot.exe" --areas "$out/areas.json" \
  -o "$out/linkdata.json" > "$out/linkdata.txt" 2>&1 &
dpid=$!
timeout 1800 python3 "$here/linkrest.py" --map "$out/boot.map" --exe "$out/boot.exe" --runtime "$rt_target/runtime/libbeamrt.a" \
  --run "$out/boot.exe" -o "$out/linkrest.json" > "$out/linkrest.txt" 2>&1 &
rpid=$!
wait "$ipid"; istatus=$?
wait "$dpid"; dstatus=$?
wait "$rpid"; status=$?
cut -c1-1200 "$out/linkimage.txt"
cut -c1-1200 "$out/linkdata.txt"
cut -c1-1200 "$out/linkrest.txt"
case "$istatus" in 0 | 3) ;; *) die "linkimage.py did not measure (status $istatus)";; esac
case "$dstatus" in 0) ;; 3) istatus=3;; *) die "linkdata.py did not measure (status $dstatus)";; esac
[ "$estatus" -eq 0 ] || istatus=3
case "$status" in 0) exit "$istatus";; 3) exit 3;; *) die "linkrest.py did not compare (status $status)";; esac
