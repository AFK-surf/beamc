#!/bin/bash
# U-ORACLE-CALLTYPES: every value a called builtin or NIF returns in a real run lies in OTP 29.1.2's
# beam_call_types return type for the types of its actual arguments (erlc drops the operand checks
# on that type). Records the calls under gdb (orc.py), turns each returned value into a case
# (ana.py) and judges it with the compiler's own beam_call_types (r1.escript --check).
# R-RT-FLOAT-FINITE: and no builtin's or NIF's result or argument and no message holds a float that is not
# finite (ana.py); sffloat (float/sffloat.erl) is the program that makes floats at their limits.
# usage: tools/machev-probe/orc/calltypes.sh [sfrows] [hello88] [sffloat]   (default all; from the repository
#   root, after run.sh's builds; needs gdb, erlc, escript with OTP 29.1.2's compiler, nm, readelf)
# hello88: scripts/headline/hello88.txt's modules, the headline's program, as a production build.
# exit: 0 every result in its type and every float finite; 4 a result outside its type, or a float that is not
#   finite; 2 the probe did not run, a result was not read or not judged, none was judged, or sffloat did not
#   end as it should or gave fewer than 40 floats to read.
set -uo pipefail
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../../.." && pwd)
target=${CARGO_TARGET_DIR:-$root/target}
out=${MACHEV_PROBE_OUT:-$target/machev-probe}/calltypes
rt=${MACHEV_RUNTIME_TARGET_DIR:-$target/machev-rt}/runtime/libbeamrt.a
beamc=$target/release/beamc
mkdir -p "$out"
otp=$(erl -noshell -eval 'io:format("~nOTPROOT=~s~n", [code:root_dir()]), halt().' | tr -d '\r' | sed -n 's/^OTPROOT=//p')
# the return types are this OTP's: another version's table would judge against other types
vsn=$(cat "$otp/releases/29/OTP_VERSION" 2>/dev/null)
[ "$vsn" = 29.1.2 ] || { echo "calltypes: OTP 29.1.2 needed, found '$vsn' ($otp)"; exit 2; }
python3 "$here/test_calltypes.py" || exit 2
build() { # program -> $out/<program>/p.exe and its module list
  local d=$out/$1 m f ins=()
  rm -rf "$d" && mkdir -p "$d/wd"
  case "$1" in
    sfrows)
      echo sfrows > "$d/modules.txt"
      erlc -o "$d/wd" "$here/../sfrows.erl" &&
      "$beamc" --target x86_64-linux --emit exe --keep-symbols --entry sfrows:main/0 --runtime "$rt" -o "$d/p.exe" "$d/wd/sfrows.beam";;
    sffloat)
      echo sffloat > "$d/modules.txt"
      erlc -o "$d/wd" "$here/float/sffloat.erl" &&
      "$beamc" --target x86_64-linux --emit exe --keep-symbols --entry sffloat:main/0 --runtime "$rt" -o "$d/p.exe" "$d/wd/sffloat.beam";;
    hello88)
      cp "$root/scripts/headline/hello88.txt" "$d/modules.txt"
      erlc -o "$d/wd" "$root/scripts/headline/programs/hello.erl" || return 1
      while read -r m; do
        case "$m" in ''|'#'*) continue;; esac
        if [ "$m" = hello ]; then ins+=("$d/wd/hello.beam"); else f=("$otp"/lib/*/ebin/"$m".beam); ins+=("${f[0]}"); fi
      done < "$d/modules.txt"
      "$beamc" --target x86_64-linux --emit exe --keep-symbols --entry init:boot/1 --runtime "$rt" -o "$d/p.exe" \
        --keep-boot "$otp/bin/start.boot" --keep-module hello \
        --boot-arg -noshell --boot-arg -s --boot-arg hello --boot-arg main --boot-arg -s --boot-arg init --boot-arg stop "${ins[@]}";;
    *) echo "unknown program $1"; return 1;;
  esac
}
one() { # exit as this script's
  local d=$out/$1
  build "$1" > "$out/$1-build.log" 2>&1 || { tail -5 "$out/$1-build.log"; echo "#CALLTYPES $1: the build failed"; return 2; }
  (cd "$d/wd" && ORC_OUT="$d/orc.jsonl" timeout 1500 gdb -q -batch -x "$here/orc.py" --args "$d/p.exe" > "$d/gdb.log" 2>&1)
  grep -q '^ORC EXIT' "$d/gdb.log" || { tail -20 "$d/gdb.log"; echo "#CALLTYPES $1: the probe did not reach the program's end"; return 2; }
  # sffloat ends with status 3 where a float was made that OTP refuses, or refused that it makes
  if [ "$1" = sffloat ] && ! grep -q '^ORC EXIT 0 ' "$d/gdb.log"; then
    tail -20 "$d/gdb.log"; echo "#CALLTYPES sffloat: the program did not end normally"; return 2
  fi
  # calls that do not return: halt/2 ends the program; sfrows:self_exit_victim/1 is killed by its own
  # exit signal inside erlang:apply/3, and the process of sfrows:length_loop/1 while erlang:length/1 yields. Any other call
  # without a return is not judged (exit 2).
  local noret=erlang:halt/2; [ "$1" = sfrows ] && noret+=,erlang:apply/3,erlang:length/1
  python3 "$here/ana.py" "$d/orc.jsonl" "$d/p.exe" "$root" "$d/modules.txt" "$d/ana" "$noret" > "$d/ana.txt" || { local rc=$?; tail -5 "$d/ana.txt"; [ "$rc" -eq 4 ] && return 4; return 2; }
  grep -E '^#(ORC|FLOATS)' "$d/ana.txt"
  if [ "$1" = sffloat ]; then
    local n; n=$(sed -n 's/^#FLOATS \([0-9]*\) read.*/\1/p' "$d/ana.txt")
    [ "${n:-0}" -ge 40 ] || { echo "#CALLTYPES sffloat: ${n:-0} floats read, 40 needed"; return 2; }
  fi
  escript "$here/r1.escript" --check "$d/ana/r1-cases.txt"
}
status=0
progs=("$@"); [ $# -gt 0 ] || progs=(sfrows hello88 sffloat)
for p in "${progs[@]}"; do (rc=0; one "$p" > "$out/$p.txt" 2>&1 || rc=$?; echo "$rc" > "$out/$p.rc") & done
wait
for p in "${progs[@]}"; do
  rc=$(cat "$out/$p.rc" 2>/dev/null || echo 2)
  echo "== calltypes $p (exit $rc)"; cat "$out/$p.txt"
  case "$rc" in 0) ;; 4) status=4;; *) [ "$status" -eq 4 ] || status=2;; esac
done
exit $status
