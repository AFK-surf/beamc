#!/usr/bin/env bash
# Dense-switch differential: every module of switchgen.py on OTP 29.1.2 and on beamc, one
# executable per module so a crash cannot hide the others. OTP's output must match
# proofs/SpecFuzz/corpus/switch_golden.tsv (line count and sha256) and beamc's must match OTP's
# byte for byte.
# usage: scripts/specfuzz/switchdiff.sh <OTP root, containing bin/erl> <beamc> <libbeamrt.a> [beamc flags...]
#   e.g. extra flags --no-opt, or --target linux-aarch64 with RUN="qemu-aarch64 -L /usr/aarch64-linux-gnu"
# On a machine without OTP give "-" as the OTP root and SWG_PREBUILT=<dir> holding the swg_*.beam
# and swg_*.otp files (OTP's outputs) of a run elsewhere, SWG_KEEP=<dir> there to keep them; the
# outputs are still checked against the golden.
# Exit status: 0 every module SAME; 1 a module differs, crashes or fails to compile;
# 2 wrong OTP release, malformed golden or OTP output differing from the golden.
set -uo pipefail
root=$(cd "$(dirname "$0")/../.." && pwd)
otp=$1 beamc=$2 rt=$3; shift 3
golden=$root/proofs/SpecFuzz/corpus/switch_golden.tsv
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
if [ "$otp" = - ]; then
  cp "${SWG_PREBUILT:?OTP root '-' needs SWG_PREBUILT}"/swg_*.beam "$SWG_PREBUILT"/swg_*.otp "$out"/ || exit 2
  cd "$out"
else
  # Results go through files: erl may print loader warnings (a missing libsctp) on stdout.
  "$otp/bin/erl" -noshell -eval '{ok,V}=file:read_file(filename:join([code:root_dir(),"releases",erlang:system_info(otp_release),"OTP_VERSION"])), ok=file:write_file("'"$out"'/otp_version",string:trim(V)), halt().'
  ver=$(cat "$out/otp_version" 2>/dev/null)
  [ "$ver" = 29.1.2 ] || { echo "need OTP 29.1.2, found '$ver'"; exit 2; }
  python3 "$root/scripts/specfuzz/switchgen.py" "$out" || exit 2
  cd "$out"
  "$otp/bin/erl" -noshell -eval '[{ok,_}=compile:file(F,[deterministic]) || F <- filelib:wildcard("*.erl")], halt().' || exit 2
  for b in swg_*.beam; do
    m=${b%.beam}
    "$otp/bin/erl" -noshell -pa . -s "$m" main -s init stop | tr -d '\r' | grep '^{' > "$m.otp"
  done
  [ -z "${SWG_KEEP:-}" ] || { mkdir -p "$SWG_KEEP" && cp swg_*.beam swg_*.otp "$SWG_KEEP"/; }
fi
mods=$(ls swg_*.beam | sed 's/\.beam$//' | sort)
[ "$(echo "$mods" | wc -l | tr -d ' ')" = "$(grep -vc '^#' "$golden")" ] || { echo "module count differs from golden"; exit 2; }
for m in $mods; do
  want=$(awk -F'\t' -v m="$m" '$1==m {print $2"\t"$3}' "$golden")
  sum=$(sha256sum < "$m.otp" 2>/dev/null || shasum -a 256 < "$m.otp")
  got="$(wc -l < "$m.otp" | tr -d ' ')	${sum%% *}"
  [ -n "$want" ] && [ "$want" = "$got" ] || { echo "OTP output of $m differs from golden ($got vs '$want')"; exit 2; }
done
# macOS has no timeout(1)
tmo() { if command -v timeout >/dev/null; then timeout 60 "$@"; else perl -e 'alarm 60; exec @ARGV' "$@"; fi; }
fail=0 same=0
for m in $mods; do
  if ! "$beamc" --emit exe "$@" --entry "$m:main/0" --runtime "$rt" -o x "$m.beam" > c.txt 2>&1; then
    echo -e "$m\tCOMPILE_FAIL\t$(head -c 200 c.txt | tr '\n' ' ')"; fail=$((fail+1)); continue
  fi
  tmo ${RUN:-} ./x > b.txt 2> e.txt; rc=$?
  if [ $rc = 0 ] && cmp -s b.txt "$m.otp"; then same=$((same+1)); continue; fi
  echo -e "$m\tDIFF\trc=$rc lines=$(wc -l < b.txt | tr -d " ")/$(wc -l < "$m.otp" | tr -d " ") wrong=$(diff "$m.otp" b.txt | grep -c '^>')"
  fail=$((fail+1))
done
echo "SAME $same, failing $fail"
[ $fail = 0 ]
