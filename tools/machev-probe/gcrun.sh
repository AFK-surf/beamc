#!/bin/bash
# Relocated on nested binaries (report mode, like run.sh): sfgc.erl keeps conses / tuples / maps
# holding binaries live across collections and compares each value with itself before; the
# printed lines must also equal OTP's, and at least one collection must have run after the
# values were taken (gdb count). Writes $out/gccheck.txt and prints it.
# Exit: 0 (report mode, failures are a warning), 3 (failures with MACHEV_PROBE_STRICT=1), other
# non-zero when the checker itself fails (erlc, beamc, gdb probe).
# usage: tools/machev-probe/gcrun.sh   (from the repository root, after run.sh built beamc)
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../.." && pwd)
target=${CARGO_TARGET_DIR:-$root/target}
out=${MACHEV_PROBE_OUT:-$target/machev-probe}
rt_target=${MACHEV_RUNTIME_TARGET_DIR:-$target/machev-rt}   # as run.sh
mkdir -p "$out"
erlc -o "$out" "$here/sfgc.erl"
"$target/release/beamc" --target x86_64-linux --emit exe --keep-symbols --entry sfgc:main/0 \
  --runtime "$rt_target/runtime/libbeamrt.a" -o "$out/sfgc.exe" "$out/sfgc.beam"
erl -noshell -pa "$out" -eval 'sfgc:main(), halt().' > "$out/sfgc.otp.raw"
rc=0; (cd "$out" && ./sfgc.exe) > "$out/sfgc.beamc.raw" 2> "$out/sfgc.beamc.err" || rc=$?
(tr -d '\r' < "$out/sfgc.otp.raw" | grep '^{' || true) > "$out/sfgc.otp.txt"
(tr -d '\r' < "$out/sfgc.beamc.raw" | grep '^{' || true) > "$out/sfgc.beamc.txt"
(cd "$out" && gdb -q -batch -x "$here/gccount.py" --args "$out/sfgc.exe" > "$out/sfgc.gdb.log" 2>&1) || true
if grep -q '^GC_PROBE_ERROR' "$out/sfgc.gdb.log" || ! grep -q '^GC_COLLECTIONS' "$out/sfgc.gdb.log"; then
  grep '^GC_PROBE_ERROR' "$out/sfgc.gdb.log" || tail -5 "$out/sfgc.gdb.log"
  if [ "$rc" -ne 0 ]; then echo "sfgc.exe (outside gdb) exited with status $rc:"; tail -5 "$out/sfgc.beamc.err"; fi
  exit 2
fi
n_gc=$(awk '/^GC_COLLECTIONS/ {print $2}' "$out/sfgc.gdb.log")
fail=0
{
  echo "# Relocated on nested binaries (sfgc): $n_gc collections after the values were taken"
  if [ "$rc" -ne 0 ]; then
    echo "- sfgc.exe exited with status $rc$([ "$rc" -gt 128 ] && echo " (signal $((rc - 128)))"):"
    tail -5 "$out/sfgc.beamc.err"; fail=1
  fi
  t=$(grep -vc '^{churn,' "$out/sfgc.otp.txt" || true)
  n=$(grep -Ec '^\{[a-z_]+,true,true,' "$out/sfgc.beamc.txt" || true)
  echo "- cases unchanged across the collections: $n / $t"
  if [ "$t" -eq 0 ] || [ "$n" != "$t" ]; then
    echo "  changed or missing (beamc):"; grep -Ev '^\{[a-z_]+,true,true,|^\{churn,' "$out/sfgc.beamc.txt" | head -5; fail=1
  fi
  if cmp -s "$out/sfgc.beamc.txt" "$out/sfgc.otp.txt"; then echo "- printed lines equal OTP's"; else
    echo "- printed lines differ from OTP's:"; diff "$out/sfgc.otp.txt" "$out/sfgc.beamc.txt" | head -10; fail=1; fi
  if [ "$n_gc" -eq 0 ]; then echo "- no collection after the values were taken: the case proves nothing"; fail=1; fi
} > "$out/gccheck.txt"
cat "$out/gccheck.txt"
# nothing compared or nothing collected: the check decided nothing, which is the check not running
# (red), not a finding
if [ "$t" -eq 0 ] || [ "${n_gc:-0}" -eq 0 ]; then
  echo "::error title=MachEv nested-binary GC check::decided nothing ($t cases, ${n_gc:-0} collections after the values were taken), see gccheck.txt"
  exit 2
fi
if [ "$fail" = 1 ]; then
  echo "::warning title=MachEv nested-binary GC check::Relocated on nested binaries failed, see gccheck.txt"
  [ "${MACHEV_PROBE_STRICT:-0}" = 1 ] && exit 3
fi
exit 0
