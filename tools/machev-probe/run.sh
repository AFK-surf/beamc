#!/bin/bash
# MachEv row check (report mode): build the corpus with the production pipeline (plus symbols),
# record every runtime-call transition of the five modelled rows under gdb, check each against
# its row (rows.json, exported from Lean by RowExport.lean).
# usage: tools/machev-probe/run.sh [--no-build]   (from the repository root; needs gdb, erlc, nm)
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../.." && pwd)
target=${CARGO_TARGET_DIR:-$root/target}
out=${MACHEV_PROBE_OUT:-$target/machev-probe}
mkdir -p "$out"
if [ "${1:-}" != "--no-build" ]; then
  (cd "$root" && cargo build --release -q -p beamc-driver --bin beamc -p beamc-bench --bin sm-dump &&
    cargo build --profile runtime -q -p beamrt-static &&
    # C10's Process offsets: the same runtime built with debug info, read by layout.py (type layout
    # does not depend on debug info; the probed program links the build above, without it)
    CARGO_PROFILE_RUNTIME_DEBUG=2 cargo build --profile runtime -q -p beamrt-static --target-dir "$target/machev-dw")
fi
beamc=$target/release/beamc
rt=$target/runtime/libbeamrt.a
erlc -o "$out" "$here/sfrows.erl"
"$beamc" --target x86_64-linux --emit exe --keep-symbols --entry sfrows:main/0 --runtime "$rt" \
  -o "$out/sfrows.exe" "$out/sfrows.beam"
(cd "$out" && ./sfrows.exe)
"$beamc" --target x86_64-linux --emit exe --keep-symbols --entry sfrows:main/0 --runtime "$target/machev-dw/runtime/libbeamrt.a" \
  -o "$out/sfrows-dw.exe" "$out/sfrows.beam" > /dev/null
LAYOUT_OUT="$out/layout.json" gdb -q -batch -x "$here/layout.py" "$out/sfrows-dw.exe" > "$out/layout.log" 2>&1 || { cat "$out/layout.log"; exit 2; }
python3 "$here/sm-extract.py" "$out/sfrows.exe" "$out/sm.bin" > /dev/null
"$target/release/sm-dump" "$out/sm.bin" > "$out/sm.json"
(cd "$out" && PROBE_OUT="$out/events.jsonl" PROBE_ERR="$out/probe.err" PROBE_SM="$out/sm.json" PROBE_LAYOUT="$out/layout.json" PROBE_STACK=4096 \
  gdb -q -batch -x "$here/probe.py" --args "$out/sfrows.exe" > "$out/gdb.log" 2>&1)
if [ -s "$out/probe.err" ]; then cat "$out/probe.err"; exit 2; fi
status=0
python3 "$here/check.py" "$here/rows.json" "$out/events.jsonl" --stackmap "$out/sm.json" > "$out/check.txt" || status=$?
cat "$out/check.txt"
if [ "$status" -eq 3 ]; then
  # Report mode: failed clauses are a warning annotation, not a red check, until the job becomes
  # a gate (MACHEV_PROBE_STRICT=1). Any other non-zero status is the checker failing.
  n=$(awk '/hard-failures/ {for (i = 1; i < NF; i++) if ($i == "hard-failures") s += $(i + 1)} END {print s + 0}' "$out/check.txt")
  echo "::warning title=MachEv row check::$n clause failures, see check.txt"
  [ "${MACHEV_PROBE_STRICT:-0}" = 1 ] && exit 3
elif [ "$status" -ne 0 ]; then
  exit "$status"
fi
exit 0
