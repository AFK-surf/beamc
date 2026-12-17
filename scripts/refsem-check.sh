#!/bin/bash
# The reference semantics against OTP 29.1.2 (TCB-REFSEM), the two differentials of
# proofs/SpecFuzz/README.md with their accepted-mismatch lists, for a scheduled health check:
#   spec    SpecFuzz: `Prim.eval` (SpecFuzz/Main.lean) on the seeded case corpus against the
#           recorded OTP answers (corpus/otp.txt), `compare.py --known corpus/known.tsv`. Needs the
#           Lean build of BeamcProofs.Spec.FullPrim; no OTP.
#   module  diff_beam.py (seed 20261201, 1080 modules + 240 v1 programs): real OTP, the Lean
#           runner (DiffFuzzMain/BeamRunner.lean, BIF answers from OTP through bif_oracle.py) and
#           beamc, `--known known_module.tsv --known known_module_v1.tsv`. Needs OTP 29.1.2, cargo and
#           the Lean build of BeamcProofs.DiffFuzz.BeamRunner.
# Each part exits non-zero on a new or changed mismatch, on a recorded mismatch that no longer
# happens (the lists only shrink: refresh them in the PR that fixes it) and when the executed or
# skipped counts change.
# usage: scripts/refsem-check.sh [spec|module|all] [--otp-bin DIR]   (from the repository root)
#   env REFSEM_OTP_BIN (the OTP 29.1.2 bin directory; else --otp-bin, else `erl` on PATH),
#       REFSEM_PROOFS_CACHE (a built proofs tree whose .lake / .deps are copied in when proofs/
#       has none, e.g. ~/beamc-cache/proofs), REFSEM_OUT (default target/refsem),
#       REFSEM_ORACLE_ROUNDS (default 8), REFSEM_BUDGET (seconds for the whole run, default 1200).
# Exit 2: wrong setup (no OTP 29.1.2, unknown argument); 1: a mismatch, a failed step or the budget
# exceeded; 0: both parts agree with their lists.
set -uo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
cd "$root"
what=${1:-all}; shift || true
otp_bin=${REFSEM_OTP_BIN:-}
while [ $# -gt 0 ]; do
  case "$1" in
    --otp-bin) otp_bin=$2; shift 2;;
    *) echo "refsem-check: unknown argument $1"; exit 2;;
  esac
done
out=${REFSEM_OUT:-$root/target/refsem}
mkdir -p "$out"
budget=${REFSEM_BUDGET:-1200}
start=$SECONDS
# run CMD... with what is left of the budget (python: macOS has no `timeout`)
within() {
  local left=$((budget - (SECONDS - start)))
  [ "$left" -gt 0 ] || { echo "refsem-check: budget of ${budget}s exceeded"; return 124; }
  python3 -c 'import subprocess, sys
try:
    sys.exit(subprocess.run(sys.argv[2:], timeout=int(sys.argv[1])).returncode)
except subprocess.TimeoutExpired:
    print("refsem-check: budget of %ss exceeded" % sys.argv[1]); sys.exit(124)' "$left" "$@"
}
if [ -n "${REFSEM_PROOFS_CACHE:-}" ]; then
  [ -d proofs/.lake ] || cp -c -R "$REFSEM_PROOFS_CACHE/.lake" proofs/ 2>/dev/null || cp -R --reflink=auto "$REFSEM_PROOFS_CACHE/.lake" proofs/
  [ -d proofs/.deps ] || [ ! -d "$REFSEM_PROOFS_CACHE/.deps" ] || cp -c -R "$REFSEM_PROOFS_CACHE/.deps" proofs/ 2>/dev/null || cp -R --reflink=auto "$REFSEM_PROOFS_CACHE/.deps" proofs/
  # a cache built against a local package directory names it in its own manifest (the gate's
  # remote-manifest.json); use it for this run and put the tracked one back on exit
  # an earlier run killed before its EXIT trap (SIGKILL) left the cache's manifest in place: put the
  # tracked one back first, so a stale swap never outlives the next run
  git -C "$root" checkout -q -- proofs/lake-manifest.json 2>/dev/null || true
  if [ -f "$REFSEM_PROOFS_CACHE/remote-manifest.json" ]; then
    cp "$REFSEM_PROOFS_CACHE/remote-manifest.json" proofs/lake-manifest.json
    trap 'git -C "$root" checkout -q -- proofs/lake-manifest.json 2>/dev/null || true' EXIT
  fi
fi
corpus=proofs/SpecFuzz/corpus
status=0

spec_part() {
  echo "== refsem spec: Prim.eval against OTP 29.1.2 ($(wc -l < $corpus/cases.txt) cases)"
  (cd proofs && within lake build -q BeamcProofs.Spec.FullPrim) > "$out/spec-build.log" 2>&1 \
    || { echo "refsem spec: lake build BeamcProofs.Spec.FullPrim failed"; tail -5 "$out/spec-build.log"; return 1; }
  (cd proofs && within lake env lean --run SpecFuzz/Main.lean SpecFuzz/corpus/cases.txt) > "$out/spec.txt" 2> "$out/spec.err" \
    || { echo "refsem spec: the Lean evaluation failed"; tail -5 "$out/spec.err"; return 1; }
  python3 scripts/specfuzz/compare.py $corpus/cases.txt $corpus/otp.txt "$out/spec.txt" \
    --known $corpus/known.tsv -o "$out/spec-diff.tsv"
}

module_part() {
  echo "== refsem module: diff_beam.py, OTP $otp_version at $otp_bin"
  within cargo build --release -q -p beamc-driver -p beamrt-static || return 1
  (cd proofs && within lake build -q BeamcProofs.DiffFuzz.BeamRunner) > "$out/module-build.log" 2>&1 \
    || { echo "refsem module: lake build BeamcProofs.DiffFuzz.BeamRunner failed"; tail -5 "$out/module-build.log"; return 1; }
  local args=(--count 1080 --v1-count 240 --otp-bin "$otp_bin" --beamc-bin target/release/beamc
              --beamrt-lib target/release/libbeamrt.a)
  # the first pass only writes the decoded stream: without --lean-out / --lean-runner diff_beam.py
  # stops right after it ("--lean-runner or --lean-out is required", a wording diff_beam.py keeps
  # for this), before running beamc; any other failure lacks that line and fails here
  rm -f "$out/decoded.txt"
  within python3 tools/diff-fuzz/diff_beam.py "${args[@]}" --dump-decoded "$out/decoded.txt" > "$out/module-dump.log" 2>&1
  [ -s "$out/decoded.txt" ] && grep -q -- "--lean-runner or --lean-out is required" "$out/module-dump.log" \
    || { echo "refsem module: diff_beam.py --dump-decoded failed"; tail -5 "$out/module-dump.log"; return 1; }
  cp $corpus/bif_answers.txt "$out/answers.txt"
  local rounds=${REFSEM_ORACLE_ROUNDS:-8} i=0
  while :; do
    (cd proofs && SF_BIF_ANSWERS="$out/answers.txt" within lake env lean --run DiffFuzzMain/BeamRunner.lean \
      < "$out/decoded.txt" > "$out/lean.txt" 2> "$out/lean.err") \
      || { echo "refsem module: the Lean runner failed"; tail -5 "$out/lean.err"; return 1; }
    grep -q '^PEND' "$out/lean.txt" || break
    i=$((i + 1))
    [ "$i" -le "$rounds" ] || { echo "refsem module: BIF requests still pending after $rounds oracle rounds"; return 1; }
    within python3 tools/diff-fuzz/bif_oracle.py --lean-out "$out/lean.txt" --answers "$out/answers.txt" --otp-bin "$otp_bin" || return 1
  done
  within python3 tools/diff-fuzz/diff_beam.py "${args[@]}" --lean-out "$out/lean.txt" \
    --known $corpus/known_module.tsv --known $corpus/known_module_v1.tsv --json-out "$out/module.json"
}

case "$what" in spec|module|all) ;; *) echo "refsem-check: spec, module or all"; exit 2;; esac
if [ "$what" != spec ]; then
  # the module part runs OTP: it must be 29.1.2 exactly, else the comparison is against the wrong
  # reference (a false green)
  [ -n "$otp_bin" ] || otp_bin=$(dirname "$(command -v erl 2>/dev/null || echo /nonexistent/erl)")
  # the release's own OTP_VERSION under its code:root_dir() (an installed prefix links bin/erl to
  # lib/erlang, so bin/.. is not the root)
  otp_root=$("$otp_bin/erl" -noshell -eval 'io:format("~s", [code:root_dir()]), halt().' 2>/dev/null)
  otp_version=$(cat "$otp_root"/releases/*/OTP_VERSION 2>/dev/null | head -1)
  [ -x "$otp_bin/erl" ] && [ "$otp_version" = 29.1.2 ] \
    || { echo "refsem-check: OTP 29.1.2 needed (REFSEM_OTP_BIN / --otp-bin), found '${otp_version:-none}' at ${otp_bin}"; exit 2; }
fi
part() {
  local t0=$SECONDS
  "$1_part"; local rc=$?
  echo "refsem $1: exit $rc in $((SECONDS - t0))s"
  return $rc
}
case "$what" in
  spec) part spec || status=1;;
  module) part module || status=1;;
  all) part spec || status=1; part module || status=1;;
esac
echo "refsem-check: $what exit $status (outputs in $out)"
exit $status
