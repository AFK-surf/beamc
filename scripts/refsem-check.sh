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
#   bif     beamrt against the reference BIF outcomes, in beamc-compiled programs (bifrt.py; with and
#           without the optimizer, each request as a non-tail call, a tail call and through
#           erlang:apply/3): inlinebif.sh --beamrt, the 16 inline BIFs, + - * and map_size, is_map_key, round, ceil, floor against their reference outcomes
#           (it closed U-INLINE-BIF-OUTCOME), and every request the module part's BIF oracle answered
#           (corpus/bif_answers.txt, plus the answers a module run in REFSEM_OUT added) against the
#           oracle's answer; the recorded OTP answers of the world oracles' cases (oracle-world.sh,
#           TCB-ORACLE; beamrt is compared with them by `cargo test`, oracle_world_tests.rs); and the three-way resolution check of a dynamic call
#           M:F/A (scripts/bif-resolution.py on beamc-bench's bif-resolution-dump: the compiler's
#           tables, beamrt's registry and OTP 29.1.2, R-RT-BIFTABLE). Needs OTP 29.1.2, cargo and the
#           Lean build of BeamcProofs.Opt.FullPassSound.Fold.InlineBifOutcome.
# Each part exits non-zero on a new or changed mismatch, on a recorded mismatch that no longer
# happens (the lists only shrink: refresh them in the PR that fixes it) and when the executed or
# skipped counts change.
# usage: scripts/refsem-check.sh [spec|module|bif|all] [--otp-bin DIR]   (from the repository root)
#   env REFSEM_OTP_BIN (the OTP 29.1.2 bin directory; else --otp-bin, else `erl` on PATH),
#       REFSEM_PROOFS_CACHE (a built proofs tree whose .lake / .deps are copied in when proofs/
#       has none, e.g. ~/beamc-cache/proofs), REFSEM_OUT (default target/refsem),
#       REFSEM_ORACLE_ROUNDS (default 8), REFSEM_BUDGET (seconds for the differentials, default 1200;
#       the cargo / lake builds do not count against it), REFSEM_BUILD_BUDGET (seconds for each
#       build, default 3600: a stale cache rebuilds).
# Exit 2: wrong setup (no OTP 29.1.2, unknown argument); 1: a mismatch, a failed step or the budget
# exceeded; 0: every part agrees (with its list).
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
# what the logs are results of (the tree need not be a git checkout, e.g. a station mirror)
if [ "$(git rev-parse --show-toplevel 2>/dev/null)" = "$(pwd -P)" ]; then
  echo "refsem-check: commit $(git rev-parse HEAD), tree $(git rev-parse 'HEAD^{tree}'), $(git status --porcelain | wc -l | tr -d ' ') files changed since"
else
  echo "refsem-check: no git checkout at $root, commit and tree unknown"
fi
budget=${REFSEM_BUDGET:-1200}
build_budget=${REFSEM_BUILD_BUDGET:-3600}
start=$SECONDS
built=0  # seconds spent in builds, not counted against the budget
# run CMD... within N seconds (python: macOS has no `timeout`); 124 when the time runs out, with
# the message on stderr (the command's stdout is often a result file)
timed() {
  local secs=$1; shift
  [ "$secs" -gt 0 ] || { echo "refsem-check: time budget exhausted" >&2; return 124; }
  python3 -c 'import subprocess, sys
try:
    sys.exit(subprocess.run(sys.argv[2:], timeout=int(sys.argv[1])).returncode)
except subprocess.TimeoutExpired:
    sys.stderr.write("refsem-check: time budget of %ss exhausted\n" % sys.argv[1]); sys.exit(124)' "$secs" "$@"
}
# a differential step, within what is left of REFSEM_BUDGET
within() { timed $((budget - (SECONDS - start - built))) "$@"; }
# a build, within REFSEM_BUILD_BUDGET, its time not counted against REFSEM_BUDGET
building() { local t0=$SECONDS rc=0; timed "$build_budget" "$@" || rc=$?; built=$((built + SECONDS - t0)); return $rc; }
# the message for a failed step: the budget, or the step's own failure
why() { [ "$1" -eq 124 ] && echo "time budget exceeded during $2" || echo "$2 failed (status $1)"; }
# a manifest copy a run killed before its EXIT trap (SIGKILL) left: put it back whatever this run does
keep=proofs/.lake-manifest.refsem-orig
[ ! -f "$keep" ] || mv "$keep" proofs/lake-manifest.json
if [ -n "${REFSEM_PROOFS_CACHE:-}" ]; then
  [ -d proofs/.lake ] || cp -c -R "$REFSEM_PROOFS_CACHE/.lake" proofs/ 2>/dev/null || cp -R --reflink=auto "$REFSEM_PROOFS_CACHE/.lake" proofs/
  [ -d proofs/.deps ] || [ ! -d "$REFSEM_PROOFS_CACHE/.deps" ] || cp -c -R "$REFSEM_PROOFS_CACHE/.deps" proofs/ 2>/dev/null || cp -R --reflink=auto "$REFSEM_PROOFS_CACHE/.deps" proofs/
  # a cache built against a local package directory names it in its own manifest (the gate's
  # remote-manifest.json); use it for this run and put the tree's own back on exit, from a copy
  # (the tree need not be a git checkout, e.g. a station mirror). A copy left by a run killed
  # before its EXIT trap (SIGKILL) is put back first, so a stale swap never outlives the next run.
  if [ -f "$REFSEM_PROOFS_CACHE/remote-manifest.json" ]; then
    cp proofs/lake-manifest.json "$keep"
    cp "$REFSEM_PROOFS_CACHE/remote-manifest.json" proofs/lake-manifest.json
    trap '[ ! -f "$root/$keep" ] || mv "$root/$keep" "$root/proofs/lake-manifest.json"' EXIT
  fi
fi
corpus=proofs/SpecFuzz/corpus
status=0

spec_part() {
  echo "== refsem spec: Prim.eval against OTP 29.1.2 ($(wc -l < $corpus/cases.txt) cases)"
  local rc=0
  building lake -d proofs build -q BeamcProofs.Spec.FullPrim > "$out/spec-build.log" 2>&1 || rc=$?
  [ "$rc" -eq 0 ] || { echo "refsem spec: $(why $rc "lake build BeamcProofs.Spec.FullPrim")"; tail -5 "$out/spec-build.log"; return 1; }
  (cd proofs && within lake env lean --run SpecFuzz/Main.lean SpecFuzz/corpus/cases.txt) > "$out/spec.txt" 2> "$out/spec.err" || rc=$?
  [ "$rc" -eq 0 ] || { echo "refsem spec: $(why $rc "the Lean evaluation")"; tail -5 "$out/spec.err"; return 1; }
  python3 scripts/specfuzz/compare.py $corpus/cases.txt $corpus/otp.txt "$out/spec.txt" \
    --known $corpus/known.tsv -o "$out/spec-diff.tsv"
}

module_part() {
  echo "== refsem module: diff_beam.py, OTP $otp_version at $otp_bin"
  local rc=0
  { building cargo build --release -q -p beamc-driver && building cargo build --profile runtime -q -p beamrt-static; } || rc=$?
  [ "$rc" -eq 0 ] || { echo "refsem module: $(why $rc "cargo build")"; return 1; }
  building lake -d proofs build -q BeamcProofs.DiffFuzz.BeamRunner > "$out/module-build.log" 2>&1 || rc=$?
  [ "$rc" -eq 0 ] || { echo "refsem module: $(why $rc "lake build BeamcProofs.DiffFuzz.BeamRunner")"; tail -5 "$out/module-build.log"; return 1; }
  local args=(--count 1080 --v1-count 240 --otp-bin "$otp_bin" --beamc-bin target/release/beamc
              --beamrt-lib target/runtime/libbeamrt.a)
  # the first pass only writes the decoded stream: without --lean-out / --lean-runner diff_beam.py
  # stops right after it ("--lean-runner or --lean-out is required", a wording diff_beam.py keeps
  # for this), before running beamc; any other failure lacks that line and fails here
  rm -f "$out/decoded.txt"
  within python3 tools/diff-fuzz/diff_beam.py "${args[@]}" --dump-decoded "$out/decoded.txt" > "$out/module-dump.log" 2>&1 || rc=$?
  [ "$rc" -ne 124 ] || { echo "refsem module: $(why 124 "diff_beam.py --dump-decoded")"; return 1; }
  rc=0
  [ -s "$out/decoded.txt" ] && grep -q -- "--lean-runner or --lean-out is required" "$out/module-dump.log" \
    || { echo "refsem module: diff_beam.py --dump-decoded failed"; tail -5 "$out/module-dump.log"; return 1; }
  cp $corpus/bif_answers.txt "$out/answers.txt"
  local rounds=${REFSEM_ORACLE_ROUNDS:-8} i=0
  while :; do
    (cd proofs && SF_BIF_ANSWERS="$out/answers.txt" within lake env lean --run DiffFuzzMain/BeamRunner.lean \
      < "$out/decoded.txt" > "$out/lean.txt" 2> "$out/lean.err") || rc=$?
    [ "$rc" -eq 0 ] || { echo "refsem module: $(why $rc "the Lean runner")"; tail -5 "$out/lean.err"; return 1; }
    grep -q '^PEND' "$out/lean.txt" || break
    i=$((i + 1))
    [ "$i" -le "$rounds" ] || { echo "refsem module: BIF requests still pending after $rounds oracle rounds"; return 1; }
    within python3 tools/diff-fuzz/bif_oracle.py --lean-out "$out/lean.txt" --answers "$out/answers.txt" --otp-bin "$otp_bin" || rc=$?
    [ "$rc" -eq 0 ] || { echo "refsem module: $(why $rc "bif_oracle.py")"; return 1; }
  done
  within python3 tools/diff-fuzz/diff_beam.py "${args[@]}" --lean-out "$out/lean.txt" \
    --known $corpus/known_module.tsv --known $corpus/known_module_v1.tsv --json-out "$out/module.json" || rc=$?
  [ "$rc" -ne 124 ] || { echo "refsem module: $(why 124 "diff_beam.py --known")"; return 1; }
  return $rc
}

bif_part() {
  echo "== refsem bif: beamrt against inlineBifOutcome and the BIF oracle, OTP $otp_version at $otp_bin"
  local rc=0
  { building cargo build --release -q -p beamc-driver && building cargo build --profile runtime -q -p beamrt-static; } || rc=$?
  [ "$rc" -eq 0 ] || { echo "refsem bif: $(why $rc "cargo build")"; return 1; }
  # a separate command: `--bin` would narrow the build above to that one binary
  building cargo build --release -q -p beamc-bench --bin bif-resolution-dump || rc=$?
  [ "$rc" -eq 0 ] || { echo "refsem bif: $(why $rc "cargo build bif-resolution-dump")"; return 1; }
  building lake -d proofs build -q BeamcProofs.Opt.FullPassSound.Fold.InlineBifOutcome BeamcProofs.Spec.FullPrim > "$out/bif-build.log" 2>&1 || rc=$?
  [ "$rc" -eq 0 ] || { echo "refsem bif: $(why $rc "lake build InlineBifOutcome")"; tail -5 "$out/bif-build.log"; return 1; }
  within scripts/specfuzz/inlinebif.sh "$otp_root" --beamrt "$root/target/release" "$root/target/runtime/libbeamrt.a" > "$out/bif-inline.txt" 2>&1 || rc=$?
  grep '^#' "$out/bif-inline.txt"
  [ "$rc" -eq 0 ] || { echo "refsem bif: $(why $rc "inlinebif.sh --beamrt")"; grep -v '^#' "$out/bif-inline.txt" | tail -20; return 1; }
  local answers=($corpus/bif_answers.txt)
  [ ! -s "$out/answers.txt" ] || answers+=("$out/answers.txt")
  python3 scripts/specfuzz/bifrt_reqs.py answers "${answers[@]}" "$out/oracle.reqs" "$out/oracle.expect"
  within python3 scripts/specfuzz/bifrt.py "$out/oracle.reqs" -o "$out/oracle.tsv" --otp "$otp_root" \
    --build target/release --runtime target/runtime/libbeamrt.a > "$out/bif-oracle.log" 2>&1 || rc=$?
  [ "$rc" -eq 0 ] || { echo "refsem bif: $(why $rc "bifrt.py on the oracle's requests")"; tail -5 "$out/bif-oracle.log"; return 1; }
  python3 scripts/specfuzz/bifrt_compare.py "$out/oracle.reqs" "$out/oracle.expect" "$out/oracle.tsv" > "$out/bif-oracle.txt" || rc=$?
  grep '^#' "$out/bif-oracle.txt"
  [ "$rc" -eq 0 ] || { echo "refsem bif: beamrt disagrees with the BIF oracle"; grep -v '^#' "$out/bif-oracle.txt" | awk -F'\t' 'NF == 1' | head -20; return $rc; }
  within scripts/specfuzz/oracle-world.sh "$otp_root" > "$out/bif-oracle-world.txt" 2>&1 || rc=$?
  grep '^#' "$out/bif-oracle-world.txt"
  [ "$rc" -eq 0 ] || { echo "refsem bif: $(why $rc "oracle-world.sh")"; tail -20 "$out/bif-oracle-world.txt"; return 1; }
  target/release/bif-resolution-dump > "$out/bif-resolution-dump.tsv" || { echo "refsem bif: bif-resolution-dump failed"; return 1; }
  within python3 scripts/bif-resolution.py "$out/bif-resolution-dump.tsv" "$otp_root" -o "$out/bif-resolution.tsv" > "$out/bif-resolution.txt" 2>&1 || rc=$?
  grep '^#' "$out/bif-resolution.txt"
  [ "$rc" -eq 0 ] || { echo "refsem bif: $(why $rc "bif-resolution.py")"; grep -A3 FAIL "$out/bif-resolution.txt" | head -20; }
  return $rc
}

case "$what" in spec|module|bif|all) ;; *) echo "refsem-check: spec, module, bif or all"; exit 2;; esac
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
  bif) part bif || status=1;;
  all) part spec || status=1; part module || status=1; part bif || status=1;;
esac
echo "refsem-check: $what exit $status (outputs in $out)"
exit $status
