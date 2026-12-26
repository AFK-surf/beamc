#!/usr/bin/env bash
# CUT-SWITCH (#1651) gate: only `beamc --certified --cut-switch` builds with `build_mode::CUT_SWITCH`.
#
# The bit has one way in, and each step of it has the callers listed here and no others
# (symbols only, not numeric literals; comment lines do not count):
#   `CUT_SWITCH`                     defined and set in beamc-core/src/build_mode.rs, read
#                                    (`& build_mode::CUT_SWITCH`) in beamc-core/src/lib.rs
#   `with_cut_switch` (pub(crate))   called outside tests by `compile_program_certified_cut` and by
#                                    `orch_trace::trace_certified`
#   `trace_certified`                called by its unit test and by beamc-fuzz-helper, which prints what
#                                    crossed the ends and writes no image
#   `compile_program_certified_cut`  called by the driver's `compile_cut` and by the measurement
#                                    tool b2-census, which writes no image
#   `compile_cut`                    called once, under `if pipeline::cut_switch()` in
#                                    `compile_certified`
#   `set_cut_switch`                 called once outside tests: main.rs, at `--cut-switch`
# The switch starts off, and without `--certified` it is an error (`cut_switch_check`).
# Lean: the strict half of the headline is stated at `certifiedMode` (`CERTIFIED_BUILD`), where
# `cutSwitch_certifiedMode` proves the bit is 0, the CUT half at `cutMode`, for the driver with the switch.
#
# `check-cut-switch-unset.sh --self-test` checks that each rule refuses its own violation, and that an
# unchanged copy is accepted.
set -euo pipefail

# The non-comment lines that hold the word $1, as `file:line`, outside crates/*/tests/.
uses() {
  { grep -rnw --include='*.rs' -- "$1" crates tools || true; } |
    { grep -v '^crates/[^/]*/tests/' || true; } | { grep -v '^[^:]*:[0-9]*: *//' || true; } |
    sed -E 's/^([^:]*):[0-9]*: */\1:/'
}

check() {
  local FAIL=0 got want
  fail() { echo "check-cut-switch-unset: $*" >&2; FAIL=1; }
  # The uses of $1 are exactly the lines on stdin (sorted, one per use).
  expect() {
    got=$(uses "$1" | LC_ALL=C sort)
    want=$(LC_ALL=C sort)
    if [ "$got" != "$want" ]; then
      fail "the uses of $1 are not the listed ones (< listed, > found):"
      diff <(printf '%s\n' "$want") <(printf '%s\n' "$got") >&2 || true
    fi
  }

  expect CUT_SWITCH <<'EOF'
crates/beamc-core/src/build_mode.rs:pub const CUT_SWITCH: u64 = 4;
crates/beamc-core/src/build_mode.rs:mode | CUT_SWITCH
crates/beamc-core/src/lib.rs:if mode & build_mode::CUT_SWITCH != 0 {
crates/beamc-core/src/lib.rs:assert_eq!(build_mode::CERTIFIED_BUILD & build_mode::CUT_SWITCH, 0);
crates/beamc-core/src/lib.rs:assert_ne!(cut_mode & build_mode::CUT_SWITCH, 0);
EOF
  # The second caller is the unit test `cut_switch_is_off_in_the_strict_mode_and_fails_closed`.
  expect with_cut_switch <<'EOF'
crates/beamc-core/src/build_mode.rs:pub(crate) const fn with_cut_switch(mode: u64) -> u64 {
crates/beamc-core/src/lib.rs:build_mode::with_cut_switch(build_mode::CERTIFIED_BUILD),
crates/beamc-core/src/lib.rs:let cut_mode = build_mode::with_cut_switch(build_mode::CERTIFIED_BUILD);
crates/beamc-core/src/orch_trace.rs:Some(_) => build_mode::with_cut_switch(build_mode::CERTIFIED_BUILD),
EOF
  expect trace_certified <<'EOF'
crates/beamc-core/src/orch_trace.rs:let trace = trace_certified(&[raw], None, change);
crates/beamc-core/src/orch_trace.rs:pub fn trace_certified(raw_modules: &[&[u8]], cut_certs: Option<&[certfmt::Cert]>, change: Change) -> OrchTrace {
tools/diff-fuzz/beamc-fuzz-helper/src/main.rs:let t = trace_certified(&refs, certs.as_deref(), change);
tools/diff-fuzz/beamc-fuzz-helper/src/main.rs:use beamc_core::orch_trace::{trace_certified, Change, CHANGES};
EOF
  expect compile_program_certified_cut <<'EOF'
crates/beamc-bench/src/bin/b2-census.rs:match beamc_core::compile_program_certified_cut(&slices, target, &w) {
crates/beamc-core/src/lib.rs:let cut = compile_program_certified_cut(&raws, Target::LinuxX86_64, &w);
crates/beamc-core/src/lib.rs:pub fn compile_program_certified_cut(
crates/beamc-driver/src/lib.rs:beamc_core::compile_program_certified_cut(inputs, target, &witness).map_err(|mut e| {
EOF
  expect compile_cut <<'EOF'
crates/beamc-driver/src/lib.rs:fn compile_cut(
crates/beamc-driver/src/lib.rs:refused_if_it_panics(|| compile_cut(&inputs, target, witness, t))?
EOF
  expect set_cut_switch <<'EOF'
crates/beamc-driver/src/lib.rs:opt_verify_report, set_certified_build, set_cut_switch, set_opt_verify, set_strict_opt_verify, set_verify_encoded,
crates/beamc-driver/src/main.rs:beamc_driver::set_cut_switch(true);
crates/beamc-driver/src/pipeline.rs:pub fn set_cut_switch(on: bool) {
EOF
  # The switch itself: off at the start, written only by `set_cut_switch`.
  expect CUT_ROUTE <<'EOF'
crates/beamc-driver/src/pipeline.rs:static CUT_ROUTE: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);
crates/beamc-driver/src/pipeline.rs:CUT_ROUTE.store(on, std::sync::atomic::Ordering::Relaxed);
crates/beamc-driver/src/pipeline.rs:CUT_ROUTE.load(std::sync::atomic::Ordering::Relaxed)
EOF
  # The line before each of the two steps that turn the route on.
  before() {
    grep -B1 -F -- "$2" "$1" | head -1 | grep -qF -- "$3" || fail "$1: \`$2\` does not come right after \`$3\`"
  }
  before crates/beamc-driver/src/main.rs 'beamc_driver::set_cut_switch(true);' '"--cut-switch" => {'
  before crates/beamc-driver/src/lib.rs 'refused_if_it_panics(|| compile_cut(' 'let certified = if pipeline::cut_switch() {'
  return "$FAIL"
}

self_test() {
  local dir bad=0
  dir=$(mktemp -d)
  # shellcheck disable=SC2064
  trap "rm -rf -- '$dir'" EXIT
  copy() {
    rm -rf -- "$dir/t"
    mkdir "$dir/t"
    cp -R crates tools "$dir/t/"
  }
  # Otherwise a copy that fails for another reason would pass every case below.
  copy
  if ! (cd "$dir/t" && check); then
    echo "self-test: refused: an unchanged copy" >&2
    return 1
  fi
  refuses() { # file, sed program, what
    copy
    sed -i.bak "$2" "$dir/t/$1"
    if cmp -s "$dir/t/$1" "$1"; then
      echo "self-test: the change for '$3' changed nothing" >&2
      bad=1
    elif (cd "$dir/t" && check) 2>/dev/null; then
      echo "self-test: accepted: $3" >&2
      bad=1
    fi
  }
  refuses crates/beamc-core/src/lib.rs 's/target, program_witness, build_mode::CERTIFIED_BUILD)/target, program_witness, build_mode::with_cut_switch(build_mode::CERTIFIED_BUILD))/' 'the strict entry sets the bit'
  refuses crates/beamc-core/src/build_mode.rs 's/^pub const CERTIFIED_BUILD: u64 = .*/pub const CERTIFIED_BUILD: u64 = CERTIFIED | OPT_VERIFY | CUT_SWITCH;/' 'the strict mode has the bit'
  refuses crates/beamc-core/src/build_mode.rs 's/^pub(crate) const fn with_cut_switch/pub const fn with_cut_switch/' 'the setter is public'
  refuses crates/beamc-driver/src/lib.rs 's/let certified = if pipeline::cut_switch() {/let certified = if true {/' 'the driver always takes Route B'
  refuses crates/beamc-driver/src/main.rs 's/"--cut-switch" => {/"--cut-switch" | "--certified" => {/' '--certified alone sets the switch'
  refuses crates/beamc-driver/src/pipeline.rs '/static CUT_ROUTE/s/new(false)/new(true)/' 'the switch starts on'
  refuses crates/beamc-driver/src/lib.rs 's/^fn compile_cut(/use beamc_core::orch_trace::trace_certified;\n&/' 'the driver has the trace of the cut build'
  return "$bad"
}

cd "$(dirname "$0")/.."
check
if [ "${1:-}" = --self-test ]; then
  self_test
  echo "OK: each rule refuses its violation, and an unchanged copy is accepted."
fi
echo "OK: only --certified --cut-switch builds with CUT_SWITCH."
