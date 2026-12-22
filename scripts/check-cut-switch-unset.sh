#!/usr/bin/env bash
# CUT-SWITCH (#1651c-(a)) gate: no non-test build sets `build_mode::CUT_SWITCH`.
#
# Three layers, each guarding one thing:
# 1. Compile time: the only setter is `build_mode::with_cut_switch`, which is `#[cfg(test)]`
#    (and so is its only caller, `compile_program_certified_cut`); a non-test build has no
#    function that sets the bit.
# 2. This script (symbols only, not numeric literals): `CUT_SWITCH` appears only in
#    `beamc-core/src/build_mode.rs` (its definition and `with_cut_switch`), as a read
#    (`& build_mode::CUT_SWITCH`) in `beamc-core/src/lib.rs`, and under `crates/*/tests/`.
#    Anything else (a second setter, `| CUT_SWITCH`, a use in another crate's sources) fails.
# 3. Lean: the headline is stated at `certifiedMode` (`CERTIFIED_BUILD`) and
#    `cutSwitch_certifiedMode` proves the bit is 0 there; the driver passes only that constant.
set -euo pipefail
cd "$(dirname "$0")/.."

FAIL=0
fail() { echo "check-cut-switch-unset: $*" >&2; FAIL=1; }

while IFS= read -r hit; do
  file=${hit%%:*}
  rest=${hit#*:}
  line=${rest#*:}
  case "$file" in
    crates/beamc-core/src/build_mode.rs) ;;
    crates/*/tests/*) ;;
    crates/beamc-core/src/lib.rs)
      # Only reads of the bit: every mention is `& build_mode::CUT_SWITCH`.
      stripped=$(printf '%s' "$line" | sed -e 's/& *build_mode::CUT_SWITCH//g')
      if printf '%s' "$stripped" | grep -q 'CUT_SWITCH'; then
        fail "$file: a use of CUT_SWITCH that is not a read (\`& build_mode::CUT_SWITCH\`): $line"
      fi
      ;;
    *) fail "$file: CUT_SWITCH outside build_mode.rs / lib.rs's reads / tests: $line" ;;
  esac
done < <(grep -rn --include='*.rs' 'CUT_SWITCH' crates | grep -v '^[^:]*:[0-9]*: *//' || true)

# The setter stays test-only.
if ! grep -B1 -n 'pub const fn with_cut_switch' crates/beamc-core/src/build_mode.rs | grep -q '#\[cfg(test)\]'; then
  fail "build_mode::with_cut_switch must be #[cfg(test)]"
fi
if grep -rn --include='*.rs' 'with_cut_switch' crates | grep -v '^crates/beamc-core/src/build_mode.rs:' | grep -v '^crates/beamc-core/src/lib.rs:' | grep -v '^crates/[^/]*/tests/' | grep -q .; then
  fail "with_cut_switch used outside beamc-core (build_mode.rs, lib.rs's test-only callers) or tests"
fi

if [ "$FAIL" -ne 0 ]; then
  exit 1
fi
echo "OK: CUT_SWITCH is set only in tests."
