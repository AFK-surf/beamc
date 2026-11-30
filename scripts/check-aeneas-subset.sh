#!/usr/bin/env bash
set -euo pipefail

CORE_SRC="crates/beamc-core/src"
FAIL=0

fail() {
  echo "AENEAS-SUBSET VIOLATION: $1" >&2
  FAIL=1
}

# 1. Must have #![no_std] and #![forbid(unsafe_code)] in lib.rs
grep -q '#!\[no_std\]' "$CORE_SRC/lib.rs" || fail "Missing #![no_std] in $CORE_SRC/lib.rs"
grep -q '#!\[forbid(unsafe_code)\]' "$CORE_SRC/lib.rs" || fail "Missing #![forbid(unsafe_code)] in $CORE_SRC/lib.rs"

# 2. Zero external dependencies in beamc-core/Cargo.toml
if awk '/^\[dependencies\]/{flag=1;next}/^\[/{flag=0}flag && /^[a-zA-Z0-9_-]+[[:space:]]*=/{print}' crates/beamc-core/Cargo.toml | grep -q .; then
  fail "crates/beamc-core/Cargo.toml must have zero external dependencies"
fi

# 3. Disallow unsafe keyword anywhere in beamc-core/src (outside comments)
if grep -rnE '(^|[^a-zA-Z0-9_])unsafe([^a-zA-Z0-9_]|$)' "$CORE_SRC" | grep -vE 'forbid\(unsafe_code\)|//'; then
  fail "Found 'unsafe' in $CORE_SRC"
fi

# 4. Disallow BTreeMap / HashMap / std:: inside non-test code
if grep -rnE '(BTreeMap|BTreeSet|HashMap|HashSet|std::)' "$CORE_SRC" | grep -v '//' | grep -v '#\[cfg(test)\]'; then
  fail "Found non-Aeneas collection/std reference in $CORE_SRC"
fi

# 5. Disallow labeled break/continue
if grep -rnE '\b(break|continue)[[:space:]]+'"'"'[a-zA-Z_]' "$CORE_SRC" | grep -v '//'; then
  fail "Found labeled break/continue in $CORE_SRC (unsupported by Aeneas)"
fi

# 6. Disallow Vec methods missing Aeneas stdlib models
if grep -rnE '\.(pop|truncate|remove|swap_remove|drain|retain)\s*\(' "$CORE_SRC" | grep -v '//'; then
  fail "Found unmodeled Vec method (.pop/.truncate/.remove/.swap_remove/.drain/.retain) in $CORE_SRC"
fi

# 7. Disallow raw float types in beamc-core non-test code (use u64 bit patterns)
if grep -rnE '(^|[^a-zA-Z0-9_])(f32|f64)([^a-zA-Z0-9_]|$)' "$CORE_SRC" | grep -v '//'; then
  fail "Found raw f32/f64 type in $CORE_SRC (use u64 IEEE-754 bit patterns)"
fi

if [ "$FAIL" -ne 0 ]; then
  exit 1
fi
echo "OK: beamc-core obeys Aeneas-extractable Rust subset."
