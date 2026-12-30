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

# Check the extraction regressions in the kernels that exhibited them (#723).
# Other selectors use short-circuit tests and mutable state successfully.
if ! python3 - "$CORE_SRC" <<'PY'
from pathlib import Path
import re
import sys

root = Path(sys.argv[1])
ok = True


def loops(body):
    for loop in re.finditer(r"\b(?:while|loop|for)\b[^{}]*\{", body):
        depth = 1
        for brace in re.finditer(r"[{}]", body[loop.end():]):
            depth += 1 if brace[0] == "{" else -1
            if depth == 0:
                yield loop.end(), body[loop.end():loop.end() + brace.start()]
                break


def check(file, function, rules, loop_rules=()):
    global ok
    source = (root / file).read_text()
    # Blank out literals and comments while retaining source line numbers.
    source = re.sub(
        r'//[^\n]*|/\*.*?\*/|"(?:\\.|[^"\\])*"',
        lambda match: re.sub(r"[^\n]", " ", match[0]),
        source,
        flags=re.S,
    )
    body = re.search(rf"(?ms)^(?:pub )?fn {function}\b.*?\{{(.*?)^\}}", source)
    if not body:
        return
    def check_region(offset, region, rules):
        global ok
        for pattern, explanation in rules:
            for match in re.finditer(pattern, region):
                line = source.count("\n", 0, body.start(1) + offset + match.start()) + 1
                print(f"{root / file}:{line}: {explanation}", file=sys.stderr)
                ok = False

    check_region(0, body[1], rules)
    if loop_rules:
        for offset, region in loops(body[1]):
            check_region(offset, region, loop_rules)


check("mach.rs", "lit_tuple_immed_elems", [
    (r"\.get\s*\(", "Use a bounds check plus indexing for borrowed literal nodes"),
], loop_rules=[
    (r"\?", "Return an Option from the element helper; break on None in the tuple loop"),
])
check("mach.rs", "emit_const_immed_tuple_eq", [], loop_rules=[
    (r"\bemit\s*\(\s*s\b", "Pass the selected buffer and propagation flag to the tuple emission loop"),
])
check("mach.rs", "sel_int_bitop", [
    (r"\brequire\s*\([^;]*?(?:&&|\|\|)", "Use separate require calls for IntBitOp operand types"),
    (r"IntBitOp::(?:Shl|Sar)\(\s*\w+\s*\)\s*\|\s*(?:\w+::)*IntBitOp::(?:Shl|Sar)\(",
     "Use separate shift arms that pass the opcode to a shared helper"),
])
check("ssa/bifs.rs", "is_direct_fast_bif", [
    (r"\bDIRECT_FAST_BIFS\s*\.\s*len\s*\(", "Use the named array length in the binary search"),
], loop_rules=[
    (r"\bDIRECT_FAST_BIFS\s*\[", "Index the constant BIF table in the comparison helper"),
])
sys.exit(0 if ok else 1)
PY
then
  fail "Found a known extraction regression in a Mach or BIF kernel"
fi

# 8. The post-encoding validator (`encode/verify*`) must stay extractable until it is extracted
#    (V1.7c). `scripts/check-verify-extractable.sh` runs Charon + Aeneas where the toolchain is
#    installed; this cheap guard rejects the constructs Aeneas cannot translate there.
VERIFY_SRC=("$CORE_SRC/encode/verify.rs" "$CORE_SRC"/encode/verify/*.rs)
if grep -nE '(starts_with|strip_prefix|is_some_and|is_none_or|sort_by|sort_unstable|split_once)\(|\.(iter|into_iter|map|filter|any|all|position|find)\(|\bfor [a-z_(), ]+ in |\|[a-z_&][a-z_&, ]*\| ' "${VERIFY_SRC[@]}" | grep -v '^[^:]*:[0-9]*:\s*//'; then
  fail "Found iterator / closure / str-pattern code in encode/verify (not extractable; see scripts/check-verify-extractable.sh)"
fi
# 9. The DERIVE replay sees only the arena, the fact set and the steps (RULES.md "DERIVE" §3).
if ! python3 "$(dirname "$0")/check-derive-boundary.py" >/dev/null; then
  python3 "$(dirname "$0")/check-derive-boundary.py"
  fail "certcheck_derive.rs refers to a type outside the DERIVE boundary"
fi
if [ "$FAIL" -ne 0 ]; then
  exit 1
fi
echo "OK: beamc-core obeys Aeneas-extractable Rust subset."
