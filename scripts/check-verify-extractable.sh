#!/usr/bin/env bash
# Check that the post-encoding validator (`crates/beamc-core/src/encode/verify*`) stays inside
# the Aeneas-extractable subset until it is extracted into `proofs/BeamcCore` (V1.7c).
#
# Runs Charon + Aeneas (toolchain from `proofs/scripts/setup-aeneas.sh`) from
# `encode::verify::verify_encoded` with the production encoder modules opaque, and fails if
# Aeneas reports any error located in the validator sources.
#
#   bash scripts/check-verify-extractable.sh
#   bash scripts/check-verify-extractable.sh --list   # the opaque rules, one per line (no toolchain needed)
#
# Needs `proofs/.deps/bin/{charon,aeneas}`. Without them it prints `SKIPPED` and exits 0:
# CI does not install the Lean/Aeneas toolchain, so a green CI check does NOT mean this ran.
# Extraction consistency is guaranteed by `proofs/scripts/extract.sh --check` (run by the
# submitter, evidence in the PR) and the extraction consistency gate that follows it. Peak memory about 3 GiB, about 15 minutes
# on one core.
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"

# Modules inside an OPAQUE item that are extracted all the same (`--include`, the more specific
# pattern wins): the all-paths liveness `flow` the validator re-runs on every AArch64 fused pair.
INCLUDE=(
  crate::encode::native::flow
)
# Production encoder code the validator calls but that is not extracted yet (V1.7c turns these
# into checker-owned canonical sequences or extracted definitions; every item backs a row of
# OPAQUE_RULES below).
OPAQUE=(
  crate::encode::native
  crate::encode::aarch64::cold_moves
  crate::encode::aarch64::cold_pool
  crate::encode::sym_ref_name
)
# What the opaque items cover, one row per step kind / rule the validator checks by calling
# production code with no Lean definition:
#   `id|what it re-emits or trusts|Lean names of the opaque functions / types it uses|opaque items`
# `proofs/scripts/top_obligations.py` counts these rows (layer "encode opaque rules"). Checked
# here: every opaque item backs a row, and a row names only opaque items. Checked by
# `proofs/scripts/project-verify.py`: the `opaque` declarations of BeamcCore/Verify/*External.lean
# are exactly the union of column 3. A row is removed when its check becomes a checker-owned
# canonical sequence or an extracted definition.
OPAQUE_RULES=(
  "x64-sites|x86-64 cold-copy call sites and frame setup (STEP_SITES)|encode.native.cold_copies.Sites encode.native.cold_copies.Sites.with_tables encode.native.cold_copies.Sites.sync encode.native.cold_copies.Sites.emit_checked encode.native.switch_stubs.emit_x64_site|crate::encode::native"
  "a64-sites|AArch64 cold-copy call sites (STEP_SITES)|encode.aarch64.cold_moves.Sites encode.aarch64.cold_moves.Sites.new encode.aarch64.cold_moves.Sites.emit_cold encode.native.switch_stubs.emit_a64_site encode.native.a64_cold_start|crate::encode::native crate::encode::aarch64::cold_moves"
  "a64-setup|AArch64 frame setup groups (STEP_A64_SETUP)|encode.native.a64_setup.emit|crate::encode::native"
  "grow|AArch64 stack growth GrowStack (STEP_GROW; x86-64 records none)|encode.native.a64_setup.emit_grow_stack|crate::encode::native"
  "a64-pair|AArch64 fused pairs incl. cbz/tbz (STEP_A64_PAIR); the flags-dead / scratch-dead liveness they are taken under is the validator's own extracted check (pair_dead_ok)|encode.native.a64_pairs.emit_pair|crate::encode::native"
  "a64-prim-site|AArch64 primitive call sites (STEP_A64_PRIM_SITE)|encode.native.a64_setup.prim_site encode.native.a64_setup.emit_prim encode.native.a64_setup.emit_prim_opcode|crate::encode::native"
  "x64-shared-stubs|x86-64 shared stubs (cold copies, setup, switch helpers)|encode.native.stub_kind encode.native.expected_x64_stub|crate::encode::native"
  "a64-shared-stubs|AArch64 shared stubs (cold copies, setup, switch helpers, cold moves, cold pool)|encode.native.stub_kind encode.native.expected_a64_stub|crate::encode::native crate::encode::aarch64::cold_pool"
  "sym-names|relocation symbol names of Mach symbol references|encode.sym_ref_name|crate::encode::sym_ref_name"
  "witness-prims|shared-stub primitive IDs from the witness's PrimTable, not checked against the Mach program or .rodata|encode.native.expected_x64_stub encode.native.expected_a64_stub|crate::encode::native"
)
for p in "${OPAQUE[@]}"; do
  used=0
  for r in "${OPAQUE_RULES[@]}"; do
    case " ${r##*|} " in *" $p "*) used=1 ;; esac
  done
  [ "$used" = 1 ] || { echo "check-verify-extractable: opaque item $p backs no OPAQUE_RULES row" >&2; exit 1; }
done
for r in "${OPAQUE_RULES[@]}"; do
  for p in ${r##*|}; do
    case " ${OPAQUE[*]} " in *" $p "*) ;; *) echo "check-verify-extractable: OPAQUE_RULES names $p, which is not opaque" >&2; exit 1 ;; esac
  done
done
if [ "${1:-}" = "--list" ]; then
  for r in "${OPAQUE_RULES[@]}"; do echo "$r"; done
  exit 0
fi

BIN="$ROOT/proofs/.deps/bin"
if [ ! -x "$BIN/charon" ] || [ ! -x "$BIN/aeneas" ]; then
  echo "check-verify-extractable: SKIPPED: no Aeneas toolchain in proofs/.deps/bin (run proofs/scripts/setup-aeneas.sh); nothing was extracted or checked"
  exit 0
fi
export PATH="$BIN:$HOME/.cargo/bin:$PATH"
WORK="$(mktemp -d)"
trap 'rm -rf "$WORK"' EXIT
args=(--start-from crate::encode::verify::verify_encoded --start-from crate::encode::verify::verify_encoded_sites --start-from crate::encode::verify::objtab::verify_object_tables --start-from crate::encode::verify::objlits::verify_object_literals --start-from crate::encode::verify::objlits::snapshot)
for p in "${OPAQUE[@]}"; do args+=(--opaque "$p"); done
for p in "${INCLUDE[@]}"; do args+=(--include "$p"); done

( cd "$ROOT/crates/beamc-core" && charon cargo --preset=aeneas --sysroot default "${args[@]}" \
    --dest-file "$WORK/verify.llbc" ) >"$WORK/charon.log" 2>&1 || {
  cat "$WORK/charon.log" >&2
  echo "check-verify-extractable: charon failed" >&2
  exit 1
}
aeneas -backend lean -split-files -no-progress-bar -dest "$WORK/out" -subdir BeamcCore/Verify \
  -namespace BeamcCore.Verify "$WORK/verify.llbc" >"$WORK/aeneas.log" 2>&1 || true
if grep -A1 'Error' "$WORK/aeneas.log" | grep -q "src/encode/verify"; then
  grep -A1 'Error' "$WORK/aeneas.log" | grep -B1 "src/encode/verify" >&2
  echo "check-verify-extractable: the validator left the Aeneas subset" >&2
  exit 1
fi
if grep -q 'Error' "$WORK/aeneas.log"; then
  grep -A1 'Error' "$WORK/aeneas.log" >&2
  echo "check-verify-extractable: Aeneas errors outside the validator" >&2
  exit 1
fi
echo "check-verify-extractable: OK (0 Aeneas errors, ${#OPAQUE[@]} opaque items backing ${#OPAQUE_RULES[@]} opaque rules, ${#INCLUDE[@]} included)"
