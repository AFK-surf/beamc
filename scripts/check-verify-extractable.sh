#!/usr/bin/env bash
# Check that the post-encoding validator (`crates/beamc-core/src/encode/verify*`) stays inside
# the Aeneas-extractable subset until it is extracted into `proofs/BeamcCore` (V1.7c).
#
# Runs Charon + Aeneas (toolchain from `proofs/scripts/setup-aeneas.sh`) from
# `encode::verify::verify_encoded` with the production encoder modules opaque, and fails if
# Aeneas reports any error located in the validator sources.
#
#   bash scripts/check-verify-extractable.sh
#
# Needs `proofs/.deps/bin/{charon,aeneas}`; prints a notice and exits 0 when they are missing
# (CI does not install the Lean/Aeneas toolchain). Peak memory about 3 GiB, about 15 minutes
# on one core.
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
BIN="$ROOT/proofs/.deps/bin"
if [ ! -x "$BIN/charon" ] || [ ! -x "$BIN/aeneas" ]; then
  echo "check-verify-extractable: no Aeneas toolchain (run proofs/scripts/setup-aeneas.sh); skipped"
  exit 0
fi
export PATH="$BIN:$HOME/.cargo/bin:$PATH"
WORK="$(mktemp -d)"
trap 'rm -rf "$WORK"' EXIT

# Production encoder code the validator calls but that is not extracted yet (V1.7c turns these
# into checker-owned canonical sequences or extracted definitions; keep this list in sync with
# the V1.7c ledger count).
OPAQUE=(
  crate::encode::native
  crate::encode::aarch64::cold_moves
  crate::encode::aarch64::cold_pool
  crate::encode::serialize_prim
  crate::encode::sym_ref_name
  crate::abi_names::native_thunk
  crate::encode::payload_free_prim_opcode
  crate::encode::export_index
)
args=(--start-from crate::encode::verify::verify_encoded)
for p in "${OPAQUE[@]}"; do args+=(--opaque "$p"); done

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
echo "check-verify-extractable: OK (0 Aeneas errors, ${#OPAQUE[@]} opaque items)"
