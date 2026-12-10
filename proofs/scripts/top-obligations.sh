#!/usr/bin/env bash
# Count the open obligations of the top-level theorem (`BeamcProofs/Top.lean`).
#
#   bash proofs/scripts/top-obligations.sh            # census from the Lean sources
#   bash proofs/scripts/top-obligations.sh --axioms   # also `#print axioms` of the theorems
#
# The census (`top_obligations.py`) prints the mechanical Lean census (obligation fields with a
# subtotal per group, sub-goals, compose deliverables, witnesses) and the layered open-item
# count used by the scoreboard (`OPEN TOTAL`, with the TCB and sub-goals listed apart). `--axioms` builds `BeamcProofs.Top` and fails unless
# `compile_program_sound_x86_64`, `compile_program_sound_aarch64` and
# `OptimizerStaticRoute.refines` depend only on `propext`, `Classical.choice` and `Quot.sound`.
set -euo pipefail
HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"

python3 "$HERE/scripts/top_obligations.py" "$HERE/BeamcProofs/Top/Obligations.lean"

if [ "${1:-}" = "--axioms" ]; then
  cd "$HERE"
  lake build BeamcProofs.Top BeamcProofs.Top.OptimizerRoute BeamcProofs.Top.Witness >/dev/null
  tmp="$(mktemp -d)"
  cat > "$tmp/TopAxioms.lean" <<'EOF'
import BeamcProofs.Top
import BeamcProofs.Top.OptimizerRoute
import BeamcProofs.Top.Witness
#print axioms BeamcProofs.Top.compile_program_sound_x86_64
#print axioms BeamcProofs.Top.compile_program_sound_aarch64
#print axioms BeamcProofs.Top.OptimizerStaticRoute.refines
#print axioms BeamcProofs.Top.blocking_satisfiable
#print axioms BeamcProofs.Top.blocking_satisfiable_resumed
EOF
  out="$(lake env lean "$tmp/TopAxioms.lean" 2>&1)"
  rm -rf "$tmp"
  echo "$out"
  bad="$(echo "$out" | grep -o "depends on axioms: \[[^]]*\]" | sed 's/.*axioms: //' | tr -d '[] ' |
    tr ',' '\n' | grep -v -x -e propext -e Classical.choice -e Quot.sound -e '' || true)"
  if [ -n "$bad" ] || [ "$(echo "$out" | grep -c 'depends on axioms')" -ne 5 ]; then
    echo "top-obligations: unexpected axioms or missing theorem: $bad" >&2
    exit 1
  fi
  echo "top-obligations: axioms OK (propext, Classical.choice, Quot.sound only)"
fi
