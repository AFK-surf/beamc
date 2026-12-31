#!/usr/bin/env bash
# Differential fuzzing driver for AFK-surf/beamc formal specifications:
#   Pipeline A: Lean X86Isa / A64Isa / FloatArithmetic vs real Linux x86-64 CPU & QEMU AArch64
#   Pipeline B: Lean FullBeamSpec (+ beamc_core::beam::decode_module + DecodeBridge)
#               vs real OTP 29.1.2 `beam.smp` and native `beamc` + `libbeamrt.a`
#
# Usage:
#   bash proofs/scripts/diff-fuzz.sh --smoke   # Fast regression gate (<15s once built)
#   bash proofs/scripts/diff-fuzz.sh --full    # Full run (50k x86 + 50k AArch64 + 1k+ BEAM)
#   bash proofs/scripts/diff-fuzz.sh --isa-only --full
#   bash proofs/scripts/diff-fuzz.sh --beam-only --full
set -euo pipefail

HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
REPO="$(cd "$HERE/.." && pwd)"
TOOLS="$REPO/tools/diff-fuzz"
BUILD="$HERE/.lake/diff-fuzz"
LEAN_BIN="$HERE/.lake/build/bin"

export PATH="$HOME/.elan/bin:$HOME/.cargo/bin:$PATH"

MODE="smoke"
RUN_ISA=1
RUN_BEAM=1
ISA_SEL="both"
SEED=20261201
WORKERS="$(nproc 2>/dev/null || echo 4)"
if [ "$WORKERS" -gt 8 ]; then WORKERS=8; fi

while [ $# -gt 0 ]; do
  case "$1" in
    --smoke) MODE="smoke" ;;
    --full) MODE="full" ;;
    --isa-only) RUN_ISA=1; RUN_BEAM=0 ;;
    --beam-only) RUN_ISA=0; RUN_BEAM=1 ;;
    --x86-only) RUN_ISA=1; RUN_BEAM=0; ISA_SEL="x86" ;;
    --a64-only) RUN_ISA=1; RUN_BEAM=0; ISA_SEL="a64" ;;
    --seed) shift; SEED="$1" ;;
    --workers) shift; WORKERS="$1" ;;
    -h|--help) sed -n '2,12p' "$0"; exit 0 ;;
    *) echo "diff-fuzz.sh: unknown argument $1" >&2; exit 2 ;;
  esac
  shift
done

if [ "$MODE" = "smoke" ]; then
  ISA_COUNT=500
  BEAM_COUNT=60
  BEAM_BATCH=20
else
  ISA_COUNT=50000
  BEAM_COUNT=1080
  BEAM_BATCH=45
fi

# Locate OTP 29 (`OTP_BIN` env override or `erlc` on PATH)
OTP_BIN="${OTP_BIN:-}"
if [ -z "$OTP_BIN" ] && command -v erlc >/dev/null 2>&1; then
  OTP_BIN="$(dirname "$(command -v erlc)")"
fi

# Pick Cargo toolchain (prefer +stable if installed, since beamrt needs stabilized c_variadic)
CARGO_CMD=(cargo)
if command -v rustup >/dev/null 2>&1 && rustup toolchain list | grep -q '^stable'; then
  CARGO_CMD=(cargo +stable)
fi

mkdir -p "$BUILD"

# Build C harnesses
if [ "$RUN_ISA" -eq 1 ]; then
  if [ "$ISA_SEL" = "x86" ] || [ "$ISA_SEL" = "both" ]; then
    if [ ! -x "$BUILD/x86_harness" ] || [ "$TOOLS/x86_harness.c" -nt "$BUILD/x86_harness" ]; then
      gcc -O2 -Wall -Wextra -o "$BUILD/x86_harness" "$TOOLS/x86_harness.c"
    fi
  fi
  if [ "$ISA_SEL" = "a64" ] || [ "$ISA_SEL" = "both" ]; then
    if [ ! -x "$BUILD/a64_harness" ] || [ "$TOOLS/a64_harness.c" -nt "$BUILD/a64_harness" ]; then
      aarch64-linux-gnu-gcc -O2 -static -Wall -Wextra -o "$BUILD/a64_harness" "$TOOLS/a64_harness.c"
    fi
  fi
fi

# Build beamc-fuzz-helper (uses real beamc-core emit_ops + decode_module + decode_etf)
if [ ! -x "$BUILD/helper-target/release/beamc-fuzz-helper" ] || \
   [ "$TOOLS/beamc-fuzz-helper/src/main.rs" -nt "$BUILD/helper-target/release/beamc-fuzz-helper" ]; then
  "${CARGO_CMD[@]}" build --locked --release \
    --manifest-path "$TOOLS/beamc-fuzz-helper/Cargo.toml" \
    --target-dir "$BUILD/helper-target" >/dev/null
fi
ln -sf helper-target/release/beamc-fuzz-helper "$BUILD/beamc-fuzz-helper"

# Build beamc & libbeamrt.a if running Pipeline B
if [ "$RUN_BEAM" -eq 1 ]; then
  if [ -z "$OTP_BIN" ]; then
    echo "diff-fuzz.sh: OTP 29 erlc not found (put erlc on PATH or set OTP_BIN)" >&2
    exit 1
  fi
  if [ ! -x "$REPO/target/debug/beamc" ] || [ ! -f "$REPO/target/debug/libbeamrt.a" ]; then
    (cd "$REPO" && "${CARGO_CMD[@]}" build -p beamc-driver -p beamrt-static >/dev/null)
  fi
fi

# Build Lean native runners and regression proofs
LEAN_TARGETS=(BeamcProofs.DiffFuzz.Regressions)
if [ "$RUN_ISA" -eq 1 ]; then
  if [ "$ISA_SEL" = "x86" ] || [ "$ISA_SEL" = "both" ]; then
    LEAN_TARGETS+=(x86_diff_runner)
  fi
  if [ "$ISA_SEL" = "a64" ] || [ "$ISA_SEL" = "both" ]; then
    LEAN_TARGETS+=(a64_diff_runner)
  fi
fi
if [ "$RUN_BEAM" -eq 1 ]; then
  LEAN_TARGETS+=(beam_diff_runner)
fi

(cd "$HERE" && lake build "${LEAN_TARGETS[@]}")

STATUS=0
if [ "$RUN_ISA" -eq 1 ]; then
  echo "=== Pipeline A: ISA Differential Fuzzing ($MODE: $ISA_COUNT cases/ISA, seed=$SEED) ==="
  python3 "$TOOLS/diff_isa.py" \
    --isa "$ISA_SEL" \
    --count "$ISA_COUNT" \
    --seed "$SEED" \
    --workers "$WORKERS" \
    --build-dir "$BUILD" \
    --lean-bin-dir "$LEAN_BIN" \
    --json-out "$BUILD/isa_report_${MODE}.json" || STATUS=1
fi

if [ "$RUN_BEAM" -eq 1 ]; then
  echo "=== Pipeline B: BEAM 3-Way Differential Fuzzing ($MODE: $BEAM_COUNT modules, seed=$SEED) ==="
  python3 "$TOOLS/diff_beam.py" \
    --count "$BEAM_COUNT" \
    --seed "$SEED" \
    --batch-size "$BEAM_BATCH" \
    --workers "$WORKERS" \
    --otp-bin "$OTP_BIN" \
    --beamc-bin "$REPO/target/debug/beamc" \
    --beamrt-lib "$REPO/target/debug/libbeamrt.a" \
    --helper-bin "$BUILD/helper-target/release/beamc-fuzz-helper" \
    --lean-runner "$LEAN_BIN/beam_diff_runner" \
    --json-out "$BUILD/beam_report_${MODE}.json" || STATUS=1
fi

exit $STATUS
