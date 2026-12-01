#!/usr/bin/env bash
# Extract Lean models of `crates/beamc-core` slices with Charon + Aeneas.
#
#   bash proofs/scripts/extract.sh                 # regenerate every slice in place
#   bash proofs/scripts/extract.sh --slice abi     # one slice (repeatable)
#   bash proofs/scripts/extract.sh --check         # fail if the committed files are stale
#
# Every slice is a `charon cargo --preset=aeneas --start-from ...` call graph (so it extracts
# in seconds instead of translating the whole crate), translated by
# `aeneas -backend lean -split-files` into `proofs/BeamcCore/<Slice>/{Types,Funs}.lean`.
# A slice must extract with zero Aeneas errors and no `FunsExternal` stubs; both are fatal.
# The generated files are never edited by hand.
set -euo pipefail

HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
REPO="$(cd "$HERE/.." && pwd)"
CRATE="$REPO/crates/beamc-core"
DEPS="$HERE/.deps"
WORK="$HERE/.extract"

CHECK=0
SLICES=()
while [ $# -gt 0 ]; do
  case "$1" in
    --check) CHECK=1 ;;
    --slice) shift; SLICES+=("$1") ;;
    --slice=*) SLICES+=("${1#--slice=}") ;;
    -h|--help) sed -n '2,12p' "$0"; exit 0 ;;
    *) echo "extract.sh: unknown argument $1" >&2; exit 2 ;;
  esac
  shift
done
ALL_SLICES=(abi encode opt)
if [ ${#SLICES[@]} -eq 0 ]; then SLICES=("${ALL_SLICES[@]}"); fi

# --- Slice definitions: output directory + Charon start points. ---------------------------

# Emitter methods of `impl <Ty>` in <file>: inherent impls are not `--start-from` patterns,
# so every `pub fn` of the impl block is listed explicitly.
impl_methods() { # <file> <Ty> <path prefix>
  awk -v ty="$2" '$0 ~ "^impl " ty " \\{" {f=1; next} f && /^}/ {f=0} f && /^    pub fn / {
    sub(/^    pub fn /, ""); sub(/[(<].*/, ""); print }' "$1" | sed "s|^|$3::$2::|"
}
# Free `pub fn` items of <file>.
free_fns() { # <file> <path prefix>
  awk '/^pub fn / { sub(/^pub fn /, ""); sub(/[(<].*/, ""); print }' "$1" | sed "s|^|$2::|"
}

slice_dir() {
  case "$1" in
    abi) echo "Abi" ;;
    encode) echo "Encode" ;;
    opt) echo "Opt" ;;
    *) echo "extract.sh: unknown slice '$1' (known: ${ALL_SLICES[*]})" >&2; exit 2 ;;
  esac
}

# Lean namespace of a slice. Slices are imported together by `BeamcProofs.lean`, so two
# slices must not translate the same Rust type (Aeneas' generated instance names are global).
slice_ns() {
  case "$1" in
    opt) echo "BeamcCore.Opt" ;;
    *) echo "beamc_core" ;;
  esac
}

slice_starts() {
  case "$1" in
    abi)
      # The frozen ABI contract + the per-target register roles (`mach::RegInfo`).
      echo "crate::abi"
      echo "crate::mach::X86_REGS"
      echo "crate::mach::A64_REGS"
      ;;
    encode)
      # Byte-level emitters of both backends + the little-endian buffer helpers they use.
      # The per-function drivers (`encode_function`, `finish_program`, ...) are not part of
      # this slice.
      local x86="$CRATE/src/encode/x86_64.rs" a64="$CRATE/src/encode/aarch64.rs"
      impl_methods "$x86" X86Emitter crate::encode::x86_64
      echo "crate::encode::x86_64::cond_code"
      impl_methods "$a64" A64Emitter crate::encode::aarch64 | grep -v '::fuse_mov$'
      free_fns "$a64" crate::encode::aarch64 | grep -vE '::(encode|encode_function_code|assemble_code)$'
      echo "crate::encode::aarch64::RET"
      echo "crate::encode::aarch64::BRK0"
      echo "crate::encode::aarch64::NOP"
      echo "crate::encode::put_u16"
      echo "crate::encode::put_u32"
      echo "crate::encode::put_u64"
      echo "crate::encode::patch_u32"
      echo "crate::encode::read_u32"
      ;;
    opt)
      # The O(N) witness checkers of `beamc-core`: exception-freedom analysis of the backend
      # (whole-program and cached-summary forms), the fact lattice + interval arithmetic of
      # the facts checker, and the register-allocation witness validator (table check +
      # SSA interference / call-spill check).
      echo "crate::mach::compute_nothrow_in"
      echo "crate::mach::compute_nothrow_from_summaries"
      echo "crate::mach::nothrow_summary"
      echo "crate::opt::facts::leq"
      echo "crate::opt::facts::join"
      echo "crate::opt::facts::meet"
      echo "crate::opt::facts::well_formed"
      echo "crate::opt::facts::arith_proven_small"
      echo "crate::opt::regcheck::check_assignments"
      echo "crate::opt::regcheck::allocatable"
      echo "crate::opt::regcheck::check_interference"
      ;;
  esac
}

# --- Toolchain. ---------------------------------------------------------------------------
if [ ! -x "$DEPS/bin/charon" ] || [ ! -x "$DEPS/bin/aeneas" ]; then
  bash "$HERE/scripts/setup-aeneas.sh"
fi
CHANNEL="$(sed -n 's/^channel = "\(.*\)"/\1/p' "$DEPS/rust-toolchain")"
export RUSTUP_TOOLCHAIN="$CHANNEL"
export PATH="$DEPS/bin:$HOME/.cargo/bin:$PATH"

mkdir -p "$WORK"
STATUS=0
for s in "${SLICES[@]}"; do
  dir="$(slice_dir "$s")"
  starts=()
  while IFS= read -r p; do starts+=(--start-from "$p"); done < <(slice_starts "$s")
  llbc="$WORK/$s.llbc"
  log="$WORK/$s.log"
  t0=$(date +%s.%N)
  ( cd "$CRATE" && charon cargo --preset=aeneas --sysroot default "${starts[@]}" \
      --dest-file "$llbc" ) >"$log" 2>&1 || { cat "$log" >&2; echo "extract.sh: charon failed on '$s'" >&2; exit 1; }
  out="$WORK/out-$s"
  rm -rf "$out"
  aeneas -backend lean -split-files -no-progress-bar -dest "$out" -subdir "BeamcCore/$dir" -namespace "$(slice_ns "$s")" \
    "$llbc" >>"$log" 2>&1 || true
  if grep -q 'Error' "$log" || [ ! -f "$out/BeamcCore/$dir/Funs.lean" ]; then
    grep -A3 'Error' "$log" >&2 || cat "$log" >&2
    echo "extract.sh: aeneas reported errors on slice '$s'" >&2
    exit 1
  fi
  if ls "$out/BeamcCore/$dir"/FunsExternal* >/dev/null 2>&1 || ls "$out/BeamcCore/$dir"/TypesExternal* >/dev/null 2>&1; then
    echo "extract.sh: slice '$s' needs external stubs:" >&2
    ls "$out/BeamcCore/$dir" >&2
    exit 1
  fi
  t1=$(date +%s.%N)
  dst="$HERE/BeamcCore/$dir"
  if [ "$CHECK" -eq 1 ]; then
    if diff -r "$out/BeamcCore/$dir" "$dst" >"$WORK/$s.diff" 2>&1; then
      printf 'extract.sh: %-7s up to date (%.1fs)\n' "$s" "$(awk -v a="$t0" -v b="$t1" 'BEGIN{print b-a}')"
    else
      head -n 40 "$WORK/$s.diff" >&2
      echo "extract.sh: proofs/BeamcCore/$dir is stale: run proofs/scripts/extract.sh --slice $s" >&2
      STATUS=1
    fi
  else
    rm -rf "$dst"
    mkdir -p "$(dirname "$dst")"
    cp -r "$out/BeamcCore/$dir" "$dst"
    printf 'extract.sh: %-7s -> proofs/BeamcCore/%s (%.1fs)\n' "$s" "$dir" "$(awk -v a="$t0" -v b="$t1" 'BEGIN{print b-a}')"
  fi
done
exit $STATUS
