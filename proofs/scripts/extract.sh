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
# A slice must extract with zero Aeneas errors; both are fatal. External stubs are fatal too,
# except for slices listed in `slice_externals`: those commit hand-written, axiom-free
# `FunsExternal.lean` / `TypesExternal.lean` models of the Rust std functions/types Aeneas does not
# model yet, and every symbol Aeneas asks for must be *defined* there (no `axiom`; `audit.sh`
# also rejects `axiom`/`sorry` in `BeamcCore/**`). The generated files are never edited by hand.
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
ALL_SLICES=(abi encode opt beam)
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
    beam) echo "Beam" ;;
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
      # The per-op "ops to bytes" core (`emit_ops` -> `emit_op`; names and errors stay outside).
      echo "crate::encode::x86_64::emit_ops"
      impl_methods "$a64" A64Emitter crate::encode::aarch64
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
      echo "crate::opt::facts::check_function"
      echo "crate::opt::regcheck::check_assignments"
      echo "crate::opt::regcheck::allocatable"
      echo "crate::opt::regcheck::check_interference"
      echo "crate::opt::regcheck::liveness_is_postfix"
      echo "crate::opt::regcheck::missing_location"
      echo "crate::opt::escape::read_only_uses"
      echo "crate::opt::escape::read_only_uses_idx"
      echo "crate::opt::escape::verify_noescape"
      echo "crate::opt::escape::unique_tree"
      echo "crate::opt::escape::reuse_ok"
      echo "crate::opt::escape::apply"
      echo "crate::opt::escape::sanitize_flags"
      # CoreSSA well-formedness checker (`verify_function` without its error string). It
      # lives in this slice because it translates the same `ssa` types (a second slice would
      # clash on Aeneas' global `instDiscriminant*` instance names).
      echo "crate::ssa::verify::verify_code"
      # Production lifter helpers carry only numeric operands and CoreSSA values.
      # The decoded BEAM types stay in the Beam slice.
      echo "crate::ssa::verify::compact_and_mark_loops_core"
      echo "crate::ssa::verify::compact_ids"
      echo "crate::ssa::lift::read_register"
      echo "crate::ssa::lift::write_register"
      echo "crate::ssa::lift::collect_edge_args"
      echo "crate::ssa::lift::collect_call_args"
      echo "crate::ssa::lift::finish_jump"
      echo "crate::ssa::lift::finish_branch"
      echo "crate::ssa::lift::finish_switch"
      echo "crate::ssa::lift::finish_return"
      echo "crate::ssa::lift::start_entry"
      echo "crate::ssa::lift::constant_instr"
      echo "crate::ssa::lift::comparison_instr"
      echo "crate::ssa::lift::make_tuple_instr"
      echo "crate::ssa::lift::tuple_element_instr"
      echo "crate::ssa::lift::cons_element_instr"
      echo "crate::ssa::lift::result_primitive"
      echo "crate::ssa::lift::effect_primitive"
      echo "crate::ssa::lift::map_put_instr"
      echo "crate::ssa::lift::record_update_instr"
      echo "crate::ssa::lift::bitstring_create_instr"
      echo "crate::ssa::lift::get_exception_instr"
      echo "crate::ssa::lift::bif_instr"
      echo "crate::ssa::lift::call_instr"
      echo "crate::ssa::lift::finish_tail_call"
      echo "crate::ssa::lift::make_fun_instr"
      echo "crate::ssa::lift::send_instr"
      echo "crate::ssa::lift::receive_peek_instr"
      echo "crate::ssa::lift::receive_wait_instr"
      echo "crate::ssa::lift::finish_raise"
      echo "crate::ssa::verify::mark_loop_header"
      # Literal relocation in lift_finish uses the same SSA instructions and functions.
      echo "crate::ssa::program::rebase_literals"
      echo "crate::ssa::program::stitch_lifted_functions"
      echo "crate::ssa::program::assemble_program"
      echo "crate::ssa::program::export_rows"
      echo "crate::ssa::program::resolve_on_load"
      # Inlining plan validation and application include the module-sensitive BIF guard.
      echo "crate::opt::inline::resolve"
      echo "crate::opt::inline::inline_site"
      echo "crate::opt::tco::tco"
      echo "crate::opt::fold::fold_instr"
      echo "crate::opt::fold::canon_cmps"
      echo "crate::opt::fold::fold_function"
      echo "crate::opt::fold::local_fixpoint"
      echo "crate::opt::fold::peephole"
      echo "crate::opt::cfg::reachable_set"
      echo "crate::opt::rewrite::remove_unreachable"
      echo "crate::opt::rewrite::dce"
      echo "crate::opt::rewrite::forward_single_pred_params"
      echo "crate::opt::gvn::gvn"
      echo "crate::opt::licm::licm"
      echo "crate::opt::dualabi::dual_abi"
      echo "crate::opt::dualabi::redirect_all"
      echo "crate::opt::sink::sink_boxes"
      echo "crate::opt::sroa::sroa"
      echo "crate::opt::sroa::sroa_phis"
      echo "crate::opt::bsm::hoist_starts"
      echo "crate::opt::unbox::unbox"
      echo "crate::opt::spec::spec_loops"
      echo "crate::opt::spec::unroll_counted"
      echo "crate::opt::specret::spec_return"
      ;;
    beam)
      # V1 frontend: `.beam` container, chunk parsers, compact-term reader, ETF, zlib, and
      # the structural validator (everything reachable from `decode_module`).
      echo "crate::beam::decode_module"
      echo "crate::beam::reader"
      ;;
  esac
}

# Extra `aeneas` flags per slice. `beam` needs `-loops-to-rec`: its loops are mutually
# recursive with functions (`read_arg`, `etf::term`), which the default `loop` combinator
# translation cannot express (`partial_fixpoint` monotonicity fails); `-sequential` keeps
# the translation time predictable on loaded machines.
slice_aeneas_flags() {
  case "$1" in
    beam) echo "-loops-to-rec -sequential" ;;
    *) echo "" ;;
  esac
}

# Slices that commit hand-written external models (see the header).
slice_externals() {
  case "$1" in
    beam|opt) return 0 ;;
    *) return 1 ;;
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
  if [ "$s" = opt ]; then
    # The derived clones of SSA instructions call this standard-library body.
    starts+=(--include 'core::option::{impl core::clone::Clone for core::option::Option<_>}::clone')
  fi
  llbc="$WORK/$s.llbc"
  log="$WORK/$s.log"
  t0=$(date +%s.%N)
  ( cd "$CRATE" && charon cargo --preset=aeneas --sysroot default "${starts[@]}" \
      --dest-file "$llbc" ) >"$log" 2>&1 || { cat "$log" >&2; echo "extract.sh: charon failed on '$s'" >&2; exit 1; }
  out="$WORK/out-$s"
  rm -rf "$out"
  rc=0
  # shellcheck disable=SC2046
  aeneas -backend lean -split-files -no-progress-bar $(slice_aeneas_flags "$s") -dest "$out" \
    -subdir "BeamcCore/$dir" -namespace "$(slice_ns "$s")" "$llbc" >>"$log" 2>&1 || rc=$?
  if [ "$rc" -ne 0 ] || grep -q 'Error' "$log" || [ ! -f "$out/BeamcCore/$dir/Funs.lean" ]; then
    echo "extract.sh: aeneas exit status $rc" >&2
    grep -A3 'Error' "$log" >&2 || cat "$log" >&2
    echo "extract.sh: aeneas reported errors on slice '$s'" >&2
    exit 1
  fi
  if [ "$s" = opt ]; then
    # The generated equality lives next to ValType.Bool, which shadows Lean's Bool.
    funs="$out/BeamcCore/$dir/Funs.lean"
    sed '/^def ssa\.ValType\.Insts\.CoreCmpPartialEqValType\.eq$/,/^[[:space:]]*let self1/ s/: Result Bool :=/: Result _root_.Bool :=/' \
      "$funs" >"$funs.tmp"
    mv "$funs.tmp" "$funs"
  fi
  dst="$HERE/BeamcCore/$dir"
  for tmpl in "$out/BeamcCore/$dir"/FunsExternal_Template.lean "$out/BeamcCore/$dir"/TypesExternal_Template.lean; do
    [ -f "$tmpl" ] || continue
    model="$(basename "$tmpl" _Template.lean).lean"
    if ! slice_externals "$s"; then
      echo "extract.sh: slice '$s' needs external stubs:" >&2
      ls "$out/BeamcCore/$dir" >&2
      exit 1
    fi
    if [ ! -f "$dst/$model" ]; then
      echo "extract.sh: slice '$s' needs a hand-written proofs/BeamcCore/$dir/$model" >&2
      exit 1
    fi
    # Every external Aeneas asks for must be defined (not postulated) by the committed model.
    for name in $(sed -n 's/^axiom \([^ ]*\).*/\1/p' "$tmpl"); do
      if ! grep -qE "^(def|structure|abbrev|inductive) $(printf '%s' "$name" | sed 's/[.]/[.]/g')( |$)" "$dst/$model"; then
        echo "extract.sh: proofs/BeamcCore/$dir/$model does not define $name" >&2
        exit 1
      fi
    done
    rm "$tmpl"
    cp "$dst/$model" "$out/BeamcCore/$dir/$model"
  done
  for model in FunsExternal.lean TypesExternal.lean; do
    if [ -f "$dst/$model" ] && [ ! -f "$out/BeamcCore/$dir/$model" ]; then
      echo "extract.sh: proofs/BeamcCore/$dir/$model is no longer needed: delete it" >&2
      exit 1
    fi
  done
  t1=$(date +%s.%N)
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
