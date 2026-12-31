#!/usr/bin/env bash
# Extract Lean models of `crates/beamc-core` slices with Charon + Aeneas.
#
#   bash proofs/scripts/extract.sh                 # regenerate every slice in place
#   bash proofs/scripts/extract.sh --slice abi     # one slice (repeatable)
#   bash proofs/scripts/extract.sh --slice opt-stages # driver stages using the current Opt model
#   bash proofs/scripts/extract.sh --slice lift   # production BEAM-to-SSA lifter
#   bash proofs/scripts/extract.sh --slice lower-rt   # lowering kernels sharing Opt SSA types
#   bash proofs/scripts/extract.sh --slice mach       # production register validation and Mach kernels
#   bash proofs/scripts/extract.sh --slice verify     # post-encoding validator encode::verify (V1.7c)
#   bash proofs/scripts/extract.sh --slice reflect    # beam::take_reflection_chunks, over the Beam slice's types
#   bash proofs/scripts/extract.sh --slice attach     # module_reflection::link_reflection (how attach links the reflection table)
#   bash proofs/scripts/extract.sh --slice orch       # compile_program's orchestration over the stage slices
#   bash proofs/scripts/extract.sh --slice mach-verify # the F0 selection checker mach_verify::linear
#   bash proofs/scripts/extract.sh --slice certcheck   # the cut checkers certcheck / certcheck_mach / certcheck_word
#   bash proofs/scripts/extract.sh --check         # fail if the committed files are stale
#   bash proofs/scripts/extract.sh --check-inputs  # Charon only: fail if an input changed (CI)
#   bash proofs/scripts/extract.sh --write-inputs  # Charon only: rewrite extract-inputs.json (merge train)
#   bash proofs/scripts/extract.sh --affected-since origin/main  # Charon only: slices whose inputs
#                                    # differ between that commit (or checkout dir) and the work tree
#
# Aeneas outputs are cached by input digest (`aeneas-normalize.sh`; ~/.cache/beamc-aeneas-out,
# `AENEAS_OUTPUT_CACHE=` turns it off); `--check` never uses the cache.
#
# Every slice is a `charon cargo --preset=aeneas --start-from ...` call graph (so it extracts
# in seconds instead of translating the whole crate), translated by
# `aeneas -backend lean -split-files` into `proofs/BeamcCore/<Slice>/{Types,Funs}.lean`.
# A slice must extract with zero Aeneas errors; both are fatal. External stubs are fatal too,
# except for slices listed in `slice_externals`: those commit hand-written, axiom-free
# `FunsExternal.lean` / `TypesExternal.lean` models of the Rust std functions/types Aeneas does not
# model yet, and every symbol Aeneas asks for must be *defined* there (no `axiom`; `audit.sh`
# also rejects `axiom`/`sorry` in `BeamcCore/**`). The generated files are never edited by hand.
#
# `Source:` comments keep the Rust file but not its line numbers (`aeneas-normalize.sh`), so an
# unrelated edit elsewhere in a file does not make the slices that extract from it stale. Every
# run ends with `check-slice-collisions.py`: no name may be emitted by two slices that a module
# opens together (that is an "Ambiguous term" in Lean).
#
# `proofs/BeamcCore/extract-inputs.json` records the digest of every Aeneas run's input (the
# normalized `.llbc`, Aeneas version and flags; `scripts/extract-inputs.py`). PRs do not edit it:
# the merge train recomputes it on the merged tree (`--write-inputs`, Charon only) and commits it
# with the pin, after `--check` showed the affected slices' models up to date; so on main the
# manifest always matches main's inputs, and `--check-inputs` (CI on main) runs only Charon and
# fails, naming the slice, when a Rust change reached an extracted item without the manifest (and
# so the models' check) following.
set -euo pipefail
# No extracted file comes near 8 GiB: a runaway start set fails here instead of filling the disk.
lim="$(ulimit -f)" # 512-byte blocks; only ever lowered
if [ "$lim" = unlimited ] || [ "$lim" -gt 16777216 ]; then ulimit -f 16777216; fi

HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
REPO="$(cd "$HERE/.." && pwd)"
CRATE="${EXTRACT_CRATE:-$REPO/crates/beamc-core}"
DEPS="$HERE/.deps"
WORK="$HERE/.lake/extract"

CHECK=0
INPUTS_ONLY=0
WRITE_INPUTS=0
AFFECTED_BASE=""
SLICES=()
while [ $# -gt 0 ]; do
  case "$1" in
    --check) CHECK=1 ;;
    --check-inputs) INPUTS_ONLY=1 ;;
    --slice) shift; SLICES+=("$1") ;;
    --slice=*) SLICES+=("${1#--slice=}") ;;
    --affected-since) shift; INPUTS_ONLY=1; AFFECTED_BASE="$1" ;;
    --affected-since=*) INPUTS_ONLY=1; AFFECTED_BASE="${1#--affected-since=}" ;;
    --write-inputs) INPUTS_ONLY=1; WRITE_INPUTS=1 ;;
    -h|--help) sed -n '2,20p' "$0"; exit 0 ;;
    *) echo "extract.sh: unknown argument $1" >&2; exit 2 ;;
  esac
  shift
done
ALL_SLICES=(abi encode opt beam lower-rt lift mach regcheck-ext bsm-ext verify reflect attach orch mach-verify certcheck)
if [ ${#SLICES[@]} -eq 0 ]; then SLICES=("${ALL_SLICES[@]}"); fi
# A check regenerates from scratch: it must not depend on a shared, mutable output cache.
if [ "$CHECK" -eq 1 ]; then export AENEAS_OUTPUT_CACHE=; fi

# --- Slice definitions: output directory + Charon start points. ---------------------------

# Emitter methods of `impl <Ty>` in <file>: inherent impls are not `--start-from` patterns,
# so every `pub fn` of the impl block is listed explicitly.
impl_methods() { # <file> <Ty> <path prefix>
  awk -v ty="$2" '$0 ~ "^impl " ty " \\{" {f=1; next} f && /^}/ {f=0} f && /^    pub fn / {
    sub(/^    pub fn /, ""); sub(/[(<].*/, ""); print }' "$1" | sed "s|^|$3::$2::|"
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

# Lean namespace of a slice. Slices are imported together by the health-check build
# (`BeamcProofsExtra` builds every module), so two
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
      # The free emitters, listed (a new `pub fn` there, e.g. a driver, must not become a start:
      # #1323's `encode_witness_with` pulled the whole encoder in and Charon wrote 144 GB).
      for f in \
        cond_code movz movn movk addsub_imm addsub_reg add_ext logic_reg logic_imm_enc madd msub \
        smulh sdiv ubfm sbfm fmov_d_x fmov_x_d fmov_d_d fneg ldr_d_uimm str_d_uimm ldur_d stur_d \
        ldr_d_reg str_d_reg fp_dp2 fsqrt fcmp fcvtzs scvtf cset b bl b_cond ldr_uimm str_uimm \
        ldur stur ldr_reg ldr_reg_sized rev ror_imm str_reg stp_pre stp_off ldp_post ldp_off adr \
        adrp mov_reg decode_bitmask encode_bitmask blr br emit_op emit_ops; do
        echo "crate::encode::aarch64::$f"
      done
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
      echo "crate::opt::rewrite::cleanup_then_schedule"
      echo "crate::opt::gvn::gvn"
      echo "crate::opt::licm::licm"
      echo "crate::opt::dualabi::dual_abi"
      echo "crate::opt::dualabi::redirect_all"
      echo "crate::opt::sink::sink_boxes"
      echo "crate::opt::sroa::sroa"
      echo "crate::opt::sroa::sroa_phis"
      echo "crate::opt::bsm::hoist_starts"
      echo "crate::opt::bsm::resume_known_starts"
      echo "crate::opt::unbox::unbox"
      echo "crate::opt::spec::spec_loops"
      echo "crate::opt::spec::unroll_counted"
      echo "crate::opt::specret::spec_return"
      ;;
    opt-stages)
      # Stages shared with the parallel driver and the checked sequential driver.
      echo "crate::opt::optimize_program"
      echo "crate::opt::optimize_program_with_stats"
      echo "crate::opt::opt_begin"
      echo "crate::opt::opt_begin_checked"
      echo "crate::opt::opt_begin_with_facts"
      echo "crate::opt::opt_checkpoint"
      echo "crate::opt::scalar_round"
      echo "crate::opt::add_scalar_stats"
      echo "crate::opt::opt_finish"
      echo "crate::opt::opt_verify_final"
      echo "crate::opt::opt_fold"
      echo "crate::opt::opt_fold_done"
      echo "crate::opt::opt_fail"
      echo "crate::opt::fold_one"
      echo "crate::opt::opt_inline_tco"
      echo "crate::opt::opt_inline"
      echo "crate::opt::tco_one"
      echo "crate::opt::opt_tco_done"
      echo "crate::opt::opt_sroa_dualabi"
      echo "crate::opt::opt_prepare_rounds"
      echo "crate::opt::rounds_enabled"
      echo "crate::opt::scalar_pre"
      echo "crate::opt::scalar_spec"
      echo "crate::opt::scalar_post"
      echo "crate::opt::opt_end_round"
      echo "crate::opt::finish_one"
      echo "crate::opt::opt_finish_flags"
      echo "crate::opt::soft_rt_ok_one"
      echo "crate::opt::opt_result"
      ;;
    beam)
      # V1 frontend: `.beam` container, chunk parsers, compact-term reader, ETF, zlib, and
      # the structural validator (everything reachable from `decode_module`).
      echo "crate::beam::decode_module"
      echo "crate::beam::check_fragment"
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
    beam|encode|opt) return 0 ;;
    *) return 1 ;;
  esac
}

# Generate the drivers while referring to the existing translations of their
# leaf passes. The Opt types keep the same namespace across both modules.
# Charon + Aeneas for the opt-stages drivers into $WORK/out-opt-stages. Its inputs are the
# drivers' bodies and the leaf passes' signatures, not the Opt slice's output, so the `opt` slice
# runs it first: an Aeneas error in a driver shows up in minutes, not after the Opt translation
# (~25 minutes). Done once per run (`--slice opt --slice opt-stages` reuses it).
OPT_STAGES_TRANSLATED=0
translate_opt_stages() {
  [ "$OPT_STAGES_TRANSLATED" -eq 1 ] && return 0
  # One manifest key whichever slice ran it (`--slice opt` or `--slice opt-stages`).
  local EXTRACT_SLICE=opt-stages
  export EXTRACT_SLICE
  local raw="$WORK/out-opt-stages" log="$WORK/opt-stages.log"
  local leaf entry
  local -a args=()
  while IFS= read -r entry; do args+=(--start-from "$entry"); done < <(slice_starts opt-stages)
  for leaf in fold::fold_function fold::canon_cmps fold::local_fixpoint fold::peephole \
    rewrite::cleanup rewrite::cleanup_then_schedule rewrite::forward_single_pred_params inline::inline_site tco::tco \
    bsm::hoist_starts bsm::resume_known_starts sroa::sroa sroa::sroa_phis dualabi::dual_abi dualabi::redirect_all \
    unbox::unbox spec::spec_loops gvn::gvn licm::licm sink::sink_boxes specret::spec_return \
    escape::apply escape::sanitize_flags inline::resolve; do
    args+=(--opaque "crate::opt::$leaf")
  done
  args+=(--opaque crate::ssa::verify::verify_code
    --include 'core::option::{impl core::clone::Clone for core::option::Option<_>}::clone')
  (cd "$CRATE" && charon cargo --preset=aeneas --sysroot default "${args[@]}" \
    --dest-file "$WORK/opt-stages.llbc") >"$log" 2>&1 || { cat "$log" >&2; return 1; }
  rm -rf "$raw"
  if ! aeneas -backend lean -split-files -no-progress-bar -sequential -dest "$raw" \
    -subdir BeamcCore/Opt -namespace BeamcCore.Opt "$WORK/opt-stages.llbc" >>"$log" 2>&1 ||
    grep -q 'Error' "$log"; then
    cat "$log" >&2
    return 1
  fi
  OPT_STAGES_TRANSLATED=1
}

# Merge the opt-stages translation into `StagesTypes.lean` / `Stages.lean` next to the Opt model.
extract_opt_stages() {
  local model="$1" destination="$2" raw="$WORK/out-opt-stages"
  translate_opt_stages || return 1

  python3 - "$HERE/scripts" "$raw/BeamcCore/Opt" "$model" "$destination" <<'PY'
from pathlib import Path
import re
import sys

sys.path.insert(0, sys.argv[1])
from project_common import EXTERNAL

generated, model, destination = map(Path, sys.argv[2:])
declaration = re.compile(
    r"^(?:@\[[^\n]*\] +)?(?:def|impl_def|structure|inductive|abbrev|instance) ([\w.]+)", re.M,
)
known = {
    name
    for filename in ("Types.lean", "Funs.lean", "FunsExternal.lean", "StagesExternal.lean")
    for name in declaration.findall((model / filename).read_text())
}
external = (generated / "FunsExternal_Template.lean").read_text()
if missing := set(EXTERNAL.findall(external)) - known:
    raise SystemExit("Unresolved Opt stage externals: " + ", ".join(sorted(missing)))

emitted = set()
for filename in ("Types.lean", "Funs.lean"):
    output = []
    source = (generated / filename).read_text()
    header, body = source.split("\nnamespace BeamcCore.Opt\n", 1)
    if not body.endswith("end BeamcCore.Opt\n"):
        raise SystemExit(f"Missing Opt namespace boundary in {filename}")
    for block in re.split(r"\n(?=/--)", body.removesuffix("end BeamcCore.Opt\n")):
        if not block.strip():
            continue
        names = set(declaration.findall(block))
        if not names or "mutual" in block.splitlines() or names & emitted:
            raise SystemExit(f"Unexpected generated declaration group in {filename}: {block[:120]}")
        if names <= known:
            continue
        if names & known:
            raise SystemExit(f"Opt stage declaration group overlaps with existing model: {names}")
        if any(name.startswith(("opt.opt_end_round_skipping", "opt.facts.CallInfo.new"))
               for name in names):
            # Aeneas emits this Rust local without escaping the Lean keyword.
            block = re.sub(r"\bgiven\b", "«given»", block)
        if any(name.startswith("opt.opt_begin") for name in names):
            # The generated witness argument shadows the Rust type namespace.
            block = re.sub(r"(?<![\w.])witness\.([A-Z]\w+)",
                           r"_root_.BeamcCore.Opt.witness.\1", block)
        output.append("\n".join(line.rstrip() for line in block.rstrip().splitlines()))
        emitted.update(names)

    if filename == "Types.lean":
        if "public import Aeneas\n" not in header:
            raise SystemExit("Unexpected Aeneas Opt stage type imports")
        header = header.replace("public import Aeneas\n", "public import BeamcCore.Opt.Funs\n")
        dest = "StagesTypes.lean"
    else:
        imports = "public import BeamcCore.Opt.Types\npublic import BeamcCore.Opt.FunsExternal"
        if imports not in header:
            raise SystemExit("Unexpected Aeneas Opt stage function imports")
        header = header.replace(imports, "public import BeamcCore.Opt.StagesExternal")
        dest = "Stages.lean"
    (destination / dest).write_text(
        header.rstrip() + "\n\nnamespace BeamcCore.Opt\n\n"
        + "\n\n".join(output) + "\n\nend BeamcCore.Opt\n"
    )
PY
}

# The Lift graph spans both frontend and SSA types. Translate its real
# dependencies, then import the canonical definitions already emitted by
# Beam, Abi, and Opt.
extract_lift() {
  local raw="$WORK/out-lift" generated="$WORK/lift" dst="$HERE/BeamcCore/Lift"
  local llbc="$WORK/lift.llbc" log="$WORK/lift.log" rec="$WORK/out-lift-rec"
  (cd "$CRATE" && charon cargo --preset=aeneas --sysroot default \
    --start-from crate::ssa::program::lift_program \
    --start-from crate::ssa::program::lift_program_mode \
    --start-from crate::ssa::program::lift_prepare_with_on_load \
    --start-from crate::ssa::program::lift_planned \
    --start-from crate::ssa::program::lift_finish \
    --start-from crate::ssa::program::check_narrow \
    --start-from crate::ssa::program::fun_index_table \
    --dest-file "$llbc") >"$log" 2>&1 || { cat "$log" >&2; return 1; }
  rm -rf "$raw"
  if ! aeneas -backend lean -split-files -no-progress-bar -sequential -dest "$raw" \
    -subdir BeamcCore/Lift -namespace BeamcCore.Lift "$llbc" >>"$log" 2>&1 ||
    grep -q 'Error' "$log"; then
    cat "$log" >&2
    return 1
  fi
  (cd "$CRATE" && charon cargo --preset=aeneas --sysroot default \
    --start-from crate::ssa::lift::max_reg_in --dest-file "$WORK/lift-rec.llbc") \
    >>"$log" 2>&1 || { cat "$log" >&2; return 1; }
  rm -rf "$rec"
  if ! aeneas -backend lean -split-files -no-progress-bar -sequential -loops-to-rec \
    -dest "$rec" -subdir BeamcCore/Lift -namespace BeamcCore.Lift "$WORK/lift-rec.llbc" \
    >>"$log" 2>&1 || grep -q 'Error' "$log"; then
    cat "$log" >&2
    return 1
  fi
  mkdir -p "$generated"
  python3 "$dst/project.py" "$raw/BeamcCore/Lift" "$rec/BeamcCore/Lift/Funs.lean" \
    "$HERE/BeamcCore" "$generated" || return 1
  if [ "$CHECK" -eq 1 ]; then
    diff -u "$dst/Types.lean" "$generated/Types.lean" &&
      diff -u "$dst/Funs.lean" "$generated/Funs.lean"
  else
    cp "$generated/Types.lean" "$generated/Funs.lean" "$dst/"
  fi
}

# `beam::take_reflection_chunks` (what `compile_program` changes in a decoded module), in its
# own slice so that the Beam slice and its many dependents stay as they are; `project-slice.py`
# drops the Beam types it translates again and qualifies their uses.
extract_reflect() {
  local raw="$WORK/out-reflect" generated="$WORK/reflect" dst="$HERE/BeamcCore/Reflect"
  local llbc="$WORK/reflect.llbc" log="$WORK/reflect.log"
  (cd "$CRATE" && charon cargo --preset=aeneas --sysroot default \
    --start-from crate::beam::take_reflection_chunks --dest-file "$llbc") >"$log" 2>&1 ||
    { cat "$log" >&2; return 1; }
  rm -rf "$raw"
  if ! aeneas -backend lean -split-files -no-progress-bar -sequential -dest "$raw" \
    -subdir BeamcCore/Reflect -namespace BeamcCore.Reflect "$llbc" >>"$log" 2>&1 ||
    grep -q 'Error' "$log"; then
    cat "$log" >&2
    return 1
  fi
  rm -rf "$generated"
  mkdir -p "$generated"
  python3 "$HERE/scripts/project-slice.py" "$raw/BeamcCore/Reflect" "$HERE/BeamcCore" "$generated" \
    BeamcCore.Reflect || return 1
  if [ "$CHECK" -eq 1 ]; then
    diff -u "$dst/Types.lean" "$generated/Types.lean" &&
      diff -u "$dst/Funs.lean" "$generated/Funs.lean"
  else
    mkdir -p "$dst"
    cp "$generated/Types.lean" "$generated/Funs.lean" "$dst/"
  fi
}

# `module_reflection::link_reflection`: how `attach` links the reflection table into `.rodata`
# behind the export table. The rest of `attach` (export symbol lookup, table contents, local fun
# rows, atom bookkeeping) reaches `CompiledProgram` only through shared borrows and
# `&mut reflection_atoms` (`META-EXTRACT-ENCODE`).
extract_attach() {
  local raw="$WORK/out-attach" generated="$WORK/attach" dst="$HERE/BeamcCore/Attach"
  local llbc="$WORK/attach.llbc" log="$WORK/attach.log"
  (cd "$CRATE" && charon cargo --preset=aeneas --sysroot default \
    --start-from crate::module_reflection::link_reflection \
    --dest-file "$llbc") >"$log" 2>&1 || { cat "$log" >&2; return 1; }
  rm -rf "$raw"
  if ! aeneas -backend lean -split-files -no-progress-bar -sequential -dest "$raw" \
    -subdir BeamcCore/Attach -namespace BeamcCore.Attach "$llbc" >>"$log" 2>&1 ||
    grep -q 'Error' "$log"; then
    cat "$log" >&2
    return 1
  fi
  rm -rf "$generated"
  mkdir -p "$generated"
  python3 "$HERE/scripts/project-slice.py" "$raw/BeamcCore/Attach" "$HERE/BeamcCore" "$generated" \
    BeamcCore.Attach || return 1
  if [ "$CHECK" -eq 1 ]; then
    diff -u "$dst/Types.lean" "$generated/Types.lean" &&
      diff -u "$dst/Funs.lean" "$generated/Funs.lean"
  else
    mkdir -p "$dst"
    cp "$generated/Types.lean" "$generated/Funs.lean" "$dst/"
  fi
}

# `compile_program_with` (the orchestration of `compile_program`) and `build_mode::CERTIFIED_BUILD`:
# its stage calls (including the encoding validator `verify_encoded_layout`, the export-table
# lookup `export_table_offset` and `link_reflection`, translated by the verify and attach slices) and the `Clone` impls of the SSA types the certified re-check copies are
# `--opaque` and resolved by `BeamcCore/Orch/FunsExternal.lean` to the existing translations;
# `project-slice.py` drops the types the stage slices already translate and qualifies the rest.
extract_orch() {
  local raw="$WORK/out-orch" generated="$WORK/orch" dst="$HERE/BeamcCore/Orch"
  local llbc="$WORK/orch.llbc" log="$WORK/orch.log"
  (cd "$CRATE" && charon cargo --preset=aeneas --sysroot default \
    --start-from crate::compile_program_with \
    --start-from crate::build_mode::CERTIFIED_BUILD \
    --opaque crate::beam::decode_module \
    --opaque crate::beam::check_fragment \
    --opaque crate::beam::take_reflection_chunks \
    --opaque crate::ssa::program::lift_program_mode \
    --opaque crate::ssa::program::check_narrow \
    --opaque crate::ssa::program::fun_index_table \
    --opaque crate::opt::wf::check_program \
    --opaque crate::opt::optimize_program \
    --opaque crate::lower_rt::lower_program_mode \
    --opaque crate::opt::wf::check_function \
    --opaque crate::ssa::verify::verify_code \
    --opaque 'crate::ssa::{impl core::clone::Clone for crate::ssa::SsaFunction}' \
    --opaque 'crate::ssa::{impl core::clone::Clone for crate::ssa::LitNode}' \
    --opaque 'crate::ssa::{impl core::clone::Clone for crate::ssa::FuncId}' \
    --opaque 'crate::ssa::{impl core::clone::Clone for crate::ssa::SsaRecordDef}' \
    --opaque crate::mach::select_and_validate_mode \
    --opaque crate::mach::match_read::facts::compute_match_ctx_params_with_external \
    --opaque crate::mach_verify::linear::check_program_strict \
    --opaque crate::certcheck_mach::path_check::check_program_cut \
    --opaque crate::encode::verify::verify_encoded_layout \
    --opaque crate::encode::verify::verify_encoded_layout_certified \
    --opaque crate::encode::verify::export_table_offset \
    --opaque crate::module_reflection::link_reflection \
    --dest-file "$llbc") >"$log" 2>&1 || { cat "$log" >&2; return 1; }
  rm -rf "$raw"
  if ! aeneas -backend lean -split-files -no-progress-bar -sequential -dest "$raw" \
    -subdir BeamcCore/Orch -namespace BeamcCore.Orch "$llbc" >>"$log" 2>&1 ||
    grep -q 'Error' "$log"; then
    cat "$log" >&2
    return 1
  fi
  rm -rf "$generated"
  mkdir -p "$generated"
  python3 "$HERE/scripts/project-slice.py" "$raw/BeamcCore/Orch" "$HERE/BeamcCore" "$generated" \
    BeamcCore.Orch || return 1
  if [ "$CHECK" -eq 1 ]; then
    diff -u "$dst/Types.lean" "$generated/Types.lean" &&
      diff -u "$dst/Funs.lean" "$generated/Funs.lean"
  else
    mkdir -p "$dst"
    cp "$generated/Types.lean" "$generated/Funs.lean" "$dst/"
  fi
}

# The F0 selection checker (`mach_verify::linear::linear_check`), the certified build's gate
# (`linear_check_certified`: `cert::check_func_cert`'s verdict on linear_check's certificate) and
# its strict whole-program check (`check_program_strict`, `certify`, `strict_result`). The certificate checks and
# helpers it calls are translated by the stage slices: they are `--opaque` here and
# `BeamcCore/MachVerify/FunsExternal.lean` resolves them to those translations;
# `project-slice.py` drops the types the stage slices already translate and qualifies the rest.
MACH_VERIFY_OPAQUE=(
  crate::abi::encode_atom
  crate::abi::encode_small
  crate::abi_names::direct_bif::call_key
  crate::abi_names::direct_bif::lookup
  crate::beam::keys::cmp_bytes
  crate::lower_rt::bs_webs_lv
  crate::lower_rt::compute_liveness
  crate::lower_rt::stackmap_check::verify_lower_rt
  crate::mach::csr_regs
  crate::mach::reg_info
  crate::mach::validate_regalloc_w
)
extract_mach_verify() {
  local raw="$WORK/out-mach-verify" generated="$WORK/mach-verify" dst="$HERE/BeamcCore/MachVerify"
  local llbc="$WORK/mach-verify.llbc" log="$WORK/mach-verify.log" item
  local -a args=(--start-from crate::mach_verify::linear::linear_check
    --start-from crate::mach_verify::linear::check_program_strict
    --start-from crate::mach_verify::linear::linear_check_certified
    --start-from crate::mach_verify::linear::certify
    --start-from crate::mach_verify::linear::strict_result
    --start-from crate::mach_verify::linear::table::arg_row_from
    --start-from crate::mach_verify::cert::check_func_cert)
  for item in "${MACH_VERIFY_OPAQUE[@]}"; do args+=(--opaque "$item"); done
  (cd "$CRATE" && charon cargo --preset=aeneas --sysroot default "${args[@]}" \
    --dest-file "$llbc") >"$log" 2>&1 || { cat "$log" >&2; return 1; }
  rm -rf "$raw"
  # `-loops-to-rec`: the template walk is mutually recursive with its loops (as in `beam`).
  if ! aeneas -backend lean -split-files -no-progress-bar -sequential -loops-to-rec -dest "$raw" \
    -subdir BeamcCore/MachVerify -namespace BeamcCore.MachVerify "$llbc" >>"$log" 2>&1 ||
    grep -q 'Error' "$log"; then
    cat "$log" >&2
    return 1
  fi
  rm -rf "$generated"
  mkdir -p "$generated"
  python3 "$HERE/scripts/project-slice.py" "$raw/BeamcCore/MachVerify" "$HERE/BeamcCore" "$generated" \
    BeamcCore.MachVerify || return 1
  if [ "$CHECK" -eq 1 ]; then
    diff -u "$dst/Types.lean" "$generated/Types.lean" &&
      diff -u "$dst/Funs.lean" "$generated/Funs.lean"
  else
    mkdir -p "$dst"
    cp "$generated/Types.lean" "$generated/Funs.lean" "$dst/"
  fi
}

# ssa_sym.ssa.type_test_code lives inside ssa_sym, where ssa.type_test_code resolves to itself.
qualify_type_test_code() {
  local funs="$1" ns="$2"
  sed "/^def ssa_sym\.ssa\.type_test_code /,/^$/ s/let i ← ssa\.type_test_code t/let i ← _root_.${ns}.ssa.type_test_code t/" \
    "$funs" >"$funs.tmp" || return 1
  mv "$funs.tmp" "$funs"
}

# The cut checkers (`certcheck::check_ssa` / `check_ssa_work`, `certcheck_mach::path_check::check_mach`,
# with `certcheck_word`, `certfmt`, `opt_verify::{cut,seg}`), the widening's selection gate.
# `opt_verify::shape` and `ssa::verify` are the Opt slice's: they are `--opaque` here and
# `BeamcCore/CertCheck/FunsExternal.lean` resolves them to those translations; `project-slice.py`
# drops the types the stage slices already translate. The symbolic arena's methods
# (`ssa_sym::sym::Arena`) are translated here, over the Opt slice's `Arena` type: the Opt slice
# translates only `new` / `clear` / `intern` / `grow` of them, not `get` / `val` / `add` / ...
# The E2 Mach-side segment producer `mach_verify::segprod::produce` is in the same slice, so the
# producer and the checker share one `Arena` / `opt_verify::seg` translation; `mach::reg_info`,
# `abi_names::direct_bif::lookup` and `ssa::bifs::resolves_to_bif` are the Mach / Lift slices'
# (`--opaque` here, resolved in `FunsExternal.lean`).
extract_certcheck() {
  local raw="$WORK/out-certcheck" generated="$WORK/certcheck" dst="$HERE/BeamcCore/CertCheck"
  local llbc="$WORK/certcheck.llbc" log="$WORK/certcheck.log"
  local -a args=(--start-from crate::certcheck::check_ssa
    --start-from crate::certcheck::check_ssa_work
    --start-from crate::certcheck_mach::path_check::check_mach
    --start-from crate::mach_verify::segprod::produce
    --start-from crate::certcheck_mach::path_check::check_program_cut
    --opaque crate::mach::reg_info
    --opaque crate::abi_names::direct_bif::lookup
    --opaque crate::ssa::bifs::resolves_to_bif
    --opaque crate::opt_verify::shape
    --opaque crate::ssa::verify)
  (cd "$CRATE" && charon cargo --preset=aeneas --sysroot default "${args[@]}" \
    --dest-file "$llbc") >"$log" 2>&1 || { cat "$log" >&2; return 1; }
  rm -rf "$raw"
  if ! aeneas -backend lean -split-files -no-progress-bar -sequential -dest "$raw" \
    -subdir BeamcCore/CertCheck -namespace BeamcCore.CertCheck "$llbc" >>"$log" 2>&1 ||
    grep -q 'Error' "$log"; then
    cat "$log" >&2
    return 1
  fi
  rm -rf "$generated"
  mkdir -p "$generated"
  python3 "$HERE/scripts/project-slice.py" "$raw/BeamcCore/CertCheck" "$HERE/BeamcCore" "$generated" \
    BeamcCore.CertCheck || return 1
  qualify_type_test_code "$generated/Funs.lean" BeamcCore.CertCheck || return 1
  if [ "$CHECK" -eq 1 ]; then
    diff -u "$dst/Types.lean" "$generated/Types.lean" &&
      diff -u "$dst/Funs.lean" "$generated/Funs.lean"
  else
    mkdir -p "$dst"
    cp "$generated/Types.lean" "$generated/Funs.lean" "$dst/"
  fi
}

# Extract one `--opaque`-bounded sub-slice of `crate::mach` into `$WORK/out-mach-<name>`.
extract_mach_part() {
  local name="$1" starts="$2" opaques="$3"
  local raw="$WORK/out-mach-$name" llbc="$WORK/mach-$name.llbc" log="$WORK/mach-$name.log"
  local sym args=()
  for sym in $starts; do
    args+=(--start-from "crate::mach::$sym")
  done
  for sym in $opaques; do
    args+=(--opaque "crate::mach::$sym")
  done
  # The selector clones SSA instructions containing optional operands.
  args+=(--include 'core::option::{impl core::clone::Clone for core::option::Option<_>}::clone')
  (cd "$CRATE" && charon cargo --preset=aeneas --sysroot default "${args[@]}" \
    --dest-file "$llbc") >"$log" 2>&1 || { cat "$log" >&2; return 1; }
  rm -rf "$raw"
  if ! OCAMLRUNPARAM="${OCAMLRUNPARAM:-o=80,O=500,s=2M}" \
    aeneas -backend lean -split-files -no-progress-bar -sequential \
      -dest "$raw" -subdir BeamcCore/Mach -namespace BeamcCore.Mach "$llbc" >>"$log" 2>&1 ||
    grep -q 'Error' "$log"; then
    cat "$log" >&2
    return 1
  fi
}

# The production Mach kernels exercise the ABI, SSA and emitter types already
# owned by other slices. Extract `crate::mach` as 16 acyclic `--opaque`
# sub-slices in bottom-up topological order so each Aeneas invocation stays
# small and memory-bounded, then verify and merge them via `project-mach.py`.
extract_mach() {
  local generated="$WORK/mach" dst="$HERE/BeamcCore/Mach"
  local -a raw_dirs=()
  local part_spec name starts opaques
  local -a parts=(
    "s1-base|validate_regalloc_w reg_allowed freg_allowed find_witness parallel_move map_safepoints frame_size_for reg_info arg_loc ret_loc select_regalloc make_plan recolor call_rt|"
    "s2-bs|sel_bs_inline bs_inline_web|call_rt parallel_move"
    "s3a1-heapmatch|heap_match::select|call_rt parallel_move"
    "s3a2-heapbs|hot_path::select_heap_or_generic|call_rt parallel_move heap_match::select"
    "s3b-map|hot_path::select_map_primitive|call_rt parallel_move"
    "s3c-fallback|hot_path::sel_prim_fallback|call_rt parallel_move hot_path::select_heap_or_generic hot_path::select_map_primitive"
    "s4a-bif|sel_bif|call_rt parallel_move"
    "s4b-guard|type_guard::select|call_rt parallel_move"
    "s4c1-flatmap|inline_bif::sel_flatmap_bif inline_bif::sel_element inline_bif::sel_small_cmp inline_bif::sel_binary_to_integer|call_rt parallel_move"
    "s4c2-callbif|inline_bif::sel_call_bif|call_rt parallel_move inline_bif::sel_flatmap_bif inline_bif::sel_element inline_bif::sel_small_cmp inline_bif::sel_binary_to_integer"
    "s5-prim|sel_prim|sel_bs_inline bs_inline_web hot_path::sel_prim_fallback sel_bif type_guard::select call_rt parallel_move"
    "s6a-peephole|peephole::run forward_spill_loads entry_guard|call_rt parallel_move"
    "s6b-branch|sel_branch emit_compare sel_switch|call_rt parallel_move sel_prim hot_path::sel_prim_fallback type_guard::select"
    "s7-instr|sel_instr|parallel_move call_rt sel_prim inline_bif::sel_call_bif hot_path::sel_prim_fallback type_guard::select sel_branch emit_compare sel_switch"
    "s8a-selterm|sel_term|call_rt parallel_move sel_branch emit_compare sel_switch sel_prim sel_instr inline_bif::sel_call_bif"
    "s8b-selectfn|select_function select_and_validate|call_rt parallel_move validate_regalloc_w select_regalloc make_plan recolor map_safepoints sel_prim sel_instr sel_term sel_branch emit_compare sel_switch peephole::run forward_spill_loads entry_guard"
  )
  for part_spec in "${parts[@]}"; do
    IFS='|' read -r name starts opaques <<<"$part_spec"
    extract_mach_part "$name" "$starts" "$opaques" || return 1
    raw_dirs+=("$WORK/out-mach-$name/BeamcCore/Mach")
  done
  mkdir -p "$generated"
  python3 "$HERE/scripts/project-mach.py" "${raw_dirs[@]}" "$HERE/BeamcCore" "$generated" ||
    return 1
  if [ "$CHECK" -eq 1 ]; then
    diff -r -x FunsExternal.lean "$dst" "$generated"
  else
    mkdir -p "$dst"
    cp "$generated/Types.lean" "$generated/Funs.lean" "$dst/"
  fi
}

# The post-encoding validator (`encode::verify::verify_encoded`, V1.7c). Its `--opaque` items
# (production encoder code it still calls) are the OPAQUE array of
# `scripts/check-verify-extractable.sh` (its INCLUDE array: modules inside them extracted anyway), the single source also counted by the scoreboard. The
# slice reuses the ABI, Encode, Opt, LowerRt and Mach models: `project-verify.py` keeps only
# the declarations no earlier slice emits; the externals are the hand-written
# `BeamcCore/Verify/{FunsExternal,TypesExternal}.lean` (std definitions, `opaque` production
# items, no axioms).
extract_verify() {
  local raw="$WORK/out-verify" llbc="$WORK/verify.llbc" log="$WORK/verify.log"
  local generated="$WORK/verify" dst="$HERE/BeamcCore/Verify" item
  local -a args=(--start-from crate::encode::verify::verify_encoded --start-from crate::encode::verify::verify_encoded_sites --start-from crate::encode::verify::objtab::verify_object_tables --start-from crate::encode::verify::objlits::verify_object_literals --start-from crate::encode::verify::objlits::snapshot --start-from crate::encode::verify::export_table_offset --start-from crate::encode::verify::verify_encoded_layout_certified)
  while IFS= read -r item; do args+=(--opaque "$item"); done < <(
    awk '/^OPAQUE=\(/{f=1; next} f && /^\)/{f=0} f {gsub(/[ \t]/, ""); if ($0 != "") print}' \
      "$REPO/scripts/check-verify-extractable.sh")
  while IFS= read -r item; do args+=(--include "$item"); done < <(
    awk '/^INCLUDE=\(/{f=1; next} f && /^\)/{f=0} f {gsub(/[ \t]/, ""); if ($0 != "") print}' \
      "$REPO/scripts/check-verify-extractable.sh")
  ( cd "$CRATE" && charon cargo --preset=aeneas --sysroot default "${args[@]}" \
      --dest-file "$llbc" ) >"$log" 2>&1 || { cat "$log" >&2; echo "extract.sh: charon failed on 'verify'" >&2; return 1; }
  rm -rf "$raw"
  aeneas -backend lean -split-files -no-progress-bar -sequential -dest "$raw" \
    -subdir BeamcCore/Verify -namespace BeamcCore.Verify "$llbc" >>"$log" 2>&1 || {
    grep -A3 'Error' "$log" >&2; echo "extract.sh: aeneas failed on 'verify'" >&2; return 1; }
  if grep -q 'Error' "$log"; then
    grep -A3 'Error' "$log" >&2
    echo "extract.sh: aeneas reported errors on slice 'verify'" >&2
    return 1
  fi
  rm -rf "$generated"
  mkdir -p "$generated"
  python3 "$HERE/scripts/project-verify.py" "$raw/BeamcCore/Verify" "$HERE/BeamcCore" "$generated" ||
    return 1
  if [ "$CHECK" -eq 1 ]; then
    diff -u "$dst/Types.lean" "$generated/Types.lean" && diff -u "$dst/Funs.lean" "$generated/Funs.lean"
  else
    mkdir -p "$dst"
    cp "$generated/Types.lean" "$generated/Funs.lean" "$dst/"
  fi
}

# Incremental regcheck extension (`check_assignments_mach`, `build_loc_tables`)
# reusing the canonical `BeamcCore.Opt` model in seconds.
extract_regcheck_ext() {
  local raw="$WORK/out-regcheck-ext" dst="$HERE/BeamcCore/Opt/RegCheckExt.lean"
  local llbc="$WORK/regcheck-ext.llbc" log="$WORK/regcheck-ext.log"
  local generated="$WORK/RegCheckExt.lean"
  (cd "$CRATE" && charon cargo --preset=aeneas --sysroot default \
    --start-from crate::opt::regcheck::check_assignments_mach \
    --start-from crate::opt::regcheck::build_loc_tables \
    --dest-file "$llbc") >"$log" 2>&1 || { cat "$log" >&2; return 1; }
  rm -rf "$raw"
  if ! aeneas -backend lean -split-files -no-progress-bar -sequential \
    -dest "$raw" -subdir BeamcCore/Opt -namespace BeamcCore.Opt "$llbc" >>"$log" 2>&1 ||
    grep -q 'Error' "$log"; then
    cat "$log" >&2
    return 1
  fi
  python3 "$HERE/scripts/project-opt-ext.py" "$raw/BeamcCore/Opt" "$HERE/BeamcCore/Opt" \
    "$generated" BeamcCore.Opt strict || return 1
  if [ "$CHECK" -eq 1 ]; then
    diff -u "$dst" "$generated"
  else
    cp "$generated" "$dst"
  fi
}

# Incremental bsm extension (PR #410 `sole_use_at_start` + updated `hoist_one`/`hoist_starts`)
# reusing unchanged helpers from `BeamcCore.Opt` in seconds.
extract_bsm_ext() {
  local raw="$WORK/out-bsm-ext" dst="$HERE/BeamcCore/Opt/BsmExt.lean"
  local llbc="$WORK/bsm-ext.llbc" log="$WORK/bsm-ext.log"
  local generated="$WORK/BsmExt.lean"
  (cd "$CRATE" && charon cargo --preset=aeneas --sysroot default \
    --start-from crate::opt::bsm::sole_use_at_start \
    --start-from crate::opt::bsm::hoist_one \
    --start-from crate::opt::bsm::hoist_starts \
    --opaque crate::opt::bsm::ctx_values \
    --opaque crate::opt::bsm::fail_region_clean \
    --opaque crate::opt::rewrite::in_edges \
    --opaque crate::opt::rewrite::apply_subst \
    --include 'core::option::{impl core::clone::Clone for core::option::Option<_>}::clone' \
    --dest-file "$llbc") >"$log" 2>&1 || { cat "$log" >&2; return 1; }
  rm -rf "$raw"
  if ! aeneas -backend lean -split-files -no-progress-bar -sequential \
    -dest "$raw" -subdir BeamcCore/Opt -namespace BeamcCore.Opt.BsmExt "$llbc" >>"$log" 2>&1 ||
    grep -q 'Error' "$log"; then
    cat "$log" >&2
    return 1
  fi
  python3 "$HERE/scripts/project-opt-ext.py" "$raw/BeamcCore/Opt" "$HERE/BeamcCore/Opt" \
    "$generated" BeamcCore.Opt.BsmExt allow-changed || return 1
  if [ "$CHECK" -eq 1 ]; then
    diff -u "$dst" "$generated"
  else
    cp "$generated" "$dst"
  fi
}

# --- Toolchain. ---------------------------------------------------------------------------
# (Re)install when missing or installed from another release (`.deps/bin/TAG`, written by
# setup-aeneas.sh; CI writes it too, so CI never runs setup-aeneas.sh).
WANT_TAG="$(sed -n 's/^AENEAS_TAG="\(.*\)"$/\1/p' "$HERE/scripts/setup-aeneas.sh")"
if [ ! -x "$DEPS/bin/charon" ] || [ ! -x "$DEPS/bin/aeneas" ] ||
   [ "$(cut -d' ' -f1 "$DEPS/bin/TAG" 2>/dev/null)" != "$WANT_TAG" ]; then
  bash "$HERE/scripts/setup-aeneas.sh" --tools-only
fi
CHANNEL="$(sed -n 's/^channel = "\(.*\)"/\1/p' "$DEPS/rust-toolchain")"
export RUSTUP_TOOLCHAIN="$CHANNEL"
export PATH="$DEPS/bin:$HOME/.cargo/bin:$PATH"
# shellcheck source=aeneas-normalize.sh
source "$HERE/scripts/aeneas-normalize.sh"

mkdir -p "$WORK"
export EXTRACT_INPUTS_PY="$HERE/scripts/extract-inputs.py"
MANIFEST="$HERE/BeamcCore/extract-inputs.json"
if [ "$INPUTS_ONLY" -eq 1 ]; then
  # Each slice runs in a child extract.sh whose `aeneas` only records the input digest and whose
  # `python3` post-processing is skipped (there is no Aeneas output to post-process).
  export EXTRACT_INPUTS_MODE=check
  python3() { if [ "${EXTRACT_INPUTS_MODE:-}" = check ]; then return 0; fi; command python3 "$@"; }
  export -f python3
  collect_inputs() { # <log> <label>: Charon for every slice, input digests into <log>
    export EXTRACT_INPUTS_LOG="$1"
    : >"$EXTRACT_INPUTS_LOG"
    for s in "${SLICES[@]}"; do
      t0=$(date +%s)
      # --check: every sub-extractor compares instead of copying, so the missing Aeneas output
      # can never replace a committed model.
      EXTRACT_SLICE="$s" bash "$0" --check --slice "$s" >"$WORK/inputs-$2-$s.out" 2>&1 || true
      echo "extract.sh: inputs of $s at $2 ($(( $(date +%s) - t0 ))s)"
    done
  }
  collect_inputs "$WORK/inputs.log" head
  if [ "$WRITE_INPUTS" -eq 1 ]; then
    # The merge train's tail step: the manifest is recomputed from the merged tree (PRs do not
    # edit it). Refuses to write when a slice's Charon run failed part-way.
    command python3 "$EXTRACT_INPUTS_PY" write "$MANIFEST" "$EXTRACT_INPUTS_LOG" "${SLICES[@]}"
    exit $?
  fi
  if [ -z "$AFFECTED_BASE" ]; then
    if command python3 "$EXTRACT_INPUTS_PY" check "$MANIFEST" "$EXTRACT_INPUTS_LOG" "${SLICES[@]}"; then
      exit 0
    fi
    echo "extract.sh: Charon output of each slice: $WORK/inputs-head-<slice>.out" >&2
    exit 1
  fi
  # --affected-since: the same digests for the crate at AFFECTED_BASE, under this work tree's slice
  # definitions. Those definitions and the post-processing are part of every slice's input, so
  # when the extraction tooling itself differs from the base, every slice is affected.
  tooling=$(command python3 "$EXTRACT_INPUTS_PY" tooling-files)
  if [ -d "$AFFECTED_BASE" ]; then
    differs=""
    for f in $tooling; do
      if ! cmp -s "$REPO/$f" "$AFFECTED_BASE/$f"; then differs="$differs $f"; fi
    done
  else
    # shellcheck disable=SC2086
    differs=$(git -C "$REPO" diff --name-only "$AFFECTED_BASE" -- $tooling | tr '\n' ' ')
  fi
  if [ -n "${differs// /}" ]; then
    echo "extract-inputs: the extraction tooling differs from $AFFECTED_BASE ($differs): every slice is affected"
    echo "regenerate (or --check) each: $(printf -- '--slice %s ' "${SLICES[@]}")"
    exit 1
  fi
  base=$(mktemp -d "$WORK/affected-base.XXXXXX")
  trap 'rm -rf "$base"' EXIT
  if [ -d "$AFFECTED_BASE" ]; then # a checkout (worktree) of the base
    mkdir -p "$base/crates"
    cp -R "$AFFECTED_BASE/Cargo.toml" "$AFFECTED_BASE/Cargo.lock" "$base/"
    cp -R "$AFFECTED_BASE/crates/beamc-core" "$base/crates/"
    rm -rf "$base/crates/beamc-core/target"
  else
    git -C "$REPO" archive "$AFFECTED_BASE" Cargo.toml Cargo.lock crates/beamc-core | tar -x -C "$base"
  fi
  # A one-member workspace: the other members are not part of the archive.
  command python3 - "$base/Cargo.toml" <<'PY'
import re, sys
p = sys.argv[1]
s = open(p).read()
s = re.sub(r"members\s*=\s*\[[^\]]*\]", 'members = ["crates/beamc-core"]', s, count=1)
open(p, "w").write(s)
PY
  export EXTRACT_EXPECT_SRC="$base"
  export EXTRACT_CRATE="$base/crates/beamc-core"
  collect_inputs "$WORK/inputs-base.log" base
  command python3 "$EXTRACT_INPUTS_PY" affected "$WORK/inputs-base.log" "$WORK/inputs.log" "$AFFECTED_BASE" \
    "${SLICES[@]}"
  exit $?
fi
if [ "${EXTRACT_INPUTS_MODE:-}" != check ]; then
  export EXTRACT_INPUTS_LOG="$WORK/inputs.log"
  : >"$EXTRACT_INPUTS_LOG"
fi
STATUS=0
# A sub-extractor that succeeded either regenerated its files or, with --check, found them
# identical (a difference makes it fail).
report() {
  if [ "$CHECK" -eq 1 ]; then
    echo "extract.sh: $1 up to date"
  else
    echo "extract.sh: $1 -> $2"
  fi
}
for s in "${SLICES[@]}"; do
  export EXTRACT_SLICE="$s"
  if [ "$s" = regcheck-ext ]; then
    if extract_regcheck_ext; then
      report regcheck-ext proofs/BeamcCore/Opt/RegCheckExt.lean
    else
      STATUS=1
    fi
    continue
  fi
  if [ "$s" = bsm-ext ]; then
    if extract_bsm_ext; then
      report bsm-ext proofs/BeamcCore/Opt/BsmExt.lean
    else
      STATUS=1
    fi
    continue
  fi
  if [ "$s" = verify ]; then
    if extract_verify; then
      report verify proofs/BeamcCore/Verify
    else
      STATUS=1
    fi
    continue
  fi
  if [ "$s" = mach ]; then
    if extract_mach; then
      report mach proofs/BeamcCore/Mach
    else
      STATUS=1
    fi
    continue
  fi
  if [ "$s" = orch ]; then
    if extract_orch; then
      report orch proofs/BeamcCore/Orch
    else
      STATUS=1
    fi
    continue
  fi
  if [ "$s" = attach ]; then
    if extract_attach; then
      report attach proofs/BeamcCore/Attach
    else
      STATUS=1
    fi
    continue
  fi
  if [ "$s" = mach-verify ]; then
    if extract_mach_verify; then
      report mach-verify proofs/BeamcCore/MachVerify
    else
      STATUS=1
    fi
    continue
  fi
  if [ "$s" = certcheck ]; then
    if extract_certcheck; then
      report certcheck proofs/BeamcCore/CertCheck
    else
      STATUS=1
    fi
    continue
  fi
  if [ "$s" = reflect ]; then
    if extract_reflect; then
      report reflect proofs/BeamcCore/Reflect
    else
      STATUS=1
    fi
    continue
  fi
  if [ "$s" = lift ]; then
    if extract_lift; then
      report lift proofs/BeamcCore/Lift
    else
      STATUS=1
    fi
    continue
  fi
  if [ "$s" = lower-rt ]; then
    lower_args=()
    if [ "$CHECK" -eq 1 ]; then lower_args+=(--check); fi
    if bash "$HERE/BeamcCore/LowerRt/extract.sh" ${lower_args[@]+"${lower_args[@]}"}; then
      report lower-rt proofs/BeamcCore/LowerRt
    else
      STATUS=1
    fi
    continue
  fi
  if [ "$s" = opt-stages ]; then
    stages="$HERE/BeamcCore/Opt"
    generated="$WORK/opt-stages"
    mkdir -p "$generated"
    extract_opt_stages "$stages" "$generated"
    if [ "$CHECK" -eq 1 ]; then
      if diff -u "$stages/StagesTypes.lean" "$generated/StagesTypes.lean" &&
        diff -u "$stages/Stages.lean" "$generated/Stages.lean"; then
        echo "extract.sh: opt-stages up to date"
      else
        STATUS=1
      fi
    else
      cp "$generated/StagesTypes.lean" "$generated/Stages.lean" "$stages/"
      echo "extract.sh: opt-stages -> proofs/BeamcCore/Opt"
    fi
    continue
  fi
  dir="$(slice_dir "$s")"
  starts=()
  while IFS= read -r p; do starts+=(--start-from "$p"); done < <(slice_starts "$s")
  if [ "$s" = opt ]; then
    # The derived clones of SSA instructions call this standard-library body.
    starts+=(--include 'core::option::{impl core::clone::Clone for core::option::Option<_>}::clone')
    translate_opt_stages || { echo "extract.sh: aeneas reported errors on the opt-stages drivers" >&2; exit 1; }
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
  # Inputs only: the opt-stages digest was recorded by translate_opt_stages before the opt run.
  if [ "${EXTRACT_INPUTS_MODE:-}" = check ]; then continue; fi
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
      "$funs" >"$funs.tmp" || exit 1
    mv "$funs.tmp" "$funs"
    qualify_type_test_code "$funs" BeamcCore.Opt || exit 1
  fi
  dst="$HERE/BeamcCore/$dir"
  templates=()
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
    templates+=("$tmpl")
  done
  # Check every template before copying any hand-written model into the output.
  if [ "${#templates[@]}" -gt 0 ]; then
    python3 "$HERE/scripts/project_common.py" "$dst" "${templates[@]}" || exit 1
    for tmpl in "${templates[@]}"; do
      model="$(basename "$tmpl" _Template.lean).lean"
      rm "$tmpl"
      cp "$dst/$model" "$out/BeamcCore/$dir/$model"
    done
  fi
  for model in FunsExternal.lean TypesExternal.lean; do
    if [ -f "$dst/$model" ] && [ ! -f "$out/BeamcCore/$dir/$model" ]; then
      echo "extract.sh: proofs/BeamcCore/$dir/$model is no longer needed: delete it" >&2
      exit 1
    fi
  done
  if [ "$s" = opt ]; then
    cp "$dst/StagesExternal.lean" "$out/BeamcCore/$dir/StagesExternal.lean"
    extract_opt_stages "$out/BeamcCore/$dir" "$out/BeamcCore/$dir"
    # These modules have their own slices and must survive an Opt-only regeneration.
    for extension in RegCheckExt.lean BsmExt.lean; do
      if [ -f "$dst/$extension" ]; then
        cp "$dst/$extension" "$out/BeamcCore/$dir/$extension"
      fi
    done
  fi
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
if [ "${EXTRACT_INPUTS_MODE:-}" = check ]; then exit 0; fi
# Two slices must not both emit a name that some module sees through both namespaces.
if ! python3 "$HERE/scripts/check-slice-collisions.py" "$HERE" >"$WORK/collisions.log"; then
  grep -A20 AMBIGUOUS "$WORK/collisions.log" >&2
  echo "extract.sh: generated declarations collide across slices (see above)" >&2
  STATUS=1
else
  tail -n 1 "$WORK/collisions.log"
fi
if [ "$STATUS" -eq 0 ]; then
  if [ "$CHECK" -eq 1 ]; then
    if [ -f "$MANIFEST" ]; then
      python3 "$EXTRACT_INPUTS_PY" check "$MANIFEST" "$EXTRACT_INPUTS_LOG" "${SLICES[@]}" || STATUS=1
    fi
  else
    python3 "$EXTRACT_INPUTS_PY" update "$MANIFEST" "$EXTRACT_INPUTS_LOG" "${SLICES[@]}"
  fi
fi
exit $STATUS
