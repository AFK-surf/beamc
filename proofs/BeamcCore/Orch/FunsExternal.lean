module
public import BeamcCore.Orch.Types
public import BeamcCore.Reflect.Funs
public import BeamcCore.Lift.Funs
public import BeamcCore.LowerRt.StackMap
public import BeamcCore.Mach.Funs
public import BeamcCore.MachVerify.Funs
public import BeamcCore.CertCheck.Funs
public import BeamcCore.Opt.Stages
public import BeamcCore.Beam.Funs
public import BeamcCore.Verify.Funs
public import BeamcCore.Attach.Funs
@[expose] public section

open Aeneas Aeneas.Std Result

/-! The eight stage calls of `compile_program_with`, extracted `--opaque` in the `orch` slice,
are the stage slices' translations of the same Rust functions. Hand-written, axiom-free. -/

namespace BeamcCore.Orch

/-- `beam::decode_module` (Beam slice). The Beam slice translates `CompileError` on its own;
the orchestration uses the Opt slice's translation of the same Rust struct (same fields). -/
def beam.decode_module (raw : Slice Std.U8) :
    Result (core.result.Result beamc_core.beam.BeamModule BeamcCore.Opt.CompileError) := do
  let r ← beamc_core.beam.decode_module raw
  match r with
  | .Ok m => ok (.Ok m)
  | .Err e => ok (.Err { stage := e.stage, message := e.message })

/-- `beam::check_fragment` (Beam slice), the certified build's fragment check; `CompileError`
converted as for `decode_module`. -/
def beam.check_fragment (modules : Slice beamc_core.beam.BeamModule) (certified : Bool) :
    Result (core.result.Result Unit BeamcCore.Opt.CompileError) := do
  let r ← beamc_core.beam.check_fragment modules certified
  match r with
  | .Ok u => ok (.Ok u)
  | .Err e => ok (.Err { stage := e.stage, message := e.message })

/-- `beam::take_reflection_chunks` (Reflect slice; `Top.take_reflection_chunks_strip`). -/
def beam.take_reflection_chunks := BeamcCore.Reflect.beam.take_reflection_chunks

/-- `ssa::program::lift_program_mode` (Lift slice), the lifter in the build's mode (the certified
build shadows `export_shadowed_mode`'s larger set). Like the Beam slice, the Lift slice uses its own
translation of `CompileError`; converted field by field as for `decode_module`. -/
def ssa.program.lift_program_mode (prog : BeamcCore.Lift.beam.BeamProgram) (mode : Std.U64) :
    Result (core.result.Result BeamcCore.Opt.ssa.SsaProgram BeamcCore.Opt.CompileError) := do
  let r ← BeamcCore.Lift.ssa.program.lift_program_mode prog mode
  match r with
  | .Ok p => ok (.Ok p)
  | .Err e => ok (.Err { stage := e.stage, message := e.message })

/-- `ssa::program::check_narrow` (Lift slice), the narrow certified build's checks after lifting;
`CompileError` converted as for `lift_program_mode`. -/
def ssa.program.check_narrow (prog : BeamcCore.Lift.beam.BeamProgram)
    (lifted : BeamcCore.Opt.ssa.SsaProgram) (certified : Bool) :
    Result (core.result.Result Unit BeamcCore.Opt.CompileError) := do
  let r ← BeamcCore.Lift.ssa.program.check_narrow prog lifted certified
  match r with
  | .Ok u => ok (.Ok u)
  | .Err e => ok (.Err { stage := e.stage, message := e.message })

/-- `ssa::program::fun_index_table` (Lift slice), the FunT index and free count of each selected
function (FUNINDEX-OF-IMAGE, IMAGE-FUNS); `CompileError` converted as for `lift_program_mode`. -/
def ssa.program.fun_index_table (prog : BeamcCore.Lift.beam.BeamProgram)
    (funcs : Slice (Std.U32 × Std.U32)) :
    Result (core.result.Result ((alloc.vec.Vec Std.U32) × (alloc.vec.Vec Std.U32))
      BeamcCore.Opt.CompileError) := do
  let r ← BeamcCore.Lift.ssa.program.fun_index_table prog funcs
  match r with
  | .Ok t => ok (.Ok t)
  | .Err e => ok (.Err { stage := e.stage, message := e.message })

/-- `opt::wf::check_program` (Opt stages): the read-only IR contract check, the one optimizer
entry the certified build still runs. -/
def opt.wf.check_program := BeamcCore.Opt.opt.wf.check_program

/-- `opt::optimize_program` (Opt stages). -/
def opt.optimize_program := BeamcCore.Opt.opt.optimize_program

/-- `lower_rt::lower_program_mode` (LowerRt slice). -/
def lower_rt.lower_program_mode := BeamcCore.LowerRt.lower_rt.lower_program_mode

/-- `opt::wf::check_function` (Opt stages). -/
def opt.wf.check_function := BeamcCore.Opt.opt.wf.check_function

/-- `String::clone` (the Opt stages' model). -/
def alloc.string.String.Insts.CoreCloneClone.clone :=
  BeamcCore.Opt.alloc.string.String.Insts.CoreCloneClone.clone

/-- The derived `Clone` impls of the SSA types the certified re-check copies (the Opt slice's
translations). -/
def ssa.FuncId.Insts.CoreCloneClone.clone := BeamcCore.Opt.ssa.FuncId.Insts.CoreCloneClone.clone
def ssa.LitNode.Insts.CoreCloneClone.clone := BeamcCore.Opt.ssa.LitNode.Insts.CoreCloneClone.clone
def ssa.SsaFunction.Insts.CoreCloneClone.clone :=
  BeamcCore.Opt.ssa.SsaFunction.Insts.CoreCloneClone.clone
def ssa.SsaRecordDef.Insts.CoreCloneClone.clone :=
  BeamcCore.Opt.ssa.SsaRecordDef.Insts.CoreCloneClone.clone

/-- `String::from(&str)` (the Beam slice's model). -/
def alloc.string.String.Insts.CoreConvertFromShared0Str.from :=
  _root_.alloc.string.String.Insts.CoreConvertFromShared0Str.from

/-- `ssa::verify::verify_code` (Opt slice). -/
def ssa.verify.verify_code := BeamcCore.Opt.ssa.verify.verify_code

/-- `mach::select_and_validate_mode` (Mach slice). -/
def mach.select_and_validate_mode :=
  BeamcCore.Mach.mach.select_and_validate_mode

/-- `mach::match_read::facts::compute_match_ctx_params_with_external` (Mach slice). -/
def mach.match_read.facts.compute_match_ctx_params_with_external :=
  BeamcCore.Mach.mach.match_read.facts.compute_match_ctx_params_with_external

/-- `mach_verify::linear::check_program_strict` (MachVerify slice): the certified build's strict
linear check of every selected function. -/
def mach_verify.linear.check_program_strict :=
  BeamcCore.MachVerify.mach_verify.linear.check_program_strict

/-- `certcheck_mach::check_program_cut` (CertCheck slice): CUT-SWITCH, the certified build's
Route B check of every selected function (E2 segments made in process + `check_mach` on the
witness's certificate). -/
def certcheck_mach.path_check.check_program_cut :=
  BeamcCore.CertCheck.certcheck_mach.path_check.check_program_cut

/-- `encode::verify::verify_encoded_layout`, the encoding validator (Verify slice). -/
def encode.verify.verify_encoded_layout := BeamcCore.Verify.encode.verify.verify_encoded_layout

/-- `encode::verify::verify_encoded_layout_certified`, the certified build's validator (Verify
slice). -/
def encode.verify.verify_encoded_layout_certified :=
  BeamcCore.Verify.encode.verify.verify_encoded_layout_certified

/-- `encode::verify::export_table_offset` (Verify slice). -/
def encode.verify.export_table_offset := BeamcCore.Verify.encode.verify.export_table_offset

/-- `String == String` (the Verify slice's model, at the root). -/
def alloc.string.String.Insts.CoreCmpPartialEqString.eq :=
  _root_.alloc.string.String.Insts.CoreCmpPartialEqString.eq

/-- `module_reflection::link_reflection` (Attach slice). -/
def module_reflection.link_reflection := BeamcCore.Attach.module_reflection.link_reflection

end BeamcCore.Orch
