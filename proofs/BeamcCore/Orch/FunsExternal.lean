module
public import BeamcCore.Orch.Types
public import BeamcCore.Reflect.Funs
public import BeamcCore.Lift.Funs
public import BeamcCore.LowerRt.StackMap
public import BeamcCore.Mach.Funs
public import BeamcCore.Opt.Stages
public import BeamcCore.Beam.Funs
@[expose] public section

open Aeneas Aeneas.Std Result

/-! The seven stage calls of `compile_program_with`, extracted `--opaque` in the `orch` slice,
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

/-- `beam::take_reflection_chunks` (Reflect slice; `Top.take_reflection_chunks_strip`). -/
def beam.take_reflection_chunks := BeamcCore.Reflect.beam.take_reflection_chunks

/-- `ssa::program::lift_program` (Lift slice). Like the Beam slice, the Lift slice uses its own
translation of `CompileError`; converted field by field as for `decode_module`. -/
def ssa.program.lift_program (prog : BeamcCore.Lift.beam.BeamProgram) :
    Result (core.result.Result BeamcCore.Opt.ssa.SsaProgram BeamcCore.Opt.CompileError) := do
  let r ← BeamcCore.Lift.ssa.program.lift_program prog
  match r with
  | .Ok p => ok (.Ok p)
  | .Err e => ok (.Err { stage := e.stage, message := e.message })

/-- `opt::wf::check_program` (Opt stages): the read-only IR contract check, the one optimizer
entry the certified build still runs. -/
def opt.wf.check_program := BeamcCore.Opt.opt.wf.check_program

/-- `opt::optimize_program` (Opt stages). -/
def opt.optimize_program := BeamcCore.Opt.opt.optimize_program

/-- `lower_rt::lower_program` (LowerRt slice). -/
def lower_rt.lower_program := BeamcCore.LowerRt.lower_rt.lower_program

/-- `mach::select_and_validate_with_external` (Mach slice). -/
def mach.select_and_validate_with_external :=
  BeamcCore.Mach.mach.select_and_validate_with_external

end BeamcCore.Orch
