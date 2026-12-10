import BeamcProofs.Opt.FullPassSound.Gvn.ReferencePreemption
import BeamcProofs.Spec.FullSsaSteps

namespace BeamcProofs.Opt.FullPassSound.Licm

open Spec FullMachine FullSsa Gvn
open BeamcCore.Opt

/-- Reference-lowered code contains no receive wait, and only a wait row blocks
(`FullSsa.Steps.ext_step_blocked`), so no machine step suspends. -/
theorem reference_step_unblocked {core : ssa.SsaProgram} {external : Exports}
    {program : Program} (lowered : BeamcProofs.Opt.Extracted.CoreToFullSsa.program core external = some program)
    {runtime : Runtime World} {before after : State World} {trace : Trace}
    (_reached : ProgramReachable runtime program before) :
    FullSsa.step runtime program before ≠ .blocked trace after := by
  intro suspended
  obtain ⟨block, read, wait⟩ := FullSsa.Steps.ext_step_blocked suspended
  have supported := reference_code_shape lowered read
  cases block with
  | prim => exact wait
  | control term => cases term <;> first | exact wait | exact supported
  | ext body => exact supported

end BeamcProofs.Opt.FullPassSound.Licm
