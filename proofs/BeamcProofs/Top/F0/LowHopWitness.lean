/-
**`lowHop` on the F0 run** (F0 closure table row 14, `P-LOWSEM`): the field `lowHop` of
`BackendParts`, with the type of the parameter `lowHop` of `f0_end_to_end`, for any `model.link`, from the run
(`RunTrace`: the certified build's `lower_program_mode` produced `stF0.low`) and
`lowHop_generic`.

Closes the field with no premise.
-/
import BeamcProofs.Top.F0.LinkAny
import BeamcProofs.Top.F0.RunTrace
import BeamcProofs.Top.LowHop
import BeamcProofs.Top.FunIndexTop

namespace BeamcProofs.Top.F0.LowHopWitness

open Aeneas Aeneas.Std Result
open BeamcCore.Opt BeamcCore.Mach BeamcCore.LowerRt
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim
open BeamcProofs.Opt.Extracted
open BeamcProofs.Top BeamcProofs.Top.F0.RunData


/-- The F0 run's FunT index table is empty: F0's one module has an empty FunT (read off the run's
data, `stF0_program`), so the plan `lift_prepare` builds from it indexes no lambda
(`funIndexOf_empty`). It does not use the deleted CompileSpec lemma that the FunT table is empty, which held only before the
switch that admits `make_fun3`. -/
theorem f0_funIndex_empty {plan : BeamcCore.Lift.ssa.program.LiftPlan} {enc : CompiledTables}
    {img obj : Image} {prod : Production}
    (trace : RunTrace prod rawF0 .LinuxX86_64 witnessF0 stF0 plan enc img obj) :
    stF0.funIndex.Empty := by
  rw [Stages.funIndex_of_prepared trace.prepared]
  apply funIndexOf_empty
  rw [Sim.BeamToSsa.LiftProgram.prepared_program (deferOnLoad := false) trace.prepared]
  intro m hm
  rw [stF0_program] at hm
  simp only [stF0, List.mem_cons, List.not_mem_nil, or_false] at hm
  subst hm
  rfl

/-- **`lowHop` on the F0 run**, under the run's FunT index table. -/
theorem f0_lowHop {World St : Type} {plan : BeamcCore.Lift.ssa.program.LiftPlan} {enc : CompiledTables} {img obj : Image}
    (model : NativeModel St World) {prod : Production}
    (trace : RunTrace prod rawF0 .LinuxX86_64 witnessF0 stF0 plan enc img obj) :
    StageResumable model.runtime (linkExternal model.link) (some stF0.funIndex) stF0.optimized
      (loweredProgram stF0.optimized stF0.low) := by
  have empty := f0_funIndex_empty trace
  obtain ⟨_, _, _, compiled, _, _⟩ := trace.compiled
  have before : Opt.Extracted.CoreToFullSsa.programExt stF0.optimized (linkExternal model.link)
      (some stF0.funIndex) = some (LinkAny.f0InputAt model.link) := by
    rw [programExt_funIndex_run empty, LinksWitness.stF0_optimized]
    exact LinkAny.f0_inputLinks_at model.link
  refine lowHop_generic model.runtime
    certifiedMode_lowerRt compiled.lowered before ?_ compiled.optimizedIds
  intro f _ n arity pc found
  unfold linkExternal at found
  split at found <;> cases found

end BeamcProofs.Top.F0.LowHopWitness
