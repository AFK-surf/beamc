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

namespace BeamcProofs.Top.F0.LowHopWitness

open Aeneas Aeneas.Std Result
open BeamcCore.Opt BeamcCore.Mach BeamcCore.LowerRt
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim
open BeamcProofs.Opt.Extracted
open BeamcProofs.Top BeamcProofs.Top.F0.RunData


/-- The certified build mode passes `lower_rt`'s certified test. -/
theorem certifiedMode_lowerRt :
    certifiedMode &&& BeamcCore.LowerRt.build_mode.CERTIFIED ≠ 0#u64 := by
  unfold certifiedMode BeamcCore.Orch.build_mode.CERTIFIED_BUILD BeamcCore.Orch.build_mode.CERTIFIED
    BeamcCore.Orch.build_mode.OPT_VERIFY BeamcCore.LowerRt.build_mode.CERTIFIED
  decide

/-- **`lowHop` on the F0 run.** -/
theorem f0_lowHop {World St : Type} {plan : BeamcCore.Lift.ssa.program.LiftPlan} {enc : CompiledTables} {img obj : Image}
    (model : NativeModel St World) {prod : Production}
    (trace : RunTrace prod rawF0 .LinuxX86_64 witnessF0 stF0 plan enc img obj) :
    StageResumable model.runtime (linkExternal model.link) stF0.optimized (loweredProgram stF0.optimized stF0.low) := by
  obtain ⟨_, _, _, compiled, _, _⟩ := trace.compiled
  have before : Opt.Extracted.CoreToFullSsa.programExt stF0.optimized (linkExternal model.link) =
      some (LinkAny.f0InputAt model.link) := by
    rw [LinksWitness.stF0_optimized]; exact LinkAny.f0_inputLinks_at model.link
  refine lowHop_generic model.runtime
    certifiedMode_lowerRt compiled.lowered before ?_
  intro f _ n arity pc found
  unfold linkExternal at found
  split at found <;> cases found

end BeamcProofs.Top.F0.LowHopWitness
