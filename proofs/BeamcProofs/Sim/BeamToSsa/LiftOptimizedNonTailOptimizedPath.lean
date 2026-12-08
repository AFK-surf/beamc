import BeamcProofs.Sim.BeamToSsa.LiftOptimizedNonTailDirectCall
import BeamcProofs.Sim.BeamToSsa.LiftOptimizedNonTailStages
import BeamcProofs.Sim.BeamToSsa.LiftContinuationTransfer


namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedNonTail

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt Spec FullMachine
open BeamcCore.Lift.ssa.program
open BeamcProofs.Opt.Extracted BeamcProofs.Opt.FullPassSound
open ProgramSimulation (Reachable)
open LiftGuard LiftMixed LiftOptimized LiftReverse LiftReachableFrames
open LiftOptimizedEcho.Fixture (vec echoRawBefore echoRawEntry echoEntrySuccessors)
open LiftOptimizedEcho.Fixture.NonTailSum
open LiftOptimizedNonTailNative (value argument result)
open LiftOptimizedNonTailStages (compacted pathState)
open LiftOptimizedEcho.Fixture.TailCall (mergedCallee compactedCallee merge_callee compact_callee)

private theorem optimized_callee_return (prep : Prepared)
    (compiled : lift_program beamProgram = ok (.Ok (core prep.plan.ctx.atoms.names)))
    {source : SourceProgram} (rows : SourceRows source) :
    FullSsa.step runtime (compacted prep.plan.ctx.atoms.names) (pathState true runtime process value 5) =
      .next [] (pathState true runtime process value 6) := by
  let atoms := prep.plan.ctx.atoms.names
  let optimized := LiftSsaExt.Program.reference (compacted atoms)
  let stopped := pathState true runtime process value 5
  obtain ⟨mergedStack, compactedStack⟩ := LiftOptimizedNonTailStages.saved_call_relocations atoms runtime process value
  obtain ⟨call, placed, _, _⟩ := placed_call prep compiled rows
  have guard := placed.guarded ((source_steps rows).1 4 (by decide)) (target_steps atoms 3 (by decide))
  obtain ⟨_, _, _, pushed, frames⟩ := guard.site.match_step ⟨.nil, rfl⟩ guard.sourceStep
  rw [guard.destination frames] at pushed
  have paired : ContinuationStates (SavedFramesAgree (core atoms) (target atoms)) (target atoms) optimized
      [LiftOptimizedNonTailStages.relocation false, LiftOptimizedNonTailStages.relocation true]
      (sourceState 6) stopped :=
    ⟨SavedFramesAcross.relocate_stack (SavedFramesAcross.relocate_stack pushed.saved mergedStack) compactedStack, rfl⟩
  have site : ContinuationSite (core atoms) (SavedFramesAgree (core atoms) (target atoms)) (target atoms) optimized
      [LiftOptimizedNonTailStages.relocation false, LiftOptimizedNonTailStages.relocation true]
      runtime source (sourceState 6) stopped (.returning argument) :=
    .returning (fun h => h) (rows 6 (by decide)) (operand := .param 1)
      (by with_unfolding_all rfl) rfl rfl (by decide)
  obtain ⟨next, _, run, _, _, _, caller, rest, dst, _, _, stack, slot, resumed, _⟩ :=
    site.match_step paired ((source_steps rows).1 6 (by decide))
  change [ssaResume] = caller :: rest at stack
  obtain ⟨rfl, rfl⟩ := List.cons.inj stack
  have sameSlot : 5 = dst := List.singleton_inj.mp slot
  subst dst
  have identified : next = pathState true runtime process value 6 := by
    rw [resumed, LiftSsaExt.Program.returnCaller_reference]
    rfl
  exact (LiftSsaExt.step_reference _ _ _).symm.trans (identified ▸ run)

theorem optimized_steps (prep : Prepared)
    (compiled : lift_program beamProgram = ok (.Ok (core prep.plan.ctx.atoms.names)))
    {source : SourceProgram} (rows : SourceRows source) :
    ∀ i < 7, FullSsa.step runtime (compacted prep.plan.ctx.atoms.names) (pathState true runtime process value i) =
      .next [] (pathState true runtime process value (i + 1)) := by
  intro i inside
  by_cases returning : i = 5
  · subst i
    exact optimized_callee_return prep compiled rows
  simp only [value]
  rw [(LiftOptimizedNonTailStages.compacted_steps prep.plan.ctx.atoms.names runtime process 42).1 i inside]
  interval_cases i <;> with_unfolding_all rfl

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedNonTail
