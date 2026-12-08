import BeamcProofs.Sim.BeamToSsa.LiftOptimizedNonTailSites
import BeamcProofs.Sim.BeamToSsa.LiftPreparedLabels


namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedNonTail

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt Spec FullMachine
open BeamcCore.Lift.ssa.program
open BeamcProofs.Opt.Extracted BeamcProofs.Opt.FullPassSound
open ProgramSimulation (Reachable)
open LiftGuard LiftMixed LiftOptimized LiftReverse LiftReachableFrames
open LiftOptimizedEcho.Fixture (vec echoRawBefore echoRawEntry echoEntrySuccessors)
open LiftOptimizedEcho.Fixture.NonTailSum
open LiftOptimizedNonTailNative (value argument result)
open LiftOptimizedNonTailStages (external before before_projected)
open LiftOptimizedEcho.Fixture.TailCall (mergedCallee compactedCallee merge_callee compact_callee)

/-- The production CALL at the caller's live cursor. Its checks concern the
compiler state, the bytecode, and the emitted row. -/
private noncomputable def call_cursor (prep : Prepared)
    (compiled : lift_program beamProgram = ok (.Ok (core prep.plan.ctx.atoms.names)))
    {source : SourceProgram} (rows : SourceRows source) :
    DirectCallCursor source (target prep.plan.ctx.atoms.names) (s := sourceState 4) (t := ssaState 3)
      (caller_placement prep .call) where
  external := external
  boxed := .of_program compiled
  projected := LiftSsaExt.program_reference (before_projected _)
  uniqueFunctionIds := by change [0, 1].Nodup; decide
  fits := by
    change (rawRows true).val.length < _
    with_unfolding_all decide
  labels := by
    have labelled := LiftReachableFrames.LocalLabels.of_program compiled prep.ready (by change [0, 1].Nodup; decide)
      (k := 0) (mc := prep.context) (by rw [prep.contextAt]; rfl) (by decide)
    change LiftReachableFrames.LocalLabels _ (input prep).mc.label_func.val caller.mod_atom.val
    rw [checkedInput, show caller.mod_atom.val = prep.context.mod_atom.val by
      rw [prep.moduleName]; rfl]
    exact labelled
  ins := call
  arity := 1#u64
  label := 4#u32
  operation := .callLocal 12 [.reg 0] (.keep 0)
  bytecode := by rw [caller_bytecode]; rfl
  opcode := rfl
  shape := rfl
  decoded := by with_unfolding_all rfl
  sourceAt := rows 4 (by decide)
  resumePc := by with_unfolding_all rfl
  stop := 10#usize
  stopAt := rfl
  within := caller_within .call
  uncaught := rfl
  xBank := ⟨by change 0 < 3; decide, by change 1 ≤ 3; decide⟩
  valuesFit := by change 4 + 1 < 2 ^ 32; decide
  landing := fun _ _ _ _ _ _ _ active => nomatch active

/-- The generic call construction reaches the exact callee entry states. -/
theorem placed_call (prep : Prepared)
    (compiled : lift_program beamProgram = ok (.Ok (core prep.plan.ctx.atoms.names)))
    {source : SourceProgram} (rows : SourceRows source) :
    ∃ call, PlacedDirectCall (core prep.plan.ctx.atoms.names) source (target prep.plan.ctx.atoms.names)
        (sourceState 4) (ssaState 3) call ∧
      call.sourceState runtime (sourceState 4) = sourceState 5 ∧
      call.targetState runtime (ssaState 3) = ssaState 4 := by
  have left := (source_steps rows).1 4 (by decide)
  have right := target_steps prep.plan.ctx.atoms.names 3 (by decide)
  obtain ⟨call, _, _, _, _, placed⟩ := (call_cursor prep compiled rows).placed left
  obtain ⟨_, _, sourceAt, targetAt, sourceRead, targetRead⟩ := placed.rows
  obtain ⟨beam, ssa⟩ := call.steps runtime source _ _ _ sourceAt targetAt sourceRead targetRead (fun _ => placed.clear)
  exact ⟨call, placed, (TracedStep.next_deterministic beam left).2, (TracedStep.next_deterministic ssa right).2⟩

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedNonTail
