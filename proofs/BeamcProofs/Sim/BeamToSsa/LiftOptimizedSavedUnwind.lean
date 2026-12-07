import BeamcProofs.Sim.BeamToSsa.LiftSavedFrameRelocation

namespace BeamcProofs.Sim.BeamToSsa.LiftReachableFrames

open BeamcCore.Opt Spec FullMachine LiftMixed
open BeamcProofs.Opt.Extracted.ProgramSimulation (Relocation)

/-- Skip a paired handler-free prefix, consume the selected caller, and
keep the entire paired suffix. The suffix may itself contain handlers. -/
theorem paired_unwind_prefix {left right : Frame} {leftProcess rightProcess : Process World}
    {exc : Exception} {leftSkip rightSkip leftRest rightRest : List Continuation}
    {leftCaller rightCaller : Continuation} {beam ssa : Handler} {outer : List Handler}
    {Agree : Continuation → Continuation → Prop}
    (leftClear : left.handlers = []) (rightClear : right.handlers = [])
    (skipped : List.Forall₂ (fun s t : Continuation => s.frame.handlers = [] ∧ t.frame.handlers = [])
      leftSkip rightSkip)
    (beamHandler : leftCaller.frame.handlers = beam :: outer)
    (ssaHandler : rightCaller.frame.handlers = [ssa]) (kind : beam.kind = ssa.kind)
    (tail : List.Forall₂ Agree leftRest rightRest) :
    let s : State World := ⟨LiftSsaExt.handlerLanding leftCaller.frame beam outer exc, leftRest, leftProcess⟩
    let t : State World := ⟨LiftSsaExt.handlerLanding rightCaller.frame ssa [] exc, rightRest, rightProcess⟩
    unwind leftProcess exc left (leftSkip ++ leftCaller :: leftRest) = .next [] s ∧
    unwind rightProcess exc right (rightSkip ++ rightCaller :: rightRest) = .next [] t ∧
    PendingLanding s.frame t.frame ∧ List.Forall₂ Agree s.stack t.stack := by
  have clear : (∀ caller ∈ leftSkip, caller.frame.handlers = []) ∧
      (∀ caller ∈ rightSkip, caller.frame.handlers = []) := by
    induction skipped with
    | nil => simp
    | cons head _ ih => simpa only [List.forall_mem_cons, head.1, head.2, true_and] using ih
  exact ⟨LiftSsaExt.unwind_to_saved_handler _ _ _ _ _ _ _ _ leftClear clear.1 beamHandler,
    LiftSsaExt.unwind_to_saved_handler _ _ _ _ _ _ _ _ rightClear clear.2 ssaHandler,
    ⟨beam, ssa, exc, rfl, rfl, kind, rfl, rfl, rfl⟩, tail⟩

/-- An actual source unwind selects the same depth in any stack relation
that preserves handler selection. Every surviving pair keeps that relation. -/
theorem unwind_paired_frames {Agree : Continuation → Continuation → Prop}
    (preservesHandlers : ∀ {source target}, Agree source target → SavedCallProtection source target)
    {left right : List Continuation} (saved : List.Forall₂ Agree left right)
    {leftProcess rightProcess : Process World} {exc : Exception} {leftFrame rightFrame : Frame}
    (leftClear : leftFrame.handlers = []) (rightClear : rightFrame.handlers = [])
    {trace : Trace} {arrived : State World}
    (ran : FullMachine.unwind leftProcess exc leftFrame left = .next trace arrived) :
    ∃ targetArrival popped,
      FullMachine.unwind rightProcess exc rightFrame right = .next trace targetArrival ∧
      PendingLanding arrived.frame targetArrival.frame ∧
      List.Forall₂ Agree arrived.stack targetArrival.stack ∧
      0 < popped ∧ left.drop popped = arrived.stack ∧ right.drop popped = targetArrival.stack := by
  induction saved generalizing leftFrame rightFrame with
  | nil =>
    rw [FullMachine.unwind.eq_def] at ran
    simp [leftClear] at ran
  | @cons source target sourceRest targetRest head rest ih =>
    cases preservesHandlers head with
    | unprotected sourceClear targetClear =>
      rw [FullMachine.unwind.eq_def] at ran
      simp only [leftClear] at ran
      obtain ⟨next, popped, step, landing, tail, _, leftRest, rightRest⟩ := ih sourceClear targetClear ran
      refine ⟨next, popped + 1, ?_, landing, tail, Nat.succ_pos popped, leftRest, rightRest⟩
      rw [FullMachine.unwind.eq_def]
      simpa only [rightClear] using step
    | guarded beam ssa outer sourceHandler targetHandler kind =>
      obtain ⟨leftStep, rightStep, landed, tail⟩ := paired_unwind_prefix
        (leftProcess := leftProcess) (rightProcess := rightProcess) (exc := exc)
        leftClear rightClear .nil sourceHandler targetHandler kind rest
      obtain ⟨rfl, rfl⟩ := TracedStep.next_deterministic ran leftStep
      exact ⟨_, 1, rightStep, landed, tail, by decide, rfl, rfl⟩

/-- The suffix keeps its complete return and handler certificates for later calls. -/
theorem SavedFramesAcross.unwind {core : ssa.SsaProgram} {original program : LiftSsaExt.Program}
    {left right : List Continuation} (saved : List.Forall₂ (SavedFramesAcross core original program) left right)
    {leftProcess rightProcess : Process World} {exc : Exception} {leftFrame rightFrame : Frame}
    (leftClear : leftFrame.handlers = []) (rightClear : rightFrame.handlers = [])
    {trace : Trace} {arrived : State World}
    (ran : FullMachine.unwind leftProcess exc leftFrame left = .next trace arrived) :
    ∃ targetArrival popped,
      FullMachine.unwind rightProcess exc rightFrame right = .next trace targetArrival ∧
      PendingLanding arrived.frame targetArrival.frame ∧
      List.Forall₂ (SavedFramesAcross core original program) arrived.stack targetArrival.stack ∧
      0 < popped ∧ left.drop popped = arrived.stack ∧ right.drop popped = targetArrival.stack :=
  unwind_paired_frames (fun agree => agree.protection) saved leftClear rightClear ran

/-- After both optimizer layouts are applied, an actual source exception
still finds its matched landing and keeps every surviving caller paired. -/
theorem unwind_merged_compacted {core : ssa.SsaProgram}
    {lifted merged compacted : LiftSsaExt.Program} {merge compact : Relocation}
    {source before middle after : List Continuation}
    (saved : List.Forall₂ (SavedFramesAgree core lifted) source before)
    (mergedStack : List.Forall₂ (SavedContinuationRelocation merge lifted merged) before middle)
    (compactedStack : List.Forall₂ (SavedContinuationRelocation compact merged compacted) middle after)
    {sProc tProc : Process World} {sFrame tFrame : Frame} {exception : Exception}
    (sourceClear : sFrame.handlers = []) (targetClear : tFrame.handlers = [])
    {trace : Trace} {arrived : State World}
    (sourceRun : FullMachine.unwind sProc exception sFrame source = .next trace arrived) :
    ∃ targetArrival popped,
      FullMachine.unwind tProc exception tFrame after = .next trace targetArrival ∧
      PendingLanding arrived.frame targetArrival.frame ∧
      List.Forall₂ (SavedFramesAcross core lifted compacted) arrived.stack targetArrival.stack ∧
      0 < popped ∧ source.drop popped = arrived.stack ∧ after.drop popped = targetArrival.stack :=
  SavedFramesAcross.unwind (SavedFramesAcross.relocate_merged_compacted saved mergedStack compactedStack)
    sourceClear targetClear sourceRun

end BeamcProofs.Sim.BeamToSsa.LiftReachableFrames
