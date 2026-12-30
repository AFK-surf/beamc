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
    (skippedPlain : List.Forall₂ (fun s t : Continuation => s.callHandler = none ∧ t.callHandler = none)
      leftSkip rightSkip)
    (leftCallerPlain : leftCaller.callHandler = none) (rightCallerPlain : rightCaller.callHandler = none)
    (beamHandler : leftCaller.frame.handlers = beam :: outer)
    (ssaHandler : rightCaller.frame.handlers = [ssa]) (kind : beam.kind = ssa.kind)
    (tail : List.Forall₂ Agree leftRest rightRest) :
    let s : State World := ⟨LiftSsaExt.handlerLanding leftCaller.frame beam outer exc, leftRest, leftProcess⟩
    let t : State World := ⟨LiftSsaExt.handlerLanding rightCaller.frame ssa [] exc, rightRest, rightProcess⟩
    unwind leftProcess exc left (leftSkip ++ leftCaller :: leftRest) = .next [] s ∧
    unwind rightProcess exc right (rightSkip ++ rightCaller :: rightRest) = .next [] t ∧
    PendingLanding s.frame t.frame ∧ List.Forall₂ Agree s.stack t.stack := by
  have cleared : (∀ caller ∈ leftSkip, caller.frame.handlers = []) ∧
      (∀ caller ∈ rightSkip, caller.frame.handlers = []) := by
    clear skippedPlain
    induction skipped with
    | nil => simp
    | cons head _ ih => simpa only [List.forall_mem_cons, head.1, head.2, true_and] using ih
  have plain : (∀ caller ∈ leftSkip, caller.callHandler = none) ∧
      (∀ caller ∈ rightSkip, caller.callHandler = none) := by
    clear cleared skipped
    induction skippedPlain with
    | nil => simp
    | cons head _ ih => simpa only [List.forall_mem_cons, head.1, head.2, true_and] using ih
  exact ⟨LiftSsaExt.unwind_to_saved_handler _ _ _ _ _ _ _ _ leftClear cleared.1 plain.1 leftCallerPlain beamHandler,
    LiftSsaExt.unwind_to_saved_handler _ _ _ _ _ _ _ _ rightClear cleared.2 plain.2 rightCallerPlain ssaHandler,
    ⟨beam, ssa, exc, rfl, rfl, kind, .inl rfl, rfl, rfl⟩, tail⟩

/-- Both executions restore the selected caller's frame without changing the
process. The saved stack below that caller remains paired. -/
structure UnwindLanding (Agree : Continuation → Continuation → Prop) (left right : List Continuation)
    (leftProcess rightProcess : Process World) (exc : Exception) (trace : Trace)
    (index : Nat) (arrived targetArrival : State World) : Prop where
  silent : trace = []
  sourceProcess : arrived.process = leftProcess
  targetProcess : targetArrival.process = rightProcess
  pending : PendingLanding arrived.frame targetArrival.frame
  skipped : List.Forall₂ (fun s t : Continuation => s.frame.handlers = [] ∧ t.frame.handlers = [])
    (left.take index) (right.take index)
  suffix : List.Forall₂ Agree arrived.stack targetArrival.stack
  sourceRest : left.drop (index + 1) = arrived.stack
  targetRest : right.drop (index + 1) = targetArrival.stack
  chosen : ∃ (source target : Continuation) (beam ssa : Handler) (outer : List Handler),
    left[index]? = some source ∧ right[index]? = some target ∧ Agree source target ∧
    source.frame.handlers = beam :: outer ∧ target.frame.handlers = [ssa] ∧
    arrived.frame = LiftSsaExt.handlerLanding source.frame beam outer exc ∧
    targetArrival.frame = LiftSsaExt.handlerLanding target.frame ssa [] exc

theorem UnwindLanding.registers {Agree : Continuation → Continuation → Prop} {left right : List Continuation}
    {leftProcess rightProcess : Process World} {exc : Exception} {trace : Trace} {index : Nat}
    {arrived targetArrival : State World}
    (landing : UnwindLanding Agree left right leftProcess rightProcess exc trace index arrived targetArrival) :
    ∃ source target, left[index]? = some source ∧ right[index]? = some target ∧
      arrived.frame.regs = source.frame.regs ∧ targetArrival.frame.regs = target.frame.regs := by
  obtain ⟨source, target, _, _, _, sourceAt, targetAt, _, _, _, sourceFrame, targetFrame⟩ := landing.chosen
  exact ⟨source, target, sourceAt, targetAt, by rw [sourceFrame]; rfl, by rw [targetFrame]; rfl⟩

theorem UnwindLanding.depth {Agree : Continuation → Continuation → Prop} {left right : List Continuation}
    {leftProcess rightProcess : Process World} {exc : Exception} {trace : Trace} {index : Nat}
    {arrived targetArrival : State World}
    (landing : UnwindLanding Agree left right leftProcess rightProcess exc trace index arrived targetArrival) :
    index + 1 + arrived.stack.length = left.length := by
  obtain ⟨_, _, sourceAt, _, _, _⟩ := landing.registers
  have within := (List.getElem?_eq_some_iff.mp sourceAt).1
  have suffix := congrArg List.length landing.sourceRest
  rw [List.length_drop] at suffix
  omega

/-- Naming the selected frame identifies the landing without running the
unwinder again. The surviving stack and process are the recorded ones. -/
theorem UnwindLanding.target_state {Agree : Continuation → Continuation → Prop}
    {left right : List Continuation} {leftProcess rightProcess : Process World}
    {exc : Exception} {trace : Trace} {index : Nat} {arrived targetArrival : State World}
    (landing : UnwindLanding Agree left right leftProcess rightProcess exc trace index arrived targetArrival)
    {caller : Continuation} {handler : Handler} (selected : right[index]? = some caller)
    (registered : caller.frame.handlers = [handler]) :
    targetArrival = ⟨LiftSsaExt.handlerLanding caller.frame handler [] exc, right.drop (index + 1), rightProcess⟩ := by
  obtain ⟨_, target, _, ssa, _, _, row, _, _, handlers, _, frame⟩ := landing.chosen
  obtain rfl := Option.some.inj (selected.symm.trans row)
  have same : ssa = handler := by simpa only [List.cons.injEq, and_true] using handlers.symm.trans registered
  subst ssa
  cases targetArrival
  exact State.mk.injEq _ _ _ _ _ _ |>.mpr ⟨frame, landing.targetRest.symm, landing.targetProcess⟩

/-- The caller selected by a real unwind carries its exceptional slot
history all the way back to the original installed function. -/
theorem UnwindLanding.saved_landing {Origin : Continuation → Continuation → Prop}
    {original program : LiftSsaExt.Program} {layouts : List Relocation} {left right : List Continuation}
    {leftProcess rightProcess : Process World} {exc : Exception} {trace : Trace}
    {index : Nat} {arrived targetArrival : State World}
    (landing : UnwindLanding (SavedFramesAcross Origin original layouts program)
      left right leftProcess rightProcess exc trace index arrived targetArrival)
    {source : Continuation} (sourceAt : left[index]? = some source) :
    ∃ (first : Continuation) (handler : Handler) (slots : Nat → Option Nat),
      Origin source first ∧ first.frame.handlers = [handler] ∧
      LandingChain (LiftSsaExt.handlerLanding first.frame handler [] exc) layouts slots targetArrival.frame := by
  obtain ⟨chosen, target, _, ssa, _, atChosen, _, selected, _, registered, _, targetFrame⟩ := landing.chosen
  obtain rfl := Option.some.inj (sourceAt.symm.trans atChosen)
  obtain ⟨first, handler, slots, initial, firstHandlers, chain⟩ := selected.landing registered exc
  exact ⟨first, handler, slots, initial, firstHandlers, targetFrame.symm ▸ chain⟩

/-- An actual source unwind selects the same depth in any stack relation
that preserves handler selection. Every surviving pair keeps that relation. -/
theorem unwind_paired_frames {Agree : Continuation → Continuation → Prop}
    (preservesHandlers : ∀ {source target}, Agree source target → SavedCallProtection source target)
    {left right : List Continuation} (saved : List.Forall₂ Agree left right)
    {leftProcess rightProcess : Process World} {exc : Exception} {leftFrame rightFrame : Frame}
    (leftClear : leftFrame.handlers = []) (rightClear : rightFrame.handlers = [])
    {trace : Trace} {arrived : State World}
    (ran : FullMachine.unwind leftProcess exc leftFrame left = .next trace arrived) :
    ∃ targetArrival index,
      FullMachine.unwind rightProcess exc rightFrame right = .next trace targetArrival ∧
      UnwindLanding Agree left right leftProcess rightProcess exc trace index arrived targetArrival := by
  induction saved generalizing leftFrame rightFrame with
  | nil =>
    rw [FullMachine.unwind.eq_def] at ran
    simp [leftClear] at ran
  | @cons source target sourceRest targetRest head rest ih =>
    cases preservesHandlers head with
    | unprotected sourceClear targetClear sourcePlain targetPlain =>
      rw [FullMachine.unwind.eq_def] at ran
      simp only [leftClear, sourcePlain] at ran
      obtain ⟨next, index, step, landing⟩ := ih sourceClear targetClear ran
      refine ⟨next, index + 1, ?_, ⟨landing.silent, landing.sourceProcess, landing.targetProcess,
        landing.pending, .cons ⟨sourceClear, targetClear⟩ landing.skipped, landing.suffix,
        landing.sourceRest, landing.targetRest, landing.chosen⟩⟩
      rw [FullMachine.unwind.eq_def]
      simpa only [rightClear, targetPlain] using step
    | guarded beam ssa outer sourceHandler targetHandler kind sourcePlain targetPlain =>
      obtain ⟨leftStep, rightStep, landed, tail⟩ := paired_unwind_prefix
        (leftProcess := leftProcess) (rightProcess := rightProcess) (exc := exc)
        leftClear rightClear .nil .nil sourcePlain targetPlain sourceHandler targetHandler kind rest
      obtain ⟨rfl, rfl⟩ := TracedStep.next_deterministic ran leftStep
      exact ⟨_, 0, rightStep, ⟨rfl, rfl, rfl, landed, .nil, tail, rfl, rfl,
        ⟨source, target, beam, ssa, outer, rfl, rfl, head, sourceHandler, targetHandler, rfl, rfl⟩⟩⟩

/-- The suffix keeps the original frame evidence and each relocation for later calls. -/
theorem SavedFramesAcross.unwind {Origin : Continuation → Continuation → Prop}
    {original program : LiftSsaExt.Program} {layouts : List Relocation}
    (initial : ∀ {source target}, Origin source target → SavedCallProtection source target)
    {left right : List Continuation} (saved : List.Forall₂ (SavedFramesAcross Origin original layouts program) left right)
    {leftProcess rightProcess : Process World} {exc : Exception} {leftFrame rightFrame : Frame}
    (leftClear : leftFrame.handlers = []) (rightClear : rightFrame.handlers = [])
    {trace : Trace} {arrived : State World}
    (ran : FullMachine.unwind leftProcess exc leftFrame left = .next trace arrived) :
    ∃ targetArrival index,
      FullMachine.unwind rightProcess exc rightFrame right = .next trace targetArrival ∧
      UnwindLanding (SavedFramesAcross Origin original layouts program)
        left right leftProcess rightProcess exc trace index arrived targetArrival :=
  unwind_paired_frames (fun agree => agree.protection initial) saved leftClear rightClear ran

/-- After both optimizer layouts are applied, an actual source exception
still finds its matched landing and keeps every surviving caller paired. -/
theorem unwind_merged_compacted {Origin : Continuation → Continuation → Prop}
    {lifted merged compacted : LiftSsaExt.Program} {merge compact : Relocation}
    (initial : ∀ {source target}, Origin source target → SavedCallProtection source target)
    {source before middle after : List Continuation}
    (saved : List.Forall₂ Origin source before)
    (mergedStack : List.Forall₂ (SavedContinuationRelocation merge lifted merged) before middle)
    (compactedStack : List.Forall₂ (SavedContinuationRelocation compact merged compacted) middle after)
    {sProc tProc : Process World} {sFrame tFrame : Frame} {exception : Exception}
    (sourceClear : sFrame.handlers = []) (targetClear : tFrame.handlers = [])
    {trace : Trace} {arrived : State World}
    (sourceRun : FullMachine.unwind sProc exception sFrame source = .next trace arrived) :
    ∃ targetArrival index,
      FullMachine.unwind tProc exception tFrame after = .next trace targetArrival ∧
      UnwindLanding (SavedFramesAcross Origin lifted [compact, merge] compacted)
        source after sProc tProc exception trace index arrived targetArrival :=
  SavedFramesAcross.unwind initial (SavedFramesAcross.relocate_merged_compacted saved mergedStack compactedStack)
    sourceClear targetClear sourceRun

end BeamcProofs.Sim.BeamToSsa.LiftReachableFrames
