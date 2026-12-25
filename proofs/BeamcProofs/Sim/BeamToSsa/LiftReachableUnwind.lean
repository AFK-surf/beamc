import BeamcProofs.Sim.BeamToSsa.LiftMixed

namespace BeamcProofs.Sim.BeamToSsa.LiftReachableFrames

open BeamcCore.Opt beamc_core Spec FullMachine LiftMixed
open BeamcProofs.Opt.Extracted
open ProgramSimulation (PairedReachable Steps)

/-- The first protected caller in two linked stacks. The skipped frames are
unprotected, and the suffix below the selected caller retains its pairing. -/
structure SavedHandlerSite (core : ssa.SsaProgram) [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] (program : LiftSsaExt.Program)
    (sourceStack targetStack : List Continuation) where
  sourceSkipped : List Continuation
  targetSkipped : List Continuation
  sourceCaller : Continuation
  targetCaller : Continuation
  sourceRest : List Continuation
  targetRest : List Continuation
  sourceHandler : Handler
  targetHandler : Handler
  outer : List Handler
  sourceShape : sourceStack = sourceSkipped ++ sourceCaller :: sourceRest
  targetShape : targetStack = targetSkipped ++ targetCaller :: targetRest
  skipped : List.Forall₂ (fun left right => (left.frame.handlers = [] ∧ right.frame.handlers = []) ∧
      left.callHandler = none ∧ right.callHandler = none)
    sourceSkipped targetSkipped
  sourceRegistered : sourceCaller.frame.handlers = sourceHandler :: outer
  targetRegistered : targetCaller.frame.handlers = [targetHandler]
  kind : sourceHandler.kind = targetHandler.kind
  caller : SavedFramesAgree core program sourceCaller targetCaller
  rest : List.Forall₂ (SavedFramesAgree core program) sourceRest targetRest

namespace SavedHandlerSite

/-- A continuing unwind from a handler-free frame identifies a protected
caller in the actual saved stack. Its linked counterpart is selected at
the same stack depth. -/
theorem of_unwind {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {program : LiftSsaExt.Program}
    {sourceStack targetStack : List Continuation} {frame : Frame} {process : Process World}
    {exc : Exception} {trace : Trace} {arrived : State World}
    (paired : List.Forall₂ (SavedFramesAgree core program) sourceStack targetStack)
    (clear : frame.handlers = []) (ran : unwind process exc frame sourceStack = .next trace arrived) :
    Nonempty (SavedHandlerSite core program sourceStack targetStack) := by
  induction paired generalizing frame with
  | nil =>
    rw [unwind.eq_def] at ran
    simp only [clear] at ran
    cases ran
  | @cons source target sourceRest targetRest head suffix ih =>
    have ⟨_, _, _, _, _, _, protection⟩ := head
    cases protection with
    | unprotected sourceClear targetClear sourcePlain targetPlain =>
      rw [unwind.eq_def] at ran
      simp only [clear, sourcePlain] at ran
      obtain ⟨deeper⟩ := ih sourceClear ran
      exact ⟨{ deeper with
        sourceSkipped := source :: deeper.sourceSkipped
        targetSkipped := target :: deeper.targetSkipped
        sourceShape := congrArg (List.cons source) deeper.sourceShape
        targetShape := congrArg (List.cons target) deeper.targetShape
        skipped := .cons ⟨⟨sourceClear, targetClear⟩, sourcePlain, targetPlain⟩ deeper.skipped }⟩
    | guarded sourceHandler targetHandler outer sourceRegistered targetRegistered kind =>
      exact ⟨⟨[], [], source, target, sourceRest, targetRest, sourceHandler, targetHandler, outer,
        rfl, rfl, .nil, sourceRegistered, targetRegistered, kind, head, suffix⟩⟩

def sourceLanding {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {program : LiftSsaExt.Program}
    {sourceStack targetStack : List Continuation}
    (site : SavedHandlerSite core program sourceStack targetStack)
    (process : Process World) (exc : Exception) : State World :=
  ⟨LiftSsaExt.handlerLanding site.sourceCaller.frame site.sourceHandler site.outer exc,
    site.sourceRest, process⟩

def targetLanding {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {program : LiftSsaExt.Program}
    {sourceStack targetStack : List Continuation}
    (site : SavedHandlerSite core program sourceStack targetStack)
    (process : Process World) (exc : Exception) : State World :=
  ⟨LiftSsaExt.handlerLanding site.targetCaller.frame site.targetHandler [] exc, site.targetRest, process⟩

private theorem skipped_clear {left right : List Continuation}
    (paired : List.Forall₂ (fun l r : Continuation => (l.frame.handlers = [] ∧ r.frame.handlers = []) ∧
      l.callHandler = none ∧ r.callHandler = none) left right) :
    ((∀ caller ∈ left, caller.frame.handlers = []) ∧ (∀ caller ∈ right, caller.frame.handlers = [])) ∧
      (∀ caller ∈ left, caller.callHandler = none) ∧ (∀ caller ∈ right, caller.callHandler = none) := by
  induction paired with
  | nil => simp
  | cons first _ rest =>
    simp only [List.forall_mem_cons, first.1.1, first.1.2, first.2.1, first.2.2, true_and]
    exact rest

private theorem callerPlain {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {program : LiftSsaExt.Program}
    {sourceStack targetStack : List Continuation}
    (site : SavedHandlerSite core program sourceStack targetStack) :
    site.sourceCaller.callHandler = none ∧ site.targetCaller.callHandler = none := by
  obtain ⟨_, _, _, _, _, _, protection⟩ := site.caller
  cases protection with
  | unprotected _ _ sourcePlain targetPlain => exact ⟨sourcePlain, targetPlain⟩
  | guarded _ _ _ _ _ _ sourcePlain targetPlain => exact ⟨sourcePlain, targetPlain⟩

theorem source_step {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {program : LiftSsaExt.Program}
    {sourceStack targetStack : List Continuation}
    (site : SavedHandlerSite core program sourceStack targetStack)
    (process : Process World) (exc : Exception) (frame : Frame) (clear : frame.handlers = []) :
    unwind process exc frame sourceStack = .next [] (site.sourceLanding process exc) := by
  exact (congrArg (unwind process exc frame) site.sourceShape).trans
    (LiftSsaExt.unwind_to_saved_handler process exc frame _ _ _ _ _ clear
      (skipped_clear site.skipped).1.1 (skipped_clear site.skipped).2.1
      (callerPlain site).1 site.sourceRegistered)

theorem target_step {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {program : LiftSsaExt.Program}
    {sourceStack targetStack : List Continuation}
    (site : SavedHandlerSite core program sourceStack targetStack)
    (process : Process World) (exc : Exception) (frame : Frame) (clear : frame.handlers = []) :
    unwind process exc frame targetStack = .next [] (site.targetLanding process exc) := by
  exact (congrArg (unwind process exc frame) site.targetShape).trans
    (LiftSsaExt.unwind_to_saved_handler process exc frame _ _ _ _ _ clear
      (skipped_clear site.skipped).1.2 (skipped_clear site.skipped).2.2
      (callerPlain site).2 site.targetRegistered)

theorem landing_agreement {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {program : LiftSsaExt.Program}
    {sourceStack targetStack : List Continuation}
    (site : SavedHandlerSite core program sourceStack targetStack)
    (sourceProcess targetProcess : Process World) (exc : Exception)
    (process : { sourceProcess with reds := 0 } = { targetProcess with reds := 0 }) :
    StatesAgree core program (site.sourceLanding sourceProcess exc) (site.targetLanding targetProcess exc) := by
  obtain ⟨_, _, _, _, _, lands, _⟩ := site.caller
  have meet : HandlersMeet core program site.sourceHandler site.outer site.targetHandler site.sourceCaller.frame
      site.targetCaller.frame := ⟨site.kind, lands _ _ _ site.sourceRegistered site.targetRegistered⟩
  exact ⟨.inr (.inl (meet.landing exc)), site.rest, process⟩

end SavedHandlerSite

/-- Extend a genuinely reached pair through a fetched raise and its linked
callee unwind. The landing frames recover the selected callers' complete
register files, including every saved Y slot. -/
theorem reachable_saved_unwind {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {program : LiftSsaExt.Program}
    {source : LiftGuard.SourceProgram} {runtime : Runtime World}
    {sourceEntry targetEntry s t ready arrived : State World} {exc : Exception} {trace setupTrace : Trace}
    (reached : PairedReachable (LiftGuard.sourceStep runtime source) (LiftSsaExt.step runtime program)
      sourceEntry targetEntry s t)
    (saved : List.Forall₂ (SavedFramesAgree core program) s.stack t.stack)
    (processAgreement : { s.process with reds := 0 } = { t.process with reds := 0 })
    (raised : LiftGuard.sourceStep runtime source s = s.raise exc)
    (setup : LiftBranchTrace.Prefix runtime program t ready setupTrace)
    (targetRaised : LiftSsaExt.step runtime program ready = ready.raise exc)
    (sourceClear : s.frame.handlers = []) (targetClear : t.frame.handlers = [])
    (ran : LiftGuard.sourceStep runtime source s = .next trace arrived) :
    ∃ site : SavedHandlerSite core program s.stack ready.stack,
      let targetArrival := site.targetLanding ready.process exc
      arrived = site.sourceLanding s.process exc ∧
      PairedReachable (LiftGuard.sourceStep runtime source) (LiftSsaExt.step runtime program)
        sourceEntry targetEntry arrived targetArrival ∧
      StatesAgree core program arrived targetArrival ∧
      arrived.frame.regs = site.sourceCaller.frame.regs ∧
      targetArrival.frame.regs = site.targetCaller.frame.regs := by
  have paired : List.Forall₂ (SavedFramesAgree core program) s.stack ready.stack :=
    setup.stack ▸ saved
  have unwinds : unwind s.process exc s.frame s.stack = .next trace arrived := raised.symm.trans ran
  obtain ⟨site⟩ := SavedHandlerSite.of_unwind paired sourceClear unwinds
  have sourceRun := site.source_step s.process exc s.frame sourceClear
  obtain ⟨rfl, rfl⟩ := TracedStep.next_deterministic unwinds sourceRun
  have targetRun := targetRaised.trans (site.target_step ready.process exc ready.frame
    (setup.handlers.trans targetClear))
  refine ⟨site, rfl, ?_, site.landing_agreement _ _ exc ?_, rfl, rfl⟩
  · exact reached.extend (.next ran (.refl _))
      (setup.steps.append (Steps.next targetRun (.refl _)))
      (by simp only [List.append_nil, setup.silent]; rfl)
  · rw [setup.process]
    exact processAgreement

/-- A failed emitted integer operation supplies both machine raise
equations needed by `reachable_saved_unwind`. Both use the same badarith
payload when the callee's operand is not an integer. -/
theorem arithmetic_raise {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {program : LiftSsaExt.Program} {s t : State World} {op : ssa.lift.ArithmeticOp}
    {sourceArgs : List FullBeam.Src} {targetArgs : List FullSsa.Operand}
    {sourceDst targetDst : Nat} {lhs rhs : FullVal}
    (sourceAt : source.fetch s.frame.point =
      some (.reference (.exec (LiftControl.arithmeticPrim op) sourceArgs [sourceDst])))
    (targetAt : program.fetch t.frame.point =
      some (.reference (.prim ⟨LiftControl.arithmeticPrim op, targetArgs, [targetDst], none⟩)))
    (sourceRead : sourceArgs.mapM (FullBeam.Src.read s.frame.regs) = some [lhs, rhs])
    (targetRead : targetArgs.mapM (FullSsa.Operand.read t.frame.regs) = some [lhs, rhs])
    (fails : LiftControl.arithmeticResult op lhs rhs = none) :
    let exc : Exception := ⟨.error, .atom atomBadarith, .nil⟩
    LiftGuard.sourceStep runtime source s = s.raise exc ∧ LiftSsaExt.step runtime program t = t.raise exc := by
  have arithmetic := arithmetic_steps runtime source program s t op sourceArgs targetArgs
    sourceDst targetDst lhs rhs sourceAt targetAt sourceRead targetRead
  simp only [fails, arithClass] at arithmetic
  exact arithmetic

end BeamcProofs.Sim.BeamToSsa.LiftReachableFrames
