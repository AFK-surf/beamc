import Batteries.Tactic.OpenPrivate
import BeamcProofs.Sim.BeamToSsa.LiftBranchTrace
import BeamcProofs.Sim.BeamToSsa.LiftMixed

/-! # A kept indirect call under an open handler (G4 `call`)

A closure call or an `apply` inside a `try` runs on the target as a caught call. Whatever the callee resolves to
(code, a builtin that returns or raises, an immediate fault, or any of these behind an unwrapped `erlang:apply`),
the two sides agree after the step: the source raises into its open handler, the target into the edge of the call
row (`caught_callee_matched`). `CalleeOutcomes` relates the two sides' outcomes: they differ only in the entry a
call goes to.
-/

namespace BeamcProofs.Sim.BeamToSsa.LiftMixed

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt Result Spec FullMachine
open BeamcProofs.Opt.Extracted
open BeamcProofs.Opt.FullPassSound (eraseInternalEvents eraseInternalEvents_append)
open ProgramSimulation (Steps)

variable {World : Type}

/-- Two outcomes of one call: the entries are a callee entry, everything else is equal. -/
inductive CalleeOutcomes (core : ssa.SsaProgram) [ProgOf core] (program : LiftSsaExt.Program) :
    LiftIndirect.Outcome → LiftIndirect.Outcome → Prop
  | enter {entry targetEntry : Point} {passed : List FullVal} :
      CalleeEntry core program ⟨entry, fun i => passed[i]?, [], none⟩ ⟨targetEntry, fun i => passed[i]?, [], none⟩ →
      CalleeOutcomes core program (.enter entry passed) (.enter targetEntry passed)
  | fault (exc : Exception) : CalleeOutcomes core program (.fault exc) (.fault exc)
  | builtin (m f : Nat) (args : List FullVal) :
      CalleeOutcomes core program (.builtin m f args) (.builtin m f args)
  | unwrapped (cost : Nat) (evs : Trace) {inner targetInner : LiftIndirect.Outcome} :
      CalleeOutcomes core program inner targetInner →
      CalleeOutcomes core program (.unwrapped cost evs inner) (.unwrapped cost evs targetInner)

/-- A raise with an open handler lands on it. -/
theorem raise_handled {s : State World} {handler : Handler} {outer : List Handler} (exc : Exception)
    (active : s.frame.handlers = handler :: outer) :
    s.raise exc = .next [] ⟨LiftSsaExt.handlerLanding s.frame handler outer exc, s.stack, s.process⟩ := by
  rw [State.raise, unwind.eq_def]
  dsimp only
  rw [active]
  rfl

/-- What an unwrapped call of a builtin does, from the result of the BIF. -/
theorem builtin_outcome (runtime : Runtime World) (s : State World) (mode : CallMode) {m f : Nat}
    {args : List FullVal} {outcome : BifOutcome} {process : Process World} {trace : Trace}
    (called : runtime.callBif s.process s.currentModule m f args = (outcome, process, trace)) :
    (LiftIndirect.Outcome.builtin m f args).exec runtime s mode = TracedStep.prepend trace (match outcome with
      | .returned value => returnCall { s with process } mode value
      | .raised exc => State.raise { s with process } exc) := by
  simp only [LiftIndirect.Outcome.exec, called]
  cases outcome <;> rfl

/-- The two sides after the call's step: they agree, or they stand at a callee entry. -/
def Arrived (core : ssa.SsaProgram) [ProgOf core] (program : LiftSsaExt.Program) (s t : State World) : Prop :=
  StatesAgree core program s t ∨
    (CalleeEntry core program s.frame t.frame ∧ List.Forall₂ (SavedFramesAgree core program) s.stack t.stack ∧
      { s.process with reds := 0 } = { t.process with reds := 0 })

section Private

open private installCallHandler finishCaughtCall execCaughtCall from BeamcProofs.Sim.BeamToSsa.LiftSsaExt
open private charge_events charge_events_cost finish_callee_entry from BeamcProofs.Sim.BeamToSsa.LiftMixed

private theorem finish_prepend (t : State World) (trace : Trace) (step : TracedStep (State World)) :
    finishCaughtCall t (step.prepend trace) = (finishCaughtCall t step).prepend trace := by
  cases step <;> rfl

/-- **Paired outcomes of a kept call under an open handler**, run from the charged states: the source raises into its
handler, the target into the edge installed for this call. -/
private theorem outcome_caught {runtime : Runtime World} {core : ssa.SsaProgram} [ProgOf core]
    {program : LiftSsaExt.Program} {s t : State World} {outcome targetOutcome : LiftIndirect.Outcome}
    (paired : CalleeOutcomes core program outcome targetOutcome)
    {edge : LiftSsaExt.ExceptionTarget} {handler : Handler} {outer : List Handler} {dst : Nat}
    (active : s.frame.handlers = handler :: outer) (clear : t.frame.handlers = [])
    (kind : HandlersMeet core program handler outer edge.handler s.frame t.frame)
    (sameModule : s.currentModule = t.currentModule)
    (stacked : List.Forall₂ (SavedFramesAgree core program) s.stack t.stack)
    (saved : SavedFramesAgree core program ⟨s.advance.frame, 0, none, none⟩
      (LiftSsaExt.protectedContinuation t edge dst none))
    (resume : ∀ value, FrameSite core (s.advance.withRegs (s.frame.regs.write 0 value)).frame
      (t.advance.withRegs (t.frame.regs.write dst value)).frame) :
    ∀ sp tp : Process World, { sp with reds := 0 } = { tp with reds := 0 } →
      ∃ left s' right t',
        outcome.exec runtime { s with process := sp } (.keep 0) = .next left s' ∧
        finishCaughtCall t (targetOutcome.exec runtime (installCallHandler { t with process := tp } edge)
          (.keep dst)) = .next right t' ∧
        eraseInternalEvents left = eraseInternalEvents right ∧ Arrived core program s' t' := by
  have landed (exc : Exception) (p : Process World) :
      finishCaughtCall t (State.raise (installCallHandler { t with process := p } edge) exc) =
        .next [] ⟨LiftSsaExt.handlerLanding t.frame edge.handler [] exc, t.stack, p⟩ := by
    rw [raise_handled (handler := edge.handler) (outer := []) exc rfl]
    rfl
  have landing (exc : Exception) (sp tp : Process World) (processes : { sp with reds := 0 } = { tp with reds := 0 }) :
      Arrived core program ⟨LiftSsaExt.handlerLanding s.frame handler outer exc, s.stack, sp⟩
        ⟨LiftSsaExt.handlerLanding t.frame edge.handler [] exc, t.stack, tp⟩ :=
    .inl ⟨.inr (.inl (kind.landing exc)), stacked, processes⟩
  induction paired with
  | @enter entry targetEntry passed callee =>
    intro sp tp processes
    exact ⟨[], ⟨⟨entry, fun i => passed[i]?, [], none⟩, ⟨s.advance.frame, 0, none, none⟩ :: s.stack, sp⟩, [],
      ⟨⟨targetEntry, fun i => passed[i]?, [], none⟩, LiftSsaExt.protectedContinuation t edge dst none :: t.stack, tp⟩,
      rfl, rfl, rfl, .inr ⟨callee, .cons saved stacked, processes⟩⟩
  | fault exc =>
    intro sp tp processes
    exact ⟨[], _, [], _, raise_handled (s := { s with process := sp }) exc active, landed exc tp, rfl,
      landing exc sp tp processes⟩
  | builtin m f args =>
    intro sp tp processes
    cases invoked : runtime.bifCall sp s.currentModule m f args with
    | mk result rest =>
      obtain ⟨world, trace⟩ := rest
      have sourceRun := builtin_outcome runtime { s with process := sp } (.keep 0)
        (Runtime.callBif_of_bifStep (process := sp) (callerMod := s.currentModule) invoked)
      have targetInvoked : runtime.bifCall tp t.currentModule m f args = (result, world, trace) := by
        rw [← Runtime.bifCall_reds processes, ← sameModule]
        exact invoked
      have targetRun := builtin_outcome runtime (installCallHandler { t with process := tp } edge) (.keep dst)
        (Runtime.callBif_of_bifStep (process := tp) (callerMod := t.currentModule) targetInvoked)
      have after : { ({ sp with world } : Process World) with reds := 0 } =
          { ({ tp with world } : Process World) with reds := 0 } :=
        congrArg (fun p : Process World => { p with world }) processes
      cases result with
      | returned value =>
        refine ⟨trace ++ [], { s.advance.withRegs (s.frame.regs.write 0 value) with process := { sp with world } },
          trace ++ [], { t.advance.withRegs (t.frame.regs.write dst value) with process := { tp with world } },
          sourceRun, ?_, rfl, .inl ⟨.inl (resume value), stacked, after⟩⟩
        rw [targetRun, finish_prepend]
        simp [finishCaughtCall, installCallHandler, TracedStep.prepend, returnCall, State.advance, State.atPc,
          State.withRegs, clear]
      | raised exc =>
        refine ⟨trace ++ [], _, trace ++ [], _, ?_, ?_, rfl, landing exc { sp with world } { tp with world } after⟩
        · rw [sourceRun]
          exact congrArg (TracedStep.prepend trace)
            (raise_handled (s := { s with process := { sp with world } }) exc active)
        · rw [targetRun, finish_prepend]
          exact congrArg (TracedStep.prepend trace) (landed exc { tp with world })
  | @unwrapped cost evs inner targetInner _ ih =>
    intro sp tp processes
    obtain ⟨left, s', right, t', sourceRun, targetRun, observed, arrived⟩ :=
      ih { sp with reds := (Spec.charge runtime.sliceReds sp.reds cost).2 }
        { tp with reds := (Spec.charge runtime.sliceReds tp.reds cost).2 } processes
    refine ⟨(State.charge { s with process := sp } runtime cost).1 ++ (evs ++ left), s',
      (State.charge { t with process := tp } runtime cost).1 ++ (evs ++ right), t', ?_, ?_, ?_, arrived⟩
    · change TracedStep.prepend _ (TracedStep.prepend evs (inner.exec runtime _ (.keep 0))) = _
      exact congrArg (fun step => TracedStep.prepend (State.charge { s with process := sp } runtime cost).1
        (TracedStep.prepend evs step)) sourceRun
    · change finishCaughtCall t (TracedStep.prepend _ (TracedStep.prepend evs
        (targetInner.exec runtime _ (.keep dst)))) = _
      rw [finish_prepend, finish_prepend]
      exact congrArg (fun step => TracedStep.prepend (State.charge { t with process := tp } runtime cost).1
        (TracedStep.prepend evs step)) targetRun
    · simp only [eraseInternalEvents_append, charge_events_cost, observed]

/-- A matched step of the target behind a silent prefix. -/
theorem arrived_behind {runtime : Runtime World} {core : ssa.SsaProgram} [ProgOf core]
    {source : LiftGuard.SourceProgram} {program : LiftSsaExt.Program} {s t u s' t' : State World}
    {setup left right : Trace} (prelude : LiftBranchTrace.Prefix runtime program t u setup)
    (beam : LiftGuard.sourceStep runtime source s = .next left s')
    (ssa : LiftSsaExt.step runtime program u = .next right t')
    (observed : eraseInternalEvents left = eraseInternalEvents right) (arrived : Arrived core program s' t') :
    ∃ raw final, ObservedSteps core runtime source program s t left raw s' final ∧
      EmissionSpan (LiftSsaExt.step runtime program) t raw final ∧ StatesAgree core program s' final := by
  have steps : ObservedSteps core runtime source program s t left (setup ++ right) s' t' :=
    .ordinary (by simpa only [List.append_nil] using Steps.next beam (.refl _))
      (prelude.steps.append (by simpa only [List.append_nil] using Steps.next ssa (.refl _)))
      (by rw [eraseInternalEvents_append, prelude.silent, List.nil_append, observed])
  have span : EmissionSpan (LiftSsaExt.step runtime program) t (setup ++ right) t' :=
    .before prelude.steps prelude.silent (.single ssa)
  rcases arrived with agrees | ⟨callee, stacked, processes⟩
  · exact ⟨_, t', steps, span, agrees⟩
  · obtain ⟨raw, final, whole, span, agrees, _⟩ :=
      finish_callee_entry (width := none) steps span True.intro callee stacked processes
    exact ⟨raw, final, whole, span, agrees⟩

/-- **A kept indirect call under an open handler always continues, and the target matches it.** `sourceRun` and
`targetRun` say that both sides charge one reduction, emit the call's events and run the paired outcomes; the events may
differ in what the observation erases. The target runs the call at `u`, behind a silent prefix (the rows that read the
operands). -/
theorem caught_callee_matched {runtime : Runtime World} {core : ssa.SsaProgram} [ProgOf core]
    {source : LiftGuard.SourceProgram} {program : LiftSsaExt.Program} {s t u : State World} {setup : Trace}
    {outcome targetOutcome : LiftIndirect.Outcome} {events targetEvents : Trace} {call : FullSsa.Term} {dst : Nat}
    (paired : CalleeOutcomes core program outcome targetOutcome)
    (sourceRun : LiftGuard.sourceStep runtime source s =
      ((outcome.exec runtime (s.charge runtime 1).2 (.keep 0)).prepend events).prepend (s.charge runtime 1).1)
    (prelude : LiftBranchTrace.Prefix runtime program t u setup)
    {edge : LiftSsaExt.ExceptionTarget} (fetched : program.fetch u.frame.point = some (.caughtCall call edge))
    (targetRun : ∀ v : State World, v.frame.regs = u.frame.regs →
      FullSsa.execTerm runtime program.tables v call =
        ((targetOutcome.exec runtime (v.charge runtime 1).2 (.keep dst)).prepend targetEvents).prepend
          (v.charge runtime 1).1)
    {handler : Handler} {outer : List Handler}
    (active : s.frame.handlers = handler :: outer) (targetClear : t.frame.handlers = [])
    (kind : HandlersMeet core program handler outer edge.handler s.frame u.frame)
    (sameModule : s.currentModule = u.currentModule)
    (agreement : StatesAgree core program s t)
    (saved : SavedFramesAgree core program ⟨s.advance.frame, 0, none, none⟩
      (LiftSsaExt.protectedContinuation u edge dst none))
    (resume : ∀ value, FrameSite core (s.advance.withRegs (s.frame.regs.write 0 value)).frame
      (u.advance.withRegs (u.frame.regs.write dst value)).frame)
    (sameEvents : eraseInternalEvents events = eraseInternalEvents targetEvents := by rfl) :
    ∃ trace s', LiftGuard.sourceStep runtime source s = .next trace s' ∧
      ∃ raw t', ObservedSteps core runtime source program s t trace raw s' t' ∧
        EmissionSpan (LiftSsaExt.step runtime program) t raw t' ∧ StatesAgree core program s' t' := by
  have clear : u.frame.handlers = [] := prelude.handlers.trans targetClear
  have stacked : List.Forall₂ (SavedFramesAgree core program) s.stack u.stack := by
    rw [prelude.stack]
    exact agreement.saved
  have processes : { (s.charge runtime 1).2.process with reds := 0 } =
      { (u.charge runtime 1).2.process with reds := 0 } := by
    change { s.process with reds := 0 } = { u.process with reds := 0 }
    rw [prelude.process]
    exact agreement.process
  obtain ⟨left, s', right, t', sourceExec, targetExec, observed, arrived⟩ :=
    outcome_caught (runtime := runtime) paired active clear kind sameModule stacked saved resume
      (s.charge runtime 1).2.process (u.charge runtime 1).2.process processes
  have beam : LiftGuard.sourceStep runtime source s = .next ((s.charge runtime 1).1 ++ (events ++ left)) s' := by
    rw [sourceRun]
    exact congrArg (fun step => TracedStep.prepend (s.charge runtime 1).1 (TracedStep.prepend events step)) sourceExec
  have ssa : LiftSsaExt.step runtime program u = .next ((u.charge runtime 1).1 ++ (targetEvents ++ right)) t' := by
    rw [LiftSsaExt.step_of_fetch runtime program u fetched]
    simp only [LiftSsaExt.exec, execCaughtCall, clear, List.isEmpty_nil, Bool.not_true]
    rw [targetRun (installCallHandler u edge) rfl]
    change finishCaughtCall u (TracedStep.prepend _ (TracedStep.prepend _ _)) = _
    rw [finish_prepend, finish_prepend]
    exact congrArg (fun step => TracedStep.prepend (u.charge runtime 1).1 (TracedStep.prepend targetEvents step))
      targetExec
  exact ⟨_, s', beam, arrived_behind prelude beam ssa
    (by simp only [eraseInternalEvents_append, charge_events, sameEvents, observed]) arrived⟩

end Private

end BeamcProofs.Sim.BeamToSsa.LiftMixed
