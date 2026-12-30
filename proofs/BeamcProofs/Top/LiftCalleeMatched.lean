import Batteries.Tactic.OpenPrivate
import BeamcProofs.Top.LiftCaughtCallee
import BeamcProofs.Top.LiftClosureFaultStop
import BeamcProofs.Top.LiftExecOutcome

/-! # Indirect calls: where they go, and that the two sides agree after them (G4 `call`)

`Goes` says what a closure call or an `apply` runs (code, a fault, a builtin, or one of these behind an unwrapped
`erlang:apply/2,3`), for every callee: `closure_goes`, `apply_goes`. The two tables of a real lift send the call to
paired outcomes (`Goes.transfer`).

`plain_callee_matched` is the counterpart of `caught_callee_matched` for a frame without handlers, for a kept and for
a tail call, and `plain_callee_stop` is for a call that ends the run. The target may read the callee first (`Prefix`):
a literal can be an exported fun, so a call behind a constant read is not always a fault.
-/

namespace BeamcProofs.Sim.BeamToSsa.LiftMixed

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt Result Spec FullMachine
open BeamcProofs.Opt.Extracted
open BeamcProofs.Opt.FullPassSound (eraseInternalEvents eraseInternalEvents_append)
open ProgramSimulation (Steps)
open LiftIndirect (Callee Resolution ExportTarget CallPair Unwraps)

variable {World : Type}

/-! ## Where an indirect call goes -/

/-- What an indirect call runs once it is charged. -/
inductive Goes (runtime : Runtime World) (exports : Exports) (funs : FunEntries) (values : List FullVal) :
    Callee → LiftIndirect.Outcome → Prop
  | resolved {callee : Callee} {outcome : LiftIndirect.Outcome} :
      Resolution runtime exports funs values callee outcome → Goes runtime exports funs values callee outcome
  | builtin {callee : Callee} {m f : Nat} : ExportTarget values callee m f →
      exports m f values.length = .builtin → runtime.isApply m f values.length = false →
      Goes runtime exports funs values callee (.builtin m f values)

/-- Every closure call goes somewhere. -/
theorem closure_goes (runtime : Runtime World) (exports : Exports) (funs : FunEntries) (s : State World)
    (values : List FullVal) (fn : FullVal) : ∃ outcome, Goes runtime exports funs values (.closure fn) outcome := by
  rcases Top.LiftClosureFaultStop.closure_call_cases runtime exports funs s values fn .tail with
    ⟨entry, passed, enters⟩ | ⟨exc, fault⟩ | ⟨m, f, target, exported, notApply⟩ | ⟨cost, evs, inner, unwrapped⟩
  · exact ⟨_, .resolved enters⟩
  · exact ⟨_, .resolved fault⟩
  · exact ⟨_, .builtin target exported notApply⟩
  · exact ⟨_, .resolved unwrapped⟩

/-- Every `apply` goes somewhere. -/
theorem apply_goes (runtime : Runtime World) (exports : Exports) (funs : FunEntries) (values : List FullVal)
    (m f : FullVal) : ∃ outcome, Goes runtime exports funs values (.apply m f) outcome := by
  by_cases atoms : ∃ a b, m = .atom a ∧ f = .atom b
  swap
  · exact ⟨_, .resolved (.badApply fun a b same =>
      atoms ⟨a, b, congrArg Prod.fst same, congrArg Prod.snd same⟩)⟩
  obtain ⟨a, b, rfl, rfl⟩ := atoms
  cases isApply : runtime.isApply a b values.length with
  | true =>
    obtain ⟨cost, evs, inner, unwraps⟩ := Unwraps.cases runtime exports funs a b values
    exact ⟨_, .resolved (.appliedUnwrap isApply unwraps)⟩
  | false =>
    cases exported : exports a b values.length with
    | function pc => exact ⟨_, .resolved (.applyEntry isApply exported)⟩
    | builtin => exact ⟨_, .builtin (.apply a b) exported isApply⟩
    | undefined => exact ⟨_, .resolved (.undefinedApply isApply exported)⟩

/-- The call charges one reduction, emits its event and runs its outcome. -/
theorem Goes.execute {runtime : Runtime World} {exports : Exports} {funs : FunEntries} {values : List FullVal}
    {callee : Callee} {outcome : LiftIndirect.Outcome}
    (goes : Goes runtime exports funs values callee outcome) (s : State World)
    (mode : CallMode) : callee.call runtime exports funs s values mode =
      ((outcome.exec runtime (s.charge runtime 1).2 mode).prepend (callee.events values)).prepend
        (s.charge runtime 1).1 := by
  cases goes with
  | resolved resolves => exact resolves.execute s mode
  | builtin target exported notApply =>
    rw [target.execute, invokeExport_of_not_apply _ _ _ _ _ notApply, invokeResolved, exported]
    rfl

/-- Whether an outcome run from `s` returns synchronously, from a builtin. -/
def outcomeReturns (runtime : Runtime World) : State World → LiftIndirect.Outcome → Bool
  | _, .enter _ _ => false
  | _, .fault _ => false
  | s, .unwrapped cost _ inner => outcomeReturns runtime (s.charge runtime cost).2 inner
  | s, .builtin m f args =>
    match (runtime.callBif s.process s.currentModule m f args).1 with
    | .returned _ => true
    | .raised _ => false

/-- The target's test for a synchronous return of a tail call reads its outcome. -/
theorem Goes.returns {runtime : Runtime World} {source : LiftGuard.SourceProgram} {program : LiftSsaExt.Program}
    {values : List FullVal} {callee : Callee} {outcome : LiftIndirect.Outcome} {s t : State World} {mode : CallMode}
    {call : FullSsa.Term} (goes : Goes runtime program.tables.exports program.tables.funs values callee outcome)
    (pair : CallPair source s t values mode .tail callee call) :
    program.tailBuiltinReturns runtime t call = outcomeReturns runtime (t.charge runtime 1).2 outcome := by
  cases goes with
  | builtin target exported notApply =>
    cases target <;> cases pair <;>
      simp_all [LiftSsaExt.Program.tailBuiltinReturns, LiftSsaExt.builtinReturns, LiftSsaExt.resolvedReturns,
        outcomeReturns]
    all_goals rfl
  | resolved resolves =>
    cases outcome with
    | fault exc => rw [pair.tailBuiltinReturns_of_fault resolves]; rfl
    | builtin m f args => cases resolves
    | enter entry passed =>
      revert pair
      cases resolves <;> intro pair <;> cases pair <;>
        simp_all [LiftSsaExt.Program.tailBuiltinReturns, LiftSsaExt.builtinReturns, LiftSsaExt.resolvedReturns,
          outcomeReturns]
    | unwrapped cost evs inner =>
      by_cases builtin : ∃ m f args, inner = .builtin m f args
      · obtain ⟨m, f, args, rfl⟩ := builtin
        revert pair
        cases resolves with
        | appliedUnwrap isApply unwraps | closureUnwrap isApply unwraps =>
          cases unwraps with
          | builtin unwrapped resolved =>
            intro pair
            cases pair <;>
              simp_all [LiftSsaExt.Program.tailBuiltinReturns, LiftSsaExt.builtinReturns, LiftSsaExt.resolvedReturns,
                outcomeReturns]
            all_goals rfl
      · rw [pair.tailBuiltinReturns_of_unwrapped resolves fun m f args same => builtin ⟨m, f, args, same⟩]
        cases inner with
        | builtin m f args => exact (builtin ⟨m, f, args, rfl⟩).elim
        | enter _ _ | fault _ => rfl
        | unwrapped _ _ _ =>
          cases resolves with
          | appliedUnwrap _ unwraps | closureUnwrap _ unwraps => cases unwraps

/-- The target's test for a synchronous return of a tail call of `m:f` reads its outcome. -/
theorem builtinReturns_goes {runtime : Runtime World} {exports : Exports} {funs : FunEntries} {values : List FullVal}
    {m f : Nat} {outcome : LiftIndirect.Outcome}
    (goes : Goes runtime exports funs values (.apply (.atom m) (.atom f)) outcome) (s : State World) :
    LiftSsaExt.builtinReturns runtime exports s m f values = outcomeReturns runtime s outcome := by
  cases goes with
  | builtin target exported notApply =>
    cases target
    simp [LiftSsaExt.builtinReturns, LiftSsaExt.resolvedReturns, notApply, exported, outcomeReturns]
    rfl
  | resolved resolves =>
    cases resolves with
    | applyEntry notApply resolved | undefinedApply notApply resolved =>
      simp [LiftSsaExt.builtinReturns, LiftSsaExt.resolvedReturns, notApply, resolved, outcomeReturns]
    | badApply invalid => exact (invalid _ _ rfl).elim
    | appliedUnwrap isApply unwraps =>
      cases unwraps with
      | function unwrapped resolved | undefined unwrapped resolved | builtin unwrapped resolved =>
        simp [LiftSsaExt.builtinReturns, LiftSsaExt.resolvedReturns, isApply, unwrapped, resolved, outcomeReturns]
        all_goals rfl
      | localEntry unwrapped | localBadArity unwrapped | raise unwrapped | localUnresolved unwrapped =>
        simp [LiftSsaExt.builtinReturns, isApply, unwrapped, outcomeReturns]

/-! ## The two sides after the call -/

theorem next_of_prepend {step : TracedStep (State World)} {pre events : Trace} {s' : State World}
    (run : step.prepend pre = .next events s') : ∃ rest, step = .next rest s' ∧ events = pre ++ rest := by
  cases step with
  | next rest next =>
    simp only [TracedStep.prepend, TracedStep.next.injEq] at run
    exact ⟨rest, by rw [run.2], run.1.symm⟩
  | done _ _ | blocked _ _ | stuck => cases run

/-- What the target does with a call's step: a tail call that returned from a builtin leaves its caller. -/
def afterMode (program : LiftSsaExt.Program) (t : State World) (returns : Bool) :
    CallMode → TracedStep (State World) → TracedStep (State World)
  | .tail, step => program.finishTailCall t returns step
  | _, step => step

theorem afterMode_prepend (program : LiftSsaExt.Program) (t : State World) (returns : Bool) (mode : CallMode)
    (step : TracedStep (State World)) (pre : Trace) :
    afterMode program t returns mode (step.prepend pre) = (afterMode program t returns mode step).prepend pre := by
  cases mode with
  | keep _ | keepMany _ => rfl
  | tail =>
    cases step with
    | done _ _ | blocked _ _ | stuck => rfl
    | next events next =>
      simp only [afterMode, TracedStep.prepend, LiftSsaExt.Program.finishTailCall]
      split
      · split <;> rfl
      · rfl

theorem afterMode_false (program : LiftSsaExt.Program) (t : State World) (mode : CallMode)
    (step : TracedStep (State World)) : afterMode program t false mode step = step := by
  cases mode with
  | keep _ | keepMany _ => rfl
  | tail => exact LiftSsaExt.Program.finishTailCall_false program t step

/-- The modes of a paired call: both sides keep their caller, which resumes alike for every value, or both are tail
calls. -/
inductive PairedModes (core : ssa.SsaProgram) [ProgOf core] (program : LiftSsaExt.Program) (s t : State World) :
    CallMode → CallMode → Prop
  | keep {dst : Nat} :
      SavedFramesAgree core program ⟨s.advance.frame, 0, none, none⟩ ⟨t.advance.frame, dst, none, none⟩ →
      (∀ value, FrameSite core (s.advance.withRegs (s.frame.regs.write 0 value)).frame
        (t.advance.withRegs (t.frame.regs.write dst value)).frame) →
      PairedModes core program s t (.keep 0) (.keep dst)
  | tail : PairedModes core program s t .tail .tail

section Private

open private charge_events charge_events_cost from BeamcProofs.Sim.BeamToSsa.LiftMixed

/-- **Paired outcomes of a call in a frame without handlers**, run from the charged states. -/
private theorem outcome_plain {runtime : Runtime World} {core : ssa.SsaProgram} [ProgOf core]
    {program : LiftSsaExt.Program} {s t : State World} {outcome targetOutcome : LiftIndirect.Outcome}
    (paired : CalleeOutcomes core program outcome targetOutcome) {sourceMode targetMode : CallMode}
    (modes : PairedModes core program s t sourceMode targetMode)
    (sourceClear : s.frame.handlers = []) (targetClear : t.frame.handlers = [])
    (sameModule : s.currentModule = t.currentModule)
    (stacked : List.Forall₂ (SavedFramesAgree core program) s.stack t.stack) :
    ∀ sp tp : Process World, { sp with reds := 0 } = { tp with reds := 0 } → ∀ left s',
      outcome.exec runtime { s with process := sp } sourceMode = .next left s' →
      ∃ right t', afterMode program t (outcomeReturns runtime { t with process := tp } targetOutcome) targetMode
          (targetOutcome.exec runtime { t with process := tp } targetMode) = .next right t' ∧
        eraseInternalEvents left = eraseInternalEvents right ∧ Arrived core program s' t' := by
  have raised (exc : Exception) (sp tp : Process World) (processes : { sp with reds := 0 } = { tp with reds := 0 })
      {left : Trace} {s' : State World} (run : State.raise { s with process := sp } exc = .next left s') :
      ∃ t', State.raise { t with process := tp } exc = .next left t' ∧ Arrived core program s' t' := by
    obtain ⟨arrival, targetRun, landing, suffix, sourceProcess, targetProcess⟩ :=
      paired_saved_unwind stacked sp tp exc s.frame t.frame sourceClear targetClear run
    exact ⟨arrival, targetRun, .inl ⟨.inr (.inl landing), suffix, by
      rw [sourceProcess, targetProcess]
      exact processes⟩⟩
  induction paired with
  | @enter entry targetEntry passed callee =>
    intro sp tp processes left s' run
    rw [show outcomeReturns runtime { t with process := tp } (.enter targetEntry passed) = false from rfl,
      afterMode_false]
    cases modes with
    | @keep dst saved resume =>
      obtain ⟨rfl, rfl⟩ := TracedStep.next_deterministic run
        (show LiftIndirect.Outcome.exec runtime { s with process := sp } (.keep 0) (.enter entry passed) =
          .next [] ⟨⟨entry, fun i => passed[i]?, [], none⟩, ⟨s.advance.frame, 0, none, none⟩ :: s.stack, sp⟩ from rfl)
      exact ⟨[], ⟨⟨targetEntry, fun i => passed[i]?, [], none⟩, ⟨t.advance.frame, dst, none, none⟩ :: t.stack, tp⟩,
        rfl, rfl, .inr ⟨callee, .cons saved stacked, processes⟩⟩
    | tail =>
      obtain ⟨rfl, rfl⟩ := TracedStep.next_deterministic run
        (show LiftIndirect.Outcome.exec runtime { s with process := sp } .tail (.enter entry passed) =
          .next [] ⟨⟨entry, fun i => passed[i]?, [], none⟩, s.stack, sp⟩ from rfl)
      exact ⟨[], ⟨⟨targetEntry, fun i => passed[i]?, [], none⟩, t.stack, tp⟩, rfl, rfl,
        .inr ⟨callee, stacked, processes⟩⟩
  | fault exc =>
    intro sp tp processes left s' run
    rw [show outcomeReturns runtime { t with process := tp } (.fault exc) = false from rfl, afterMode_false]
    obtain ⟨t', targetRun, arrived⟩ := raised exc sp tp processes run
    exact ⟨left, t', targetRun, rfl, arrived⟩
  | builtin m f args =>
    intro sp tp processes left s' run
    cases invoked : runtime.bifCall sp s.currentModule m f args with
    | mk result rest =>
      obtain ⟨world, trace⟩ := rest
      have sourceRun := builtin_outcome runtime { s with process := sp } sourceMode
        (Runtime.callBif_of_bifStep (process := sp) (callerMod := s.currentModule) invoked)
      have targetInvoked : runtime.bifCall tp t.currentModule m f args = (result, world, trace) := by
        rw [← Runtime.bifCall_reds processes, ← sameModule]
        exact invoked
      have targetCall := Runtime.callBif_of_bifStep (process := tp) (callerMod := t.currentModule) targetInvoked
      have targetRun := builtin_outcome runtime { t with process := tp } targetMode targetCall
      have after : { ({ sp with world } : Process World) with reds := 0 } =
          { ({ tp with world } : Process World) with reds := 0 } :=
        congrArg (fun p : Process World => { p with world }) processes
      rw [sourceRun] at run
      rw [targetRun, afterMode_prepend]
      cases result with
      | raised exc =>
        have noReturn : outcomeReturns runtime { t with process := tp } (.builtin m f args) = false := by
          change (match (runtime.callBif tp t.currentModule m f args).1 with
            | .returned _ => true
            | .raised _ => false) = false
          rw [targetCall]
        rw [noReturn, afterMode_false]
        obtain ⟨rest, inner, rfl⟩ := next_of_prepend run
        obtain ⟨t', raisedRun, arrived⟩ := raised exc { sp with world } { tp with world } after inner
        refine ⟨trace ++ rest, t', ?_, rfl, arrived⟩
        change TracedStep.prepend trace (State.raise { t with process := { tp with world } } exc) = _
        rw [raisedRun]
        rfl
      | returned value =>
        have didReturn : outcomeReturns runtime { t with process := tp } (.builtin m f args) = true := by
          change (match (runtime.callBif tp t.currentModule m f args).1 with
            | .returned _ => true
            | .raised _ => false) = true
          rw [targetCall]
        obtain ⟨rest, inner, rfl⟩ := next_of_prepend run
        cases modes with
        | @keep dst saved resume =>
          obtain ⟨rfl, rfl⟩ := TracedStep.next_deterministic inner
            (show returnCall { s with process := { sp with world } } (.keep 0) value = .next []
              { s.advance.withRegs (s.frame.regs.write 0 value) with process := { sp with world } } from rfl)
          exact ⟨trace ++ [], { t.advance.withRegs (t.frame.regs.write dst value) with process := { tp with world } },
            rfl, rfl, .inl ⟨.inl (resume value), stacked, after⟩⟩
        | tail =>
          rw [didReturn]
          change returnValues { s with process := { sp with world } } [value] = _ at inner
          cases sourceStack : s.stack with
          | nil => simp [returnValues, sourceStack] at inner
          | cons caller callers =>
            -- the split is on an equation: the goal keeps `t.stack`
            obtain ⟨targetCaller, targetCallers, targetStack⟩ : ∃ caller callers, t.stack = caller :: callers := by
              cases found : t.stack with
              | nil => rw [sourceStack, found] at stacked; cases stacked
              | cons caller callers => exact ⟨caller, callers, rfl⟩
            rw [sourceStack, targetStack] at stacked
            obtain ⟨⟨dst, sourceDst, sourceWorker, targetDst, resume, -⟩, remaining⟩ := List.forall₂_cons.mp stacked
            have back : returnValues { s with process := { sp with world } } [value] = .next []
                ⟨{ caller.frame with regs := caller.frame.regs.write 0 value }, callers, { sp with world }⟩ := by
              simp [returnValues, sourceStack, sourceDst, sourceWorker, RegFile.writeMany]
            obtain ⟨rfl, rfl⟩ := TracedStep.next_deterministic inner back
            have targetBack : returnCall { t with process := { tp with world } } .tail value = .next []
                ⟨{ targetCaller.frame with regs := targetCaller.frame.regs.write dst value }, targetCallers,
                  { tp with world }⟩ := by
              change returnValues { t with process := { tp with world } } [value] = _
              simp [returnValues, targetStack, targetDst, RegFile.writeMany]
            have left_ : afterMode program t true .tail (returnCall { t with process := { tp with world } } .tail
                value) = .next [] ⟨{ (program.returnCaller targetCaller).frame with
                  regs := (program.returnCaller targetCaller).frame.regs.write dst value }, targetCallers,
                  { tp with world }⟩ := by
              rw [targetBack]
              simp only [afterMode, LiftSsaExt.Program.finishTailCall, targetStack, ↓reduceIte]
              rw [LiftSsaExt.Program.returnCaller_write]
            refine ⟨trace ++ [], ⟨{ (program.returnCaller targetCaller).frame with
              regs := (program.returnCaller targetCaller).frame.regs.write dst value }, targetCallers,
              { tp with world }⟩, ?_, rfl, .inl ⟨.inl (resume value), remaining, after⟩⟩
            exact congrArg (TracedStep.prepend trace) left_
  | @unwrapped cost evs inner targetInner _ ih =>
    intro sp tp processes left s' run
    obtain ⟨charged, step, rfl⟩ := next_of_prepend run
    obtain ⟨rest, innerRun, rfl⟩ := next_of_prepend step
    obtain ⟨right, t', targetRun, observed, arrived⟩ :=
      ih { sp with reds := (Spec.charge runtime.sliceReds sp.reds cost).2 }
        { tp with reds := (Spec.charge runtime.sliceReds tp.reds cost).2 } processes _ _ innerRun
    refine ⟨(State.charge { t with process := tp } runtime cost).1 ++ (evs ++ right), t', ?_, ?_, arrived⟩
    · change afterMode program t _ targetMode (TracedStep.prepend _ (TracedStep.prepend evs
        (targetInner.exec runtime _ targetMode))) = _
      rw [afterMode_prepend, afterMode_prepend]
      exact congrArg (fun step => TracedStep.prepend (State.charge { t with process := tp } runtime cost).1
        (TracedStep.prepend evs step)) targetRun
    · simp only [eraseInternalEvents_append, charge_events_cost, observed]

/-- The target's step at a paired call. -/
private theorem target_run {runtime : Runtime World} {core : ssa.SsaProgram} [ProgOf core]
    {source : LiftGuard.SourceProgram} {program : LiftSsaExt.Program} {s u : State World}
    {values : List FullVal} {callee : Callee} {call : FullSsa.Term} {targetOutcome : LiftIndirect.Outcome}
    {sourceMode targetMode : CallMode}
    (targetGoes : Goes runtime program.tables.exports program.tables.funs values callee targetOutcome)
    (pair : CallPair source s u values sourceMode targetMode callee call)
    (fetched : program.fetch u.frame.point = some (.reference (.control call)))
    (modes : PairedModes core program s u sourceMode targetMode) :
    LiftSsaExt.step runtime program u = afterMode program u
      (outcomeReturns runtime (u.charge runtime 1).2 targetOutcome) targetMode
      (((targetOutcome.exec runtime (u.charge runtime 1).2 targetMode).prepend (callee.events values)).prepend
        (u.charge runtime 1).1) := by
  rw [pair.target_step fetched, targetGoes.execute]
  cases modes with
  | keep _ _ => rfl
  | tail =>
    rw [targetGoes.returns pair]
    rfl

/-- **A call in a frame without handlers, kept or tail**: when the source continues, the target matches it, wherever the
call goes. The target runs the call at `u`, behind a silent prefix, and may emit other internal events. -/
theorem plain_outcome_matched {runtime : Runtime World} {core : ssa.SsaProgram} [ProgOf core]
    {source : LiftGuard.SourceProgram} {program : LiftSsaExt.Program} {s t u : State World}
    {outcome targetOutcome : LiftIndirect.Outcome} {setup events targetEvents : Trace}
    {sourceMode targetMode : CallMode} (paired : CalleeOutcomes core program outcome targetOutcome)
    (sourceRun : LiftGuard.sourceStep runtime source s =
      ((outcome.exec runtime (s.charge runtime 1).2 sourceMode).prepend events).prepend (s.charge runtime 1).1)
    (targetRun : LiftSsaExt.step runtime program u = afterMode program u
      (outcomeReturns runtime (u.charge runtime 1).2 targetOutcome) targetMode
      (((targetOutcome.exec runtime (u.charge runtime 1).2 targetMode).prepend targetEvents).prepend
        (u.charge runtime 1).1))
    (sameEvents : eraseInternalEvents events = eraseInternalEvents targetEvents)
    (prelude : LiftBranchTrace.Prefix runtime program t u setup)
    (modes : PairedModes core program s u sourceMode targetMode)
    (sourceClear : s.frame.handlers = []) (targetClear : t.frame.handlers = [])
    (sameModule : s.currentModule = u.currentModule) (agreement : StatesAgree core program s t)
    {trace : Trace} {s' : State World} (step : LiftGuard.sourceStep runtime source s = .next trace s') :
    ∃ raw t', ObservedSteps core runtime source program s t trace raw s' t' ∧
      EmissionSpan (LiftSsaExt.step runtime program) t raw t' ∧ StatesAgree core program s' t' := by
  have run := step
  rw [sourceRun] at run
  obtain ⟨charged, chargedRun, rfl⟩ := next_of_prepend run
  obtain ⟨left, outcomeRun, rfl⟩ := next_of_prepend chargedRun
  have stacked : List.Forall₂ (SavedFramesAgree core program) s.stack u.stack := by
    rw [prelude.stack]
    exact agreement.saved
  have processes : { (s.charge runtime 1).2.process with reds := 0 } =
      { (u.charge runtime 1).2.process with reds := 0 } := by
    change { s.process with reds := 0 } = { u.process with reds := 0 }
    rw [prelude.process]
    exact agreement.process
  obtain ⟨right, t', targetExec, observed, arrived⟩ := outcome_plain paired modes sourceClear
    (prelude.handlers.trans targetClear) sameModule stacked (s.charge runtime 1).2.process
    (u.charge runtime 1).2.process processes left s' outcomeRun
  have targetStep : LiftSsaExt.step runtime program u =
      .next ((u.charge runtime 1).1 ++ (targetEvents ++ right)) t' := by
    rw [targetRun, afterMode_prepend, afterMode_prepend]
    exact congrArg (fun step => TracedStep.prepend (u.charge runtime 1).1
      (TracedStep.prepend targetEvents step)) targetExec
  exact arrived_behind prelude step targetStep
    (by simp only [eraseInternalEvents_append, charge_events, sameEvents, observed]) arrived

/-- **An indirect call in a frame without handlers, kept or tail**: when the source continues, the target matches it,
wherever the call goes. The target runs the call at `u`, behind a silent prefix. -/
theorem plain_callee_matched {runtime : Runtime World} {core : ssa.SsaProgram} [ProgOf core]
    {source : LiftGuard.SourceProgram} {program : LiftSsaExt.Program} {s t u : State World}
    {values : List FullVal} {callee : Callee} {call : FullSsa.Term}
    {outcome targetOutcome : LiftIndirect.Outcome} {setup : Trace}
    {sourceMode targetMode : CallMode} (paired : CalleeOutcomes core program outcome targetOutcome)
    (goes : Goes runtime source.tables.exports source.tables.funs values callee outcome)
    (targetGoes : Goes runtime program.tables.exports program.tables.funs values callee targetOutcome)
    (prelude : LiftBranchTrace.Prefix runtime program t u setup)
    (pair : CallPair source s u values sourceMode targetMode callee call)
    (fetched : program.fetch u.frame.point = some (.reference (.control call)))
    (modes : PairedModes core program s u sourceMode targetMode)
    (sourceClear : s.frame.handlers = []) (targetClear : t.frame.handlers = [])
    (sameModule : s.currentModule = u.currentModule) (agreement : StatesAgree core program s t)
    {trace : Trace} {s' : State World} (step : LiftGuard.sourceStep runtime source s = .next trace s') :
    ∃ raw t', ObservedSteps core runtime source program s t trace raw s' t' ∧
      EmissionSpan (LiftSsaExt.step runtime program) t raw t' ∧ StatesAgree core program s' t' :=
  plain_outcome_matched paired (by rw [pair.source_step, goes.execute])
    (target_run targetGoes pair fetched modes) rfl prelude modes sourceClear targetClear sameModule agreement step

/-- How a source outcome that does not continue ends: stuck, or with the target's final state. -/
private theorem outcome_ends {runtime : Runtime World} {core : ssa.SsaProgram} [ProgOf core]
    {program : LiftSsaExt.Program} {s t : State World} {outcome targetOutcome : LiftIndirect.Outcome}
    (paired : CalleeOutcomes core program outcome targetOutcome) {sourceMode targetMode : CallMode}
    (modes : PairedModes core program s t sourceMode targetMode)
    (sourceClear : s.frame.handlers = []) (targetClear : t.frame.handlers = [])
    (sameModule : s.currentModule = t.currentModule)
    (stacked : List.Forall₂ (SavedFramesAgree core program) s.stack t.stack) :
    ∀ sp tp : Process World, { sp with reds := 0 } = { tp with reds := 0 } →
      (∃ left s', outcome.exec runtime { s with process := sp } sourceMode = .next left s') ∨
      outcome.exec runtime { s with process := sp } sourceMode = .stuck ∨
      ∃ left right final, outcome.exec runtime { s with process := sp } sourceMode = .done left final ∧
        afterMode program t (outcomeReturns runtime { t with process := tp } targetOutcome) targetMode
          (targetOutcome.exec runtime { t with process := tp } targetMode) = .done right final ∧
        eraseInternalEvents left = eraseInternalEvents right := by
  have raised (exc : Exception) (sp tp : Process World) :
      (∃ left s', State.raise { s with process := sp } exc = .next left s') ∨
      ∃ left final, State.raise { s with process := sp } exc = .done left final ∧
        State.raise { t with process := tp } exc = .done left final := by
    rcases Top.LiftExecOutcome.unwind_cases sp exc s.stack s.frame with next | ⟨left, final, exits⟩
    · exact .inl next
    · exact .inr ⟨left, final, exits,
        paired_saved_exit stacked sp tp exc s.frame t.frame sourceClear targetClear exits⟩
  induction paired with
  | enter _ =>
    intro sp tp _
    cases modes with
    | keep _ _ => exact .inl ⟨_, _, rfl⟩
    | tail => exact .inl ⟨_, _, rfl⟩
  | fault exc =>
    intro sp tp _
    rcases raised exc sp tp with next | ⟨left, final, sourceRun, targetRun⟩
    · exact .inl next
    · refine .inr (.inr ⟨left, left, final, sourceRun, ?_, rfl⟩)
      rw [show outcomeReturns runtime { t with process := tp } (.fault exc) = false from rfl, afterMode_false]
      exact targetRun
  | builtin m f args =>
    intro sp tp processes
    cases invoked : runtime.bifCall sp s.currentModule m f args with
    | mk result rest =>
      obtain ⟨world, trace⟩ := rest
      have sourceRun := builtin_outcome runtime { s with process := sp } sourceMode
        (Runtime.callBif_of_bifStep (process := sp) (callerMod := s.currentModule) invoked)
      have targetInvoked : runtime.bifCall tp t.currentModule m f args = (result, world, trace) := by
        rw [← Runtime.bifCall_reds processes, ← sameModule]
        exact invoked
      have targetCall := Runtime.callBif_of_bifStep (process := tp) (callerMod := t.currentModule) targetInvoked
      have targetRun := builtin_outcome runtime { t with process := tp } targetMode targetCall
      rw [sourceRun, targetRun, afterMode_prepend]
      cases result with
      | raised exc =>
        have noReturn : outcomeReturns runtime { t with process := tp } (.builtin m f args) = false := by
          change (match (runtime.callBif tp t.currentModule m f args).1 with
            | .returned _ => true
            | .raised _ => false) = false
          rw [targetCall]
        rw [noReturn, afterMode_false]
        rcases raised exc { sp with world } { tp with world } with
          ⟨left, s', next⟩ | ⟨left, final, sourceEnd, targetEnd⟩
        · exact .inl ⟨trace ++ left, s', congrArg (TracedStep.prepend trace) next⟩
        · exact .inr (.inr ⟨trace ++ left, trace ++ left, final, congrArg (TracedStep.prepend trace) sourceEnd,
            congrArg (TracedStep.prepend trace) targetEnd, rfl⟩)
      | returned value =>
        cases modes with
        | keep _ _ => exact .inl ⟨_, _, rfl⟩
        | tail =>
          -- the split is on an equation: the goal keeps `s.stack`
          have stackCases : (∃ caller callers, s.stack = caller :: callers) ∨ s.stack = [] := by
            cases s.stack with
            | nil => exact .inr rfl
            | cons caller callers => exact .inl ⟨caller, callers, rfl⟩
          rcases stackCases with ⟨caller, callers, sourceStack⟩ | sourceStack
          · have back : returnCall { s with process := { sp with world } } .tail value =
                returnValues { s with process := { sp with world } } [value] := rfl
            cases written : caller.frame.regs.writeMany (caller.workerDsts.getD [caller.dst]) [value] with
            | none =>
              refine .inr (.inl ?_)
              have stuck : returnCall { s with process := { sp with world } } .tail value = .stuck := by
                rw [back]
                simp [returnValues, sourceStack, written]
              exact congrArg (TracedStep.prepend trace) stuck
            | some regs =>
              refine .inl ⟨trace ++ [], ⟨{ caller.frame with regs }, callers, { sp with world }⟩, ?_⟩
              have next : returnCall { s with process := { sp with world } } .tail value =
                  .next [] ⟨{ caller.frame with regs }, callers, { sp with world }⟩ := by
                rw [back]
                simp [returnValues, sourceStack, written]
              exact congrArg (TracedStep.prepend trace) next
          · have targetStack : t.stack = [] := by
              rw [sourceStack] at stacked
              exact List.forall₂_nil_left_iff.mp stacked
            have sourceEnd : returnCall { s with process := { sp with world } } .tail value =
                .done [.evReturn value] (.returned value) := by
              change returnValues { s with process := { sp with world } } [value] = _
              simp [returnValues, sourceStack]
            have targetEnd : returnCall { t with process := { tp with world } } .tail value =
                .done [.evReturn value] (.returned value) := by
              change returnValues { t with process := { tp with world } } [value] = _
              simp [returnValues, targetStack]
            refine .inr (.inr ⟨trace ++ [.evReturn value], trace ++ [.evReturn value], .returned value,
              ?_, ?_, rfl⟩)
            · exact congrArg (TracedStep.prepend trace) sourceEnd
            show TracedStep.prepend trace _ = TracedStep.prepend trace (.done [.evReturn value] (.returned value))
            refine congrArg (TracedStep.prepend trace) ?_
            change afterMode program t _ .tail (returnCall { t with process := { tp with world } } .tail value) = _
            rw [targetEnd]
            rfl
  | @unwrapped cost evs inner targetInner _ ih =>
    intro sp tp processes
    rcases ih { sp with reds := (Spec.charge runtime.sliceReds sp.reds cost).2 }
        { tp with reds := (Spec.charge runtime.sliceReds tp.reds cost).2 } processes with
      ⟨left, s', next⟩ | stuck | ⟨left, right, final, sourceEnd, targetEnd, observed⟩
    · exact .inl ⟨_, s', congrArg (fun step => TracedStep.prepend
        (State.charge { s with process := sp } runtime cost).1 (TracedStep.prepend evs step)) next⟩
    · exact .inr (.inl (congrArg (fun step => TracedStep.prepend
        (State.charge { s with process := sp } runtime cost).1 (TracedStep.prepend evs step)) stuck))
    · refine .inr (.inr ⟨(State.charge { s with process := sp } runtime cost).1 ++ (evs ++ left),
        (State.charge { t with process := tp } runtime cost).1 ++ (evs ++ right), final,
        congrArg (fun step => TracedStep.prepend (State.charge { s with process := sp } runtime cost).1
          (TracedStep.prepend evs step)) sourceEnd, ?_, ?_⟩)
      · change afterMode program t _ targetMode (TracedStep.prepend _ (TracedStep.prepend evs
          (targetInner.exec runtime _ targetMode))) = _
        rw [afterMode_prepend, afterMode_prepend]
        exact congrArg (fun step => TracedStep.prepend (State.charge { t with process := tp } runtime cost).1
          (TracedStep.prepend evs step)) targetEnd
      · simp only [eraseInternalEvents_append, charge_events_cost, observed]

/-- **A call in a frame without handlers that ends the run** ends the target's with the same result. -/
theorem plain_outcome_stop {runtime : Runtime World} {core : ssa.SsaProgram} [ProgOf core]
    {source : LiftGuard.SourceProgram} {program : LiftSsaExt.Program} {s t u : State World}
    {outcome targetOutcome : LiftIndirect.Outcome} {setup events targetEvents : Trace}
    {sourceMode targetMode : CallMode} (paired : CalleeOutcomes core program outcome targetOutcome)
    (sourceRun : LiftGuard.sourceStep runtime source s =
      ((outcome.exec runtime (s.charge runtime 1).2 sourceMode).prepend events).prepend (s.charge runtime 1).1)
    (targetRun : LiftSsaExt.step runtime program u = afterMode program u
      (outcomeReturns runtime (u.charge runtime 1).2 targetOutcome) targetMode
      (((targetOutcome.exec runtime (u.charge runtime 1).2 targetMode).prepend targetEvents).prepend
        (u.charge runtime 1).1))
    (sameEvents : eraseInternalEvents events = eraseInternalEvents targetEvents)
    (prelude : LiftBranchTrace.Prefix runtime program t u setup)
    (modes : PairedModes core program s u sourceMode targetMode)
    (sourceClear : s.frame.handlers = []) (targetClear : t.frame.handlers = [])
    (sameModule : s.currentModule = u.currentModule) (agreement : StatesAgree core program s t)
    (noNext : ∀ events s', LiftGuard.sourceStep runtime source s ≠ .next events s')
    (notStuck : LiftGuard.sourceStep runtime source s ≠ .stuck) :
    LiftReverse.StopSite runtime program t (LiftGuard.sourceStep runtime source s) := by
  have stacked : List.Forall₂ (SavedFramesAgree core program) s.stack u.stack := by
    rw [prelude.stack]
    exact agreement.saved
  have processes : { (s.charge runtime 1).2.process with reds := 0 } =
      { (u.charge runtime 1).2.process with reds := 0 } := by
    change { s.process with reds := 0 } = { u.process with reds := 0 }
    rw [prelude.process]
    exact agreement.process
  rcases outcome_ends (runtime := runtime) paired modes sourceClear (prelude.handlers.trans targetClear) sameModule
      stacked (s.charge runtime 1).2.process (u.charge runtime 1).2.process processes with
    ⟨left, s', next⟩ | stuck | ⟨left, right, final, sourceEnd, targetEnd, observed⟩
  · refine (noNext ((s.charge runtime 1).1 ++ (events ++ left)) s' ?_).elim
    rw [sourceRun]
    exact congrArg (fun step => TracedStep.prepend (s.charge runtime 1).1
      (TracedStep.prepend events step)) next
  · refine (notStuck ?_).elim
    rw [sourceRun]
    exact congrArg (fun step => TracedStep.prepend (s.charge runtime 1).1
      (TracedStep.prepend events step)) stuck
  · have ends : LiftGuard.sourceStep runtime source s =
        .done ((s.charge runtime 1).1 ++ (events ++ left)) final := by
      rw [sourceRun]
      exact congrArg (fun step => TracedStep.prepend (s.charge runtime 1).1
        (TracedStep.prepend events step)) sourceEnd
    have targetStep : LiftSsaExt.step runtime program u =
        .done ((u.charge runtime 1).1 ++ (targetEvents ++ right)) final := by
      rw [targetRun, afterMode_prepend, afterMode_prepend]
      exact congrArg (fun step => TracedStep.prepend (u.charge runtime 1).1
        (TracedStep.prepend targetEvents step)) targetEnd
    rw [ends]
    exact .done prelude.steps prelude.silent targetStep
      (by simp only [eraseInternalEvents_append, charge_events, sameEvents, observed])

/-- **An indirect call in a frame without handlers that ends the run** ends the target's with the same result. -/
theorem plain_callee_stop {runtime : Runtime World} {core : ssa.SsaProgram} [ProgOf core]
    {source : LiftGuard.SourceProgram} {program : LiftSsaExt.Program} {s t u : State World}
    {values : List FullVal} {callee : Callee} {call : FullSsa.Term}
    {outcome targetOutcome : LiftIndirect.Outcome} {setup : Trace}
    {sourceMode targetMode : CallMode} (paired : CalleeOutcomes core program outcome targetOutcome)
    (goes : Goes runtime source.tables.exports source.tables.funs values callee outcome)
    (targetGoes : Goes runtime program.tables.exports program.tables.funs values callee targetOutcome)
    (prelude : LiftBranchTrace.Prefix runtime program t u setup)
    (pair : CallPair source s u values sourceMode targetMode callee call)
    (fetched : program.fetch u.frame.point = some (.reference (.control call)))
    (modes : PairedModes core program s u sourceMode targetMode)
    (sourceClear : s.frame.handlers = []) (targetClear : t.frame.handlers = [])
    (sameModule : s.currentModule = u.currentModule) (agreement : StatesAgree core program s t)
    (noNext : ∀ events s', LiftGuard.sourceStep runtime source s ≠ .next events s')
    (notStuck : LiftGuard.sourceStep runtime source s ≠ .stuck) :
    LiftReverse.StopSite runtime program t (LiftGuard.sourceStep runtime source s) :=
  plain_outcome_stop paired (by rw [pair.source_step, goes.execute])
    (target_run targetGoes pair fetched modes) rfl prelude modes sourceClear targetClear sameModule agreement noNext
    notStuck

end Private

end BeamcProofs.Sim.BeamToSsa.LiftMixed

/-! ## The tables of a real lift -/

namespace BeamcProofs.Top.LiftB0Resolve

open Spec FullMachine
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftMixed (Goes)

/-- A call the source sends to a builtin the target sends to the same builtin. -/
theorem builtin_transfer {World : Type} {runtime : Runtime World} {srcExports tgtExports : Exports}
    {srcFuns tgtFuns : FunEntries} {values : List FullVal} {callee : LiftIndirect.Callee} {m f : Nat}
    (target : LiftIndirect.ExportTarget values callee m f) (exported : srcExports m f values.length = .builtin)
    (notApply : runtime.isApply m f values.length = false)
    (classes : ∀ m f a, classify tgtExports m f a = classify srcExports m f a) :
    Goes runtime srcExports srcFuns values callee (.builtin m f values) ∧
      Goes runtime tgtExports tgtFuns values callee (.builtin m f values) := by
  have same := classes m f values.length
  simp only [classify, exported] at same
  have found : tgtExports m f values.length = .builtin := by
    cases e : tgtExports m f values.length <;> rw [e] at same <;> first | rfl | cases same
  exact ⟨.builtin target exported notApply, .builtin target found notApply⟩

end BeamcProofs.Top.LiftB0Resolve
