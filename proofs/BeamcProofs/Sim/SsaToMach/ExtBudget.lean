/-
The reductions budget is unobservable in every `FullSsa` row, extended rows included.

`Licm.execTerm_budget` covers the terminators of the reference translation
(`Gvn.ReferenceBlock`); `execTerm_budget_all` covers every terminator and `execExt_budget` every
extended row, so `observed_budget` and the check-stripping simulation built on it
(`LowerRtReductionTrace`, `LowerRtResumable`) hold for every `programExt` program (L-EXT, L6-2).
-/
import BeamcProofs.Opt.FullPassSound.Licm.Budget

namespace BeamcProofs.Sim.SsaToMach.ExtBudget

open Spec FullMachine FullSsa
open Opt.FullPassSound
open BeamcProofs.Opt.FullPassSound.Licm (withBudget observedResult jump_budget edge_budget
  raise_budget execTerm_budget primitive_budget outcomeBudget)

variable {World : Type}

private theorem erase_idem (t : Trace) : eraseInternalEvents (eraseInternalEvents t) = eraseInternalEvents t := by
  simp only [eraseInternalEvents, List.filter_filter, Bool.and_self]

theorem observed_prepend (trace : Trace) (step : TracedStep (State World)) :
    observedResult (step.prepend trace) = (observedResult step).prepend (eraseInternalEvents trace) := by
  cases step <;> simp [observedResult, TracedStep.prepend, eraseInternalEvents_append]

theorem erase_charge (slice reds cost : Nat) :
    eraseInternalEvents (Spec.charge slice reds cost).1 = [] := by
  unfold Spec.charge
  split <;> simp [yieldTrace, eraseInternalEvents]

theorem waitTimeout_budget (runtime : Runtime World) (s : State World) (budget resume : Nat)
    (timeout : FullVal) :
    observedResult (waitTimeout runtime (withBudget s budget) resume timeout) =
      observedResult (waitTimeout runtime s resume timeout) := by
  unfold waitTimeout
  simp only [withBudget]
  split
  · exact raise_budget { s with process := { s.process with mailbox := s.process.mailbox.reset } }
      budget _
  · rename_i duration _
    by_cases hz : duration = some 0
    · simp only [hz, ite_true]
      rfl
    · simp only [hz, ite_false]
      rw [Runtime.waitIn_setReds]
      cases runtime.waitIn s.process duration with
      | arrived process =>
        simp only [WaitResult.map, observed_prepend]
        exact congrArg (fun r : TracedStep (State World) => r.prepend _)
          (jump_budget runtime { s with process } budget resume)
      | timedOut process => rfl
      | blocked process => rfl

/-- **Every terminator**: the budget is unobservable. -/
theorem execTerm_budget_all (runtime : Runtime World) (p : FullSsa.Program) (s : State World)
    (budget : Nat) (term : Term) :
    observedResult (execTerm runtime p (withBudget s budget) term) =
      observedResult (execTerm runtime p s term) := by
  cases term
  case branch target => exact jump_budget runtime s budget target
  case installHandler slot target kind => rfl
  case removeTry slot =>
    simp only [execTerm, tryEnd, popHandler, withBudget]
    split <;> (try split) <;> rfl
  case landingPad slot =>
    simp only [execTerm, tryCase, withBudget]
    split <;> (try split) <;> rfl
  case raiseTryClause operand =>
    simp only [execTerm, tryCaseEnd, withBudget]
    split
    · exact raise_budget s budget _
    · rfl
  case finishCatch slot =>
    simp only [execTerm, catchEnd, popHandler, withBudget]
    split <;> (try split) <;> (try split) <;> rfl
  case throwException cls reason stacktrace =>
    simp only [execTerm, withBudget]
    split
    · exact raise_budget s budget _
    · rfl
  case reenterLocal target args =>
    simp only [execTerm, withBudget]
    split
    · rfl
    · simp only [State.charge, observedResult, erase_charge]
      rfl
  case recvWait resume timeout =>
    simp only [execTerm, withBudget]
    split
    · exact waitTimeout_budget runtime s budget resume _
    · rfl
  case recvWaitForever resume =>
    simp only [execTerm]
    exact waitTimeout_budget runtime s budget resume _
  all_goals exact execTerm_budget runtime p s budget _ trivial

/-- Extended primitives cannot observe the budget either. -/
theorem extPrim_budget (runtime : Runtime World) (caller : Nat) (process : Process World)
    (budget : Nat) (op : ExtPrim) : ∀ (args : List FullVal),
    op.eval runtime caller { process with reds := budget } args =
      outcomeBudget budget (op.eval runtime caller process args) := by
  induction op with
  | boxBool inner ih =>
    intro args
    simp only [ExtPrim.eval, ih]
    generalize inner.eval runtime caller process args = r
    cases r with
    | values values next events =>
      simp only [outcomeBudget]
      split <;> split <;> simp_all [outcomeBudget]
    | failed => rfl
    | malformed => rfl
  | test op boxed =>
    intro args
    simp only [ExtPrim.eval, primitive_budget]
    generalize Prim.eval runtime caller process op args = r
    cases r <;> rfl
  | _ =>
    intro args
    unfold ExtPrim.eval
    first
      | exact primitive_budget runtime caller process budget _ _
      | (split
         all_goals first
           | rfl
           | (exfalso; simp_all; done)
           | exact primitive_budget runtime caller process budget _ _
           | (split <;> rfl))

theorem execExtPrimitive_budget (runtime : Runtime World) (s : State World) (budget : Nat)
    (op : ExtPrim) (args : List Operand) (writes : List Nat)
    (fail : State World → Exception → TracedStep (State World))
    (failSame : ∀ (t : State World) exc,
      observedResult (fail (withBudget t budget) exc) = observedResult (fail t exc)) :
    observedResult (execExtPrimitive runtime (withBudget s budget) op args writes fail) =
      observedResult (execExtPrimitive runtime s op args writes fail) := by
  unfold execExtPrimitive
  simp only [withBudget, State.currentModule]
  split
  · rfl
  · rename_i values _
    rw [extPrim_budget]
    cases op.eval runtime s.frame.point.modAtom s.process values with
    | malformed => rfl
    | values defs process events =>
      simp only [outcomeBudget]
      split <;> rfl
    | failed exception process events =>
      simp only [outcomeBudget, observed_prepend]
      exact congrArg (fun r : TracedStep (State World) => r.prepend _)
        (failSame { s with process := process } exception)

/-- What a wait row does with the outcome of `waitTimeout` (the body of `execWait`). -/
def waitPost (runtime : Runtime World) (s : State World) (value : FullVal) (timedOut : Option Nat)
    (resume : Edge) : TracedStep (State World) → TracedStep (State World)
  | .next trace next =>
    if (timeoutValue runtime value).isNone then .next trace next
    else if waitExpires runtime s value then
      .next trace (next.atPc (timedOut.getD next.frame.point.pc))
    else (execEdge runtime next resume).prepend trace
  | other => other

theorem execWait_post (runtime : Runtime World) (s : State World) (value : FullVal)
    (timedOut : Option Nat) (resume : Edge) :
    execWait runtime s value timedOut resume =
      waitPost runtime s value timedOut resume (waitTimeout runtime s s.advance.frame.point.pc value) := by
  unfold execWait
  cases waitTimeout runtime s s.advance.frame.point.pc value <;> rfl

theorem waitPost_observed (runtime : Runtime World) (s : State World) (value : FullVal)
    (timedOut : Option Nat) (resume : Edge) {r1 r2 : TracedStep (State World)}
    (same : observedResult r1 = observedResult r2) :
    observedResult (waitPost runtime s value timedOut resume r1) =
      observedResult (waitPost runtime s value timedOut resume r2) := by
  cases r1 <;> cases r2 <;> simp only [observedResult, TracedStep.next.injEq, TracedStep.done.injEq,
    TracedStep.blocked.injEq, reduceCtorEq] at same
  case next.next tr1 n1 tr2 n2 =>
    obtain ⟨htr, hn⟩ := same
    have frame : n1.frame = n2.frame := by
      have := congrArg State.frame hn
      exact this
    simp only [waitPost]
    split
    · simp only [observedResult, htr]
      exact congrArg _ hn
    · split
      · simp only [observedResult, htr]
        rw [frame]
        exact congrArg _
          (congrArg (fun st : State World => st.atPc (timedOut.getD n2.frame.point.pc)) hn)
      · rw [observed_prepend, observed_prepend, htr, ← edge_budget runtime n1 0 resume,
          ← edge_budget runtime n2 0 resume, hn]
  all_goals simp_all [waitPost, observedResult]

theorem waitExpires_budget (runtime : Runtime World) (s : State World) (budget : Nat)
    (value : FullVal) : waitExpires runtime (withBudget s budget) value = waitExpires runtime s value := by
  unfold waitExpires
  rcases timeoutValue runtime value with _ | _ | ticks
  · rfl
  · rfl
  · dsimp only [withBudget]
    rw [Runtime.waitIn_setReds]
    cases runtime.waitIn s.process (some ticks) <;> rfl

theorem execWait_budget (runtime : Runtime World) (s : State World) (budget : Nat) (value : FullVal)
    (timedOut : Option Nat) (resume : Edge) :
    observedResult (execWait runtime (withBudget s budget) value timedOut resume) =
      observedResult (execWait runtime s value timedOut resume) := by
  rw [execWait_post, execWait_post]
  rw [show waitPost runtime (withBudget s budget) value timedOut resume =
      waitPost runtime s value timedOut resume by
    funext r; unfold waitPost; rw [waitExpires_budget]]
  exact waitPost_observed runtime s value timedOut resume
    (waitTimeout_budget runtime s budget _ value)

theorem finishCaughtCall_observed (s : State World) (handler : Handler) (r : TracedStep (State World)) :
    observedResult (finishCaughtCall s handler r) =
      observedResult (finishCaughtCall s handler (observedResult r)) := by
  cases r <;> simp [finishCaughtCall, observedResult, erase_idem, withBudget]

/-- **Every extended row**: the budget is unobservable. -/
theorem execExt_budget (runtime : Runtime World) (p : FullSsa.Program) (s : State World)
    (budget : Nat) (block : ExtBlock) :
    observedResult (execExt runtime p (withBudget s budget) block) =
      observedResult (execExt runtime p s block) := by
  cases block with
  | primitive op args writes failure =>
    simp only [execExt]
    apply execExtPrimitive_budget
    intro t exc
    cases failure with
    | some target => exact jump_budget runtime t budget target
    | none => exact raise_budget t budget exc
  | caughtPrimitive op args writes handler =>
    simp only [execExt]
    apply execExtPrimitive_budget
    intro t exc
    rfl
  | caughtCall call handler =>
    simp only [execExt]
    have hf : (withBudget s budget).frame = s.frame := rfl
    rw [hf]
    by_cases guard : (!s.frame.handlers.isEmpty || !call.protectable) = true
    · simp only [guard, ite_true]
    · simp only [guard, Bool.false_eq_true, ite_false]
      rw [show ∀ r, finishCaughtCall (withBudget s budget) handler.handler r =
          finishCaughtCall s handler.handler r by intro r; cases r <;> rfl]
      rw [finishCaughtCall_observed]
      have e : observedResult (execTerm runtime p
            { withBudget s budget with frame := { s.frame with handlers := [handler.handler] }, stack := [] }
            call) =
          observedResult (execTerm runtime p
            { s with frame := { s.frame with handlers := [handler.handler] }, stack := [] } call) :=
        execTerm_budget_all runtime p
          { s with frame := { s.frame with handlers := [handler.handler] }, stack := [] } budget call
      rw [e, ← finishCaughtCall_observed]
  | select kind value cases fallback =>
    simp only [execExt, withBudget]
    split
    · rfl
    · exact edge_budget runtime s budget _
  | recvPeek message flag =>
    simp only [execExt, withBudget, Runtime.lookIn_setReds]
    rfl
  | recvWait duration timedOut resume =>
    simp only [execExt, withBudget]
    split
    · exact execWait_budget runtime s budget _ _ _
    · rfl
  | recvWaitForever resume => exact execWait_budget runtime s budget _ _ _
  | landing kind writes =>
    simp only [execExt, withBudget]
    split
    · split
      · split <;> rfl
      · rfl
    · rfl
  | nifStart modOp funOp arityOp args writes boxed =>
    simp only [execExt]
    unfold execNifStart
    have hf : (withBudget s budget).frame = s.frame := rfl
    have hw : (withBudget s budget).process.world = s.process.world := rfl
    rw [hf, hw]
    split
    · split
      · split
        · split
          · rw [nifCall_eq_execTerm runtime p, nifCall_eq_execTerm runtime p]
            exact execTerm_budget_all runtime _ s budget _
          · rfl
        · rfl
      · split <;> rfl
    · rfl

end BeamcProofs.Sim.SsaToMach.ExtBudget
