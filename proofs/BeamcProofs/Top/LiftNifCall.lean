import BeamcProofs.Sim.BeamToSsa.LiftMixed
import BeamcProofs.Sim.BeamToSsa.LiftReverse

/-! **A loaded NIF's call on both sides** (NIFSTART-PLACED (c)). At a `-nifs` stub whose NIF is
loaded, the source's `nif_start` and the target's `nifStart` query row both run
`FullMachine.nifCall` on the stub's arguments (`FullBeam.exec .nifStart`, `FullSsa.execNifStart`).
`nifCall` is the tail `apply` of `M:F` over the all-builtin export table `nifExports` and the empty
closure table `nifFuns`; after its reduction charge and `evApply` it either calls a builtin or raises,
and which one, with which events, depends on `M`, `F` and the arguments only (`nifPlan`,
`nifCall_plan`). So the two sides agree on the call's outcome: a builtin that returns to a caller is
a continuing step (`nif_loaded_continue`), a return to an empty stack or a raise with no handler
anywhere ends both runs alike (`nif_loaded_stop`). -/

namespace BeamcProofs.Top.LiftNifCall

open Spec FullMachine
open BeamcProofs.Opt.Extracted
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftMixed
open BeamcCore.Opt
open BeamcProofs.Opt.FullPassSound (eraseInternalEvents eraseInternalEvents_append)
open BeamcProofs.Opt.Extracted.ProgramSimulation (Steps)

variable {World : Type}

/-! ## `nifCall`, factored -/

/-- The reductions an unwrapping charges. -/
def unwrappedCost : Unwrapped → Nat
  | .call _ _ _ _ c | .localFun _ _ _ _ _ _ _ c | .raise _ _ c => c

theorem unwrappedCost_after (evs : Trace) (cost : Nat) (u : Unwrapped) :
    unwrappedCost (u.after evs cost) = cost + unwrappedCost u := by
  cases u <;> rfl

/-- No level of `erlang:apply/2,3` unwrapping costs a reduction. -/
theorem unwrapApply_cost (runtime : Runtime World) (m f : Nat) (args : List FullVal) :
    unwrappedCost (unwrapApply runtime m f args) = 0 := by
  fun_induction unwrapApply runtime m f args <;> (try rw [unwrappedCost_after]) <;>
    simp_all [unwrappedCost]

theorem charge_zero (runtime : Runtime World) (s : State World) : s.charge runtime 0 = ([], s) := by
  obtain ⟨frame, stack, process⟩ := s
  simp [State.charge, Spec.charge]

@[simp] theorem prepend_nil (x : TracedStep (State World)) : TracedStep.prepend [] x = x := by
  cases x <;> rfl

theorem prepend_prepend (a b : Trace) (x : TracedStep (State World)) :
    TracedStep.prepend a (TracedStep.prepend b x) = TracedStep.prepend (a ++ b) x := by
  cases x <;> simp [TracedStep.prepend]

/-- What a loaded NIF's call does after its charge and `evApply`: call the builtin `m:f(xs)` or
raise `exc`, after the unwrapping's events `evs`. -/
inductive NifPlan where
  | builtin (m f : Nat) (xs : List FullVal) (evs : Trace)
  | raise (exc : Exception) (evs : Trace)

/-- The plan of `nifCall runtime _ m f values`: `invokeExport`'s unwrapping of `erlang:apply/2,3`
over `nifExports` (every key a builtin) and `nifFuns` (no closure entry). -/
def nifPlan (runtime : Runtime World) (m f : Nat) (values : List FullVal) : NifPlan :=
  if runtime.isApply m f values.length then
    match unwrapApply runtime m f values with
    | .call m' f' xs evs _ => .builtin m' f' xs evs
    | .localFun funVal m' _ arity captures xs evs _ =>
      if xs.length ≠ arity then
        .raise ⟨.error, .tuple [.atom atomBadarity, .tuple [funVal, xs.foldr FullVal.cons .nil]], .nil⟩ evs
      else .raise (unresolvedLocalExc runtime funVal m' xs captures) evs
    | .raise exc evs _ => .raise exc evs
  else .builtin m f values []

/-- A plan run from the charged state. -/
def NifPlan.run (runtime : Runtime World) (s : State World) : NifPlan → TracedStep (State World)
  | .builtin m f xs evs => TracedStep.prepend evs (invokeResolved runtime nifExports s m f xs .tail)
  | .raise exc evs => TracedStep.prepend evs (s.raise exc)

/-- **`nifCall`, factored**: the charge, `evApply`, then the plan from the charged state. -/
theorem nifCall_plan (runtime : Runtime World) (s : State World) (m f : Nat) (values : List FullVal) :
    nifCall runtime s m f values =
      TracedStep.prepend (s.charge runtime 1).1 (TracedStep.prepend [.evApply m f values]
        ((nifPlan runtime m f values).run runtime (s.charge runtime 1).2)) := by
  unfold nifCall apply
  simp only []
  congr 1
  by_cases applied : runtime.isApply m f values.length = true
  · rw [invokeExport_of_apply _ _ _ _ _ applied]
    have cost := unwrapApply_cost runtime m f values
    simp only [nifPlan, applied, ↓reduceIte]
    cases unwrapped : unwrapApply runtime m f values with
    | call m' f' xs evs c =>
      rw [unwrapped] at cost
      simp only [unwrappedCost] at cost
      subst cost
      simp [charge_zero, NifPlan.run]
    | localFun funVal m' index arity captures xs evs c =>
      rw [unwrapped] at cost
      simp only [unwrappedCost] at cost
      subst cost
      by_cases wrong : xs.length ≠ arity
      · simp [charge_zero, NifPlan.run, enterLocalFun, wrong]
      · simp [charge_zero, NifPlan.run, enterLocalFun, wrong, nifFuns]
    | raise exc evs c =>
      rw [unwrapped] at cost
      simp only [unwrappedCost] at cost
      subst cost
      simp [charge_zero, NifPlan.run]
  · have notApplied : runtime.isApply m f values.length = false := by simpa using applied
    rw [invokeExport_of_not_apply _ _ _ _ _ notApplied]
    simp [nifPlan, notApplied, NifPlan.run]

/-! ## Unwinding with no handler anywhere -/

/-- With no handler in the frame or any saved caller, an exception ends the process. -/
theorem unwind_exits (p : Process World) (exc : Exception) :
    ∀ (stack : List Continuation) (frame : Frame), frame.handlers = [] →
      (∀ c ∈ stack, c.callHandler = none ∧ c.frame.handlers = []) →
      unwind p exc frame stack = .done [.evExit exc] (.exited exc)
  | [], frame, clear, _ => by
    rw [unwind]
    simp [clear]
  | caller :: rest, frame, clear, stackClear => by
    rw [unwind]
    have ⟨noCall, callerClear⟩ := stackClear caller (by simp)
    simp only [clear, noCall]
    exact unwind_exits p exc rest caller.frame callerClear
      (fun c inside => stackClear c (by simp [inside]))

/-- The saved callers of an agreeing target are unprotected when the source's are. -/
theorem target_stack_clear {core : ssa.SsaProgram} [LiftMixed.ProgOf core] {program : LiftSsaExt.Program} :
    ∀ {left right : List Continuation}, List.Forall₂ (SavedFramesAgree core program) left right →
      (∀ c ∈ left, c.callHandler = none ∧ c.frame.handlers = []) →
      ∀ c ∈ right, c.callHandler = none ∧ c.frame.handlers = []
  | [], [], .nil, _ => by simp
  | beam :: beams, ssa :: ssas, .cons head tail, clear => by
    intro c member
    rcases List.mem_cons.mp member with rfl | later
    · obtain ⟨_, _, _, _, _, protection⟩ := head
      have ⟨_, beamClear⟩ := clear beam (by simp)
      cases protection with
      | unprotected _ ssaClear _ ssaCall => exact ⟨ssaCall, ssaClear⟩
      | guarded _ _ _ beamHandlers => rw [beamClear] at beamHandlers; cases beamHandlers
    · exact target_stack_clear tail (fun c inside => clear c (by simp [inside])) c later

/-! ## The two sides -/

private theorem charge_events (runtime : Runtime World) (state : State World) :
    eraseInternalEvents (state.charge runtime 1).1 = [] := by
  simp only [State.charge, Spec.charge]
  split <;> rfl

@[simp] private theorem charged_frame (runtime : Runtime World) (s : State World) (cost : Nat) :
    (s.charge runtime cost).2.frame = s.frame := rfl

@[simp] private theorem charged_stack (runtime : Runtime World) (s : State World) (cost : Nat) :
    (s.charge runtime cost).2.stack = s.stack := rfl

@[simp] private theorem charged_module (runtime : Runtime World) (s : State World) (cost : Nat) :
    (s.charge runtime cost).2.currentModule = s.currentModule := rfl

@[simp] private theorem charged_world (runtime : Runtime World) (s : State World) (cost : Nat) :
    (s.charge runtime cost).2.process.world = s.process.world := by
  simp [State.charge]

/-- The plan's builtin call on a charged state. -/
private theorem resolved_builtin (runtime : Runtime World) (s : State World) {m f : Nat}
    {xs : List FullVal} {outcome : BifOutcome} {world : World} {bifTrace : Trace}
    (invoked : runtime.bifCall s.process s.currentModule m f xs = (outcome, world, bifTrace)) :
    invokeResolved runtime nifExports (s.charge runtime 1).2 m f xs .tail =
      TracedStep.prepend bifTrace
        (match outcome with
          | .returned v => returnValue { (s.charge runtime 1).2 with process :=
              { (s.charge runtime 1).2.process with world } } v
          | .raised exc => ({ (s.charge runtime 1).2 with process :=
              { (s.charge runtime 1).2.process with world } } : State World).raise exc) := by
  have call : runtime.callBif (s.charge runtime 1).2.process (s.charge runtime 1).2.currentModule m f xs =
      (outcome, { (s.charge runtime 1).2.process with world }, bifTrace) := by
    exact Runtime.callBif_of_bifStep invoked
  simp only [invokeResolved, nifExports, call]
  cases outcome <;> rfl

variable {runtime : Runtime World} {source : LiftGuard.SourceProgram} {program : LiftSsaExt.Program}
  {core : ssa.SsaProgram} [LiftMixed.ProgOf core]

/-- **The continuing half.** A source `nif_start` whose loaded NIF's call takes a continuing step
(a builtin returning to a saved caller) is matched by the target's silent prefix and its `nifStart`
row on the same values: both return the builtin's value to the paired callers. -/
theorem nif_loaded_continue {s t ready s' : State World} {setup trace : Trace} {m f : Nat}
    {values : List FullVal}
    (beam : LiftGuard.sourceStep runtime source s = nifCall runtime s m f values)
    (prelude : LiftBranchTrace.Prefix runtime program t ready setup)
    (targetRun : LiftSsaExt.step runtime program ready = nifCall runtime ready m f values)
    (agreement : StatesAgree core program s t) (sameModule : s.currentModule = ready.currentModule)
    (clear : s.frame.handlers = []) (stackClear : ∀ c ∈ s.stack, c.callHandler = none ∧ c.frame.handlers = [])
    (step : LiftGuard.sourceStep runtime source s = .next trace s') :
    ∃ raw t', ObservedSteps core runtime source program s t trace raw s' t' ∧
      EmissionSpan (LiftSsaExt.step runtime program) t raw t' ∧ StatesAgree core program s' t' := by
  have readyStack : ready.stack = t.stack := prelude.stack
  have readyProcess : { s.process with reds := 0 } = { ready.process with reds := 0 } := by
    rw [prelude.process]; exact agreement.process
  have run := step
  rw [beam, nifCall_plan] at run
  rw [nifCall_plan] at targetRun
  cases plan : nifPlan runtime m f values with
  | raise exc evs =>
    exfalso
    rw [plan] at run
    simp only [NifPlan.run, State.raise, charged_frame, charged_stack,
      unwind_exits _ exc s.stack s.frame clear stackClear, TracedStep.prepend] at run
    cases run
  | builtin m' f' xs evs =>
    rw [plan] at run targetRun
    cases invoked : runtime.bifCall s.process s.currentModule m' f' xs with
    | mk outcome rest =>
    obtain ⟨world, bifTrace⟩ := rest
    have invokedT : runtime.bifCall ready.process ready.currentModule m' f' xs =
        (outcome, world, bifTrace) := by
      rw [← Runtime.bifCall_reds readyProcess, ← sameModule, invoked]
    simp only [NifPlan.run, resolved_builtin runtime s invoked] at run
    simp only [NifPlan.run, resolved_builtin runtime ready invokedT] at targetRun
    cases outcome with
    | raised exc =>
      exfalso
      simp only [State.raise, charged_frame, charged_stack,
        unwind_exits _ exc s.stack s.frame clear stackClear, TracedStep.prepend] at run
      cases run
    | returned value =>
      cases stack : s.stack with
      | nil =>
        exfalso
        simp [returnValue, returnValues, stack, TracedStep.prepend] at run
      | cons caller rest =>
        cases targetStack : t.stack with
        | nil =>
          have impossible := agreement.saved
          rw [stack, targetStack] at impossible
          cases impossible
        | cons targetCaller tail =>
          have saved := agreement.saved
          rw [stack, targetStack] at saved
          obtain ⟨relation, remaining⟩ := List.forall₂_cons.mp saved
          obtain ⟨dst, sourceDst, sourceWorker, targetDst, resume, protection⟩ := relation
          have ⟨_, callerClear⟩ := stackClear caller (by simp [stack])
          have targetClear : targetCaller.frame.handlers = [] := by
            cases protection with
            | unprotected _ ssaClear _ _ => exact ssaClear
            | guarded _ _ _ beamHandlers => rw [callerClear] at beamHandlers; cases beamHandlers
          have plain := LiftSsaExt.Program.returnCaller_clear program targetCaller targetClear
          let sourceProcess := { (s.charge runtime 1).2.process with world }
          let targetProcess := { (ready.charge runtime 1).2.process with world }
          let arrived : State World :=
            ⟨{ caller.frame with regs := caller.frame.regs.write 0 value }, rest, sourceProcess⟩
          let landed : State World :=
            ⟨{ targetCaller.frame with regs := targetCaller.frame.regs.write dst value }, tail, targetProcess⟩
          have sourceRan : LiftGuard.sourceStep runtime source s =
              .next ((s.charge runtime 1).1 ++ ([.evApply m f values] ++ (evs ++ bifTrace))) arrived := by
            rw [beam, nifCall_plan, plan]
            simp [NifPlan.run, resolved_builtin runtime s invoked, returnValue, returnValues, stack,
              sourceDst, sourceWorker, RegFile.writeMany, TracedStep.prepend, arrived, sourceProcess]
          have targetRan : LiftSsaExt.step runtime program ready =
              .next ((ready.charge runtime 1).1 ++ ([.evApply m f values] ++ (evs ++ bifTrace))) landed := by
            rw [targetRun]
            simp [returnValue, returnValues, readyStack, targetStack, targetDst, RegFile.writeMany,
              TracedStep.prepend, landed, targetProcess]
          obtain ⟨rfl, rfl⟩ := TracedStep.next_deterministic step sourceRan
          refine ⟨setup ++ ((ready.charge runtime 1).1 ++ ([.evApply m f values] ++ (evs ++ bifTrace))),
            landed, ?_, .before prelude.steps prelude.silent (.single targetRan), ?_⟩
          · have sourceSteps : Steps (LiftGuard.sourceStep runtime source) s
                ((s.charge runtime 1).1 ++ ([.evApply m f values] ++ (evs ++ bifTrace))) arrived := by
              simpa only [List.append_nil] using Steps.next sourceRan (Steps.refl arrived)
            have targetSteps : Steps (LiftSsaExt.step runtime program) ready
                ((ready.charge runtime 1).1 ++ ([.evApply m f values] ++ (evs ++ bifTrace))) landed := by
              simpa only [List.append_nil] using Steps.next targetRan (Steps.refl landed)
            refine .ordinary sourceSteps (prelude.steps.append targetSteps) ?_
            simp only [eraseInternalEvents_append, charge_events, prelude.silent, List.nil_append]
          · refine ⟨.inl ?_, remaining, ?_⟩
            · have site := resume value
              rw [plain] at site
              exact site
            · have base := congrArg (fun (p : Process World) => { p with world }) agreement.process
              have readyProcess := prelude.process
              show ({ sourceProcess with reds := 0 } : Process World) = { targetProcess with reds := 0 }
              simp only [sourceProcess, targetProcess, State.charge] at base ⊢
              rw [readyProcess]
              exact base

/-- **The stopping half.** A source `nif_start` whose loaded NIF's call does not take a continuing
step stops as the target's `nifStart` row does after its silent prefix: a builtin returning to an
empty stack returns from both, and a raise (from the builtin or the unwrapping) exits both, no
handler being anywhere. -/
theorem nif_loaded_stop {s t ready : State World} {setup : Trace} {m f : Nat} {values : List FullVal}
    (beam : LiftGuard.sourceStep runtime source s = nifCall runtime s m f values)
    (prelude : LiftBranchTrace.Prefix runtime program t ready setup)
    (targetRun : LiftSsaExt.step runtime program ready = nifCall runtime ready m f values)
    (agreement : StatesAgree core program s t) (sameModule : s.currentModule = ready.currentModule)
    (clear : s.frame.handlers = []) (stackClear : ∀ c ∈ s.stack, c.callHandler = none ∧ c.frame.handlers = [])
    (readyClear : ready.frame.handlers = [])
    (noNext : ∀ events s', LiftGuard.sourceStep runtime source s ≠ .next events s') :
    LiftReverse.StopSite runtime program t (LiftGuard.sourceStep runtime source s) := by
  have readyStack : ready.stack = t.stack := prelude.stack
  have readyProcess : { s.process with reds := 0 } = { ready.process with reds := 0 } := by
    rw [prelude.process]; exact agreement.process
  have targetStackClear := target_stack_clear agreement.saved stackClear
  rw [← readyStack] at targetStackClear
  have exitsAt (events : Trace) (exc : Exception) :
      eraseInternalEvents ((ready.charge runtime 1).1 ++ ([.evApply m f values] ++ (events ++ [.evExit exc]))) =
        eraseInternalEvents ((s.charge runtime 1).1 ++ ([.evApply m f values] ++ (events ++ [.evExit exc]))) := by
    simp only [eraseInternalEvents_append, charge_events, List.nil_append]
  rw [beam] at noNext ⊢
  rw [nifCall_plan] at noNext ⊢
  rw [nifCall_plan] at targetRun
  cases plan : nifPlan runtime m f values with
  | raise exc evs =>
    try rw [plan] at targetRun
    simp only [NifPlan.run, State.raise, charged_frame, charged_stack,
      unwind_exits _ exc s.stack s.frame clear stackClear, TracedStep.prepend]
    simp only [NifPlan.run, State.raise, charged_frame, charged_stack,
      unwind_exits _ exc ready.stack ready.frame readyClear targetStackClear, TracedStep.prepend] at targetRun
    exact .done prelude.steps prelude.silent targetRun (exitsAt evs exc)
  | builtin m' f' xs evs =>
    try rw [plan] at targetRun
    try rw [plan] at noNext
    cases invoked : runtime.bifCall s.process s.currentModule m' f' xs with
    | mk outcome rest =>
    obtain ⟨world, bifTrace⟩ := rest
    have invokedT : runtime.bifCall ready.process ready.currentModule m' f' xs =
        (outcome, world, bifTrace) := by
      rw [← Runtime.bifCall_reds readyProcess, ← sameModule, invoked]
    simp only [NifPlan.run, resolved_builtin runtime s invoked] at noNext ⊢
    simp only [NifPlan.run, resolved_builtin runtime ready invokedT] at targetRun
    cases outcome with
    | raised exc =>
      simp only [State.raise, charged_frame, charged_stack,
        unwind_exits _ exc s.stack s.frame clear stackClear, TracedStep.prepend]
      simp only [State.raise, charged_frame, charged_stack,
        unwind_exits _ exc ready.stack ready.frame readyClear targetStackClear, TracedStep.prepend] at targetRun
      refine .done prelude.steps prelude.silent targetRun ?_
      simp only [eraseInternalEvents_append, charge_events, List.nil_append]
    | returned value =>
      cases stack : s.stack with
      | cons caller rest =>
        exfalso
        cases written : caller.frame.regs.writeMany (caller.workerDsts.getD [caller.dst]) [value] with
        | none =>
          -- a malformed saved caller: the source is stuck, which `noNext` allows; the target is
          -- stuck alike only through the paired caller, so this case is ruled out by agreement
          have saved := agreement.saved
          rw [stack] at saved
          obtain ⟨targetCaller, tail, _, relation, _⟩ : ∃ tc tl, t.stack = tc :: tl ∧
              SavedFramesAgree core program caller tc ∧ List.Forall₂ (SavedFramesAgree core program) rest tl := by
            cases targetStack : t.stack with
            | nil => rw [targetStack] at saved; cases saved
            | cons tc tl =>
              rw [targetStack] at saved
              obtain ⟨h, r⟩ := List.forall₂_cons.mp saved
              exact ⟨tc, tl, rfl, h, r⟩
          obtain ⟨dst, sourceDst, sourceWorker, _, _, _⟩ := relation
          simp [RegFile.writeMany, sourceDst, sourceWorker] at written
        | some regs =>
          apply noNext ((s.charge runtime 1).1 ++ ([.evApply m f values] ++ (evs ++ bifTrace)))
            ⟨{ caller.frame with regs }, rest, { (s.charge runtime 1).2.process with world }⟩
          simp [returnValue, returnValues, stack, written, TracedStep.prepend]
      | nil =>
        cases targetStack : t.stack with
        | cons _ _ =>
          have impossible := agreement.saved
          rw [stack, targetStack] at impossible
          cases impossible
        | nil =>
          simp only [returnValue, returnValues, charged_stack, stack, TracedStep.prepend]
          simp only [returnValue, returnValues, charged_stack, readyStack, targetStack,
            TracedStep.prepend] at targetRun
          refine .done prelude.steps prelude.silent targetRun ?_
          simp only [eraseInternalEvents_append, charge_events, List.nil_append]

end BeamcProofs.Top.LiftNifCall
