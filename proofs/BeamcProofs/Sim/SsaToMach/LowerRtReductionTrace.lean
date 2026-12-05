import BeamcProofs.Opt.FullPassSound.Licm.Budget

namespace BeamcProofs.Sim.SsaToMach.LowerRtReductionTrace

open Spec FullMachine FullSsa
open Opt.FullPassSound
open Opt.FullPassSound.Licm (withBudget observedResult)

variable {World : Type}

/-- The instructions removed by compaction are exactly the explicit charge
operations. Out-of-range PCs are retained so that they still get stuck. -/
def keep (program : FullSsa.Program) (m pc : Nat) : Bool :=
  match (program.blocks m)[pc]? with
  | some (.control (.checkReductions _)) => false
  | _ => true

def layout (retained : Nat → Nat → Bool) : PcLayout := fun m => Compaction.position (retained m)

def compact (retained : Nat → Nat → Bool) (program : FullSsa.Program) : FullSsa.Program :=
  Compaction.apply retained (fun _ _ => id) program

/-- A policy can omit only an explicit reduction charge. -/
def RemovesOnlyCharges (retained : Nat → Nat → Bool) (program : FullSsa.Program) : Prop :=
  ∀ m pc, retained m pc = false → keep program m pc = false

/-- All code belongs to the instruction fragment supported by CoreToFullSsa. -/
def ReferenceCode (program : FullSsa.Program) : Prop :=
  ∀ (m pc : Nat) (block : FullSsa.Block), (program.blocks m)[pc]? = some block → Gvn.ReferenceBlock block

private def observedStep (runtime : Runtime World) (program : FullSsa.Program) : StepFn (State World) :=
  fun state => observedResult (FullSsa.step runtime program state)

private def traces (step : StepFn (State World)) (state : State World) (trace : Trace) : Prop :=
  ∃ fuel, (TracedStep.run step fuel state).1 = trace

private theorem observed_budget (runtime : Runtime World) {program : FullSsa.Program}
    (reference : ReferenceCode program) (state : State World) (budget : Nat) :
    observedStep runtime program (withBudget state budget) = observedStep runtime program state := by
  have code := reference state.currentModule state.frame.point.pc
  unfold observedStep FullSsa.step
  change observedResult (match (program.blocks state.currentModule)[state.frame.point.pc]? with
    | none => .stuck
    | some block => FullSsa.exec runtime program (withBudget state budget) block) = _
  cases found : (program.blocks state.currentModule)[state.frame.point.pc]? with
  | none => rfl
  | some block =>
    cases block with
    | prim body => exact Licm.execPrim_budget runtime state budget body
    | control term => exact Licm.execTerm_budget runtime program state budget term (code _ found)

private theorem observed_normalizes (result : TracedStep (State World)) :
    match observedResult result with
    | .next _ after | .blocked _ after => withBudget after 0 = after
    | _ => True := by
  cases result <;> exact (by first | rfl | trivial)

private theorem normalized_after (runtime : Runtime World) (program : FullSsa.Program)
    (state : State World) :
    match observedStep runtime program state with
    | .next _ after | .blocked _ after => withBudget after 0 = after
    | _ => True :=
  observed_normalizes _

private theorem observed_run (runtime : Runtime World) {program : FullSsa.Program}
    (reference : ReferenceCode program) (fuel : Nat) (state : State World) :
    (TracedStep.run (observedStep runtime program) fuel state).1 =
      eraseRuntimeEvents (TracedStep.run (FullSsa.step runtime program) fuel state).1 := by
  induction fuel generalizing state with
  | zero => rfl
  | succ fuel ih =>
    simp only [TracedStep.run, observedStep]
    cases FullSsa.step runtime program state with
    | stuck | done | blocked => rfl
    | next trace after =>
      simp only [observedResult, eraseRuntimeEvents_append]
      have same :
          (TracedStep.run (observedStep runtime program) fuel (withBudget after 0)).1 =
            (TracedStep.run (observedStep runtime program) fuel after).1 := by
        cases fuel with
        | zero => rfl
        | succ fuel =>
          rw [TracedStep.run, TracedStep.run, observed_budget runtime reference]
      rw [same, ih]

private theorem observed_finite (runtime : Runtime World) {p q : FullSsa.Program}
    (pRef : ReferenceCode p) (qRef : ReferenceCode q) {s t : State World}
    (refines : ObservableTraceRefines (traces (observedStep runtime p) s)
      (traces (observedStep runtime q) t)) :
    ObservableTraceRefines (executionTraces runtime p s) (executionTraces runtime q t) := by
  rintro visible ⟨_, ⟨n, rfl⟩, rfl⟩
  have erase_twice (trace : Trace) : eraseRuntimeEvents (eraseRuntimeEvents trace) =
      eraseRuntimeEvents trace := by
    simp only [eraseRuntimeEvents, List.filter_filter, Bool.and_self]
  obtain ⟨_, ⟨k, rfl⟩, matchTrace⟩ := refines _ ⟨_, ⟨n, rfl⟩, by
    rw [observed_run runtime pRef, erase_twice]⟩
  exact ⟨_, ⟨k, rfl⟩, by simpa only [observed_run runtime qRef, erase_twice] using matchTrace⟩

private theorem keep_outside (program : FullSsa.Program) (m pc : Nat)
    (outside : (program.blocks m).size ≤ pc) : keep program m pc = true := by
  simp [keep, Array.getElem?_eq_none outside]

private theorem omitted_step (runtime : Runtime World) (program : FullSsa.Program) (state : State World)
    (omitted : keep program state.currentModule state.frame.point.pc = false) :
    observedStep runtime program state = .next [] (withBudget state.advance 0) := by
  unfold keep at omitted
  cases lookup : (program.blocks state.currentModule)[state.frame.point.pc]? with
  | none => simp [lookup] at omitted
  | some block =>
    cases block with
    | prim body => simp [lookup] at omitted
    | control term =>
      cases term <;> simp only [lookup, reduceCtorEq] at omitted
      case checkReductions cost =>
        simp only [observedStep, FullSsa.step, lookup, FullSsa.exec, FullSsa.execTerm,
          State.charge, observedResult]
        have silent : eraseRuntimeEvents (Spec.charge runtime.sliceReds state.process.reds cost).1 = [] := by
          unfold Spec.charge
          split <;> rfl
        rw [silent]
        rfl

private theorem observed_layout (place : PcLayout) (result : TracedStep (State World)) :
    observedResult (place.result result) = place.result (observedResult result) := by
  cases result <;> rfl

private theorem retained_step (runtime : Runtime World) (program : FullSsa.Program)
    (retained : Nat → Nat → Bool) (state : State World)
    (keepState : retained state.currentModule state.frame.point.pc = true) :
    observedStep runtime (compact retained program) ((layout retained).state state) =
      (layout retained).result (observedStep runtime program state) := by
  have matched := Compaction.kept_step retained (fun _ _ => id) runtime program state
    keepState (fun _ _ _ _ => rfl)
  exact (congrArg observedResult matched).trans (observed_layout _ _)

private def forward (runtime : Runtime World) (program : FullSsa.Program)
    (reference : ReferenceCode program) (retained : Nat → Nat → Bool)
    (safe : RemovesOnlyCharges retained program) :
    StutteringSimulation (observedStep runtime program) (observedStep runtime (compact retained program)) where
  related := fun t s => s = (layout retained).state (withBudget t 0)
  rank := fun t _ => (program.blocks t.currentModule).size - t.frame.point.pc
  continuing := by
    intro t s related out t' takes
    subst s
    cases flag : retained t.currentModule t.frame.point.pc with
    | false =>
      rw [omitted_step runtime program t (safe _ _ flag), TracedStep.next.injEq] at takes
      obtain ⟨rfl, rfl⟩ := takes
      have same := Compaction.omitted_advance (retained) (withBudget t 0) flag
      refine ⟨0, [], _, .nil _, same.symm, rfl, fun _ => ?_⟩
      have inside : t.frame.point.pc < (program.blocks t.currentModule).size := by
        by_contra outside
        have rejected := safe _ _ flag
        rw [keep_outside program _ _ (by omega)] at rejected
        contradiction
      change (program.blocks t.currentModule).size - (t.frame.point.pc + 1) <
        (program.blocks t.currentModule).size - t.frame.point.pc
      omega
    | true =>
      have kept := retained_step runtime program retained (withBudget t 0) flag
      rw [observed_budget runtime reference, takes] at kept
      have normalized := normalized_after runtime program t
      rw [takes] at normalized
      refine ⟨1, out, _, ?_, congrArg (layout retained).state normalized.symm, rfl, by omega⟩
      simpa only [PcLayout.result, List.append_nil] using Segment.cons kept (.nil _)
  finished := by
    rintro t _ ⟨rfl⟩ out final takes
    cases flag : retained t.currentModule t.frame.point.pc with
    | false => rw [omitted_step runtime program t (safe _ _ flag)] at takes; contradiction
    | true =>
      have kept := retained_step runtime program retained (withBudget t 0) flag
      rw [observed_budget runtime reference, takes] at kept
      exact ⟨0, [], out, _, .nil _, kept, rfl⟩
  suspended := by
    rintro t _ ⟨rfl⟩ out t' takes
    cases flag : retained t.currentModule t.frame.point.pc with
    | false => rw [omitted_step runtime program t (safe _ _ flag)] at takes; contradiction
    | true =>
      have kept := retained_step runtime program retained (withBudget t 0) flag
      rw [observed_budget runtime reference, takes] at kept
      have normalized := normalized_after runtime program t
      rw [takes] at normalized
      exact ⟨0, [], out, _, _, .nil _, kept, congrArg (layout retained).state normalized.symm, rfl⟩

private def backward (runtime : Runtime World) (program : FullSsa.Program)
    (reference : ReferenceCode program) (retained : Nat → Nat → Bool)
    (safe : RemovesOnlyCharges retained program) :
    StutteringSimulation (observedStep runtime (compact retained program)) (observedStep runtime program) := by
  classical
  refine StutteringSimulation.ofSourceReplay
    (fun state => (layout retained).state (withBudget state 0)) (fun _ => True) ?_
  intro state _
  have existsKept : ∃ i, retained state.currentModule (state.frame.point.pc + i) = true :=
    ⟨(program.blocks state.currentModule).size, by
      cases atEnd : retained state.currentModule (state.frame.point.pc + (program.blocks state.currentModule).size)
      · have rejected := safe _ _ atEnd
        rw [keep_outside program _ _ (Nat.le_add_left _ _)] at rejected
        contradiction
      · rfl⟩
  let distance := Nat.find existsKept
  have kept := Nat.find_spec existsKept
  have before : ∀ i < distance, retained state.currentModule (state.frame.point.pc + i) = false :=
    fun i earlier => Bool.eq_false_of_not_eq_true (Nat.find_min existsKept earlier)
  obtain ⟨ready, path, _, mapped, sameModule, pc⟩ :=
    Compaction.replayOmitted (observedStep runtime program) (retained)
      (fun s => (layout retained).state (withBudget s 0)) (fun _ => True)
      (fun s _ skipped => ⟨_, omitted_step runtime program s (safe _ _ skipped), trivial,
        Compaction.omitted_advance (retained) (withBudget s 0) skipped, rfl, rfl⟩)
      distance state trivial before
  refine ⟨distance, ready, path, ?_⟩
  have matched := retained_step runtime program retained (withBudget ready 0)
    (by change retained ready.currentModule ready.frame.point.pc = true
        rw [sameModule, pc]
        exact kept)
  rw [observed_budget runtime reference, mapped] at matched
  have normalized := normalized_after runtime program ready
  cases takes : observedStep runtime program ready
  all_goals rw [takes] at matched normalized
  all_goals simp only [PcLayout.result] at matched
  all_goals first | exact ⟨by simpa only [normalized] using matched, trivial⟩ | exact matched

/-- Two linked programs with the same reduction-free compacted code have
the same finite observations from corresponding entries. The relocation
also maps the active handlers and every saved continuation. -/
theorem finite_of_compact_eq (runtime : Runtime World) {source target : FullSsa.Program}
    (sourceRef : ReferenceCode source) (targetRef : ReferenceCode target)
    {sourceKeep targetKeep : Nat → Nat → Bool}
    (sourceSafe : RemovesOnlyCharges sourceKeep source) (targetSafe : RemovesOnlyCharges targetKeep target)
    (code : compact targetKeep target = compact sourceKeep source) {s t : State World}
    (entry : (layout targetKeep).state (withBudget t 0) = (layout sourceKeep).state (withBudget s 0)) :
    ObservableTraceRefines (executionTraces runtime target t) (executionTraces runtime source s) := by
  apply observed_finite runtime targetRef sourceRef
  have lowered := (forward runtime target targetRef targetKeep targetSafe).finite (t := t) rfl
  have replayed := (backward runtime source sourceRef sourceKeep sourceSafe).finite (s := s) (And.intro rfl trivial)
  rw [code, entry] at lowered
  exact fun _ trace => replayed _ (lowered _ trace)

end BeamcProofs.Sim.SsaToMach.LowerRtReductionTrace
