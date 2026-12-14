import BeamcProofs.Opt.FullPassSound.Licm.Budget
import BeamcProofs.Sim.SsaToMach.ExtBudget

namespace BeamcProofs.Sim.SsaToMach.LowerRtReductionTrace

open Spec FullMachine FullSsa
open Opt.FullPassSound
open Opt.FullPassSound.Licm (withBudget observedResult)

variable {World : Type}

/-- FullSsa's two runtime checks are invisible after runtime-event erasure.
A heap check reads no registers, binds no results, and has no failure edge. -/
inductive ErasableCheck : FullSsa.Block → Prop where
  | reductions (cost : Nat) : ErasableCheck (.control (.checkReductions cost))
  | heap (words : Nat) : ErasableCheck (.prim ⟨.gcSafepoint words, [], [], none⟩)

def layout (retained : Nat → Nat → Bool) : PcLayout := fun m => Compaction.position (retained m)

def compact (retained : Nat → Nat → Bool) (program : FullSsa.Program) : FullSsa.Program :=
  Compaction.apply retained (fun _ _ => id) program

/-- A policy can omit only an existing, erasable runtime check. -/
def RemovesOnlyChecks (retained : Nat → Nat → Bool) (program : FullSsa.Program) : Prop :=
  ∀ m pc, retained m pc = false →
    ∃ block, (program.blocks m)[pc]? = some block ∧ ErasableCheck block

theorem RemovesOnlyChecks.keep_outside {retained : Nat → Nat → Bool} {program : FullSsa.Program}
    (safe : RemovesOnlyChecks retained program) (m pc : Nat)
    (outside : (program.blocks m).size ≤ pc) : retained m pc = true := by
  cases flag : retained m pc
  · obtain ⟨_, read, _⟩ := safe m pc flag
    rw [Array.getElem?_eq_none outside] at read
    contradiction
  · rfl

/-- All code belongs to the instruction fragment supported by CoreToFullSsa. -/
def ReferenceCode (program : FullSsa.Program) : Prop :=
  ∀ (m pc : Nat) (block : FullSsa.Block), (program.blocks m)[pc]? = some block → Gvn.ReferenceBlock block

def observedStep (runtime : Runtime World) (program : FullSsa.Program) : StepFn (State World) :=
  fun state => observedResult (FullSsa.step runtime program state)

private def traces (step : StepFn (State World)) (state : State World) (trace : Trace) : Prop :=
  ∃ fuel, (TracedStep.run step fuel state).1 = trace

/-- **The budget is unobservable in every row** (L-EXT, L6-2): `ExtBudget.execTerm_budget_all`
and `ExtBudget.execExt_budget`; no restriction to the reference translation. -/
theorem observed_budget (runtime : Runtime World) {program : FullSsa.Program}
    (state : State World) (budget : Nat) :
    observedStep runtime program (withBudget state budget) = observedStep runtime program state := by
  unfold observedStep FullSsa.step
  change observedResult (match (program.blocks state.currentModule)[state.frame.point.pc]? with
    | none => .stuck
    | some block => FullSsa.exec runtime program (withBudget state budget) block) = _
  cases found : (program.blocks state.currentModule)[state.frame.point.pc]? with
  | none => rfl
  | some block =>
    cases block with
    | ext body => exact ExtBudget.execExt_budget runtime program state budget body
    | prim body => exact Licm.execPrim_budget runtime state budget body
    | control term => exact ExtBudget.execTerm_budget_all runtime program state budget term

theorem observed_normalizes (result : TracedStep (State World)) :
    match observedResult result with
    | .next _ after | .blocked _ after => withBudget after 0 = after
    | _ => True := by
  cases result <;> exact (by first | rfl | trivial)

theorem normalized_after (runtime : Runtime World) (program : FullSsa.Program)
    (state : State World) :
    match observedStep runtime program state with
    | .next _ after | .blocked _ after => withBudget after 0 = after
    | _ => True :=
  observed_normalizes _

private theorem observed_run (runtime : Runtime World) {program : FullSsa.Program}
    (fuel : Nat) (state : State World) :
    (TracedStep.run (observedStep runtime program) fuel state).1 =
      eraseInternalEvents (TracedStep.run (FullSsa.step runtime program) fuel state).1 := by
  induction fuel generalizing state with
  | zero => rfl
  | succ fuel ih =>
    simp only [TracedStep.run, observedStep]
    cases FullSsa.step runtime program state with
    | stuck | done | blocked => rfl
    | next trace after =>
      simp only [observedResult, eraseInternalEvents_append]
      have same :
          (TracedStep.run (observedStep runtime program) fuel (withBudget after 0)).1 =
            (TracedStep.run (observedStep runtime program) fuel after).1 := by
        cases fuel with
        | zero => rfl
        | succ fuel =>
          rw [TracedStep.run, TracedStep.run, observed_budget runtime]
      rw [same, ih]

private theorem observed_finite (runtime : Runtime World) {p q : FullSsa.Program}
    {s t : State World}
    (refines : ObservableTraceRefines (traces (observedStep runtime p) s)
      (traces (observedStep runtime q) t)) :
    ObservableTraceRefines (executionTraces runtime p s) (executionTraces runtime q t) := by
  rintro visible ⟨_, ⟨n, rfl⟩, rfl⟩
  have erase_twice (trace : Trace) : eraseInternalEvents (eraseInternalEvents trace) =
      eraseInternalEvents trace := by
    simp only [eraseInternalEvents, List.filter_filter, Bool.and_self]
  obtain ⟨_, ⟨k, rfl⟩, matchTrace⟩ := refines _ ⟨_, ⟨n, rfl⟩, by
    rw [observed_run runtime, erase_twice]⟩
  exact ⟨_, ⟨k, rfl⟩, by simpa only [observed_run runtime, erase_twice] using matchTrace⟩

theorem omitted_step (runtime : Runtime World) (program : FullSsa.Program) (state : State World)
    {block : FullSsa.Block}
    (atPc : (program.blocks state.currentModule)[state.frame.point.pc]? = some block)
    (omitted : ErasableCheck block) :
    observedStep runtime program state = .next [] (withBudget state.advance 0) := by
  cases omitted with
  | reductions cost =>
    simp only [observedStep, FullSsa.step, atPc, FullSsa.exec, FullSsa.execTerm,
      State.charge, observedResult]
    have silent : eraseInternalEvents (Spec.charge runtime.sliceReds state.process.reds cost).1 = [] := by
      unfold Spec.charge
      split <;> rfl
    rw [silent]
    rfl
  | heap words =>
    simp only [observedStep, FullSsa.step, atPc, FullSsa.exec]
    rfl

theorem skipped_step (runtime : Runtime World) (program : FullSsa.Program)
    {retained : Nat → Nat → Bool} (safe : RemovesOnlyChecks retained program) (state : State World)
    (skipped : retained state.currentModule state.frame.point.pc = false) :
    observedStep runtime program state = .next [] (withBudget state.advance 0) := by
  obtain ⟨_, atPc, omitted⟩ := safe _ _ skipped
  exact omitted_step runtime program state atPc omitted

theorem observed_layout (place : PcLayout) (result : TracedStep (State World)) :
    observedResult (place.result result) = place.result (observedResult result) := by
  cases result <;> rfl

/-- A program without extended rows constrains no compaction. -/
theorem waitNextKept_of_reference {retained : Nat → Nat → Bool} {program : FullSsa.Program}
    (reference : ReferenceCode program) : Compaction.WaitNextKept retained program :=
  Compaction.WaitNextKept.of_no_ext fun m pc _ found => (reference m pc _ found).elim

theorem retained_step (runtime : Runtime World) (program : FullSsa.Program)
    (retained : Nat → Nat → Bool) (wait : Compaction.WaitNextKept retained program) (state : State World)
    (keepState : retained state.currentModule state.frame.point.pc = true) :
    observedStep runtime (compact retained program) ((layout retained).state state) =
      (layout retained).result (observedStep runtime program state) := by
  have matched := Compaction.kept_step retained (fun _ _ => id) runtime program state
    keepState wait
    (fun _ _ _ _ => rfl)
  exact (congrArg observedResult matched).trans (observed_layout _ _)

def forward (runtime : Runtime World) (program : FullSsa.Program)
    (retained : Nat → Nat → Bool) (wait : Compaction.WaitNextKept retained program)
    (safe : RemovesOnlyChecks retained program) :
    StutteringSimulation (observedStep runtime program) (observedStep runtime (compact retained program)) where
  related := fun t s => s = (layout retained).state (withBudget t 0)
  rank := fun t _ => (program.blocks t.currentModule).size - t.frame.point.pc
  continuing := by
    intro t s related out t' takes
    subst s
    cases flag : retained t.currentModule t.frame.point.pc with
    | false =>
      rw [skipped_step runtime program safe t flag, TracedStep.next.injEq] at takes
      obtain ⟨rfl, rfl⟩ := takes
      have same := Compaction.omitted_advance (retained) (withBudget t 0) flag
      refine ⟨0, [], _, .nil _, same.symm, rfl, fun _ => ?_⟩
      have inside : t.frame.point.pc < (program.blocks t.currentModule).size := by
        by_contra outside
        exact Bool.noConfusion (flag.symm.trans (safe.keep_outside _ _ (by omega)))
      change (program.blocks t.currentModule).size - (t.frame.point.pc + 1) <
        (program.blocks t.currentModule).size - t.frame.point.pc
      omega
    | true =>
      have kept := retained_step runtime program retained wait (withBudget t 0) flag
      rw [observed_budget runtime, takes] at kept
      have normalized := normalized_after runtime program t
      rw [takes] at normalized
      refine ⟨1, out, _, ?_, congrArg (layout retained).state normalized.symm, rfl, by omega⟩
      simpa only [PcLayout.result, List.append_nil] using Segment.cons kept (.nil _)
  finished := by
    rintro t _ ⟨rfl⟩ out final takes
    cases flag : retained t.currentModule t.frame.point.pc with
    | false => rw [skipped_step runtime program safe t flag] at takes; contradiction
    | true =>
      have kept := retained_step runtime program retained wait (withBudget t 0) flag
      rw [observed_budget runtime, takes] at kept
      exact ⟨0, [], out, _, .nil _, kept, rfl⟩
  suspended := by
    rintro t _ ⟨rfl⟩ out t' takes
    cases flag : retained t.currentModule t.frame.point.pc with
    | false => rw [skipped_step runtime program safe t flag] at takes; contradiction
    | true =>
      have kept := retained_step runtime program retained wait (withBudget t 0) flag
      rw [observed_budget runtime, takes] at kept
      have normalized := normalized_after runtime program t
      rw [takes] at normalized
      exact ⟨0, [], out, _, _, .nil _, kept, congrArg (layout retained).state normalized.symm, rfl⟩

def backward (runtime : Runtime World) (program : FullSsa.Program)
    (retained : Nat → Nat → Bool) (wait : Compaction.WaitNextKept retained program)
    (safe : RemovesOnlyChecks retained program) :
    StutteringSimulation (observedStep runtime (compact retained program)) (observedStep runtime program) := by
  classical
  refine StutteringSimulation.ofSourceReplay
    (fun state => (layout retained).state (withBudget state 0)) (fun _ => True) ?_
  intro state _
  have existsKept : ∃ i, retained state.currentModule (state.frame.point.pc + i) = true :=
    ⟨(program.blocks state.currentModule).size, safe.keep_outside _ _ (Nat.le_add_left _ _)⟩
  let distance := Nat.find existsKept
  have kept := Nat.find_spec existsKept
  have before : ∀ i < distance, retained state.currentModule (state.frame.point.pc + i) = false :=
    fun i earlier => Bool.eq_false_of_not_eq_true (Nat.find_min existsKept earlier)
  obtain ⟨ready, path, _, mapped, sameModule, pc⟩ :=
    Compaction.replayOmitted (observedStep runtime program) (retained)
      (fun s => (layout retained).state (withBudget s 0)) (fun _ => True)
      (fun s _ skipped => ⟨_, skipped_step runtime program safe s skipped, trivial,
        Compaction.omitted_advance (retained) (withBudget s 0) skipped, rfl, rfl⟩)
      distance state trivial before
  refine ⟨distance, ready, path, ?_⟩
  have matched := retained_step runtime program retained wait (withBudget ready 0)
    (by change retained ready.currentModule ready.frame.point.pc = true
        rw [sameModule, pc]
        exact kept)
  rw [observed_budget runtime, mapped] at matched
  have normalized := normalized_after runtime program ready
  cases takes : observedStep runtime program ready
  all_goals rw [takes] at matched normalized
  all_goals simp only [PcLayout.result] at matched
  all_goals first | exact ⟨by simpa only [normalized] using matched, trivial⟩ | exact matched

/-- Two linked programs with the same compacted code after check erasure have
the same finite observations from corresponding entries. The relocation
also maps the active handlers and every saved continuation. -/
theorem finite_of_compact_eq (runtime : Runtime World) {source target : FullSsa.Program}
    {sourceKeep targetKeep : Nat → Nat → Bool}
    (sourceWait : Compaction.WaitNextKept sourceKeep source)
    (targetWait : Compaction.WaitNextKept targetKeep target)
    (sourceSafe : RemovesOnlyChecks sourceKeep source) (targetSafe : RemovesOnlyChecks targetKeep target)
    (code : compact targetKeep target = compact sourceKeep source) {s t : State World}
    (entry : (layout targetKeep).state (withBudget t 0) = (layout sourceKeep).state (withBudget s 0)) :
    ObservableTraceRefines (executionTraces runtime target t) (executionTraces runtime source s) := by
  apply observed_finite runtime
  have lowered := (forward runtime target targetKeep targetWait targetSafe).finite (t := t) rfl
  have replayed := (backward runtime source sourceKeep sourceWait sourceSafe).finite (s := s) (And.intro rfl trivial)
  rw [code, entry] at lowered
  exact fun _ trace => replayed _ (lowered _ trace)

end BeamcProofs.Sim.SsaToMach.LowerRtReductionTrace
