import BeamcProofs.Opt.FullPassSound.Licm.Budget

namespace BeamcProofs.Opt.FullPassSound.Licm

open Spec FullMachine FullSsa
open Aeneas Aeneas.Std
open BeamcCore.Opt

/-- The same reference machine with runtime scheduling events and remaining
reductions projected out after each step. -/
def observedStep (runtime : Runtime World) (program : Program) (state : State World) :
    TracedStep (State World) :=
  observedResult (FullSsa.step runtime program state)

theorem observed_step_budget {core : ssa.SsaProgram} {externals : Exports}
    {program : Program} (lowered : Extracted.CoreToFullSsa.program (funIndex := none) core externals = some program)
    (runtime : Runtime World) (state : State World) (budget : Nat) :
    observedStep runtime program (withBudget state budget) = observedStep runtime program state := by
  unfold observedStep FullSsa.step
  change (observedResult (match (program.blocks state.currentModule)[state.frame.point.pc]? with
    | none => .stuck
    | some body => exec runtime program (withBudget state budget) body)) = _
  cases read : (program.blocks state.currentModule)[state.frame.point.pc]? with
  | none => rfl
  | some body =>
    have supported := Gvn.reference_code_shape lowered read
    cases body with
    | ext _ => exact False.elim supported
    | prim op => exact execPrim_budget runtime state budget op
    | control term => exact execTerm_budget runtime program state budget term supported

private theorem erase_twice (trace : Trace) :
    eraseInternalEvents (eraseInternalEvents trace) = eraseInternalEvents trace := by
  induction trace with
  | nil => rfl
  | cons event rest ih => cases event <;> simp_all [eraseInternalEvents]

/-- An actual reference transition has the same visible result as the
normalized machine and reaches the normalization of its real successor. -/
def observe_actual {core : ssa.SsaProgram} {external : Exports} {program : Program}
    (lowered : Extracted.CoreToFullSsa.program (funIndex := none) core external = some program)
    (runtime : Runtime World) :
    StutteringSimulation (FullSsa.step runtime program) (observedStep runtime program) where
  related actual abstract := abstract = withBudget actual 0
  rank _ _ := 0
  continuing := by
    intro actual abstract related trace following step
    subst abstract
    have projected : observedStep runtime program (withBudget actual 0) =
        .next (eraseInternalEvents trace) (withBudget following 0) := by
      rw [observed_step_budget lowered]
      simp only [observedStep, step, observedResult]
    refine ⟨1, eraseInternalEvents trace, withBudget following 0, ?_,
      rfl, erase_twice _, by simp⟩
    simpa only [List.append_nil] using Segment.cons projected (Segment.nil _)
  finished := by
    intro actual abstract related trace result step
    subst abstract
    have projected : observedStep runtime program (withBudget actual 0) =
        .done (eraseInternalEvents trace) result := by
      rw [observed_step_budget lowered]
      simp only [observedStep, step, observedResult]
    exact ⟨0, [], eraseInternalEvents trace, _, .nil _, projected, by simp only [List.nil_append, erase_twice]⟩
  suspended := by
    intro actual abstract related trace following step
    subst abstract
    have projected : observedStep runtime program (withBudget actual 0) =
        .blocked (eraseInternalEvents trace) (withBudget following 0) := by
      rw [observed_step_budget lowered]
      simp only [observedStep, step, observedResult]
    exact ⟨0, [], eraseInternalEvents trace, _, _, .nil _, projected, rfl,
      by simp only [List.nil_append, erase_twice]⟩

/-- Conversely, each normalized transition is realized by the full reference
machine with the same visible events, at any scheduling budget. -/
def realize_observed {core : ssa.SsaProgram} {external : Exports} {program : Program}
    (lowered : Extracted.CoreToFullSsa.program (funIndex := none) core external = some program)
    (runtime : Runtime World) :
    StutteringSimulation (observedStep runtime program) (FullSsa.step runtime program) where
  related abstract actual := abstract = withBudget actual 0
  rank _ _ := 0
  continuing := by
    intro abstract actual related trace following step
    subst abstract
    rw [observed_step_budget lowered, observedStep] at step
    cases ran : FullSsa.step runtime program actual with
    | next events next =>
      change observedResult _ = _ at step
      rw [ran] at step
      cases step
      refine ⟨1, events, next, ?_, rfl, (erase_twice events).symm, by simp⟩
      simpa only [List.append_nil] using Segment.cons ran (Segment.nil _)
    | stuck => rw [ran] at step; cases step
    | done _ _ => rw [ran] at step; cases step
    | blocked _ _ => rw [ran] at step; cases step
  finished := by
    intro abstract actual related trace final step
    subst abstract
    rw [observed_step_budget lowered, observedStep] at step
    cases ran : FullSsa.step runtime program actual with
    | done events result =>
      rw [ran] at step
      cases step
      exact ⟨0, [], events, _, .nil _, ran, by simp only [List.nil_append, erase_twice]⟩
    | stuck => rw [ran] at step; cases step
    | next _ _ => rw [ran] at step; cases step
    | blocked _ _ => rw [ran] at step; cases step
  suspended := by
    intro abstract actual related trace following step
    subst abstract
    rw [observed_step_budget lowered, observedStep] at step
    cases ran : FullSsa.step runtime program actual with
    | blocked events next =>
      rw [ran] at step
      cases step
      exact ⟨0, [], events, _, next, .nil _, ran, rfl, by simp only [List.nil_append, erase_twice]⟩
    | stuck => rw [ran] at step; cases step
    | next _ _ => rw [ran] at step; cases step
    | done _ _ => rw [ran] at step; cases step

/-- The normalized machine has an actual reachable representative. -/
def ObservedReachable (runtime : Runtime World) (program : Program) (state : State World) : Prop :=
  ∃ actual, ProgramReachable runtime program actual ∧ state = withBudget actual 0

theorem ObservedReachable.next {core : ssa.SsaProgram} {external : Exports}
    {program : Program} {runtime : Runtime World} {before after : State World} {trace : Trace}
    (lowered : Extracted.CoreToFullSsa.program (funIndex := none) core external = some program)
    (reachable : ObservedReachable runtime program before)
    (runs : observedStep runtime program before = .next trace after) :
    ObservedReachable runtime program after := by
  obtain ⟨actual, reached, normal⟩ := reachable
  obtain ⟨_, _, next, path, related, _⟩ := (realize_observed lowered runtime).continuing normal runs
  exact ⟨next, reached.segment path, related⟩

theorem ObservedReachable.blocked {core : ssa.SsaProgram} {external : Exports}
    {program : Program} {runtime : Runtime World} {before after : State World} {trace : Trace}
    (lowered : Extracted.CoreToFullSsa.program (funIndex := none) core external = some program)
    (reachable : ObservedReachable runtime program before)
    (runs : observedStep runtime program before = .blocked trace after) :
    ObservedReachable runtime program after := by
  obtain ⟨actual, reached, normal⟩ := reachable
  obtain ⟨_, _, _, _, suspended, path, blocking, related, _⟩ :=
    (realize_observed lowered runtime).suspended normal runs
  exact ⟨suspended, .blocked (reached.segment path) blocking, related⟩

theorem observe_segment {core : ssa.SsaProgram} {external : Exports}
    {program : Program} {runtime : Runtime World} {before after : State World} {n : Nat} {trace : Trace}
    (lowered : Extracted.CoreToFullSsa.program (funIndex := none) core external = some program)
    (runs : Segment (FullSsa.step runtime program) before n trace after) :
    Segment (observedStep runtime program) (withBudget before 0) n (eraseInternalEvents trace)
      (withBudget after 0) := by
  induction runs with
  | nil => exact .nil _
  | @cons before trace next n tail after ran rest ih =>
    have projected : observedStep runtime program (withBudget before 0) =
        .next (eraseInternalEvents trace) (withBudget next 0) := by
      rw [observed_step_budget lowered]
      simp only [observedStep, ran, observedResult]
    rw [eraseInternalEvents_append]
    exact .cons projected ih

end BeamcProofs.Opt.FullPassSound.Licm
