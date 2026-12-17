import BeamcProofs.Opt.FullPassSound.Licm.StepDispatch
import BeamcProofs.Opt.FullPassSound.Licm.ReferenceUnblocked

namespace BeamcProofs.Opt.FullPassSound.Licm

open Aeneas Aeneas.Std
open BeamcCore.Opt
open Spec FullMachine FullSsa Gvn

variable {p q : ssa.SsaProgram} {fi : Usize} {fx fx' : opt.facts.Facts}
  {round : HoistRound fi p q fx fx'} {source target : Program} {external : Exports}
  {linked : LinkedHoistRound round source target external} {runtime : Runtime World}

def roundPrefixBound (insertion : LinkedInsertion linked) : Nat :=
  insertion.bodies.length + 1 + insertion.bodies.length

private theorem projected_next {core : ssa.SsaProgram} {externals : Exports} {program : Program}
    (lowered : Extracted.CoreToFullSsa.program (funIndex := none) core externals = some program)
    {before after : State World} {trace : Trace}
    (actual : FullSsa.step runtime program before = .next trace after) :
    observedStep runtime program (withBudget before 0) = .next (eraseInternalEvents trace) (withBudget after 0) := by
  rw [observed_step_budget lowered, observedStep, actual]
  rfl

private theorem projected_done {core : ssa.SsaProgram} {externals : Exports} {program : Program}
    (lowered : Extracted.CoreToFullSsa.program (funIndex := none) core externals = some program)
    {before : State World} {trace : Trace} {final : Final}
    (actual : FullSsa.step runtime program before = .done trace final) :
    observedStep runtime program (withBudget before 0) = .done (eraseInternalEvents trace) final := by
  rw [observed_step_budget lowered, observedStep, actual]
  rfl

private theorem ReadyRound.advance {insertion : LinkedInsertion linked}
    (rows : LinkedRetainedRows linked) (conditions : RoundConditions insertion runtime)
    {t s t' : State World} {output : Trace} (ready : ReadyRound insertion runtime t s)
    (runs : observedStep runtime target t = .next output t') :
    ∃ n trace s', 0 < n ∧ Segment (observedStep runtime source) s n trace s' ∧
      BeforePairedStep (observedStep runtime target) (ReadyRound insertion runtime) (roundPrefixBound insertion) t' s' ∧
      eraseInternalEvents trace = eraseInternalEvents output := by
  obtain ⟨old, new, rfl, rfl, reachedOld, reachedNew, phase⟩ := ready
  cases phase.step rows conditions reachedOld reachedNew with
  | stuck _ actual => rw [observed_step_budget linked.lowerTarget, observedStep, actual] at runs; cases runs
  | done _ actual _ => rw [projected_done linked.lowerTarget actual] at runs; cases runs
  | blocked _ actual _ _ => exact (reference_step_unblocked linked.lowerTarget actual).elim
  | @next oldTrace newTrace rest oldAfter middle newAfter count sourceStep targetStep visible suffix enough quiet pair =>
    have projected := projected_next linked.lowerTarget targetStep
    obtain ⟨events, middleAt⟩ := TracedStep.next.inj (projected.symm.trans runs)
    subst output
    obtain ⟨sourceCount, sourceFinal, targetCount, targetFinal, replay, bound, later, paired⟩ :=
      ready_after_paired_step rows conditions pair (.next reachedOld sourceStep)
        ((reachedNew.next targetStep).segment suffix)
    have projectedSuffix := observe_segment linked.lowerTarget suffix
    rw [quiet] at projectedSuffix
    refine ⟨sourceCount + 1, eraseInternalEvents oldTrace, sourceFinal, by omega, ?_,
      ⟨count + targetCount, targetFinal, by unfold roundPrefixBound; omega, ?_, paired⟩, by rw [visible]⟩
    · simpa only [List.append_nil] using Segment.cons (projected_next linked.lowerSource sourceStep) replay
    · simpa only [middleAt, List.nil_append] using projectedSuffix.append later

private theorem ReadyRound.finish {insertion : LinkedInsertion linked}
    (rows : LinkedRetainedRows linked) (conditions : RoundConditions insertion runtime)
    {t s : State World} {output : Trace} {final : Final} (ready : ReadyRound insertion runtime t s)
    (runs : observedStep runtime target t = .done output final) :
    ∃ n earlier last s', Segment (observedStep runtime source) s n earlier s' ∧
      observedStep runtime source s' = .done last final ∧
      eraseInternalEvents (earlier ++ last) = eraseInternalEvents output := by
  obtain ⟨old, new, rfl, rfl, reachedOld, reachedNew, phase⟩ := ready
  cases phase.step rows conditions reachedOld reachedNew with
  | stuck _ actual => rw [observed_step_budget linked.lowerTarget, observedStep, actual] at runs; cases runs
  | next _ actual _ _ _ _ _ => rw [projected_next linked.lowerTarget actual] at runs; cases runs
  | blocked _ actual _ _ => exact (reference_step_unblocked linked.lowerTarget actual).elim
  | done sourceStep targetStep visible =>
    obtain ⟨events, outcome⟩ := TracedStep.done.inj ((projected_done linked.lowerTarget targetStep).symm.trans runs)
    subst output
    subst final
    exact ⟨0, [], _, _, .nil _, projected_done linked.lowerSource sourceStep, by simp only [List.nil_append, visible]⟩

private theorem ReadyRound.unsuspended {insertion : LinkedInsertion linked}
    {t s t' : State World} {output : Trace} (ready : ReadyRound insertion runtime t s)
    (runs : observedStep runtime target t = .blocked output t') : False := by
  obtain ⟨_, new, _, rfl, _, _, _⟩ := ready
  rw [observed_step_budget linked.lowerTarget, observedStep] at runs
  generalize raw : FullSsa.step runtime target new = stepResult at runs
  cases stepResult with
  | blocked => exact reference_step_unblocked linked.lowerTarget raw
  | stuck | next | done => cases runs

/-- The observed reference machines agree across an actual production
hoist round, with a finite rank for the target's silent preheader prefix. -/
noncomputable def roundObservedSimulation {insertion : LinkedInsertion linked}
    (rows : LinkedRetainedRows linked) (conditions : RoundConditions insertion runtime) :
    StutteringSimulation (observedStep runtime target) (observedStep runtime source) :=
  simulateWithTargetPrefixes (ReadyRound insertion runtime) (roundPrefixBound insertion)
    (ReadyRound.advance rows conditions) (ReadyRound.finish rows conditions)
    (fun ready runs => (ReadyRound.unsuspended ready runs).elim)

theorem roundObservedSimulation_bounded {insertion : LinkedInsertion linked}
    (rows : LinkedRetainedRows linked) (conditions : RoundConditions insertion runtime)
    (targetState sourceState : State World) :
    (roundObservedSimulation rows conditions).rank targetState sourceState ≤ roundPrefixBound insertion :=
  target_prefix_rank_bound (roundPrefixBound insertion) targetState sourceState

end BeamcProofs.Opt.FullPassSound.Licm
