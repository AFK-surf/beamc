import BeamcProofs.Sim.BeamToSsa.LiftReverse

set_option Elab.async false
set_option maxHeartbeats 2000000

namespace BeamcProofs.Sim.EndToEnd

open Spec FullMachine
open BeamToSsa
open BeamcProofs.Opt.Extracted.ProgramSimulation (Steps Reachable)
open BeamcProofs.Opt.FullPassSound

variable {World : Type}

/-- A finite run that reaches a real blocking step. The count records
continuing steps before the block. Fuel exhaustion cannot witness a block. -/
inductive SuspendedTrace (step : State World → TracedStep (State World)) :
    Nat → State World → Trace → State World → Prop where
  | blocked {start suspended events} (last : step start = .blocked events suspended) :
    SuspendedTrace step 0 start events suspended
  | next {n start mid suspended first rest} (ran : step start = .next first mid)
      (tail : SuspendedTrace step n mid rest suspended) :
    SuspendedTrace step (n + 1) start (first ++ rest) suspended

theorem SuspendedTrace.run {step : State World → TracedStep (State World)}
    {n : Nat} {start suspended : State World} {events : Trace}
    (pause : SuspendedTrace step n start events suspended) :
    TracedStep.run step (n + 1) start = (events, some (.inr suspended)) := by
  induction pause with
  | blocked last => simp [TracedStep.run, last]
  | next first _ ih =>
    rw [TracedStep.run, first]
    dsimp only
    rw [ih]

theorem SuspendedTrace.prepend {step : State World → TracedStep (State World)}
    {start middle suspended : State World} {n : Nat} {prefixEvents events : Trace}
    (before : Steps step start prefixEvents middle)
    (last : SuspendedTrace step n middle events suspended) :
    ∃ total, SuspendedTrace step total start (prefixEvents ++ events) suspended := by
  induction before with
  | refl => exact ⟨n, last⟩
  | next first _ ih =>
    obtain ⟨total, rest⟩ := ih last
    exact ⟨total + 1, by simpa only [List.append_assoc] using SuspendedTrace.next first rest⟩

private theorem SuspendedTrace.drop_segment {step : State World → TracedStep (State World)}
    {start mid suspended : State World} {n fuel : Nat} {prefixEvents events : Trace}
    (prefixRun : Segment step start n prefixEvents mid)
    (paused : SuspendedTrace step fuel start events suspended) :
    ∃ remaining tail, fuel = n + remaining ∧ events = prefixEvents ++ tail ∧
      SuspendedTrace step remaining mid tail suspended := by
  induction prefixRun generalizing fuel events with
  | nil => exact ⟨fuel, events, by simp, rfl, paused⟩
  | cons first _ ih =>
    cases paused with
    | blocked blocked => rw [first] at blocked; cases blocked
    | next next tail =>
      obtain ⟨rfl, rfl⟩ := TracedStep.next_deterministic first next
      obtain ⟨remaining, suffix, fuelEq, traceEq, last⟩ := ih tail
      exact ⟨remaining, suffix, by omega, by simp only [traceEq, List.append_assoc], last⟩

private theorem SuspendedTrace.no_continue {step : State World → TracedStep (State World)}
    {start suspended : State World} {n : Nat} {events : Trace}
    (pause : SuspendedTrace step n start events suspended)
    (stopped : ∀ events next, step start ≠ .next events next) :
    step start = .blocked events suspended := by
  cases pause with
  | blocked last => exact last
  | next first _ => exact (stopped _ _ first).elim

private theorem steps_segment {step : State World → TracedStep (State World)}
    {start mid : State World} {events : Trace} (ran : Steps step start events mid) :
    ∃ n, Segment step start n events mid := by
  induction ran with
  | refl => exact ⟨0, .nil _⟩
  | next first _ ih =>
    obtain ⟨n, rest⟩ := ih
    exact ⟨n + 1, .cons first rest⟩

/-- Transfer an actual lifted blocking step to the folded source.
Continuing source-only steps decrease the source rank, just as in the
finite-prefix proof. Target progress consumes the known distance to the wait. -/
theorem lifted_suspension_to_folded {runtime : Runtime World} {core : BeamcCore.Opt.ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core]
    {source : LiftGuard.SourceProgram} {target : LiftSsaExt.Program}
    {entry linkedEntry : State World} (coverage : LiftReverse.CoupledCoverage core runtime source target entry linkedEntry)
    (fuel : Nat) (s t : State World) {trace : Trace} {suspended : State World}
    (reached : Reachable (LiftGuard.sourceStep runtime source) entry s)
    (targetReached : Reachable (LiftSsaExt.step runtime target) linkedEntry t)
    (related : coverage.related s t)
    (paused : SuspendedTrace (LiftSsaExt.step runtime target) fuel t trace suspended) :
    ∃ n events waiting, SuspendedTrace (LiftGuard.sourceStep runtime source) n s events waiting ∧
      eraseRuntimeEvents events = eraseRuntimeEvents trace := by
  cases sourceStep : LiftGuard.sourceStep runtime source s with
  | next first next =>
    obtain ⟨raw, after, observed, span, agreement⟩ :=
      coverage.continuing s t next first reached targetReached related sourceStep
    have same := LiftReverse.observed_eq coverage.fallbackFree reached observed
    obtain ⟨n, segment, advance, _⟩ := LiftReverse.Coverage.atomic span
    obtain ⟨remaining, suffix, fuelEq, traceEq, waiting⟩ := paused.drop_segment segment
    have progress (zero : n = 0) : LiftReverse.sourceRank source next < LiftReverse.sourceRank source s :=
      LiftReverse.Coverage.stutters (advance zero)
    obtain ⟨sourceFuel, events, atWait, rest, visible⟩ := lifted_suspension_to_folded coverage remaining next after
      (reached.extend observed.runs.1) (targetReached.extend observed.runs.2) agreement waiting
    exact ⟨sourceFuel + 1, first ++ events, atWait, .next sourceStep rest,
      by simp only [traceEq, eraseRuntimeEvents_append, same, visible]⟩
  | stuck =>
    have stopped := coverage.stops s t reached targetReached related (by simp [sourceStep])
    rw [sourceStep] at stopped
    cases stopped with
    | stuck setup _ stop =>
      obtain ⟨_, prefixRun⟩ := steps_segment setup
      obtain ⟨_, _, _, _, tail⟩ := paused.drop_segment prefixRun
      have blocked := tail.no_continue (by simp [stop])
      rw [stop] at blocked
      cases blocked
  | done events final =>
    have stopped := coverage.stops s t reached targetReached related (by simp [sourceStep])
    rw [sourceStep] at stopped
    cases stopped with
    | done setup _ stop _ =>
      obtain ⟨_, prefixRun⟩ := steps_segment setup
      obtain ⟨_, _, _, _, tail⟩ := paused.drop_segment prefixRun
      have blocked := tail.no_continue (by simp [stop])
      rw [stop] at blocked
      cases blocked
  | blocked events waiting =>
    have stopped := coverage.stops s t reached targetReached related (by simp [sourceStep])
    rw [sourceStep] at stopped
    cases stopped with
    | blocked setup quiet stop same =>
      obtain ⟨_, prefixRun⟩ := steps_segment setup
      obtain ⟨_, _, _, traceEq, tail⟩ := paused.drop_segment prefixRun
      have found := tail.no_continue (by simp [stop])
      rw [stop] at found
      cases found
      exact ⟨0, events, waiting, .blocked sourceStep,
        by simp only [traceEq, eraseRuntimeEvents_append, quiet, List.nil_append, same]⟩
termination_by (fuel, LiftReverse.sourceRank source s)
decreasing_by
  by_cases zero : n = 0
  · have eq : remaining = fuel := by omega
    rw [eq]
    exact Prod.Lex.right _ (progress zero)
  · exact Prod.Lex.left _ _ (by omega)

/-- Restore the canonical BEAM frames at a genuine suspended outcome. -/
theorem folded_suspension_to_canonical {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {foldSites : Point → Bool} {folded foldedWait raw : State World} {n : Nat} {trace : Trace}
    (pause : SuspendedTrace (LiftGuard.sourceStep runtime (LiftIndirect.foldClosureTails foldSites source))
      n folded trace foldedWait)
    (related : LiftTailSource.States source raw folded) :
    ∃ n events waiting, SuspendedTrace (LiftGuard.sourceStep runtime source) n raw events waiting ∧
      eraseRuntimeEvents events = eraseRuntimeEvents trace ∧ LiftTailSource.States source waiting foldedWait := by
  induction pause generalizing raw with
  | blocked last =>
    have aligned := LiftTailSource.match_folded_step (runtime := runtime) (selected := foldSites) related
    rw [last] at aligned
    obtain ⟨_, _, _, waiting, before, blocked, equal, ends⟩ := aligned
    obtain ⟨n, stopped⟩ := (SuspendedTrace.blocked blocked).prepend before
    exact ⟨n, _, waiting, stopped, equal, ends⟩
  | next first _ ih =>
    have aligned := LiftTailSource.match_folded_step (runtime := runtime) (selected := foldSites) related
    rw [first] at aligned
    obtain ⟨events, after, before, same, relation⟩ := aligned
    obtain ⟨_, _, waiting, stopped, visible, ends⟩ := ih relation
    obtain ⟨n, path⟩ := stopped.prepend before
    exact ⟨n, _, waiting, path, by simp only [eraseRuntimeEvents_append, same, visible], ends⟩

end BeamcProofs.Sim.EndToEnd
