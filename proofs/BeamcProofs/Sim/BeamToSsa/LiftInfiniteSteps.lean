import BeamcProofs.Opt.Extracted.ProgramSimulation
import BeamcProofs.Opt.FullPassSound.Stuttering

namespace BeamcProofs.Sim.BeamToSsa.LiftInfiniteSteps

open Spec FullMachine
open BeamcProofs.Opt.Extracted.ProgramSimulation (Steps)
open BeamcProofs.Opt.FullPassSound

theorem segment {step : State World → TracedStep (State World)}
    (path : Steps step s events t) : ∃ n, Segment step s n events t := by
  induction path with
  | refl => exact ⟨0, .nil _⟩
  | next first _ ih =>
    obtain ⟨n, rest⟩ := ih
    exact ⟨n + 1, .cons first rest⟩

theorem segment_steps {step : State World → TracedStep (State World)}
    (path : Segment step s n events t) : Steps step s events t := by
  induction path with
  | nil => exact .refl _
  | cons first _ ih => exact .next first ih

theorem visible_prefix_congr {left right : Nat → Trace}
    (same : ∀ n, eraseRuntimeEvents (left n) = eraseRuntimeEvents (right n)) (visible : Trace) :
    VisiblePrefix left visible ↔ VisiblePrefix right visible := by
  have aligned (n : Nat) : eraseRuntimeEvents (accumulated left n) =
      eraseRuntimeEvents (accumulated right n) := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [accumulated, eraseRuntimeEvents_append, ih, same n]
  constructor
  · rintro ⟨n, tail, read⟩
    exact ⟨n, tail, (aligned n).symm.trans read⟩
  · rintro ⟨n, tail, read⟩
    exact ⟨n, tail, (aligned n).trans read⟩

private theorem accumulated_suffix (events : Nat → Trace) {start finish : Nat}
    (inside : start ≤ finish) :
    ∃ tail, accumulated events finish = accumulated events start ++ tail := by
  induction finish with
  | zero =>
    have equal : start = 0 := by omega
    subst start
    exact ⟨[], rfl⟩
  | succ finish ih =>
    by_cases equal : start = finish + 1
    · subst start
      exact ⟨[], (List.append_nil _).symm⟩
    · have bound : start ≤ finish := by omega
      obtain ⟨tail, same⟩ := ih bound
      exact ⟨tail ++ events finish, by rw [accumulated, same, List.append_assoc]⟩

/-- Coherent cuts may group arbitrarily many concrete native steps.
Strictly increasing cuts preserve all prefixes, including cuts inside a group. -/
theorem visible_prefix_at_cuts {events grouped : Nat → Trace} {cut : Nat → Nat}
    (zero : cut 0 = 0) (progress : ∀ n, cut n < cut (n + 1))
    (partition : ∀ n, accumulated events (cut (n + 1)) =
      accumulated events (cut n) ++ grouped n) (visible : Trace) :
    VisiblePrefix grouped visible ↔ VisiblePrefix events visible := by
  have aligned (n : Nat) : accumulated grouped n = accumulated events (cut n) := by
    induction n with
    | zero => simp only [zero, accumulated]
    | succ n ih => rw [accumulated, ih, partition n]
  constructor
  · rintro ⟨n, tail, seen⟩
    exact ⟨cut n, tail, (congrArg eraseRuntimeEvents (aligned n)).symm.trans seen⟩
  · rintro ⟨n, tail, seen⟩
    have beyond (i : Nat) : i ≤ cut i := by
      induction i with
      | zero => exact Nat.zero_le _
      | succ i ih => have advances := progress i; omega
    obtain ⟨extra, extended⟩ := accumulated_suffix events (beyond n)
    exact ⟨n, tail ++ eraseRuntimeEvents extra, by
      rw [aligned, extended, eraseRuntimeEvents_append, seen, List.append_assoc]⟩

def RunsForever (step : StepFn S) (s : S) : Prop :=
  ∃ states events, InfiniteRun step s states events

theorem RunsForever.next {step : StepFn S} {s : S} (run : RunsForever step s) :
    ∃ events t, step s = .next events t := by
  obtain ⟨states, events, initial, next⟩ := run
  exact ⟨events 0, states 1, initial ▸ next 0⟩

theorem RunsForever.after {step : StepFn S} {s t : S} {events : Trace}
    (run : RunsForever step s) (first : step s = .next events t) : RunsForever step t := by
  obtain ⟨states, emitted, initial, next⟩ := run
  have same := next 0
  rw [initial, first] at same
  refine ⟨fun n => states (n + 1), fun n => emitted (n + 1), ?_, fun n => next (n + 1)⟩
  exact (TracedStep.next.inj same).2.symm

theorem RunsForever.after_segment {step : StepFn S} {s t : S} {n : Nat} {events : Trace}
    (run : RunsForever step s) (path : Segment step s n events t) : RunsForever step t := by
  induction path with
  | nil => exact run
  | cons first _ ih => exact ih (run.after first)

theorem deterministic {step : StepFn S} {s : S} {left right : Nat → S}
    {leftEvents rightEvents : Nat → Trace}
    (a : InfiniteRun step s left leftEvents) (b : InfiniteRun step s right rightEvents) :
    leftEvents = rightEvents := by
  have aligned (n : Nat) : left n = right n := by
    induction n with
    | zero => exact a.1.trans b.1.symm
    | succ n ih =>
      have second : step (left n) = .next (rightEvents n) (right (n + 1)) := by rw [ih]; exact b.2 n
      obtain ⟨_, same⟩ := TracedStep.next.inj ((a.2 n).symm.trans second)
      exact same
  funext n
  exact (TracedStep.next.inj ((a.2 n).symm.trans (by rw [aligned n]; exact b.2 n))).1

private noncomputable def chooseNext {step : StepFn S} {ready : S → Prop}
    (next : ∀ s, ready s → ∃ events t, step s = .next events t ∧ ready t)
    (s : {s // ready s}) : {row : Trace × {s // ready s} // step s.1 = .next row.1 row.2.1} :=
  Classical.choice (by
    obtain ⟨events, t, takes, live⟩ := next s.1 s.2
    exact ⟨⟨(events, ⟨t, live⟩), takes⟩⟩)

theorem of_progress {step : StepFn S} {ready : S → Prop} {s : S}
    (initial : ready s)
    (next : ∀ s, ready s → ∃ events t, step s = .next events t ∧ ready t) : RunsForever step s := by
  let build : Nat → {s // ready s} := Nat.rec ⟨s, initial⟩ (fun _ prev => (chooseNext next prev).1.2)
  exact ⟨fun n => (build n).1, fun n => (chooseNext next (build n)).1.1,
    rfl, fun n => (chooseNext next (build n)).2⟩

end BeamcProofs.Sim.BeamToSsa.LiftInfiniteSteps
