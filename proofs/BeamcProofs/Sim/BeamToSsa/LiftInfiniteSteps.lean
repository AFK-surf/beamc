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
    (same : ∀ n, eraseInternalEvents (left n) = eraseInternalEvents (right n)) (visible : Trace) :
    VisiblePrefix left visible ↔ VisiblePrefix right visible := by
  have aligned (n : Nat) : eraseInternalEvents (accumulated left n) =
      eraseInternalEvents (accumulated right n) := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [accumulated, eraseInternalEvents_append, ih, same n]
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
    exact ⟨cut n, tail, (congrArg eraseInternalEvents (aligned n)).symm.trans seen⟩
  · rintro ⟨n, tail, seen⟩
    have beyond (i : Nat) : i ≤ cut i := by
      induction i with
      | zero => exact Nat.zero_le _
      | succ i ih => have advances := progress i; omega
    obtain ⟨extra, extended⟩ := accumulated_suffix events (beyond n)
    exact ⟨n, tail ++ eraseInternalEvents extra, by
      rw [aligned, extended, eraseInternalEvents_append, seen, List.append_assoc]⟩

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

private theorem accumulated_shift (events : Nat → Trace) (n : Nat) :
    accumulated events (n + 1) = events 0 ++ accumulated (fun i => events (i + 1)) n := by
  induction n with
  | zero => simp [accumulated]
  | succ n ih =>
    change accumulated events (n + 1) ++ events (n + 1) =
      events 0 ++ (accumulated (fun i => events (i + 1)) n ++ events (n + 1))
    rw [ih, List.append_assoc]

private theorem visible_prefix_shift {events : Nat → Trace}
    (quiet : eraseInternalEvents (events 0) = []) (visible : Trace) :
    VisiblePrefix events visible ↔ VisiblePrefix (fun i => events (i + 1)) visible := by
  constructor
  · rintro ⟨n, suffix, seen⟩
    cases n with
    | zero => exact ⟨0, suffix, seen⟩
    | succ n =>
      exact ⟨n, suffix, by simpa only [accumulated_shift, eraseInternalEvents_append,
        quiet, List.nil_append] using seen⟩
  · rintro ⟨n, suffix, seen⟩
    exact ⟨n + 1, suffix, by
      rw [accumulated_shift, eraseInternalEvents_append, quiet, List.nil_append, seen]⟩

theorem silent_segment_observations {step : StepFn S} {start stop : S} {n : Nat}
    {events : Trace} (segment : Segment step start n events stop)
    (quiet : eraseInternalEvents events = []) :
    ObservableTraceRefines (fun tr => ∃ fuel, (TracedStep.run step fuel start).1 = tr)
        (fun tr => ∃ fuel, (TracedStep.run step fuel stop).1 = tr) ∧
      ObservableTraceRefines (fun tr => ∃ fuel, (TracedStep.run step fuel stop).1 = tr)
        (fun tr => ∃ fuel, (TracedStep.run step fuel start).1 = tr) := by
  constructor
  · induction segment with
    | nil => exact fun _ seen => seen
    | @cons start head mid n tail stop first rest ih =>
      have headQuiet : eraseInternalEvents head = [] := by
        have := quiet
        rw [eraseInternalEvents_append, List.append_eq_nil_iff] at this
        exact this.1
      have tailQuiet : eraseInternalEvents tail = [] := by
        have := quiet
        rw [eraseInternalEvents_append, List.append_eq_nil_iff] at this
        exact this.2
      rintro visible ⟨_, ⟨fuel, rfl⟩, seen⟩
      cases fuel with
      | zero => exact ⟨[], ⟨0, rfl⟩, seen⟩
      | succ fuel =>
        refine ih tailQuiet visible ⟨_, ⟨fuel, rfl⟩, ?_⟩
        simpa only [TracedStep.run, first, eraseInternalEvents_append, headQuiet,
          List.nil_append] using seen
  · rintro visible ⟨_, ⟨fuel, rfl⟩, seen⟩
    refine ⟨_, ⟨n + fuel, rfl⟩, ?_⟩
    rw [segment.run, eraseInternalEvents_append, quiet, List.nil_append, seen]

theorem infinite_after_silent {step : StepFn S} {start stop : S} {n : Nat}
    {trace : Trace} (segment : Segment step start n trace stop) (quiet : eraseInternalEvents trace = [])
    {states events} (run : InfiniteRun step start states events) :
    ∃ after output, InfiniteRun step stop after output ∧
      ∀ visible, VisiblePrefix events visible ↔ VisiblePrefix output visible := by
  induction segment generalizing states events with
  | nil => exact ⟨states, events, run, fun _ => Iff.rfl⟩
  | @cons start head mid n tail stop first rest ih =>
    rw [eraseInternalEvents_append, List.append_eq_nil_iff] at quiet
    have decoded := run.2 0
    rw [run.1, first] at decoded
    obtain ⟨headEq, midEq⟩ := TracedStep.next.inj decoded
    have suffix : InfiniteRun step mid (fun i => states (i + 1)) (fun i => events (i + 1)) :=
      ⟨midEq.symm, fun i => run.2 (i + 1)⟩
    obtain ⟨after, output, infinite, prefixes⟩ := ih quiet.2 suffix
    exact ⟨after, output, infinite, fun visible =>
      (visible_prefix_shift (headEq ▸ quiet.1) visible).trans (prefixes visible)⟩

theorem infinite_prepend_silent {step : StepFn S} {start stop : S} {n : Nat}
    {trace : Trace} (segment : Segment step start n trace stop) (quiet : eraseInternalEvents trace = [])
    {states events} (run : InfiniteRun step stop states events) :
    ∃ before output, InfiniteRun step start before output ∧
      ∀ visible, VisiblePrefix output visible ↔ VisiblePrefix events visible := by
  induction segment with
  | nil => exact ⟨states, events, run, fun _ => Iff.rfl⟩
  | @cons start head mid n tail stop first rest ih =>
    rw [eraseInternalEvents_append, List.append_eq_nil_iff] at quiet
    obtain ⟨after, next, infinite, prefixes⟩ := ih quiet.2 run
    let before : Nat → S
      | 0 => start
      | i + 1 => after i
    let output : Nat → Trace
      | 0 => head
      | i + 1 => next i
    refine ⟨before, output, ⟨rfl, ?_⟩, fun visible =>
      (visible_prefix_shift (events := output) quiet.1 visible).trans (prefixes visible)⟩
    intro i
    cases i with
    | zero => simpa only [before, output, infinite.1] using first
    | succ i => exact infinite.2 i

end BeamcProofs.Sim.BeamToSsa.LiftInfiniteSteps
