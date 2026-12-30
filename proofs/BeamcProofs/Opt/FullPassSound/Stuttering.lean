import BeamcProofs.Opt.FullPassSound.Trace

namespace BeamcProofs.Opt.FullPassSound

open Spec

abbrev StepFn (S : Type) := S → TracedStep S

def InfiniteRun (step : StepFn S) (start : S) (states : Nat → S) (events : Nat → Trace) : Prop :=
  states 0 = start ∧ ∀ n, step (states n) = .next (events n) (states (n + 1))

/-- A segment records the observations of every continuing step. Terminal and
suspended steps can occur only after the segment ends. -/
inductive Segment (step : StepFn S) : S → Nat → Trace → S → Prop
  | nil (state : S) : Segment step state 0 [] state
  | cons (first : step start = .next head mid) (rest : Segment step mid n tail stop) :
      Segment step start (n + 1) (head ++ tail) stop

theorem Segment.append {step : StepFn S}
    (first : Segment step a n traceBefore b) (rest : Segment step b m suffix c) :
    Segment step a (n + m) (traceBefore ++ suffix) c := by
  induction first with
  | nil => simpa using rest
  | cons next _ ih =>
    simpa only [Nat.succ_add, List.append_assoc] using Segment.cons next (ih rest)

theorem Segment.run {step : StepFn S} (segment : Segment step a n trace b)
    (fuel : Nat) :
    TracedStep.run step (n + fuel) a =
      (trace ++ (TracedStep.run step fuel b).1, (TracedStep.run step fuel b).2) := by
  induction segment with
  | nil => simp
  | cons next _ ih =>
    simp only [Nat.succ_add, TracedStep.run, next, ih, List.append_assoc]

/-- Local obligations for a backwards simulation. The rank excludes an infinite
target execution taking only finitely many source steps. -/
structure StutteringSimulation (target : StepFn T) (source : StepFn S) where
  related : T → S → Prop
  rank : T → S → Nat
  continuing : ∀ {t s}, related t s → ∀ {output t'},
    target t = .next output t' →
    ∃ n trace s', Segment source s n trace s' ∧ related t' s' ∧
      eraseInternalEvents trace = eraseInternalEvents output ∧
      (n = 0 → rank t' s' < rank t s)
  finished : ∀ {t s}, related t s → ∀ {output final},
    target t = .done output final →
    ∃ n traceBefore last s', Segment source s n traceBefore s' ∧
      source s' = .done last final ∧
      eraseInternalEvents (traceBefore ++ last) = eraseInternalEvents output
  suspended : ∀ {t s}, related t s → ∀ {output t'},
    target t = .blocked output t' →
    ∃ n traceBefore last s' s'', Segment source s n traceBefore s' ∧
      source s' = .blocked last s'' ∧ related t' s'' ∧
      eraseInternalEvents (traceBefore ++ last) = eraseInternalEvents output

theorem StutteringSimulation.finite {target : StepFn T} {source : StepFn S}
    (sim : StutteringSimulation target source) {t s} (rel : sim.related t s) :
    ObservableTraceRefines
      (fun trace => ∃ fuel, (TracedStep.run target fuel t).1 = trace)
      (fun trace => ∃ fuel, (TracedStep.run source fuel s).1 = trace) := by
  rintro visible ⟨targetTrace, ⟨fuel, htarget⟩, projected⟩
  subst targetTrace
  subst visible
  induction fuel generalizing t s with
  | zero => exact ⟨[], ⟨0, rfl⟩, rfl⟩
  | succ fuel ih =>
    rw [TracedStep.run]
    cases hstep : target t with
    | stuck => exact ⟨[], ⟨0, rfl⟩, rfl⟩
    | done output final =>
      obtain ⟨n, traceBefore, last, s', segment, lastStep, projection⟩ := sim.finished rel hstep
      exact ⟨traceBefore ++ last, ⟨n + 1, by rw [segment.run 1, TracedStep.run, lastStep]⟩, projection⟩
    | blocked output t' =>
      obtain ⟨n, traceBefore, last, s', _, segment, lastStep, _, projection⟩ := sim.suspended rel hstep
      exact ⟨traceBefore ++ last, ⟨n + 1, by rw [segment.run 1, TracedStep.run, lastStep]⟩, projection⟩
    | next output t' =>
      obtain ⟨n, trace, s', segment, relation, projection, _⟩ := sim.continuing rel hstep
      obtain ⟨tail, ⟨k, run⟩, projectedTail⟩ := ih relation
      refine ⟨trace ++ tail, ⟨n + k, ?_⟩, ?_⟩
      · rw [segment.run]
        simp only [run]
      · simp only [eraseInternalEvents_append, projection, projectedTail]


def accumulated (events : Nat → Trace) : Nat → Trace
  | 0 => []
  | n + 1 => accumulated events n ++ events n

private theorem accumulated_succ (events : Nat → Trace) (n : Nat) :
    accumulated events (n + 1) = events 0 ++ accumulated (events ∘ Nat.succ) n := by
  induction n with
  | zero => simp [accumulated]
  | succ n ih => simp only [accumulated, Function.comp_apply, ← List.append_assoc, ← ih]

/-- A finite visible prefix may end within a step's event list. -/
def VisiblePrefix (events : Nat → Trace) (visible : Trace) : Prop :=
  ∃ n suffix, eraseInternalEvents (accumulated events n) = visible ++ suffix

private theorem accumulated_extends (events : Nat → Trace) {m n : Nat} (h : m ≤ n) :
    ∃ suffix, eraseInternalEvents (accumulated events n) =
      eraseInternalEvents (accumulated events m) ++ suffix := by
  induction n with
  | zero =>
    have hm : m = 0 := by omega
    exact ⟨[], by simp [hm]⟩
  | succ n ih =>
    by_cases hm : m ≤ n
    · obtain ⟨extra, extend⟩ := ih hm
      refine ⟨extra ++ eraseInternalEvents (events n), ?_⟩
      simp only [accumulated, eraseInternalEvents_append, extend, List.append_assoc]
    · have hm' : m = n + 1 := by omega
      exact ⟨[], by simp [hm']⟩

private def nextState (step : StepFn S) (state : S) : S :=
  match step state with
  | .next _ next => next
  | _ => state

private def stateAt (step : StepFn S) (start : S) : Nat → S
  | 0 => start
  | n + 1 => nextState step (stateAt step start n)

private theorem stateAt_succ (step : StepFn S) (start : S) (n : Nat) :
    stateAt step start (n + 1) = stateAt step (nextState step start) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change nextState step (stateAt step start (n + 1)) =
      nextState step (stateAt step (nextState step start) n)
    rw [ih]

private def eventsAt (step : StepFn S) (start : S) (n : Nat) : Trace :=
  match step (stateAt step start n) with
  | .next events _ => events
  | _ => []

private theorem Segment.nonterminal {step : StepFn S} (path : Segment step start n events stop)
    {i : Nat} (inside : i < n) :
    step (stateAt step start i) =
      .next (eventsAt step start i) (stateAt step start (i + 1)) := by
  induction path generalizing i with
  | nil => omega
  | @cons start head mid length tail stop first rest ih =>
    cases i with
    | zero => simp [stateAt, nextState, eventsAt, first]
    | succ i =>
      have shift (j : Nat) : stateAt step start (j + 1) = stateAt step mid j := by
        rw [stateAt_succ]
        simp only [nextState, first]
      have shiftEvents : eventsAt step start (i + 1) = eventsAt step mid i := by
        simp only [eventsAt, shift i]
      rw [shiftEvents, shift i, shift (i + 1)]
      exact ih (by omega)

private theorem Segment.accumulated_eq {step : StepFn S}
    (path : Segment step start n events stop) : accumulated (eventsAt step start) n = events := by
  induction path with
  | nil => rfl
  | @cons start head mid n tail stop first rest ih =>
    have shift : eventsAt step start ∘ Nat.succ = eventsAt step mid := by
      funext i
      simp [eventsAt, stateAt_succ, nextState, first]
    rw [accumulated_succ, shift, ih]
    simp [eventsAt, stateAt, first]

private structure MatchedStep {target : StepFn T} {source : StepFn S}
    (sim : StutteringSimulation target source) (t : T) (s : S) (output : Trace) (t' : T) where
  count : Nat
  trace : Trace
  finish : S
  path : Segment source s count trace finish
  related : sim.related t' finish
  projected : eraseInternalEvents trace = eraseInternalEvents output
  progress : count = 0 → sim.rank t' finish < sim.rank t s

private noncomputable def chooseStep {target : StepFn T} {source : StepFn S}
    (sim : StutteringSimulation target source) {t s output t'}
    (rel : sim.related t s) (next : target t = .next output t') :
    MatchedStep sim t s output t' :=
  Classical.choice (by
    obtain ⟨n, trace, s', path, related, observed, progress⟩ := sim.continuing rel next
    exact ⟨⟨n, trace, s', path, related, observed, progress⟩⟩)

private structure Checkpoint {target : StepFn T} {source : StepFn S}
    (sim : StutteringSimulation target source) (start : S) (state : T) (visible : Trace) where
  count : Nat
  trace : Trace
  finish : S
  path : Segment source start count trace finish
  related : sim.related state finish
  projected : eraseInternalEvents trace = visible

private noncomputable def replay {target : StepFn T} {source : StepFn S}
    (sim : StutteringSimulation target source) {t s states events}
    (infinite : InfiniteRun target t states events) (rel : sim.related t s) :
    (n : Nat) → Checkpoint sim s (states n) (eraseInternalEvents (accumulated events n))
  | 0 => ⟨0, [], s, .nil s, infinite.1.symm ▸ rel, rfl⟩
  | n + 1 =>
    let prior := replay sim infinite rel n
    let step := chooseStep sim prior.related (infinite.2 n)
    ⟨prior.count + step.count, prior.trace ++ step.trace, step.finish,
      prior.path.append step.path, step.related, by
        rw [eraseInternalEvents_append, prior.projected, step.projected,
          accumulated, eraseInternalEvents_append]⟩

private theorem replay_progress {target : StepFn T} {source : StepFn S}
    (sim : StutteringSimulation target source) {t s states events}
    (infinite : InfiniteRun target t states events) (rel : sim.related t s) (n : Nat) :
    let prior := replay sim infinite rel n
    let after := replay sim infinite rel (n + 1)
    prior.count < after.count ∨
      prior.count = after.count ∧ sim.rank (states (n + 1)) after.finish <
        sim.rank (states n) prior.finish := by
  let prior := replay sim infinite rel n
  let step := chooseStep sim prior.related (infinite.2 n)
  change prior.count < prior.count + step.count ∨
    prior.count = prior.count + step.count ∧
      sim.rank (states (n + 1)) step.finish < sim.rank (states n) prior.finish
  by_cases zero : step.count = 0
  · exact .inr ⟨by omega, step.progress zero⟩
  · exact .inl (by omega)

private theorem unbounded_clock (count rank : Nat → Nat)
    (progress : ∀ n, count n < count (n + 1) ∨
      count n = count (n + 1) ∧ rank (n + 1) < rank n) :
    ∀ limit, ∃ n, limit < count n := by
  intro limit
  by_cases found : ∃ n, limit < count n
  · exact found
  exfalso
  have hlimit (n : Nat) : count n ≤ limit := Nat.le_of_not_gt (fun h => found ⟨n, h⟩)
  let measure n := (limit - count n, rank n)
  let order : (Nat × Nat) → (Nat × Nat) → Prop := Prod.Lex Nat.lt Nat.lt
  have decreasing (n : Nat) : order (measure (n + 1)) (measure n) := by
    obtain h | ⟨equal, lowerRank⟩ := progress n
    · refine Prod.Lex.left _ _ ?_
      change limit - count (n + 1) < limit - count n
      have := hlimit (n + 1)
      omega
    · have other : limit - count (n + 1) = limit - count n := by rw [equal]
      change Prod.Lex Nat.lt Nat.lt (limit - count (n + 1), rank (n + 1))
        (limit - count n, rank n)
      rw [other]
      exact Prod.Lex.right _ lowerRank
  have wf : WellFounded order := (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf
  have impossible (value) : ∀ n, measure n ≠ value := by
    induction value using wf.induction with
    | h value ih =>
      intro n equal
      have smaller : order (measure (n + 1)) value := equal ▸ decreasing n
      exact ih _ smaller (n + 1) rfl
  exact impossible (measure 0) 0 rfl

/-- Every infinite target execution has an infinite source execution with the
same set of finite language-visible prefixes. This includes silent divergence. -/
theorem StutteringSimulation.infinite {target : StepFn T} {source : StepFn S}
    (sim : StutteringSimulation target source) {t s states events} (rel : sim.related t s)
    (infinite : InfiniteRun target t states events) :
    ∃ sourceStates sourceEvents, InfiniteRun source s sourceStates sourceEvents ∧
      ∀ visible, VisiblePrefix sourceEvents visible ↔ VisiblePrefix events visible := by
  let checkpoints := replay sim infinite rel
  let count n := (checkpoints n).count
  have unbounded := unbounded_clock count (fun n => sim.rank (states n) (checkpoints n).finish)
    (replay_progress sim infinite rel)
  refine ⟨stateAt source s, eventsAt source s, ⟨rfl, ?_⟩, ?_⟩
  · intro i
    obtain ⟨n, inside⟩ := unbounded i
    exact (checkpoints n).path.nonterminal inside
  · have equal (n : Nat) :
        eraseInternalEvents (accumulated (eventsAt source s) (count n)) =
          eraseInternalEvents (accumulated events n) :=
      (congrArg eraseInternalEvents (checkpoints n).path.accumulated_eq).trans
        (checkpoints n).projected
    intro visible
    constructor
    · rintro ⟨i, suffix, hp⟩
      obtain ⟨n, hn⟩ := unbounded i
      obtain ⟨extra, he⟩ := accumulated_extends (eventsAt source s) (Nat.le_of_lt hn)
      exact ⟨n, suffix ++ extra, by rw [← equal, he, hp, List.append_assoc]⟩
    · rintro ⟨n, suffix, hp⟩
      exact ⟨count n, suffix, (equal n).trans hp⟩

end BeamcProofs.Opt.FullPassSound
