/-
# Resumable refinement: one interface for every hop of the end-to-end chain

The end-to-end conclusion (`NativeRefines`) used to observe a process only up to its first
blocking `receive`, because each hop exported an entry-based contract (`ProgramPipelineSound`,
`LiftReverse.Coverage`, `TraceSelection`) that forgets how the states of its two sides relate
after a block. This file gives the shared interface every hop provides instead.

* **Scheduler resumption.** `resumeStep step` resumes a blocked run at once: a
  `.blocked trace next` step becomes `.next trace next`. `next` is the suspended state; stepping it
  again re-polls the runtime (`runtime.wait` with the updated world, `Spec/FullMachine.lean:290`),
  which is what the scheduler does when it resumes the process. A run of `resumeStep` therefore
  covers a process's whole life: wait, wake up on a message, continue.
* **Hops between deterministic semantics** (lift, optimizer stages, `lower_rt`): a
  `ResumableHop` is a `StutteringSimulation` (`Opt/FullPassSound/Stuttering.lean:38`: a state
  relation kept by `.next`, `.done` and `.blocked`→resume, with a stuttering rank) that holds at
  the two entry states and has a bounded rank. `StutteringSimulation.resume` turns it into a
  simulation of the resumed semantics; `ResumableHop.trans` composes hops (the relation of the
  composite is the relational composition), using `StutteringSimulation.thenBounded`. A hop also
  maps a stuck target state to a stuck source state (`stuckMatches`), so the resumed source safety
  `SafeFrom` transfers down the chain (`ResumableHop.safe`): the native hop may assume that the
  lowered program never gets stuck.
* **The native hop** (final bytes + runtime events → lowered program): a `NativeSimulation`, the
  same shape for a nondeterministic edge relation. A native process waiting for a message is a
  sequence of native edges that the resumed source matches with its re-polls.
* **Consequences.** `NativeSimulation.refines` derives every clause of `NativeRefines` for the
  resumed source from one native simulation plus native progress: finite prefixes, terminal
  results, and divergence (always an infinite run of the resumed source, so a process blocked
  forever is a source that re-polls forever with only scheduler yields).
  `NativeSimulation.thenHop` composes the native hop with a deterministic one, so the whole chain
  is one native simulation into the source.
-/
import BeamcProofs.Top.Pipeline
import BeamcProofs.Opt.FullPassSound.Shared.PassComposition

namespace BeamcProofs.Top

open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim
open BeamcProofs.Opt.FullPassSound (StepFn StutteringSimulation Segment InfiniteRun VisiblePrefix
  eraseRuntimeEvents eraseRuntimeEvents_append)

/-! ## Scheduler resumption -/

/-- Resume a blocked run at once: the scheduler steps the suspended state again. -/
def resumeStep {S : Type} (step : StepFn S) : StepFn S := fun s =>
  match step s with
  | .blocked trace next => .next trace next
  | other => other

theorem resumeStep_next {S : Type} {step : StepFn S} {s t : S} {trace : Trace}
    (h : step s = .next trace t) : resumeStep step s = .next trace t := by
  simp [resumeStep, h]

theorem resumeStep_blocked {S : Type} {step : StepFn S} {s t : S} {trace : Trace}
    (h : step s = .blocked trace t) : resumeStep step s = .next trace t := by
  simp [resumeStep, h]

theorem resumeStep_done {S : Type} {step : StepFn S} {s : S} {trace : Trace} {final : Final}
    (h : step s = .done trace final) : resumeStep step s = .done trace final := by
  simp [resumeStep, h]

theorem resumeStep_cases {S : Type} {step : StepFn S} {s : S} {result : TracedStep S}
    (h : resumeStep step s = result) :
    (∃ trace t, result = .next trace t ∧ (step s = .next trace t ∨ step s = .blocked trace t)) ∨
      (∃ trace final, result = .done trace final ∧ step s = .done trace final) ∨
      (result = .stuck ∧ step s = .stuck) := by
  unfold resumeStep at h
  cases hs : step s with
  | next trace t => rw [hs] at h; exact .inl ⟨trace, t, h.symm, .inl rfl⟩
  | blocked trace t => rw [hs] at h; exact .inl ⟨trace, t, h.symm, .inr rfl⟩
  | done trace final => rw [hs] at h; exact .inr (.inl ⟨trace, final, h.symm, rfl⟩)
  | stuck => rw [hs] at h; exact .inr (.inr ⟨h.symm, rfl⟩)

theorem _root_.BeamcProofs.Opt.FullPassSound.Segment.resume {S : Type} {step : StepFn S} {a b : S} {n : Nat} {trace : Trace}
    (segment : Segment step a n trace b) : Segment (resumeStep step) a n trace b := by
  induction segment with
  | nil => exact .nil _
  | cons first _ ih => exact .cons (resumeStep_next first) ih

/-- A simulation of the raw semantics is a simulation of the resumed semantics: a target block is
matched by source steps ending in a source block whose resumed state is related again. -/
def _root_.BeamcProofs.Opt.FullPassSound.StutteringSimulation.resume {S T : Type} {target : StepFn T} {source : StepFn S}
    (sim : StutteringSimulation target source) :
    StutteringSimulation (resumeStep target) (resumeStep source) where
  related := sim.related
  rank := sim.rank
  continuing := by
    intro t s related output t' executed
    rcases resumeStep_cases executed with ⟨trace, next, same, raw⟩ | ⟨_, _, same, _⟩ | ⟨same, _⟩
    · cases same
      rcases raw with raw | raw
      · obtain ⟨n, trace, s', segment, after, projected, drop⟩ := sim.continuing related raw
        exact ⟨n, trace, s', segment.resume, after, projected, drop⟩
      · obtain ⟨n, before, last, s', s'', segment, blocked, after, projected⟩ :=
          sim.suspended related raw
        refine ⟨n + 1, before ++ last, s'', ?_, after, projected, by omega⟩
        simpa using segment.resume.append (.cons (resumeStep_blocked blocked) (.nil s''))
    · cases same
    · cases same
  finished := by
    intro t s related output final executed
    rcases resumeStep_cases executed with ⟨_, _, same, _⟩ | ⟨trace, f, same, raw⟩ | ⟨same, _⟩
    · cases same
    · cases same
      obtain ⟨n, before, last, s', segment, done, projected⟩ := sim.finished related raw
      exact ⟨n, before, last, s', segment.resume, resumeStep_done done, projected⟩
    · cases same
  suspended := by
    intro t s _ output t' executed
    rcases resumeStep_cases executed with ⟨_, _, same, _⟩ | ⟨_, _, same, _⟩ | ⟨same, _⟩ <;> cases same

private theorem replay {M S : Type} {middle : StepFn M} {source : StepFn S}
    (simulation : StutteringSimulation middle source) {m m' : M} {s : S}
    {steps : Nat} {trace : Trace} (segment : Segment middle m steps trace m')
    (related : simulation.related m s) :
    ∃ n sourceTrace s', Segment source s n sourceTrace s' ∧
      simulation.related m' s' ∧ eraseRuntimeEvents sourceTrace = eraseRuntimeEvents trace ∧
      (n = 0 → simulation.rank m' s' ≤ simulation.rank m s) ∧
      (n = 0 → 0 < steps → simulation.rank m' s' < simulation.rank m s) := by
  induction segment generalizing s with
  | nil => exact ⟨0, [], s, .nil s, related, rfl, fun _ => Nat.le_refl _, by simp⟩
  | @cons start head mid length tail stop first rest ih =>
    obtain ⟨n, early, after, beforeSegment, next, earlyEvents, decreases⟩ :=
      simulation.continuing related first
    obtain ⟨k, late, finish, suffix, final, lateEvents, weak, _⟩ := ih next
    have projection : eraseRuntimeEvents (early ++ late) = eraseRuntimeEvents (head ++ tail) := by
      rw [eraseRuntimeEvents_append, eraseRuntimeEvents_append, earlyEvents, lateEvents]
    have rankDrops (zero : n + k = 0) : simulation.rank stop finish < simulation.rank start s :=
      Nat.lt_of_le_of_lt (weak (by omega)) (decreases (by omega))
    exact ⟨n + k, early ++ late, finish, beforeSegment.append suffix, final, projection,
      fun zero => Nat.le_of_lt (rankDrops zero), fun zero _ => rankDrops zero⟩

/-! ## Hops between deterministic semantics -/

/-- **The interface of a deterministic hop.** `target` refines `source` from the two entry
states, resumably: a stuttering simulation (kept by `.next`, `.done` and `.blocked`→resume) that
relates the entries and has a bounded rank (needed to compose hops). Every hop of the chain
except the native one provides an instance: lift (lifted program → BEAM source), each optimizer
stage, `lower_rt`. -/
structure ResumableHop {S T : Type} (target : StepFn T) (source : StepFn S)
    (targetStart : T) (sourceStart : S) where
  sim : StutteringSimulation target source
  bound : Nat
  bounded : ∀ t s, sim.rank t s ≤ bound
  initial : sim.related targetStart sourceStart
  /-- The target gets stuck only where the source does, so source safety transfers down the
  chain (`ResumableHop.safe`). -/
  stuckMatches : ∀ {t s}, sim.related t s → target t = .stuck →
    ∃ n trace s', Segment source s n trace s' ∧ source s' = .stuck

/-- Hops compose; the composite relates `t` and `s` when some intermediate state is related to
both. -/
noncomputable def ResumableHop.trans {S M T : Type} {target : StepFn T} {middle : StepFn M}
    {source : StepFn S} {targetStart : T} {middleStart : M} {sourceStart : S}
    (first : ResumableHop middle source middleStart sourceStart)
    (second : ResumableHop target middle targetStart middleStart) :
    ResumableHop target source targetStart sourceStart where
  sim := first.sim.thenBounded second.sim second.bound second.bounded
  bound := first.bound * (second.bound + 1) + second.bound
  bounded := StutteringSimulation.thenBounded_rank_bound first.sim second.sim first.bound second.bound
    first.bounded second.bounded
  initial := ⟨middleStart, second.initial, first.initial⟩
  stuckMatches := by
    intro t s related stuck
    obtain ⟨m, lastAt, firstAt⟩ := related
    obtain ⟨n, trace, m', segment, middleStuck⟩ := second.stuckMatches lastAt stuck
    obtain ⟨k, sourceTrace, s', replayed, firstAfter, _, _, _⟩ := replay first.sim segment firstAt
    obtain ⟨j, rest, s'', tail, sourceStuck⟩ := first.stuckMatches firstAfter middleStuck
    exact ⟨k + j, sourceTrace ++ rest, s'', replayed.append tail, sourceStuck⟩

/-- No state reachable from `start` in the resumed semantics gets stuck: the source has defined
behavior across every block and wake-up (the resumed form of `SourceSafe`). -/
def SafeFrom {S : Type} (step : StepFn S) (start : S) : Prop :=
  ∀ n trace s, Segment (resumeStep step) start n trace s → step s ≠ .stuck

/-- Safety transfers from the source to the target of a hop. -/
theorem ResumableHop.safe {S T : Type} {target : StepFn T} {source : StepFn S}
    {targetStart : T} {sourceStart : S} (hop : ResumableHop target source targetStart sourceStart)
    (safe : SafeFrom source sourceStart) : SafeFrom target targetStart := by
  intro n trace t segment stuck
  obtain ⟨k, sourceTrace, s, replayed, related, _, _, _⟩ := replay hop.sim.resume segment hop.initial
  obtain ⟨j, rest, s', tail, sourceStuck⟩ := hop.stuckMatches related stuck
  exact safe _ _ _ (replayed.append tail.resume) sourceStuck

/-! ## The native hop -/

/-- **The interface of the native hop.** Every native step from a related state (an instruction,
a reduction check, a runtime event, a step of waiting for a message) is matched by source steps
with the same language-level events, the rank dropping when the source does not move; every
native exit or return is matched by a source run ending in the same result. `source` is a
resumed semantics, so waiting is matched by re-polls. -/
structure NativeSimulation {St W : Type} (edge : EventState St W → Trace → EventState St W → Prop)
    (ends : EventState St W → Trace → Final → Prop) (source : StepFn (State W)) where
  related : EventState St W → State W → Prop
  rank : EventState St W → State W → Nat
  bound : Nat
  bounded : ∀ n s, rank n s ≤ bound
  continuing : ∀ {n s}, related n s → ∀ {output n'}, edge n output n' →
    ∃ k trace s', Segment source s k trace s' ∧ related n' s' ∧
      eraseRuntimeEvents trace = eraseRuntimeEvents output ∧ (k = 0 → rank n' s' < rank n s)
  finished : ∀ {n s}, related n s → ∀ {output final}, ends n output final →
    ∃ k before last s', Segment source s k before s' ∧ source s' = .done last final ∧
      eraseRuntimeEvents (before ++ last) = eraseRuntimeEvents output

section Compose

variable {St W : Type} {edge : EventState St W → Trace → EventState St W → Prop}
  {ends : EventState St W → Trace → Final → Prop} {middle source : StepFn (State W)}

private def pairScore (hop : StutteringSimulation middle source)
    (native : NativeSimulation edge ends middle) (n : EventState St W) (m : State W) (s : State W) : Nat :=
  hop.rank m s * (native.bound + 1) + native.rank n m

private noncomputable def leastScore (hop : StutteringSimulation middle source)
    (native : NativeSimulation edge ends middle) (n : EventState St W) (s : State W) : Nat := by
  classical
  exact if witness : ∃ r m, native.related n m ∧ hop.related m s ∧ pairScore hop native n m s = r
    then Classical.choose (BeamcProofs.Opt.FullPassSound.exists_least_nat witness) else 0

private theorem leastScore_at (hop : StutteringSimulation middle source)
    (native : NativeSimulation edge ends middle) {n : EventState St W} {s : State W}
    (related : ∃ m, native.related n m ∧ hop.related m s) :
    ∃ m, native.related n m ∧ hop.related m s ∧ pairScore hop native n m s = leastScore hop native n s := by
  classical
  obtain ⟨m, last, first⟩ := related
  have inhabited : ∃ r m, native.related n m ∧ hop.related m s ∧ pairScore hop native n m s = r :=
    ⟨_, m, last, first, rfl⟩
  rw [leastScore, dite_eq_left inhabited]
  exact (Classical.choose_spec (BeamcProofs.Opt.FullPassSound.exists_least_nat inhabited)).1

private theorem leastScore_le (hop : StutteringSimulation middle source)
    (native : NativeSimulation edge ends middle) {n : EventState St W} {m : State W} {s : State W}
    (last : native.related n m) (first : hop.related m s) :
    leastScore hop native n s ≤ pairScore hop native n m s := by
  classical
  have atScore : ∃ m', native.related n m' ∧ hop.related m' s ∧
      pairScore hop native n m' s = pairScore hop native n m s := ⟨m, last, first, rfl⟩
  rw [leastScore, dite_eq_left ⟨_, atScore⟩]
  exact (Classical.choose_spec (BeamcProofs.Opt.FullPassSound.exists_least_nat ⟨_, atScore⟩)).2 _ atScore

/-- **Composition with a deterministic hop.** A native simulation into `middle` followed by a
bounded stuttering simulation of `middle` by `source` is a native simulation into `source`; its
relation is the relational composition. -/
noncomputable def NativeSimulation.thenHop (native : NativeSimulation edge ends middle)
    (hop : StutteringSimulation middle source) (hopBound : Nat) (hopBounded : ∀ m s, hop.rank m s ≤ hopBound) :
    NativeSimulation edge ends source where
  related n s := ∃ m, native.related n m ∧ hop.related m s
  rank := leastScore hop native
  bound := hopBound * (native.bound + 1) + native.bound
  bounded := by
    intro n s
    classical
    by_cases related : ∃ m, native.related n m ∧ hop.related m s
    · obtain ⟨m, _, _, score⟩ := leastScore_at hop native related
      rw [← score]
      exact Nat.add_le_add (Nat.mul_le_mul_right _ (hopBounded m s)) (native.bounded n m)
    · unfold leastScore
      split
      · rename_i witness
        obtain ⟨_, m, last, first, _⟩ := witness
        exact absurd ⟨m, last, first⟩ related
      · exact Nat.zero_le _
  continuing := by
    intro n s related output n' executed
    obtain ⟨m, lastAt, firstAt, minimal⟩ := leastScore_at hop native related
    obtain ⟨j, middleTrace, m', segment, lastAfter, observed, lastDrop⟩ := native.continuing lastAt executed
    obtain ⟨k, trace, s', replayed, firstAfter, projected, weak, firstDrop⟩ := replay hop segment firstAt
    refine ⟨k, trace, s', replayed, ⟨m', lastAfter, firstAfter⟩, projected.trans observed, ?_⟩
    intro zero
    apply Nat.lt_of_le_of_lt (leastScore_le hop native lastAfter firstAfter)
    rw [← minimal]
    unfold pairScore
    cases segment with
    | nil =>
      have sameSource : s' = s := by
        cases replayed with
        | nil => rfl
        | cons _ _ => omega
      subst s'
      exact Nat.add_lt_add_left (lastDrop rfl) _
    | cons _ _ =>
      have decreases := firstDrop zero (by omega)
      have scaled := Nat.mul_le_mul_right (native.bound + 1) (Nat.succ_le_of_lt decreases)
      rw [Nat.succ_mul] at scaled
      have ceiling := native.bounded n' m'
      omega
  finished := by
    intro n s related output final executed
    obtain ⟨m, lastAt, firstAt⟩ := related
    obtain ⟨j, middleTrace, middleLast, m', segment, middleDone, observation⟩ :=
      native.finished lastAt executed
    obtain ⟨k, trace, s', replayed, firstAfter, projected, _, _⟩ := replay hop segment firstAt
    obtain ⟨k', suffix, last, halt, replayLast, finish, observed⟩ := hop.finished firstAfter middleDone
    refine ⟨k + k', trace ++ suffix, last, halt, replayed.append replayLast, finish, ?_⟩
    rw [List.append_assoc, eraseRuntimeEvents_append trace, projected, observed,
      ← eraseRuntimeEvents_append]
    exact observation

end Compose

/-! ## From the interface to the conclusion -/

section Refines

variable {St W : Type} {edge : EventState St W → Trace → EventState St W → Prop}
  {ends : EventState St W → Trace → Final → Prop} {source : StepFn (State W)}

theorem NativeSimulation.segment (sim : NativeSimulation edge ends source)
    {native : EventState St W} {start : State W} (related : sim.related native start)
    {trace : Trace} {reached : EventState St W} (path : EventPath edge native trace reached) :
    ∃ k sourceTrace s, Segment source start k sourceTrace s ∧
      eraseRuntimeEvents sourceTrace = eraseRuntimeEvents trace ∧ sim.related reached s := by
  induction path generalizing start with
  | refl => exact ⟨0, [], start, .nil start, rfl, related⟩
  | step first _ ih =>
    obtain ⟨k, early, s', segment, after, projected, _⟩ := sim.continuing related first
    obtain ⟨k', late, s'', rest, same, final⟩ := ih after
    exact ⟨k + k', early ++ late, s'', segment.append rest,
      by rw [eraseRuntimeEvents_append, eraseRuntimeEvents_append, projected, same], final⟩

/-- The run of `source` along a native infinite execution, as a deterministic step function on
the execution's index: what `StutteringSimulation.infinite` consumes. -/
private def indexSimulation (sim : NativeSimulation edge ends source)
    {states : Nat → EventState St W} {events : Nat → Trace}
    (run : ∀ n, edge (states n) (events n) (states (n + 1))) :
    StutteringSimulation (fun i => .next (events i) (i + 1)) source where
  related i s := sim.related (states i) s
  rank i s := sim.rank (states i) s
  continuing := by
    intro i s related output j executed
    obtain ⟨rfl, rfl⟩ := TracedStep.next.inj executed
    exact sim.continuing related (run i)
  finished := by
    intro i s _ output final executed
    cases executed
  suspended := by
    intro i s _ output j executed
    cases executed

/-- **The interface gives the conclusion.** A native simulation into a source semantics, related
at the entry, with native progress, gives every clause of `NativeRefines`; divergence always
lands in an infinite source run. -/
theorem NativeSimulation.refines (sim : NativeSimulation edge ends source)
    {abi : EventABI St W} (endsIsFinal : ∀ n trace final, EventFinal abi n trace final → ends n trace final)
    {native : EventState St W} {start : State W} (related : sim.related native start)
    (progress : ∀ trace reached, EventPath edge native trace reached →
      (∃ events next, edge reached events next) ∨ ∃ last final, EventFinal abi reached last final) :
    NativeRefines edge abi native source start where
  prefixes trace reached path := by
    obtain ⟨k, sourceTrace, s, segment, same, _⟩ := sim.segment related path
    refine ⟨k + 0, ?_⟩
    rw [segment.run 0]
    simp [TracedStep.run, same]
  terminal trace reached last final path ended := by
    obtain ⟨k, sourceTrace, s, segment, same, here⟩ := sim.segment related path
    obtain ⟨k', before, lastSource, s', rest, done, projected⟩ :=
      sim.finished here (endsIsFinal _ _ _ ended)
    refine ⟨k + k' + 1, sourceTrace ++ before ++ lastSource, ?_, ?_⟩
    · rw [(segment.append rest).run 1]
      simp [TracedStep.run, done]
    · simp only [eraseRuntimeEvents_append] at projected ⊢
      rw [same, List.append_assoc, projected]
  progress := progress
  diverges states events run := by
    let index := indexSimulation sim run.2
    have start' : index.related 0 start := by
      show sim.related (states 0) start
      rw [run.1]
      exact related
    obtain ⟨sourceStates, sourceEvents, sourceRun, same⟩ :=
      index.infinite start' (states := fun i => i) ⟨rfl, fun _ => rfl⟩
    exact .inl ⟨sourceStates, sourceEvents, sourceRun, same⟩

/-- **The whole chain.** A native simulation into the resumed lowered program, related at the
booted native state and the lowered entry, followed by a resumable hop from the lowered program
to the source (the composite of `lower_rt`, the optimizer stages and the lift, by
`ResumableHop.trans`), gives `NativeRefines` against the **resumed** source: the process is
covered across every block and wake-up, not only up to its first block. -/
theorem resumable_refines {middle source : StepFn (State W)}
    (native : NativeSimulation edge ends (resumeStep middle))
    {middleStart start : State W} (hop : ResumableHop middle source middleStart start)
    {abi : EventABI St W} (endsIsFinal : ∀ n trace final, EventFinal abi n trace final → ends n trace final)
    {nativeStart : EventState St W} (related : native.related nativeStart middleStart)
    (progress : ∀ trace reached, EventPath edge nativeStart trace reached →
      (∃ events next, edge reached events next) ∨ ∃ last final, EventFinal abi reached last final) :
    NativeRefines edge abi nativeStart (resumeStep source) start :=
  (native.thenHop hop.sim.resume hop.bound hop.bounded).refines endsIsFinal
    ⟨middleStart, related, hop.initial⟩ progress

end Refines

end BeamcProofs.Top
