/-
# Resumable refinement: one interface for every hop of the end-to-end chain

**The authoritative conclusion is the resumed one.** Since this interface, the top-level
theorems (`compile_program_sound_x86_64` / `_aarch64`) state `NativeRefines` against
`resumeStep` of the source under the resumed safety premise `SafeFrom`, proved by
`resumable_refines_safe`. The earlier statement (raw source, `SourceSafe` up to the first block,
`DivergeMatch` with a blocking branch) is neither implied by nor implies this one: its blocking
branch forbids native events after the source blocks, while here the source can be woken up.

The end-to-end conclusion (`NativeRefines`) used to observe a process only up to its first
blocking `receive`, because each hop exported an entry-based contract (`ProgramPipelineSound`,
`LiftReverse.Coverage`, `TraceSelection`) that forgets how the states of its two sides relate
after a block. This file gives the shared interface every hop provides instead.

* **Scheduler resumption.** `resumeStep step` resumes a blocked run at once: a
  `.blocked trace next` step becomes `.next trace next`. `next` is the suspended state; stepping it
  again re-polls the runtime (`runtime.wait` with the updated world, `Spec/FullMachine.lean:290`),
  which is what the scheduler does when it resumes the process. A run of `resumeStep` therefore
  covers a process's whole life: wait, wake up on a message, continue.
* **One shape for every hop: `RankedSimulation`.** A state relation such that every target step
  (`edge`) is matched by source steps with the same language-level events, the rank dropping in a
  well-founded order when the source does not move, and every target end by a source run ending
  the same way. The rank is well-founded, not bounded: loops inside one SSA step run a
  data-dependent number of times.
* **Hops between deterministic semantics** (lift, optimizer stages, `lower_rt`): a
  `ResumableHop` is a ranked simulation of the resumed target by the resumed source that relates
  the two entry states (`ResumableHop.ofStuttering` builds one from a `Nat`-ranked
  `StutteringSimulation` of the raw semantics, `Opt/FullPassSound/Stuttering.lean:38`);
  `ResumableHop.trans` composes hops (relational composition, lexicographic rank). A hop also
  maps a stuck target state to a stuck source state (`stuckMatches`), so the resumed source safety
  `SafeFrom` transfers down the chain (`ResumableHop.safe`). Hops are owed only from safe sources
  (`SafeHop`): where BEAM behavior is undefined the target may do anything.
* **The native hop** (final bytes + runtime events → lowered program): a `NativeSimulation`, the
  same shape for the nondeterministic native edge relation. A native process waiting for a
  message is a sequence of native edges that the resumed source matches with its re-polls.
* **Consequences.** `RankedSimulation.refines` derives every clause of `NativeRefines` for the
  resumed source from one native simulation plus native progress: finite prefixes, terminal
  results, and divergence (always an infinite run of the resumed source, so a process blocked
  forever is a source that re-polls forever with only scheduler yields).
  `RankedSimulation.thenHop` composes the native hop with a deterministic one, so the whole chain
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

/-- No state reachable from `start` in the resumed semantics gets stuck: the source has defined
behavior across every block and wake-up (the resumed form of `SourceSafe`). -/
def SafeFrom {S : Type} (step : StepFn S) (start : S) : Prop :=
  ∀ n trace s, Segment (resumeStep step) start n trace s → step s ≠ .stuck

/-! ## Ranked simulations: the one shape of every hop -/

/-- The edges of a deterministic step function. -/
abbrev stepEdge {S : Type} (step : StepFn S) : S → Trace → S → Prop :=
  fun s output s' => step s = .next output s'

/-- The ends of a deterministic step function. -/
abbrev stepEnds {S : Type} (step : StepFn S) : S → Trace → Final → Prop :=
  fun s output final => step s = .done output final

/-- **The shared interface.** Every step of the target (`edge`, possibly nondeterministic) from a
related state is matched by source steps with the same language-level events, the rank dropping
when the source does not move; every end of the target (`ends`) is matched by a source run ending
in the same result.

**The rank is well-founded, not bounded.** Generated code has loops inside one SSA step
(V2's scan of the OTP stdlib: 422 of 11,795 functions, e.g. the flatmap key search and whole
tuple copies) whose iteration count is data, and an SSA rewrite can do the same; no constant
bounds the target steps between two source steps. So the rank lives in any type with a strict,
transitive, total, well-founded order (`Rank`, `lt`): a hop can take the lexicographic order on
(remaining loop iterations, remaining ops), or `Nat` (`RankedSimulation.ofStuttering`). -/
structure RankedSimulation {T S : Type} (edge : T → Trace → T → Prop)
    (ends : T → Trace → Final → Prop) (source : StepFn S) where
  related : T → S → Prop
  Rank : Type
  lt : Rank → Rank → Prop
  wf : WellFounded lt
  trans : ∀ {a b c}, lt a b → lt b c → lt a c
  total : ∀ a b, lt a b ∨ a = b ∨ lt b a
  rank : T → S → Rank
  continuing : ∀ {t s}, related t s → ∀ {output t'}, edge t output t' →
    ∃ k trace s', Segment source s k trace s' ∧ related t' s' ∧
      eraseRuntimeEvents trace = eraseRuntimeEvents output ∧ (k = 0 → lt (rank t' s') (rank t s))
  finished : ∀ {t s}, related t s → ∀ {output final}, ends t output final →
    ∃ k before last s', Segment source s k before s' ∧ source s' = .done last final ∧
      eraseRuntimeEvents (before ++ last) = eraseRuntimeEvents output

/-- A well-founded relation has a minimal element in every inhabited predicate. -/
theorem exists_minimal {α : Type} {lt : α → α → Prop} (wf : WellFounded lt) {holds : α → Prop}
    {a : α} (start : holds a) : ∃ x, holds x ∧ ∀ y, holds y → ¬ lt y x := by
  classical
  refine wf.induction (C := fun a => holds a → ∃ x, holds x ∧ ∀ y, holds y → ¬ lt y x) a ?_ start
  intro a ih here
  by_cases below : ∃ y, holds y ∧ lt y a
  · obtain ⟨y, valid, lower⟩ := below
    exact ih y lower valid
  · exact ⟨a, here, fun y valid lower => below ⟨y, valid, lower⟩⟩

/-- A `Nat`-ranked stuttering simulation of the raw semantics (`Opt/FullPassSound/Stuttering.lean`,
what the optimizer and `lower_rt` proofs produce) is a ranked simulation of the resumed semantics. -/
def RankedSimulation.ofStuttering {S T : Type} {target : StepFn T} {source : StepFn S}
    (sim : StutteringSimulation target source) :
    RankedSimulation (stepEdge (resumeStep target)) (stepEnds (resumeStep target)) (resumeStep source) where
  related := sim.related
  Rank := Nat
  lt := (· < ·)
  wf := Nat.lt_wfRel.wf
  trans := Nat.lt_trans
  total := Nat.lt_trichotomy
  rank := sim.rank
  continuing := by
    intro t s related output t' executed
    exact sim.resume.continuing related executed
  finished := by
    intro t s related output final executed
    exact sim.resume.finished related executed

/-- Replaying a deterministic run of the target through a simulation. -/
private theorem replay {M S : Type} {middle : StepFn M} {source : StepFn S}
    {ends : M → Trace → Final → Prop}
    (hop : RankedSimulation (stepEdge middle) ends source) {m m' : M} {s : S}
    {steps : Nat} {trace : Trace} (segment : Segment middle m steps trace m')
    (related : hop.related m s) :
    ∃ n sourceTrace s', Segment source s n sourceTrace s' ∧
      hop.related m' s' ∧ eraseRuntimeEvents sourceTrace = eraseRuntimeEvents trace ∧
      (n = 0 → hop.rank m' s' = hop.rank m s ∨ hop.lt (hop.rank m' s') (hop.rank m s)) ∧
      (n = 0 → 0 < steps → hop.lt (hop.rank m' s') (hop.rank m s)) := by
  induction segment generalizing s with
  | nil => exact ⟨0, [], s, .nil s, related, rfl, fun _ => .inl rfl, by simp⟩
  | @cons start head mid length tail stop first rest ih =>
    obtain ⟨n, early, after, beforeSegment, next, earlyEvents, decreases⟩ :=
      hop.continuing related first
    obtain ⟨k, late, finish, suffix, final, lateEvents, weak, _⟩ := ih next
    have projection : eraseRuntimeEvents (early ++ late) = eraseRuntimeEvents (head ++ tail) := by
      rw [eraseRuntimeEvents_append, eraseRuntimeEvents_append, earlyEvents, lateEvents]
    have rankDrops (zero : n + k = 0) : hop.lt (hop.rank stop finish) (hop.rank start s) := by
      have firstDrop := decreases (by omega)
      rcases weak (by omega) with same | lower
      · rw [same]
        exact firstDrop
      · exact hop.trans lower firstDrop
    exact ⟨n + k, early ++ late, finish, beforeSegment.append suffix, final, projection,
      fun zero => .inr (rankDrops zero), fun zero _ => rankDrops zero⟩

section Compose

variable {T M S : Type} {edge : T → Trace → T → Prop} {ends : T → Trace → Final → Prop}
  {middle : StepFn M} {source : StepFn S}

/-- The composite's order: lexicographic on (hop rank, outer rank). -/
private def lexLt (hop : RankedSimulation (stepEdge middle) (stepEnds middle) source)
    (outer : RankedSimulation edge ends middle) : hop.Rank × outer.Rank → hop.Rank × outer.Rank → Prop :=
  Prod.Lex hop.lt outer.lt

variable (hop : RankedSimulation (stepEdge middle) (stepEnds middle) source)
  (outer : RankedSimulation edge ends middle)

private theorem lexLt_iff {p q : hop.Rank × outer.Rank} :
    lexLt hop outer p q ↔ hop.lt p.1 q.1 ∨ p.1 = q.1 ∧ outer.lt p.2 q.2 := by
  obtain ⟨a, b⟩ := p
  obtain ⟨c, d⟩ := q
  constructor
  · intro h
    cases h with
    | left _ _ lower => exact .inl lower
    | right _ lower => exact .inr ⟨rfl, lower⟩
  · rintro (lower | ⟨same, lower⟩)
    · exact .left _ _ lower
    · simp only at same lower
      subst same
      exact .right _ lower

private theorem lexLt_wf : WellFounded (lexLt hop outer) :=
  (Prod.lex ⟨hop.lt, hop.wf⟩ ⟨outer.lt, outer.wf⟩).wf

private theorem lexLt_trans {p q r : hop.Rank × outer.Rank}
    (first : lexLt hop outer p q) (second : lexLt hop outer q r) : lexLt hop outer p r := by
  rw [lexLt_iff] at first second ⊢
  rcases first with lower | ⟨same, lower⟩ <;> rcases second with lower' | ⟨same', lower'⟩
  · exact .inl (hop.trans lower lower')
  · exact .inl (same' ▸ lower)
  · exact .inl (same ▸ lower')
  · exact .inr ⟨same.trans same', outer.trans lower lower'⟩

private theorem lexLt_total (p q : hop.Rank × outer.Rank) :
    lexLt hop outer p q ∨ p = q ∨ lexLt hop outer q p := by
  obtain ⟨a, b⟩ := p
  obtain ⟨c, d⟩ := q
  simp only [lexLt_iff]
  rcases hop.total a c with lower | same | higher
  · exact .inl (.inl lower)
  · subst same
    rcases outer.total b d with lower | same | higher
    · exact .inl (.inr ⟨rfl, lower⟩)
    · exact .inr (.inl (by rw [same]))
    · exact .inr (.inr (.inr ⟨rfl, higher⟩))
  · exact .inr (.inr (.inl higher))

private def pairScore (n : T) (m : M) (s : S) : hop.Rank × outer.Rank :=
  (hop.rank m s, outer.rank n m)

private theorem scoreMinimal (n : T) (s : S) (witness : ∃ m, outer.related n m ∧ hop.related m s) :
    ∃ r, (∃ m, outer.related n m ∧ hop.related m s ∧ pairScore hop outer n m s = r) ∧
      ∀ y, (∃ m, outer.related n m ∧ hop.related m s ∧ pairScore hop outer n m s = y) →
        ¬ lexLt hop outer y r :=
  match witness with
  | ⟨_, last, first⟩ => exists_minimal (lexLt_wf hop outer) ⟨_, last, first, rfl⟩

/-- The least score over the middle states relating `n` and `s` (the score at `anchor` when there
is none; never used then). -/
private noncomputable def leastScore (anchor : M) (n : T) (s : S) : hop.Rank × outer.Rank := by
  classical
  exact if witness : ∃ m, outer.related n m ∧ hop.related m s then
    Classical.choose (scoreMinimal hop outer n s witness)
    else pairScore hop outer n anchor s

private theorem leastScore_spec (anchor : M) {n : T} {s : S}
    (related : ∃ m, outer.related n m ∧ hop.related m s) :
    (∃ m, outer.related n m ∧ hop.related m s ∧ pairScore hop outer n m s = leastScore hop outer anchor n s) ∧
    ∀ m, outer.related n m → hop.related m s →
      leastScore hop outer anchor n s = pairScore hop outer n m s ∨
        lexLt hop outer (leastScore hop outer anchor n s) (pairScore hop outer n m s) := by
  classical
  rw [leastScore, dite_eq_left related]
  obtain ⟨attained, least⟩ := Classical.choose_spec (scoreMinimal hop outer n s related)
  refine ⟨attained, fun m last first => ?_⟩
  rcases lexLt_total hop outer (Classical.choose (scoreMinimal hop outer n s related))
      (pairScore hop outer n m s) with lower | same | higher
  · exact .inr lower
  · exact .inl same
  · exact absurd higher (least _ ⟨m, last, first, rfl⟩)

/-- **Composition with a deterministic hop.** A ranked simulation into `middle` followed by a
ranked simulation of `middle`'s steps by `source` is a ranked simulation into `source`; its
relation is the relational composition and its rank the least lexicographic (hop rank, outer
rank) over the middle states in between. `anchor` is any middle state (only the type has to be
inhabited). No bound on either rank is needed. -/
noncomputable def RankedSimulation.thenHop (outer : RankedSimulation edge ends middle)
    (hop : RankedSimulation (stepEdge middle) (stepEnds middle) source) (anchor : M) :
    RankedSimulation edge ends source where
  related n s := ∃ m, outer.related n m ∧ hop.related m s
  Rank := hop.Rank × outer.Rank
  lt := lexLt hop outer
  wf := lexLt_wf hop outer
  trans := lexLt_trans hop outer
  total := lexLt_total hop outer
  rank := leastScore hop outer anchor
  continuing := by
    intro n s related output n' executed
    obtain ⟨⟨m, lastAt, firstAt, minimal⟩, _⟩ := leastScore_spec hop outer anchor related
    obtain ⟨j, middleTrace, m', segment, lastAfter, observed, lastDrop⟩ := outer.continuing lastAt executed
    obtain ⟨k, trace, s', replayed, firstAfter, projected, weak, firstDrop⟩ := replay hop segment firstAt
    refine ⟨k, trace, s', replayed, ⟨m', lastAfter, firstAfter⟩, projected.trans observed, ?_⟩
    intro zero
    have dropped : lexLt hop outer (pairScore hop outer n' m' s') (pairScore hop outer n m s) := by
      rw [lexLt_iff]
      cases segment with
      | nil =>
        have sameSource : s' = s := by
          cases replayed with
          | nil => rfl
          | cons _ _ => omega
        subst s'
        exact .inr ⟨rfl, lastDrop rfl⟩
      | cons _ _ => exact .inl (firstDrop zero (by omega))
    show lexLt hop outer (leastScore hop outer anchor n' s') (leastScore hop outer anchor n s)
    rw [← minimal]
    rcases (leastScore_spec hop outer anchor ⟨m', lastAfter, firstAfter⟩).2 m' lastAfter firstAfter with
      same | lower
    · rw [same]
      exact dropped
    · exact lexLt_trans hop outer lower dropped
  finished := by
    intro n s related output final executed
    obtain ⟨m, lastAt, firstAt⟩ := related
    obtain ⟨j, middleTrace, middleLast, m', segment, middleDone, observation⟩ :=
      outer.finished lastAt executed
    obtain ⟨k, trace, s', replayed, firstAfter, projected, _, _⟩ := replay hop segment firstAt
    obtain ⟨k', suffix, last, halt, replayLast, finish, observed⟩ := hop.finished firstAfter middleDone
    refine ⟨k + k', trace ++ suffix, last, halt, replayed.append replayLast, finish, ?_⟩
    rw [List.append_assoc, eraseRuntimeEvents_append trace, projected, observed,
      ← eraseRuntimeEvents_append]
    exact observation

end Compose

/-! ## Hops between deterministic semantics -/

/-- A ranked simulation of the resumed `target` by the resumed `source`. -/
abbrev HopSimulation {S T : Type} (target : StepFn T) (source : StepFn S) :=
  RankedSimulation (stepEdge (resumeStep target)) (stepEnds (resumeStep target)) (resumeStep source)

/-- **The interface of a deterministic hop.** `target` refines `source` from the two entry
states, resumably: a ranked simulation of the resumed semantics that relates the entries. Every
hop of the chain except the native one provides an instance: lift (lifted program → BEAM
source), each optimizer stage, `lower_rt`; a `Nat`-ranked `StutteringSimulation` of the raw
semantics gives one by `ResumableHop.ofStuttering`. The obligations ask for it only when the
source is safe (`SafeHop`). -/
structure ResumableHop {S T : Type} (target : StepFn T) (source : StepFn S)
    (targetStart : T) (sourceStart : S) where
  sim : HopSimulation target source
  initial : sim.related targetStart sourceStart
  /-- The target gets stuck only where the source does, so source safety transfers down the
  chain (`ResumableHop.safe`). -/
  stuckMatches : ∀ {t s}, sim.related t s → target t = .stuck →
    ∃ n trace s', Segment (resumeStep source) s n trace s' ∧ source s' = .stuck

/-- A hop from a stuttering simulation of the raw semantics. -/
def ResumableHop.ofStuttering {S T : Type} {target : StepFn T} {source : StepFn S}
    {targetStart : T} {sourceStart : S} (sim : StutteringSimulation target source)
    (initial : sim.related targetStart sourceStart)
    (stuckMatches : ∀ {t s}, sim.related t s → target t = .stuck →
      ∃ n trace s', Segment (resumeStep source) s n trace s' ∧ source s' = .stuck) :
    ResumableHop target source targetStart sourceStart :=
  ⟨.ofStuttering sim, initial, stuckMatches⟩

/-- Hops compose; the composite relates `t` and `s` when some intermediate state is related to
both. -/
noncomputable def ResumableHop.trans {S M T : Type} {target : StepFn T} {middle : StepFn M}
    {source : StepFn S} {targetStart : T} {middleStart : M} {sourceStart : S}
    (first : ResumableHop middle source middleStart sourceStart)
    (second : ResumableHop target middle targetStart middleStart) :
    ResumableHop target source targetStart sourceStart where
  sim := second.sim.thenHop first.sim middleStart
  initial := ⟨middleStart, second.initial, first.initial⟩
  stuckMatches := by
    intro t s related stuck
    obtain ⟨m, lastAt, firstAt⟩ := related
    obtain ⟨n, trace, m', segment, middleStuck⟩ := second.stuckMatches lastAt stuck
    obtain ⟨k, sourceTrace, s', replayed, firstAfter, _, _, _⟩ := replay first.sim segment firstAt
    obtain ⟨j, rest, s'', tail, sourceStuck⟩ := first.stuckMatches firstAfter middleStuck
    exact ⟨k + j, sourceTrace ++ rest, s'', replayed.append tail, sourceStuck⟩

/-- Safety transfers from the source to the target of a hop. -/
theorem ResumableHop.safe {S T : Type} {target : StepFn T} {source : StepFn S}
    {targetStart : T} {sourceStart : S} (hop : ResumableHop target source targetStart sourceStart)
    (safe : SafeFrom source sourceStart) : SafeFrom target targetStart := by
  intro n trace t segment stuck
  obtain ⟨k, sourceTrace, s, replayed, related, _, _, _⟩ := replay hop.sim segment hop.initial
  obtain ⟨j, rest, s', tail, sourceStuck⟩ := hop.stuckMatches related stuck
  exact safe _ _ _ (replayed.append tail) sourceStuck

/-- **A hop owed only from safe sources** (the form of every hop obligation): where the source can
get stuck (behavior BEAM leaves undefined), the target may do anything. -/
def SafeHop {S T : Type} (target : StepFn T) (source : StepFn S) (targetStart : T)
    (sourceStart : S) : Prop :=
  SafeFrom source sourceStart → Nonempty (ResumableHop target source targetStart sourceStart)

/-- Safe hops compose: the middle program is safe by `ResumableHop.safe`. -/
theorem SafeHop.trans {S M T : Type} {target : StepFn T} {middle : StepFn M}
    {source : StepFn S} {targetStart : T} {middleStart : M} {sourceStart : S}
    (first : SafeHop middle source middleStart sourceStart)
    (second : SafeHop target middle targetStart middleStart) :
    SafeHop target source targetStart sourceStart := by
  intro safe
  obtain ⟨hopFirst⟩ := first safe
  obtain ⟨hopSecond⟩ := second (hopFirst.safe safe)
  exact ⟨hopFirst.trans hopSecond⟩

/-! ## The native hop -/

/-- **The interface of the native hop**: a ranked simulation of the native edges (an
instruction, a reduction check, a runtime event, a step of waiting for a message) into a resumed
source semantics, whose re-polls match a native process waiting for a message. Its rank is
well-founded, not bounded (see `RankedSimulation`). -/
abbrev NativeSimulation {St W : Type} (edge : EventState St W → Trace → EventState St W → Prop)
    (ends : EventState St W → Trace → Final → Prop) (source : StepFn (State W)) :=
  RankedSimulation edge ends source

/-! ## From the interface to the conclusion -/

section Refines

variable {St W : Type} {edge : EventState St W → Trace → EventState St W → Prop}
  {ends : EventState St W → Trace → Final → Prop} {source : StepFn (State W)}

theorem RankedSimulation.segment (sim : NativeSimulation edge ends source)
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

/-- Along a native execution, from index `i` related to source state `s`: the native run stutters
`t` times (the source stays at `s`), then a native step is matched by source steps. -/
private def Moves (sim : NativeSimulation edge ends source) (states : Nat → EventState St W)
    (events : Nat → Trace) : Nat → Nat → State W → Prop
  | 0, i, s => ∃ k trace s', 0 < k ∧ Segment source s k trace s' ∧ sim.related (states (i + 1)) s' ∧
      eraseRuntimeEvents trace = eraseRuntimeEvents (events i)
  | t + 1, i, s => sim.related (states (i + 1)) s ∧
      eraseRuntimeEvents [] = eraseRuntimeEvents (events i) ∧ Moves sim states events t (i + 1) s

/-- The native run cannot stutter forever: by well-founded induction on the rank. -/
private theorem moves_exists (sim : NativeSimulation edge ends source)
    {states : Nat → EventState St W} {events : Nat → Trace}
    (run : ∀ n, edge (states n) (events n) (states (n + 1))) (r : sim.Rank) :
    ∀ i s, sim.rank (states i) s = r → sim.related (states i) s →
      ∃ t, Moves sim states events t i s := by
  refine sim.wf.induction (C := fun r => ∀ i s, sim.rank (states i) s = r →
    sim.related (states i) s → ∃ t, Moves sim states events t i s) r ?_
  intro r ih i s ranked related
  obtain ⟨k, trace, s', segment, after, projected, drop⟩ := sim.continuing related (run i)
  rcases Nat.eq_zero_or_pos k with zero | positive
  · subst zero
    have lower := drop rfl
    cases segment with
    | nil =>
      obtain ⟨t, moves⟩ := ih (sim.rank (states (i + 1)) s) (ranked ▸ lower) (i + 1) s rfl after
      exact ⟨t + 1, after, projected, moves⟩
  · exact ⟨0, k, trace, s', positive, segment, after, projected⟩

/-- The number of native steps before the source next moves (the least one). -/
private noncomputable def stall (sim : NativeSimulation edge ends source)
    (states : Nat → EventState St W) (events : Nat → Trace) (i : Nat) (s : State W) : Nat := by
  classical
  exact if moves : ∃ t, Moves sim states events t i s then
    Classical.choose (BeamcProofs.Opt.FullPassSound.exists_least_nat moves) else 0

private theorem stall_spec (sim : NativeSimulation edge ends source)
    {states : Nat → EventState St W} {events : Nat → Trace}
    (run : ∀ n, edge (states n) (events n) (states (n + 1))) {i : Nat} {s : State W}
    (related : sim.related (states i) s) :
    Moves sim states events (stall sim states events i s) i s ∧
      ∀ t, Moves sim states events t i s → stall sim states events i s ≤ t := by
  classical
  have moves := moves_exists sim run _ i s rfl related
  rw [stall, dite_eq_left moves]
  exact Classical.choose_spec (BeamcProofs.Opt.FullPassSound.exists_least_nat moves)

/-- The run of `source` along a native infinite execution, as a deterministic step function on
the execution's index: what `StutteringSimulation.infinite` consumes. Its `Nat` rank is the
number of native steps before the source next moves, finite by the well-founded native rank. -/
private noncomputable def indexSimulation (sim : NativeSimulation edge ends source)
    {states : Nat → EventState St W} {events : Nat → Trace}
    (run : ∀ n, edge (states n) (events n) (states (n + 1))) :
    StutteringSimulation (fun i => .next (events i) (i + 1)) source where
  related i s := sim.related (states i) s
  rank := stall sim states events
  continuing := by
    intro i s related output j executed
    obtain ⟨rfl, rfl⟩ := TracedStep.next.inj executed
    obtain ⟨moves, _⟩ := stall_spec sim run related
    generalize stalled : stall sim states events i s = t at moves
    cases t with
    | zero =>
      obtain ⟨k, trace, s', positive, segment, after, projected⟩ := moves
      exact ⟨k, trace, s', segment, after, projected, fun zero => absurd zero (by omega)⟩
    | succ t =>
      obtain ⟨after, projected, rest⟩ := moves
      refine ⟨0, [], s, .nil s, after, projected, fun _ => ?_⟩
      have least := (stall_spec sim run after).2 t rest
      show stall sim states events (i + 1) s < t + 1
      omega
  finished := by
    intro i s _ output final executed
    cases executed
  suspended := by
    intro i s _ output j executed
    cases executed

/-- **The interface gives the conclusion.** A native simulation into a source semantics, related
at the entry, with native progress, gives every clause of `NativeRefines`; divergence always
lands in an infinite source run. -/
theorem RankedSimulation.refines (sim : NativeSimulation edge ends source)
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
  (native.thenHop hop.sim middleStart).refines endsIsFinal
    ⟨middleStart, related, hop.initial⟩ progress

/-- **The whole chain, with source safety** (the form the obligations use). The native hop only
has to be given where the lowered program never gets stuck, which follows from the source's
safety through the hop (`ResumableHop.safe`). -/
theorem resumable_refines_safe {middle source : StepFn (State W)}
    {middleStart start : State W} (hop : ResumableHop middle source middleStart start)
    (safe : SafeFrom source start)
    {nativeStart : EventState St W}
    (native : SafeFrom middle middleStart →
      ∃ sim : NativeSimulation edge ends (resumeStep middle), sim.related nativeStart middleStart)
    {abi : EventABI St W} (endsIsFinal : ∀ n trace final, EventFinal abi n trace final → ends n trace final)
    (progress : ∀ trace reached, EventPath edge nativeStart trace reached →
      (∃ events next, edge reached events next) ∨ ∃ last final, EventFinal abi reached last final) :
    NativeRefines edge abi nativeStart (resumeStep source) start := by
  obtain ⟨sim, related⟩ := native (hop.safe safe)
  exact resumable_refines sim hop endsIsFinal related progress

end Refines

end BeamcProofs.Top
