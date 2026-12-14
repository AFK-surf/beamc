/-
# Resumable refinement: the interface core (no backend dependencies)

The shared interface every hop of the end-to-end chain provides, split out of
`Top/Resumable.lean` so that stage proofs (optimizer, `lower_rt`, the SSA symbolic layer) can use
it without importing the compiler's backend: scheduler resumption (`resumeStep`), resumed safety
(`SafeFrom`), the one simulation shape (`RankedSimulation`, well-founded rank), its relational-source
variant and composition (`RankedSimulationRel`, `RankedSimulationRel.compose`, of which
`RankedSimulation.thenHop` is the deterministic-middle case), deterministic hops
(`ResumableHop`, `ofStuttering`, `trans`, `safe`) and hops owed from safe sources (`SafeHop`).
The native hop and the end-to-end consequences stay in `Top/Resumable.lean`. Names and the
namespace are unchanged (`BeamcProofs.Top`). See `Top/Resumable.lean` for the overview.
-/
import BeamcProofs.Opt.FullPassSound.Stuttering

namespace BeamcProofs.Top

open BeamcProofs.Spec FullMachine
open BeamcProofs.Opt.FullPassSound (StepFn StutteringSimulation Segment eraseInternalEvents
  eraseInternalEvents_append)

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
      eraseInternalEvents trace = eraseInternalEvents output ∧ (k = 0 → lt (rank t' s') (rank t s))
  finished : ∀ {t s}, related t s → ∀ {output final}, ends t output final →
    ∃ k before last s', Segment source s k before s' ∧ source s' = .done last final ∧
      eraseInternalEvents (before ++ last) = eraseInternalEvents output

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

/-! ## Counted paths of a relation -/

/-- `n` steps of the relation `edge` from `a` to `b`, with the concatenated events. -/
inductive RelSeg {M : Type} (edge : M → Trace → M → Prop) : M → Nat → Trace → M → Prop where
  | nil (m : M) : RelSeg edge m 0 [] m
  | cons {a b c : M} {n : Nat} {first rest : Trace} :
      edge a first b → RelSeg edge b n rest c → RelSeg edge a (n + 1) (first ++ rest) c

theorem RelSeg.append {M : Type} {edge : M → Trace → M → Prop} {a b c : M} {n k : Nat}
    {first rest : Trace} (p : RelSeg edge a n first b) (q : RelSeg edge b k rest c) :
    RelSeg edge a (n + k) (first ++ rest) c := by
  induction p with
  | nil => simpa using q
  | @cons a' b' c' n' first' rest' step _ ih =>
    rw [List.append_assoc, show n' + 1 + k = (n' + k) + 1 by omega]
    exact .cons step (ih q)

/-- A run of a step function is a counted path of its edges. -/
theorem _root_.BeamcProofs.Opt.FullPassSound.Segment.toRelSeg {M : Type} {step : StepFn M}
    {a b : M} {n : Nat} {trace : Trace} (segment : Segment step a n trace b) :
    RelSeg (stepEdge step) a n trace b := by
  induction segment with
  | nil => exact .nil _
  | cons first _ ih => exact .cons first ih

/-- A counted path of a step function's edges is a run of it. -/
theorem RelSeg.toSegment {M : Type} {step : StepFn M} {a b : M} {n : Nat} {trace : Trace}
    (path : RelSeg (stepEdge step) a n trace b) : Segment step a n trace b := by
  induction path with
  | nil => exact .nil _
  | cons first _ ih => exact .cons first ih

/-! ## Ranked simulations into a relation, possibly lagging -/

/-- `owed` is emitted from `m`: some counted path of `edge` emits it (up to runtime events) as a
prefix of its events, or ends with it emitted. -/
def Realized {M : Type} (edge : M → Trace → M → Prop) (ends : M → Trace → Final → Prop) (m : M)
    (owed : Trace) : Prop :=
  ∃ k trace m', RelSeg edge m k trace m' ∧
    (eraseInternalEvents owed <+: eraseInternalEvents trace ∨
      ∃ last final, ends m' last final ∧ eraseInternalEvents owed <+: eraseInternalEvents (trace ++ last))

/-- **A ranked simulation whose source is a relation.** Every target step from a related state is
matched by a counted path of middle steps, the rank dropping when the middle does not move; every
target end by a middle path ending in the same result.

**Lag.** The relation carries `owed`: events the target has emitted and the middle has not yet
(a single source step emitting several events that the target emits over several steps, e.g. a
tail BIF call: the native code emits the BIF event at the call and the return later, the lowered
program both in its final step). A matched step relates the events up to the new lag
(`owed ++ output` against `trace ++ owed'`); an end settles the lag; and what is owed is
`Realized` from the middle state, so the lag is always made good. With `owed = []` throughout
(`RankedSimulation.toRel`) this is the per-step event match.

`guard` is a fact about the middle state the hop may assume at the start of each matched step
without maintaining it itself (default: none). `compose` discharges it from the next hop's
relation (`hop.related m s owed → guard m`): a precondition of a middle edge (a runtime call
site's well-formedness) that only the next hop's relation knows. It holds at the start `m` of a
matched segment only, not at the middle states inside it. -/
structure RankedSimulationRel {T M : Type} (edge : T → Trace → T → Prop)
    (ends : T → Trace → Final → Prop) (midEdge : M → Trace → M → Prop)
    (midEnds : M → Trace → Final → Prop) (guard : M → Prop := fun _ => True) where
  related : T → M → Trace → Prop
  Rank : Type
  lt : Rank → Rank → Prop
  wf : WellFounded lt
  trans : ∀ {a b c}, lt a b → lt b c → lt a c
  total : ∀ a b, lt a b ∨ a = b ∨ lt b a
  rank : T → M → Trace → Rank
  continuing : ∀ {t m owed}, related t m owed → guard m → ∀ {output t'}, edge t output t' →
    ∃ k trace m' owed', RelSeg midEdge m k trace m' ∧ related t' m' owed' ∧
      eraseInternalEvents (owed ++ output) = eraseInternalEvents (trace ++ owed') ∧
      (k = 0 → lt (rank t' m' owed') (rank t m owed))
  finished : ∀ {t m owed}, related t m owed → guard m → ∀ {output final}, ends t output final →
    ∃ k before m' last, RelSeg midEdge m k before m' ∧ midEnds m' last final ∧
      eraseInternalEvents (before ++ last) = eraseInternalEvents (owed ++ output)
  realize : ∀ {t m owed}, related t m owed → guard m → owed ≠ [] → Realized midEdge midEnds m owed

theorem RankedSimulationRel.realized {T M : Type} {edge : T → Trace → T → Prop}
    {ends : T → Trace → Final → Prop} {midEdge : M → Trace → M → Prop}
    {midEnds : M → Trace → Final → Prop} {guard : M → Prop}
    (sim : RankedSimulationRel edge ends midEdge midEnds guard) {t : T} {m : M} {owed : Trace}
    (related : sim.related t m owed) (guarded : guard m) : Realized midEdge midEnds m owed := by
  by_cases empty : owed = []
  · subst empty
    exact ⟨0, [], m, .nil m, .inl (by simp [eraseInternalEvents])⟩
  · exact sim.realize related guarded empty

private theorem prefix_cat {a b c : Trace} (lower : b <+: c) : a ++ b <+: a ++ c :=
  (List.prefix_append_right_inj a).mpr lower

section Compose

variable {T M X : Type} {edge : T → Trace → T → Prop} {ends : T → Trace → Final → Prop}
  {midEdge : M → Trace → M → Prop} {midEnds : M → Trace → Final → Prop}
  {srcEdge : X → Trace → X → Prop} {srcEnds : X → Trace → Final → Prop}

/-- Replaying a counted middle path through a simulation of the middle relation; the lag carries
through. -/
theorem RankedSimulationRel.replay (hop : RankedSimulationRel midEdge midEnds srcEdge srcEnds)
    {m m' : M} {x : X} {owed : Trace} {steps : Nat} {trace : Trace}
    (path : RelSeg midEdge m steps trace m') (related : hop.related m x owed) :
    ∃ n sourceTrace x' owed', RelSeg srcEdge x n sourceTrace x' ∧ hop.related m' x' owed' ∧
      eraseInternalEvents (owed ++ trace) = eraseInternalEvents (sourceTrace ++ owed') ∧
      (n = 0 → hop.rank m' x' owed' = hop.rank m x owed ∨
        hop.lt (hop.rank m' x' owed') (hop.rank m x owed)) ∧
      (n = 0 → 0 < steps → hop.lt (hop.rank m' x' owed') (hop.rank m x owed)) := by
  induction path generalizing x owed with
  | nil => exact ⟨0, [], x, owed, .nil x, related, by simp, fun _ => .inl rfl, by simp⟩
  | @cons start mid stop length head tail first rest ih =>
    obtain ⟨n, early, after, owedMid, beforeSegment, next, earlyEvents, decreases⟩ :=
      hop.continuing related trivial first
    obtain ⟨k, late, finish, owedEnd, suffix, final, lateEvents, weak, _⟩ := ih next
    have projection : eraseInternalEvents (owed ++ (head ++ tail)) =
        eraseInternalEvents ((early ++ late) ++ owedEnd) := by
      simp only [eraseInternalEvents_append, List.append_assoc] at earlyEvents lateEvents ⊢
      rw [← List.append_assoc, earlyEvents, List.append_assoc, lateEvents]
    have rankDrops (zero : n + k = 0) :
        hop.lt (hop.rank stop finish owedEnd) (hop.rank start x owed) := by
      have firstDrop := decreases (by omega)
      rcases weak (by omega) with same | lower
      · rw [same]
        exact firstDrop
      · exact hop.trans lower firstDrop
    exact ⟨n + k, early ++ late, finish, owedEnd, beforeSegment.append suffix, final, projection,
      fun zero => .inr (rankDrops zero), fun zero _ => rankDrops zero⟩

variable {guard : M → Prop} (hop : RankedSimulationRel midEdge midEnds srcEdge srcEnds)
  (outer : RankedSimulationRel edge ends midEdge midEnds guard)

/-- The composite's order: lexicographic on (hop rank, outer rank). -/
def RankedSimulationRel.lexLt : hop.Rank × outer.Rank → hop.Rank × outer.Rank → Prop :=
  Prod.Lex hop.lt outer.lt

theorem RankedSimulationRel.lexLt_iff {p q : hop.Rank × outer.Rank} :
    RankedSimulationRel.lexLt hop outer p q ↔ hop.lt p.1 q.1 ∨ p.1 = q.1 ∧ outer.lt p.2 q.2 := by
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

theorem RankedSimulationRel.lexLt_wf : WellFounded (RankedSimulationRel.lexLt hop outer) :=
  (Prod.lex ⟨hop.lt, hop.wf⟩ ⟨outer.lt, outer.wf⟩).wf

theorem RankedSimulationRel.lexLt_trans {p q r : hop.Rank × outer.Rank}
    (first : RankedSimulationRel.lexLt hop outer p q) (second : RankedSimulationRel.lexLt hop outer q r) :
    RankedSimulationRel.lexLt hop outer p r := by
  rw [RankedSimulationRel.lexLt_iff] at first second ⊢
  rcases first with lower | ⟨same, lower⟩ <;> rcases second with lower' | ⟨same', lower'⟩
  · exact .inl (hop.trans lower lower')
  · exact .inl (same' ▸ lower)
  · exact .inl (same ▸ lower')
  · exact .inr ⟨same.trans same', outer.trans lower lower'⟩

theorem RankedSimulationRel.lexLt_total (p q : hop.Rank × outer.Rank) :
    RankedSimulationRel.lexLt hop outer p q ∨ p = q ∨ RankedSimulationRel.lexLt hop outer q p := by
  obtain ⟨a, b⟩ := p
  obtain ⟨c, d⟩ := q
  simp only [RankedSimulationRel.lexLt_iff]
  rcases hop.total a c with lower | same | higher
  · exact .inl (.inl lower)
  · subst same
    rcases outer.total b d with lower | same | higher
    · exact .inl (.inr ⟨rfl, lower⟩)
    · exact .inr (.inl (by rw [same]))
    · exact .inr (.inr (.inr ⟨rfl, higher⟩))
  · exact .inr (.inr (.inl higher))

/-- A middle state between `n` and `x`, with the lags of the two hops, accounting for `owed`. -/
def RankedSimulationRel.Between (n : T) (x : X) (owed : Trace) (w : M × Trace × Trace) : Prop :=
  outer.related n w.1 w.2.1 ∧ hop.related w.1 x w.2.2 ∧ owed = w.2.2 ++ w.2.1

/-- The score of a middle state between `n` and `x`. -/
def RankedSimulationRel.pairScore (n : T) (x : X) (w : M × Trace × Trace) : hop.Rank × outer.Rank :=
  (hop.rank w.1 x w.2.2, outer.rank n w.1 w.2.1)

theorem RankedSimulationRel.scoreMinimal (n : T) (x : X) (owed : Trace)
    (witness : ∃ w, RankedSimulationRel.Between hop outer n x owed w) :
    ∃ r, (∃ w, RankedSimulationRel.Between hop outer n x owed w ∧
        RankedSimulationRel.pairScore hop outer n x w = r) ∧
      ∀ y, (∃ w, RankedSimulationRel.Between hop outer n x owed w ∧
          RankedSimulationRel.pairScore hop outer n x w = y) →
        ¬ RankedSimulationRel.lexLt hop outer y r :=
  match witness with
  | ⟨_, between⟩ => exists_minimal (RankedSimulationRel.lexLt_wf hop outer) ⟨_, between, rfl⟩

/-- The least score over the middle states between `n` and `x` accounting for `owed` (the score
at `anchor` when there is none; never used then). -/
noncomputable def RankedSimulationRel.leastScore (anchor : M) (n : T) (x : X) (owed : Trace) :
    hop.Rank × outer.Rank := by
  classical
  exact if witness : ∃ w, RankedSimulationRel.Between hop outer n x owed w then
    Classical.choose (RankedSimulationRel.scoreMinimal hop outer n x owed witness)
    else RankedSimulationRel.pairScore hop outer n x (anchor, [], [])

theorem RankedSimulationRel.leastScore_spec (anchor : M) {n : T} {x : X} {owed : Trace}
    (related : ∃ w, RankedSimulationRel.Between hop outer n x owed w) :
    (∃ w, RankedSimulationRel.Between hop outer n x owed w ∧
      RankedSimulationRel.pairScore hop outer n x w = RankedSimulationRel.leastScore hop outer anchor n x owed) ∧
    ∀ w, RankedSimulationRel.Between hop outer n x owed w →
      RankedSimulationRel.leastScore hop outer anchor n x owed = RankedSimulationRel.pairScore hop outer n x w ∨
        RankedSimulationRel.lexLt hop outer (RankedSimulationRel.leastScore hop outer anchor n x owed)
          (RankedSimulationRel.pairScore hop outer n x w) := by
  classical
  rw [RankedSimulationRel.leastScore, dite_eq_left related]
  obtain ⟨attained, least⟩ := Classical.choose_spec (RankedSimulationRel.scoreMinimal hop outer n x owed related)
  refine ⟨attained, fun w between => ?_⟩
  rcases RankedSimulationRel.lexLt_total hop outer
      (Classical.choose (RankedSimulationRel.scoreMinimal hop outer n x owed related))
      (RankedSimulationRel.pairScore hop outer n x w) with lower | same | higher
  · exact .inr lower
  · exact .inl same
  · exact absurd higher (least _ ⟨w, between, rfl⟩)

/-- **Composition through a relational middle.** A ranked simulation of the target into the
middle relation followed by a ranked simulation of the middle relation into the source relation is
a ranked simulation of the target into the source relation. Its relation is the relational
composition, with the lags concatenated (the source is behind the middle by the hop's lag, the
middle behind the target by the outer one); its rank is the least lexicographic (hop rank, outer
rank) over the middle states in between. `anchor` is any middle state (only the type has to be
inhabited); `hopGuard` discharges the outer hop's `guard` from the next hop's relation. -/
noncomputable def RankedSimulationRel.compose (anchor : M)
    (hopGuard : ∀ {m x owed}, hop.related m x owed → guard m) :
    RankedSimulationRel edge ends srcEdge srcEnds where
  related n x owed := ∃ w, RankedSimulationRel.Between hop outer n x owed w
  Rank := hop.Rank × outer.Rank
  lt := RankedSimulationRel.lexLt hop outer
  wf := RankedSimulationRel.lexLt_wf hop outer
  trans := RankedSimulationRel.lexLt_trans hop outer
  total := RankedSimulationRel.lexLt_total hop outer
  rank := RankedSimulationRel.leastScore hop outer anchor
  continuing := by
    intro n x owed related _ output n' executed
    obtain ⟨⟨⟨m, lag, hopLag⟩, ⟨lastAt, firstAt, split⟩, minimal⟩, _⟩ :=
      RankedSimulationRel.leastScore_spec hop outer anchor related
    obtain ⟨j, middleTrace, m', lag', path, lastAfter, observed, lastDrop⟩ :=
      outer.continuing lastAt (hopGuard firstAt) executed
    obtain ⟨k, trace, x', hopLag', replayed, firstAfter, projected, weak, firstDrop⟩ :=
      hop.replay path firstAt
    have between : RankedSimulationRel.Between hop outer n' x' (hopLag' ++ lag') (m', lag', hopLag') :=
      ⟨lastAfter, firstAfter, rfl⟩
    refine ⟨k, trace, x', hopLag' ++ lag', replayed, ⟨_, between⟩, ?_, ?_⟩
    · subst split
      simp only [eraseInternalEvents_append, List.append_assoc] at observed projected ⊢
      rw [observed, ← List.append_assoc, projected, List.append_assoc]
    intro zero
    have dropped : RankedSimulationRel.lexLt hop outer
        (RankedSimulationRel.pairScore hop outer n' x' (m', lag', hopLag'))
        (RankedSimulationRel.pairScore hop outer n x (m, lag, hopLag)) := by
      rw [RankedSimulationRel.lexLt_iff]
      cases path with
      | nil =>
        rcases weak zero with same | lower
        · exact .inr ⟨same, lastDrop rfl⟩
        · exact .inl lower
      | cons _ _ => exact .inl (firstDrop zero (by omega))
    show RankedSimulationRel.lexLt hop outer (RankedSimulationRel.leastScore hop outer anchor n' x' _)
      (RankedSimulationRel.leastScore hop outer anchor n x owed)
    rw [← minimal]
    rcases (RankedSimulationRel.leastScore_spec hop outer anchor ⟨_, between⟩).2 _ between with
      same | lower
    · rw [same]
      exact dropped
    · exact RankedSimulationRel.lexLt_trans hop outer lower dropped
  finished := by
    intro n x owed related _ output final executed
    obtain ⟨⟨m, lag, hopLag⟩, lastAt, firstAt, split⟩ := related
    obtain ⟨j, middleTrace, m', middleLast, path, middleDone, observation⟩ :=
      outer.finished lastAt (hopGuard firstAt) executed
    obtain ⟨k, trace, x', hopLag', replayed, firstAfter, projected, _, _⟩ := hop.replay path firstAt
    obtain ⟨k', suffix, x'', last, replayLast, finish, observed⟩ :=
      hop.finished firstAfter trivial middleDone
    refine ⟨k + k', trace ++ suffix, x'', last, replayed.append replayLast, finish, ?_⟩
    subst split
    simp only [eraseInternalEvents_append, List.append_assoc] at observation projected observed ⊢
    rw [observed, ← List.append_assoc, ← projected, List.append_assoc, observation]
  realize := by
    intro n x owed related _ nonempty
    obtain ⟨⟨m, lag, hopLag⟩, lastAt, firstAt, split⟩ := related
    subst split
    obtain ⟨j, middleTrace, m', path, outcome⟩ := outer.realized lastAt (hopGuard firstAt)
    obtain ⟨k, trace, x', hopLag', replayed, firstAfter, projected, _, _⟩ := hop.replay path firstAt
    simp only [eraseInternalEvents_append] at projected
    rcases outcome with covered | ⟨middleLast, final, middleDone, covered⟩
    · -- The middle emits the outer lag; the source then owes `hopLag'`, which it emits next.
      have ahead : eraseInternalEvents (hopLag ++ lag) <+:
          eraseInternalEvents trace ++ eraseInternalEvents hopLag' := by
        rw [eraseInternalEvents_append, ← projected]
        exact prefix_cat covered
      obtain ⟨k', rest, x'', more, outcome'⟩ := hop.realized firstAfter trivial
      rcases outcome' with covered' | ⟨last, final', done, covered'⟩
      · refine ⟨k + k', trace ++ rest, x'', replayed.append more, .inl ?_⟩
        rw [eraseInternalEvents_append trace rest]
        exact ahead.trans (prefix_cat covered')
      · refine ⟨k + k', trace ++ rest, x'', replayed.append more, .inr ⟨last, final', done, ?_⟩⟩
        rw [List.append_assoc, eraseInternalEvents_append trace (rest ++ last)]
        exact ahead.trans (prefix_cat covered')
    · -- The middle ends having emitted the outer lag; the source ends with it too.
      obtain ⟨k', suffix, x'', last, replayLast, finish, observed⟩ :=
        hop.finished firstAfter trivial middleDone
      refine ⟨k + k', trace ++ suffix, x'', replayed.append replayLast, .inr ⟨last, final, finish, ?_⟩⟩
      have ahead : eraseInternalEvents (hopLag ++ lag) <+:
          eraseInternalEvents hopLag ++ eraseInternalEvents (middleTrace ++ middleLast) := by
        rw [eraseInternalEvents_append]
        exact prefix_cat covered
      simp only [eraseInternalEvents_append, List.append_assoc] at observed ahead ⊢
      rw [observed, ← List.append_assoc, ← projected, List.append_assoc]
      exact ahead

end Compose

/-! ## Deterministic sources: `RankedSimulation` as the lag-free case -/

/-- A ranked simulation into a step function is a lag-free one into its edges (no guard). -/
def RankedSimulation.toRel {T M : Type} {edge : T → Trace → T → Prop}
    {ends : T → Trace → Final → Prop} {middle : StepFn M} (sim : RankedSimulation edge ends middle) :
    RankedSimulationRel edge ends (stepEdge middle) (stepEnds middle) where
  related t m owed := owed = [] ∧ sim.related t m
  Rank := sim.Rank
  lt := sim.lt
  wf := sim.wf
  trans := sim.trans
  total := sim.total
  rank t m _ := sim.rank t m
  continuing := by
    rintro t m owed ⟨rfl, related⟩ _ output t' executed
    obtain ⟨k, trace, m', segment, after, projected, drop⟩ := sim.continuing related executed
    exact ⟨k, trace, m', [], segment.toRelSeg, ⟨rfl, after⟩, by simpa using projected.symm, drop⟩
  finished := by
    rintro t m owed ⟨rfl, related⟩ _ output final executed
    obtain ⟨k, before, last, m', segment, done, projected⟩ := sim.finished related executed
    exact ⟨k, before, m', last, segment.toRelSeg, done, by simpa using projected⟩
  realize := by
    rintro t m owed ⟨rfl, _⟩ _ nonempty
    exact absurd rfl nonempty

/-- A lag-free ranked simulation into a step function's edges is a `RankedSimulation`. -/
def RankedSimulationRel.ofLagFree {T S : Type} {edge : T → Trace → T → Prop}
    {ends : T → Trace → Final → Prop} {source : StepFn S}
    (sim : RankedSimulationRel edge ends (stepEdge source) (stepEnds source))
    (lagFree : ∀ {t s owed}, sim.related t s owed → owed = []) : RankedSimulation edge ends source where
  related t s := sim.related t s []
  Rank := sim.Rank
  lt := sim.lt
  wf := sim.wf
  trans := sim.trans
  total := sim.total
  rank t s := sim.rank t s []
  continuing := by
    intro t s related output t' executed
    obtain ⟨k, trace, s', owed', path, after, projected, drop⟩ := sim.continuing related trivial executed
    obtain rfl := lagFree after
    exact ⟨k, trace, s', path.toSegment, after, by simpa using projected.symm, drop⟩
  finished := by
    intro t s related output final executed
    obtain ⟨k, before, s', last, path, done, projected⟩ := sim.finished related trivial executed
    exact ⟨k, before, last, s', path.toSegment, done, by simpa using projected⟩

/-- Replaying a deterministic run of the target through a simulation. -/
private theorem replay {M S : Type} {middle : StepFn M} {source : StepFn S}
    (hop : RankedSimulation (stepEdge middle) (stepEnds middle) source) {m m' : M} {s : S}
    {steps : Nat} {trace : Trace} (segment : Segment middle m steps trace m')
    (related : hop.related m s) :
    ∃ n sourceTrace s', Segment source s n sourceTrace s' ∧
      hop.related m' s' ∧ eraseInternalEvents sourceTrace = eraseInternalEvents trace := by
  obtain ⟨n, sourceTrace, s', owed', path, ⟨rfl, after⟩, projected, _, _⟩ :=
    hop.toRel.replay segment.toRelSeg ⟨rfl, related⟩
  exact ⟨n, sourceTrace, s', path.toSegment, after, by simpa using projected.symm⟩

/-- **Composition with a deterministic hop.** A ranked simulation into `middle` followed by a
ranked simulation of `middle`'s steps by `source` is a ranked simulation into `source`: the
relational composition `RankedSimulationRel.compose` of the two lag-free hops (`toRel`, no guard),
which is lag-free. Its relation is the relational composition and its rank the least
lexicographic (hop rank, outer rank) over the middle states in between. `anchor` is any middle
state (only the type has to be inhabited). No bound on either rank is needed. -/
noncomputable def RankedSimulation.thenHop {T M S : Type} {edge : T → Trace → T → Prop}
    {ends : T → Trace → Final → Prop} {middle : StepFn M} {source : StepFn S}
    (outer : RankedSimulation edge ends middle)
    (hop : RankedSimulation (stepEdge middle) (stepEnds middle) source) (anchor : M) :
    RankedSimulation edge ends source :=
  (RankedSimulationRel.compose hop.toRel outer.toRel anchor fun _ => trivial).ofLagFree <| by
    intro t s owed related
    obtain ⟨w, ⟨outerLag, _⟩, ⟨hopLag, _⟩, split⟩ := related
    rw [split, outerLag, hopLag]
    rfl

/-- The composite relates `t` and `s` exactly when some middle state is related to both. -/
theorem RankedSimulation.thenHop_related {T M S : Type} {edge : T → Trace → T → Prop}
    {ends : T → Trace → Final → Prop} {middle : StepFn M} {source : StepFn S}
    (outer : RankedSimulation edge ends middle)
    (hop : RankedSimulation (stepEdge middle) (stepEnds middle) source) (anchor : M) {t : T} {s : S} :
    (outer.thenHop hop anchor).related t s ↔ ∃ m, outer.related t m ∧ hop.related m s := by
  show (∃ w, RankedSimulationRel.Between hop.toRel outer.toRel t s [] w) ↔ _
  dsimp only [RankedSimulationRel.Between, RankedSimulation.toRel]
  constructor
  · rintro ⟨⟨m, _, _⟩, ⟨_, last⟩, ⟨_, first⟩, _⟩
    exact ⟨m, last, first⟩
  · rintro ⟨m, last, first⟩
    exact ⟨(m, [], []), ⟨rfl, last⟩, ⟨rfl, first⟩, rfl⟩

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

/-- The identity hop: a semantics refines itself from any state. -/
def ResumableHop.refl {S : Type} (step : StepFn S) (start : S) : ResumableHop step step start start where
  sim := {
    related := fun t s => t = s
    Rank := Unit
    lt := fun _ _ => False
    wf := ⟨fun a => ⟨a, fun _ h => h.elim⟩⟩
    trans := fun h _ => h.elim
    total := fun _ _ => .inr (.inl rfl)
    rank := fun _ _ => ()
    continuing := by
      intro t s related output t' executed
      subst related
      exact ⟨1, output ++ [], t', .cons executed (.nil t'), rfl, by simp, fun h => absurd h (by omega)⟩
    finished := by
      intro t s related output final executed
      subst related
      exact ⟨0, [], output, t, .nil t, executed, by simp⟩ }
  initial := rfl
  stuckMatches := by
    intro t s related stuck
    subst related
    exact ⟨0, [], t, .nil t, stuck⟩

/-- Hops compose; the composite relates `t` and `s` when some intermediate state is related to
both. -/
noncomputable def ResumableHop.trans {S M T : Type} {target : StepFn T} {middle : StepFn M}
    {source : StepFn S} {targetStart : T} {middleStart : M} {sourceStart : S}
    (first : ResumableHop middle source middleStart sourceStart)
    (second : ResumableHop target middle targetStart middleStart) :
    ResumableHop target source targetStart sourceStart where
  sim := second.sim.thenHop first.sim middleStart
  initial := (RankedSimulation.thenHop_related _ _ _).mpr ⟨middleStart, second.initial, first.initial⟩
  stuckMatches := by
    intro t s related stuck
    obtain ⟨m, lastAt, firstAt⟩ := (RankedSimulation.thenHop_related _ _ _).mp related
    obtain ⟨n, trace, m', segment, middleStuck⟩ := second.stuckMatches lastAt stuck
    obtain ⟨k, sourceTrace, s', replayed, firstAfter, _⟩ := replay first.sim segment firstAt
    obtain ⟨j, rest, s'', tail, sourceStuck⟩ := first.stuckMatches firstAfter middleStuck
    exact ⟨k + j, sourceTrace ++ rest, s'', replayed.append tail, sourceStuck⟩

/-- Safety transfers from the source to the target of a hop. -/
theorem ResumableHop.safe {S T : Type} {target : StepFn T} {source : StepFn S}
    {targetStart : T} {sourceStart : S} (hop : ResumableHop target source targetStart sourceStart)
    (safe : SafeFrom source sourceStart) : SafeFrom target targetStart := by
  intro n trace t segment stuck
  obtain ⟨k, sourceTrace, s, replayed, related, _⟩ := replay hop.sim segment hop.initial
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

end BeamcProofs.Top
