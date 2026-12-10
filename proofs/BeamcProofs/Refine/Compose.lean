/-
# Composing a hop into a relational middle semantics with a hop out of it

The backend reaches the lowered program in two hops: the native edges into the middle semantics
`MachEv`, and `MachEv` into the resumed lowered `FullSsa` program. `MachEv` is a *relation*
(`MachEvStep`, with `MachEv.Ends`), not a step function: registers the ABI havocs across calls and
the spill area a frame entry leaves unconstrained take any value, and the native state need not
match a chosen successor. So the first hop is a `RankedSimulationRel`, a ranked simulation whose
source is a relation (a target step is matched by a counted path of middle steps, `RelSeg`), and
the second an ordinary `RankedSimulation` whose target edges are the middle relation.

* `RankedSimulationRel.compose`: the two compose into a `RankedSimulation` of the target into the
  resumed source (relational composition; rank the least lexicographic (second, first) score over
  the middle states in between, as `RankedSimulation.thenHop`).
* `composeAt`: the same, related at the two entries given as explicit premises (the shape of
  `BackendSim.simulates`).
* `progress_of_hops`: progress does not follow from a simulation; it follows from the first hop's
  local progress (a target state related to a middle state that steps or ends steps or ends), the
  second hop's matching of middle dead ends by stuck source runs, and the source's safety.

F0 ledger row 21 (the first vertical slice, `proofs/F0.md`).
-/
import BeamcProofs.Refine.Resumable
import BeamcProofs.Sim.MachToIsa.EventTrace

namespace BeamcProofs.Top

open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim (EventPath)
open BeamcProofs.Opt.FullPassSound (StepFn Segment eraseRuntimeEvents eraseRuntimeEvents_append)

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

/-! ## Ranked simulations into a relation -/

/-- **A ranked simulation whose source is a relation.** Every target step from a related state is
matched by a counted path of middle steps with the same language-level events, the rank dropping
when the middle does not move; every target end by a middle path ending in the same result.

`guard` is a fact about the middle state the hop may assume at the start of each matched step
without maintaining it itself (default: none). `compose` discharges it from the next hop's
relation (`hop.related m s → guard m`): a precondition of a middle edge (a runtime call site's
well-formedness) that only the next hop's relation knows. It holds at the start `m` of a matched
segment only, not at the middle states inside it. -/
structure RankedSimulationRel {T M : Type} (edge : T → Trace → T → Prop)
    (ends : T → Trace → Final → Prop) (midEdge : M → Trace → M → Prop)
    (midEnds : M → Trace → Final → Prop) (guard : M → Prop := fun _ => True) where
  related : T → M → Prop
  Rank : Type
  lt : Rank → Rank → Prop
  wf : WellFounded lt
  trans : ∀ {a b c}, lt a b → lt b c → lt a c
  total : ∀ a b, lt a b ∨ a = b ∨ lt b a
  rank : T → M → Rank
  continuing : ∀ {t m}, related t m → guard m → ∀ {output t'}, edge t output t' →
    ∃ k trace m', RelSeg midEdge m k trace m' ∧ related t' m' ∧
      eraseRuntimeEvents trace = eraseRuntimeEvents output ∧ (k = 0 → lt (rank t' m') (rank t m))
  finished : ∀ {t m}, related t m → guard m → ∀ {output final}, ends t output final →
    ∃ k before m' last, RelSeg midEdge m k before m' ∧ midEnds m' last final ∧
      eraseRuntimeEvents (before ++ last) = eraseRuntimeEvents output

section Compose

variable {T M S : Type} {edge : T → Trace → T → Prop} {ends : T → Trace → Final → Prop}
  {midEdge : M → Trace → M → Prop} {midEnds : M → Trace → Final → Prop} {source : StepFn S}

/-- Replaying a counted middle path through a simulation of the middle relation. -/
theorem RankedSimulation.replayRel (hop : RankedSimulation midEdge midEnds source)
    {m m' : M} {s : S} {steps : Nat} {trace : Trace} (path : RelSeg midEdge m steps trace m')
    (related : hop.related m s) :
    ∃ n sourceTrace s', Segment source s n sourceTrace s' ∧
      hop.related m' s' ∧ eraseRuntimeEvents sourceTrace = eraseRuntimeEvents trace ∧
      (n = 0 → hop.rank m' s' = hop.rank m s ∨ hop.lt (hop.rank m' s') (hop.rank m s)) ∧
      (n = 0 → 0 < steps → hop.lt (hop.rank m' s') (hop.rank m s)) := by
  induction path generalizing s with
  | nil => exact ⟨0, [], s, .nil s, related, rfl, fun _ => .inl rfl, by simp⟩
  | @cons start mid stop length head tail first rest ih =>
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

variable {guard : M → Prop} (hop : RankedSimulation midEdge midEnds source)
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

/-- The score of a middle state between `n` and `s`. -/
def RankedSimulationRel.pairScore (n : T) (m : M) (s : S) : hop.Rank × outer.Rank :=
  (hop.rank m s, outer.rank n m)

theorem RankedSimulationRel.scoreMinimal (n : T) (s : S)
    (witness : ∃ m, outer.related n m ∧ hop.related m s) :
    ∃ r, (∃ m, outer.related n m ∧ hop.related m s ∧ RankedSimulationRel.pairScore hop outer n m s = r) ∧
      ∀ y, (∃ m, outer.related n m ∧ hop.related m s ∧ RankedSimulationRel.pairScore hop outer n m s = y) →
        ¬ RankedSimulationRel.lexLt hop outer y r :=
  match witness with
  | ⟨_, last, first⟩ => exists_minimal (RankedSimulationRel.lexLt_wf hop outer) ⟨_, last, first, rfl⟩

/-- The least score over the middle states relating `n` and `s` (the score at `anchor` when there
is none; never used then). -/
noncomputable def RankedSimulationRel.leastScore (anchor : M) (n : T) (s : S) : hop.Rank × outer.Rank := by
  classical
  exact if witness : ∃ m, outer.related n m ∧ hop.related m s then
    Classical.choose (RankedSimulationRel.scoreMinimal hop outer n s witness)
    else RankedSimulationRel.pairScore hop outer n anchor s

theorem RankedSimulationRel.leastScore_spec (anchor : M) {n : T} {s : S}
    (related : ∃ m, outer.related n m ∧ hop.related m s) :
    (∃ m, outer.related n m ∧ hop.related m s ∧
      RankedSimulationRel.pairScore hop outer n m s = RankedSimulationRel.leastScore hop outer anchor n s) ∧
    ∀ m, outer.related n m → hop.related m s →
      RankedSimulationRel.leastScore hop outer anchor n s = RankedSimulationRel.pairScore hop outer n m s ∨
        RankedSimulationRel.lexLt hop outer (RankedSimulationRel.leastScore hop outer anchor n s)
          (RankedSimulationRel.pairScore hop outer n m s) := by
  classical
  rw [RankedSimulationRel.leastScore, dite_eq_left related]
  obtain ⟨attained, least⟩ := Classical.choose_spec (RankedSimulationRel.scoreMinimal hop outer n s related)
  refine ⟨attained, fun m last first => ?_⟩
  rcases RankedSimulationRel.lexLt_total hop outer
      (Classical.choose (RankedSimulationRel.scoreMinimal hop outer n s related))
      (RankedSimulationRel.pairScore hop outer n m s) with lower | same | higher
  · exact .inr lower
  · exact .inl same
  · exact absurd higher (least _ ⟨m, last, first, rfl⟩)

/-- **Composition through a relational middle.** A ranked simulation of the target into the
middle relation followed by a ranked simulation of the middle relation by `source` is a ranked
simulation of the target by `source`; its relation is the relational composition and its rank the
least lexicographic (hop rank, outer rank) over the middle states in between. `anchor` is any
middle state (only the type has to be inhabited); `hopGuard` discharges the outer hop's `guard`
from the next hop's relation. -/
noncomputable def RankedSimulationRel.compose (anchor : M)
    (hopGuard : ∀ {m s}, hop.related m s → guard m) : RankedSimulation edge ends source where
  related n s := ∃ m, outer.related n m ∧ hop.related m s
  Rank := hop.Rank × outer.Rank
  lt := RankedSimulationRel.lexLt hop outer
  wf := RankedSimulationRel.lexLt_wf hop outer
  trans := RankedSimulationRel.lexLt_trans hop outer
  total := RankedSimulationRel.lexLt_total hop outer
  rank := RankedSimulationRel.leastScore hop outer anchor
  continuing := by
    intro n s related output n' executed
    obtain ⟨⟨m, lastAt, firstAt, minimal⟩, _⟩ :=
      RankedSimulationRel.leastScore_spec hop outer anchor related
    obtain ⟨j, middleTrace, m', path, lastAfter, observed, lastDrop⟩ := outer.continuing lastAt (hopGuard firstAt) executed
    obtain ⟨k, trace, s', replayed, firstAfter, projected, _, firstDrop⟩ := hop.replayRel path firstAt
    refine ⟨k, trace, s', replayed, ⟨m', lastAfter, firstAfter⟩, projected.trans observed, ?_⟩
    intro zero
    have dropped : RankedSimulationRel.lexLt hop outer (RankedSimulationRel.pairScore hop outer n' m' s')
        (RankedSimulationRel.pairScore hop outer n m s) := by
      rw [RankedSimulationRel.lexLt_iff]
      cases path with
      | nil =>
        have sameSource : s' = s := by
          cases replayed with
          | nil => rfl
          | cons _ _ => omega
        subst s'
        exact .inr ⟨rfl, lastDrop rfl⟩
      | cons _ _ => exact .inl (firstDrop zero (by omega))
    show RankedSimulationRel.lexLt hop outer (RankedSimulationRel.leastScore hop outer anchor n' s')
      (RankedSimulationRel.leastScore hop outer anchor n s)
    rw [← minimal]
    rcases (RankedSimulationRel.leastScore_spec hop outer anchor ⟨m', lastAfter, firstAfter⟩).2 m'
        lastAfter firstAfter with same | lower
    · rw [same]
      exact dropped
    · exact RankedSimulationRel.lexLt_trans hop outer lower dropped
  finished := by
    intro n s related output final executed
    obtain ⟨m, lastAt, firstAt⟩ := related
    obtain ⟨j, middleTrace, m', middleLast, path, middleDone, observation⟩ :=
      outer.finished lastAt (hopGuard firstAt) executed
    obtain ⟨k, trace, s', replayed, firstAfter, projected, _, _⟩ := hop.replayRel path firstAt
    obtain ⟨k', suffix, last, halt, replayLast, finish, observed⟩ := hop.finished firstAfter middleDone
    refine ⟨k + k', trace ++ suffix, last, halt, replayed.append replayLast, finish, ?_⟩
    rw [List.append_assoc, eraseRuntimeEvents_append trace, projected, observed,
      ← eraseRuntimeEvents_append]
    exact observation

end Compose

/-! ## The backend shape: entries and progress -/

section Backend

variable {T M S : Type} {edge : T → Trace → T → Prop} {ends : T → Trace → Final → Prop}
  {midEdge : M → Trace → M → Prop} {midEnds : M → Trace → Final → Prop} {low : StepFn S}

/-- **The composed simulation, related at the entries** (`BackendSim.simulates`'s shape): the two
hops, each related at its entry, give a ranked simulation of the target into the resumed source
related at the outer entries. -/
theorem composeAt {guard : M → Prop} (outer : RankedSimulationRel edge ends midEdge midEnds guard)
    (hop : RankedSimulation midEdge midEnds (resumeStep low))
    (hopGuard : ∀ {m s}, hop.related m s → guard m)
    {t₀ : T} {m₀ : M} {s₀ : S} (startOuter : outer.related t₀ m₀) (startHop : hop.related m₀ s₀) :
    ∃ sim : RankedSimulation edge ends (resumeStep low), sim.related t₀ s₀ :=
  ⟨outer.compose hop m₀ hopGuard, m₀, startOuter, startHop⟩

/-- A target path from a related state is matched by a source segment, ending related. -/
theorem RankedSimulation.path_segment {X Y : Type} {e : X → Trace → X → Prop}
    {f : X → Trace → Final → Prop} {source : StepFn Y} (sim : RankedSimulation e f source)
    {x : X} {y : Y} (related : sim.related x y) {trace : Trace} {x' : X}
    (path : EventPath e x trace x') :
    ∃ k sourceTrace y', Segment source y k sourceTrace y' ∧
      eraseRuntimeEvents sourceTrace = eraseRuntimeEvents trace ∧ sim.related x' y' := by
  induction path generalizing y with
  | refl => exact ⟨0, [], y, .nil y, rfl, related⟩
  | step first _ ih =>
    obtain ⟨k, early, y₁, segment, after, projected, _⟩ := sim.continuing related first
    obtain ⟨k', late, y₂, rest, same, final⟩ := ih after
    exact ⟨k + k', early ++ late, y₂, segment.append rest,
      by rw [eraseRuntimeEvents_append, eraseRuntimeEvents_append, projected, same], final⟩

/-- **Progress through two hops.** From related entries, every state the target reaches takes a
step, ends, or is at a fail-stop (`failStop`: an instance-level failure such as a failed stack
growth or runtime call, which the target reports rather than steps out of), provided:
* `local_`: the first hop's local progress — a target state related to a middle state that takes
  a step or ends (and satisfies `guard`), itself takes a step, ends or fail-stops;
* `deadEnd`: the second hop's matching of dead ends — a middle state related to a source state
  that neither steps nor ends is matched by a source run reaching a stuck state;
* `safe`: the source never gets stuck from its entry.

This is stronger in its premises than `BackendSim.progress` (`Top/Obligations.lean`) as stated
today, which assumes only the boot relation: it additionally needs the two entry relations and the
source's `SafeFrom`, the premises `BackendSim.simulates` already has. Progress is only claimed when
the source itself cannot get stuck. -/
theorem progress_of_hops {guard : M → Prop} (failStop : T → Prop)
    (outer : RankedSimulationRel edge ends midEdge midEnds guard)
    (hop : RankedSimulation midEdge midEnds (resumeStep low))
    (hopGuard : ∀ {m s}, hop.related m s → guard m)
    (local_ : ∀ {t m}, outer.related t m → guard m →
      ((∃ trace m', midEdge m trace m') ∨ ∃ last final, midEnds m last final) →
      (∃ events t', edge t events t') ∨ (∃ last final, ends t last final) ∨ failStop t)
    (deadEnd : ∀ {m s}, hop.related m s → (¬ ∃ trace m', midEdge m trace m') →
      (¬ ∃ last final, midEnds m last final) →
      ∃ n trace s', Segment (resumeStep low) s n trace s' ∧ low s' = .stuck)
    {t₀ : T} {m₀ : M} {s₀ : S} (startOuter : outer.related t₀ m₀) (startHop : hop.related m₀ s₀)
    (safe : SafeFrom low s₀) :
    ∀ trace t, EventPath edge t₀ trace t →
      (∃ events t', edge t events t') ∨ (∃ last final, ends t last final) ∨ failStop t := by
  intro trace t path
  obtain ⟨k, sourceTrace, s, segment, _, m, related, hopRelated⟩ :=
    RankedSimulation.path_segment (outer.compose hop m₀ hopGuard) ⟨m₀, startOuter, startHop⟩ path
  apply local_ related (hopGuard hopRelated)
  by_contra neither
  obtain ⟨n, rest, s', tail, sourceStuck⟩ :=
    deadEnd hopRelated (fun h => neither (.inl h)) (fun h => neither (.inr h))
  exact safe _ _ _ (segment.append tail) sourceStuck

end Backend

end BeamcProofs.Top
