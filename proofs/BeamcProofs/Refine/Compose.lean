/-
# Composing a hop into a relational middle semantics with a hop out of it

The backend reaches the lowered program in two hops: the native edges into the middle semantics
`MachEv`, and `MachEv` into the resumed lowered `FullSsa` program. `MachEv` is a *relation*
(`MachEvStep`, with `MachEv.Ends`), not a step function: registers the ABI havocs across calls and
the spill area a frame entry leaves unconstrained take any value, and the native state need not
match a chosen successor. So the first hop is a `RankedSimulationRel`, a ranked simulation whose
source is a relation (a target step is matched by a counted path of middle steps, `RelSeg`), and
the second a `RankedSimulationRel` whose target edges are the middle relation and whose source is
the resumed step function's edges. Either may lag (`owed`: a tail BIF call emits the BIF event on
the native call edge, the lowered program in its final step).

* `RankedSimulationRel.compose` (in `Refine/Resumable.lean`, where `RankedSimulation.thenHop` is
  its special case with a deterministic middle): the two compose into a `RankedSimulationRel` of the
  target into the resumed source (relational composition; rank the least lexicographic (second,
  first) score over the middle states in between).
* `composeAt`: the same, related at the two entries given as explicit premises (the shape of
  `BackendSim.simulates`).
* `progress_of_hops`: progress does not follow from a simulation; it follows from the first hop's
  local progress (a target state related to a middle state that steps or ends steps or ends), the
  second hop's matching of middle dead ends by stuck source runs, and the source's safety.
  `progress_of_hops_avoid` asks the first hop only about middle states with no dead state (`bad`,
  e.g. `MachEv`'s `fault`) ahead (`hop_noBadAhead`: a middle path to a dead state is replayed by
  the second hop into a stuck source run).

F0 ledger row 21 (the first vertical slice, `proofs/F0.md`).
-/
import BeamcProofs.Refine.Resumable
import BeamcProofs.Sim.MachToIsa.EventTrace

namespace BeamcProofs.Top

open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim (EventPath)
open BeamcProofs.Opt.FullPassSound (StepFn Segment eraseInternalEvents eraseInternalEvents_append)

/-! ## The backend shape: entries and progress -/

section Backend

variable {T M S : Type} {edge : T → Trace → T → Prop} {ends : T → Trace → Final → Prop}
  {midEdge : M → Trace → M → Prop} {midEnds : M → Trace → Final → Prop} {low : StepFn S}
  {lowEnds : S → Trace → Final → Prop}

/-- **The composed simulation, related at the entries** (`BackendSim.simulates`'s shape): the two
hops, each related at its entry with nothing owed, give a ranked simulation of the target into the
resumed source related at the outer entries. The source's ends `lowEnds` are the second hop's
(`stepEnds`, or `EndsUpTo` of it for a hop that matches exits up to stack traces). -/
theorem composeAt {guard : M → Prop} (outer : RankedSimulationRel edge ends midEdge midEnds guard)
    (hop : RankedSimulationRel midEdge midEnds (stepEdge (resumeStep low)) lowEnds)
    (hopGuard : ∀ {m s owed}, hop.related m s owed → guard m)
    {t₀ : T} {m₀ : M} {s₀ : S} (startOuter : outer.related t₀ m₀ []) (startHop : hop.related m₀ s₀ []) :
    ∃ sim : RankedSimulationRel edge ends (stepEdge (resumeStep low)) lowEnds,
      sim.related t₀ s₀ [] :=
  ⟨RankedSimulationRel.compose hop outer m₀ hopGuard, (m₀, [], []), startOuter, startHop, rfl⟩

/-- A target path from a related state is matched by a source segment, ending related; the events
agree up to the lags at the two ends. -/
theorem RankedSimulationRel.path_segment {X Y : Type} {e : X → Trace → X → Prop}
    {f : X → Trace → Final → Prop} {source : StepFn Y}
    {g : Y → Trace → Final → Prop} (sim : RankedSimulationRel e f (stepEdge source) g)
    {x : X} {y : Y} {owed : Trace} (related : sim.related x y owed) {trace : Trace} {x' : X}
    (path : EventPath e x trace x') :
    ∃ k sourceTrace y' owed', Segment source y k sourceTrace y' ∧
      eraseInternalEvents (owed ++ trace) = eraseInternalEvents (sourceTrace ++ owed') ∧
      sim.related x' y' owed' := by
  induction path generalizing y owed with
  | refl => exact ⟨0, [], y, owed, .nil y, by simp, related⟩
  | step first _ ih =>
    obtain ⟨k, early, y₁, owed₁, segment, after, projected, _⟩ := sim.continuing related trivial first
    obtain ⟨k', late, y₂, owed₂, rest, same, final⟩ := ih after
    refine ⟨k + k', early ++ late, y₂, owed₂, segment.toSegment.append rest, ?_, final⟩
    simp only [eraseInternalEvents_append, List.append_assoc] at projected same ⊢
    rw [← List.append_assoc, projected, List.append_assoc, same]

/-- **No dead state ahead of a hop-related state.** A middle state related by the second hop to a
source state reached from a safe entry reaches no `bad` state (a dead one: no edge, no end, not a
permitted middle terminal) by any counted middle path: the hop replays the path into the source
(`RankedSimulationRel.replay`), and the dead end there is matched by a stuck source run
(`deadEnd`), which `safe` excludes. -/
theorem hop_noBadAhead (midStop : M → Prop) (bad : M → Prop)
    (badDead : ∀ {m}, bad m → (¬ ∃ trace m', midEdge m trace m') ∧
      (¬ ∃ last final, midEnds m last final) ∧ ¬ midStop m)
    (hop : RankedSimulationRel midEdge midEnds (stepEdge (resumeStep low)) lowEnds)
    (deadEnd : ∀ {m s owed}, hop.related m s owed → (¬ ∃ trace m', midEdge m trace m') →
      (¬ ∃ last final, midEnds m last final) → ¬ midStop m →
      ∃ n trace s', Segment (resumeStep low) s n trace s' ∧ low s' = .stuck)
    {s₀ s : S} {n : Nat} {before : Trace} (reached : Segment (resumeStep low) s₀ n before s)
    {m : M} {owed : Trace} (related : hop.related m s owed) (safe : SafeFrom low s₀) :
    ∀ k trace m', RelSeg midEdge m k trace m' → ¬ bad m' := by
  intro k trace m' path isBad
  obtain ⟨_, _, x', _, replayed, related', _, _⟩ := hop.replay path related
  obtain ⟨dead, deadEnds, deadStop⟩ := badDead isBad
  obtain ⟨_, _, _, tail, sourceStuck⟩ := deadEnd related' dead deadEnds deadStop
  exact safe _ _ _ ((reached.append replayed.toSegment).append tail) sourceStuck

/-- Every middle state a middle path reaches from `m` satisfies `guard`. -/
def GuardAhead (midEdge : M → Trace → M → Prop) (guard : M → Prop) (m : M) : Prop :=
  ∀ k trace m', RelSeg midEdge m k trace m' → guard m'

/-- `GuardAhead` holds after a middle step. -/
theorem GuardAhead.step {guard : M → Prop} {m m' : M} {tr : Trace} (ahead : GuardAhead midEdge guard m)
    (e : midEdge m tr m') : GuardAhead midEdge guard m' :=
  fun k trace m'' path => ahead (k + 1) (tr ++ trace) m'' (.cons e path)

/-- **The guard ahead of a hop-related state** (lead ruling 12-12 09:48): the second hop simulates
every middle step, so every middle path from a related state is replayed into the source and ends
related (`RankedSimulationRel.replay`); a related state satisfies the guard (`hopGuard`, the second
hop's obligation). The first hop's invariant (`runningPlan_of`'s `guardNext`) reads it. -/
theorem guardAhead_of_machSim {guard : M → Prop} {lowEnds : S → Trace → Final → Prop}
    (hop : RankedSimulationRel midEdge midEnds (stepEdge (resumeStep low)) lowEnds)
    (hopGuard : ∀ {m s owed}, hop.related m s owed → guard m)
    {m : M} {s : S} {owed : Trace} (related : hop.related m s owed) : GuardAhead midEdge guard m := by
  intro k trace m' path
  obtain ⟨_, _, _, _, _, related', _, _⟩ := hop.replay path related
  exact hopGuard related'

/-- **Progress through two hops, with no dead state ahead.** From related entries, every state
the target reaches takes a step, ends, or is at a fail-stop (`failStop`, e.g.
`EventABI.failStopAt`: an instance-level failure such as an out-of-memory runtime call, which the
target reports rather than steps out of), provided:
* `local_`: the first hop's local progress — a target state related to a middle state that
  reaches no `bad` state by any middle path (`NoBadAhead`, supplied here by `hop_noBadAhead`) and
  takes a step, ends or is at a permitted middle terminal (`midStop`: `MachEv.Halts`,
  `MachEv.StackExit`, `MachEv.Killed`), and satisfies `guard`, itself takes a step, ends or fail-stops (how a
  middle `StackExit` maps to the target's terminals is the first hop's business, settled with the
  top-level statement);
* `badDead`: a `bad` middle state is dead — no edge, no end, not a permitted middle terminal (on
  F0, `MachEv`'s `fault` after a `Trap`, `Sim/F0/Hop.lean` `fault_dead`);
* `deadEnd`: the second hop's matching of dead ends — a middle state related to a source state
  that neither steps, nor ends, nor is at a permitted middle terminal, is matched by a source run
  reaching a stuck state (permitted middle terminals have no source counterpart and need none);
* `safe`: the source never gets stuck from its entry.

`NoBadAhead` is a conjunct of `local_`'s whole premise: a first hop that merges several middle steps
into one target step (a silent op before a `Trap`) may face a target state already at the dead
end's counterpart while the middle state is still steps before it.

Its premises match `BackendSim.progress` (`Top/Obligations.lean`), which, like
`BackendSim.simulates`, takes the lowered entry and the lowered program's `SafeFrom` there.
Progress is only claimed when the source itself cannot get stuck. -/
theorem progress_of_hops_avoid {guard : M → Prop} (failStop : T → Prop) (midStop : M → Prop)
    (bad : M → Prop)
    (badDead : ∀ {m}, bad m → (¬ ∃ trace m', midEdge m trace m') ∧
      (¬ ∃ last final, midEnds m last final) ∧ ¬ midStop m)
    (outer : RankedSimulationRel edge ends midEdge midEnds guard)
    (hop : RankedSimulationRel midEdge midEnds (stepEdge (resumeStep low)) lowEnds)
    (hopGuard : ∀ {m s owed}, hop.related m s owed → guard m)
    (local_ : ∀ {t m owed}, outer.related t m owed → guard m →
      (∀ k trace m', RelSeg midEdge m k trace m' → ¬ bad m') →
      ((∃ trace m', midEdge m trace m') ∨ (∃ last final, midEnds m last final) ∨ midStop m) →
      (∃ events t', edge t events t') ∨ (∃ last final, ends t last final) ∨ failStop t)
    (deadEnd : ∀ {m s owed}, hop.related m s owed → (¬ ∃ trace m', midEdge m trace m') →
      (¬ ∃ last final, midEnds m last final) → ¬ midStop m →
      ∃ n trace s', Segment (resumeStep low) s n trace s' ∧ low s' = .stuck)
    {t₀ : T} {m₀ : M} {s₀ : S} (startOuter : outer.related t₀ m₀ []) (startHop : hop.related m₀ s₀ [])
    (safe : SafeFrom low s₀) :
    ∀ trace t, EventPath edge t₀ trace t →
      (∃ events t', edge t events t') ∨ (∃ last final, ends t last final) ∨ failStop t := by
  intro trace t path
  obtain ⟨k, sourceTrace, s, owed, segment, _, ⟨_, related, hopRelated, _⟩⟩ :=
    RankedSimulationRel.path_segment (RankedSimulationRel.compose hop outer m₀ hopGuard)
      ⟨(m₀, [], []), startOuter, startHop, rfl⟩ path
  apply local_ related (hopGuard hopRelated)
    (hop_noBadAhead midStop bad badDead hop deadEnd segment hopRelated safe)
  by_contra neither
  obtain ⟨n, rest, s', tail, sourceStuck⟩ :=
    deadEnd hopRelated (fun h => neither (.inl h)) (fun h => neither (.inr (.inl h)))
      (fun h => neither (.inr (.inr h)))
  exact safe _ _ _ (segment.append tail) sourceStuck

/-- **Progress through two hops** (`progress_of_hops_avoid` with no `bad` middle state): `local_`
needs no `NoBadAhead`. -/
theorem progress_of_hops {guard : M → Prop} (failStop : T → Prop) (midStop : M → Prop)
    (outer : RankedSimulationRel edge ends midEdge midEnds guard)
    (hop : RankedSimulationRel midEdge midEnds (stepEdge (resumeStep low)) lowEnds)
    (hopGuard : ∀ {m s owed}, hop.related m s owed → guard m)
    (local_ : ∀ {t m owed}, outer.related t m owed → guard m →
      ((∃ trace m', midEdge m trace m') ∨ (∃ last final, midEnds m last final) ∨ midStop m) →
      (∃ events t', edge t events t') ∨ (∃ last final, ends t last final) ∨ failStop t)
    (deadEnd : ∀ {m s owed}, hop.related m s owed → (¬ ∃ trace m', midEdge m trace m') →
      (¬ ∃ last final, midEnds m last final) → ¬ midStop m →
      ∃ n trace s', Segment (resumeStep low) s n trace s' ∧ low s' = .stuck)
    {t₀ : T} {m₀ : M} {s₀ : S} (startOuter : outer.related t₀ m₀ []) (startHop : hop.related m₀ s₀ [])
    (safe : SafeFrom low s₀) :
    ∀ trace t, EventPath edge t₀ trace t →
      (∃ events t', edge t events t') ∨ (∃ last final, ends t last final) ∨ failStop t :=
  progress_of_hops_avoid failStop midStop (fun _ => False) (fun h => h.elim) outer hop hopGuard
    (fun related guarded _ live => local_ related guarded live) deadEnd startOuter startHop safe

end Backend

end BeamcProofs.Top
