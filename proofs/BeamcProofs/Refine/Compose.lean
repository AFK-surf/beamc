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

F0 ledger row 21 (the first vertical slice, `proofs/F0.md`).
-/
import BeamcProofs.Refine.Resumable
import BeamcProofs.Sim.MachToIsa.EventTrace

namespace BeamcProofs.Top

open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim (EventPath)
open BeamcProofs.Opt.FullPassSound (StepFn Segment eraseRuntimeEvents eraseRuntimeEvents_append)

/-! ## The backend shape: entries and progress -/

section Backend

variable {T M S : Type} {edge : T → Trace → T → Prop} {ends : T → Trace → Final → Prop}
  {midEdge : M → Trace → M → Prop} {midEnds : M → Trace → Final → Prop} {low : StepFn S}

/-- **The composed simulation, related at the entries** (`BackendSim.simulates`'s shape): the two
hops, each related at its entry with nothing owed, give a ranked simulation of the target into the
resumed source related at the outer entries. -/
theorem composeAt {guard : M → Prop} (outer : RankedSimulationRel edge ends midEdge midEnds guard)
    (hop : RankedSimulationRel midEdge midEnds (stepEdge (resumeStep low)) (stepEnds (resumeStep low)))
    (hopGuard : ∀ {m s owed}, hop.related m s owed → guard m)
    {t₀ : T} {m₀ : M} {s₀ : S} (startOuter : outer.related t₀ m₀ []) (startHop : hop.related m₀ s₀ []) :
    ∃ sim : RankedSimulationRel edge ends (stepEdge (resumeStep low)) (stepEnds (resumeStep low)),
      sim.related t₀ s₀ [] :=
  ⟨RankedSimulationRel.compose hop outer m₀ hopGuard, (m₀, [], []), startOuter, startHop, rfl⟩

/-- A target path from a related state is matched by a source segment, ending related; the events
agree up to the lags at the two ends. -/
theorem RankedSimulationRel.path_segment {X Y : Type} {e : X → Trace → X → Prop}
    {f : X → Trace → Final → Prop} {source : StepFn Y}
    (sim : RankedSimulationRel e f (stepEdge source) (stepEnds source))
    {x : X} {y : Y} {owed : Trace} (related : sim.related x y owed) {trace : Trace} {x' : X}
    (path : EventPath e x trace x') :
    ∃ k sourceTrace y' owed', Segment source y k sourceTrace y' ∧
      eraseRuntimeEvents (owed ++ trace) = eraseRuntimeEvents (sourceTrace ++ owed') ∧
      sim.related x' y' owed' := by
  induction path generalizing y owed with
  | refl => exact ⟨0, [], y, owed, .nil y, by simp, related⟩
  | step first _ ih =>
    obtain ⟨k, early, y₁, owed₁, segment, after, projected, _⟩ := sim.continuing related trivial first
    obtain ⟨k', late, y₂, owed₂, rest, same, final⟩ := ih after
    refine ⟨k + k', early ++ late, y₂, owed₂, segment.toSegment.append rest, ?_, final⟩
    simp only [eraseRuntimeEvents_append, List.append_assoc] at projected same ⊢
    rw [← List.append_assoc, projected, List.append_assoc, same]

/-- **Progress through two hops.** From related entries, every state the target reaches takes a
step, ends, or is at a fail-stop (`failStop`, e.g. `EventABI.failStopAt`: an instance-level
failure such as an out-of-memory runtime call, which the target reports rather than steps out
of), provided:
* `local_`: the first hop's local progress — a target state related to a middle state that takes
  a step, ends or is at a permitted middle terminal (`midStop`: `MachEv.Halts`,
  `MachEv.StackExit`), and satisfies `guard`, itself takes a step, ends or fail-stops (how a
  middle `StackExit` maps to the target's terminals is the first hop's business, settled with the
  top-level statement);
* `deadEnd`: the second hop's matching of dead ends — a middle state related to a source state
  that neither steps, nor ends, nor is at a permitted middle terminal, is matched by a source run
  reaching a stuck state (permitted middle terminals have no source counterpart and need none);
* `safe`: the source never gets stuck from its entry.

This is stronger in its premises than `BackendSim.progress` (`Top/Obligations.lean`) as stated
today, which assumes only the boot relation: it additionally needs the two entry relations and the
source's `SafeFrom`, the premises `BackendSim.simulates` already has. Progress is only claimed when
the source itself cannot get stuck. -/
theorem progress_of_hops {guard : M → Prop} (failStop : T → Prop) (midStop : M → Prop)
    (outer : RankedSimulationRel edge ends midEdge midEnds guard)
    (hop : RankedSimulationRel midEdge midEnds (stepEdge (resumeStep low)) (stepEnds (resumeStep low)))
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
      (∃ events t', edge t events t') ∨ (∃ last final, ends t last final) ∨ failStop t := by
  intro trace t path
  obtain ⟨k, sourceTrace, s, owed, segment, _, ⟨_, related, hopRelated, _⟩⟩ :=
    RankedSimulationRel.path_segment (RankedSimulationRel.compose hop outer m₀ hopGuard)
      ⟨(m₀, [], []), startOuter, startHop, rfl⟩ path
  apply local_ related (hopGuard hopRelated)
  by_contra neither
  obtain ⟨n, rest, s', tail, sourceStuck⟩ :=
    deadEnd hopRelated (fun h => neither (.inl h)) (fun h => neither (.inr (.inl h)))
      (fun h => neither (.inr (.inr h)))
  exact safe _ _ _ (segment.append tail) sourceStuck

end Backend

end BeamcProofs.Top
