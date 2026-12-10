/-
# Template simulations: a relational semantics refining a resumed step function template by template

The second backend hop matches each lowered `FullSsa` instruction (or straight-line run of them) by
a template instance: a bounded sequence of `MachEv` steps during which the source does not move,
whose last step completes the instance together with one or more source steps. This file builds
the `RankedSimulationRel` of such a hop from per-step facts, independently of `MachEv`:

* `R m s` — the boundary relation, between template instances (`MachRel`);
* `Rin m s k owed` — in flight: `k` middle steps into the current instance, the source still at
  `s`, the instance having emitted `owed` that the source has not (a tail BIF call emits the BIF
  event at the call, the source with the return);
* `bound s` — no instance started at source state `s` runs `bound s` middle steps in flight.

`TemplateSim` collects the hypotheses: entering an instance at a boundary (`enter`), each middle
step in flight either staying in flight (owing its events) or completing the instance with a
source segment of at least one step emitting what is owed (`step`), the bound (`bounded`), middle
ends (`ends`), and the source emitting what is owed (`realize`). `TemplateSim.sim` is the ranked
simulation (`related m s owed := ∃ k, Rin m s k owed`, rank `bound s - k` for the greatest such
`k`); `TemplateSim.deadEnd` gives the dead-end matching
`progress_of_hops` asks of the second hop, from a local fact about stuck in-flight states.

F0 ledger row 21 (the first vertical slice, `proofs/F0.md`).
-/
import BeamcProofs.Refine.Compose

namespace BeamcProofs.Top

open BeamcProofs.Spec FullMachine
open BeamcProofs.Opt.FullPassSound (StepFn Segment eraseRuntimeEvents)

/-- **The hypotheses of a template simulation.** -/
structure TemplateSim {M S : Type} (midEdge : M → Trace → M → Prop)
    (midEnds : M → Trace → Final → Prop) (low : StepFn S)
    (R : M → S → Prop) (Rin : M → S → Nat → Trace → Prop) (bound : S → Nat) : Prop where
  /-- At a boundary an instance starts, owing nothing. -/
  enter : ∀ {m s}, R m s → Rin m s 0 []
  /-- In flight, an instance has run fewer than `bound s` middle steps. -/
  bounded : ∀ {m s k owed}, Rin m s k owed → k < bound s
  /-- A middle step in flight stays in flight, owing its events too, or completes the instance
  with at least one source step emitting what was owed and the step's events. -/
  step : ∀ {m s k owed}, Rin m s k owed → ∀ {trace m'}, midEdge m trace m' →
    Rin m' s (k + 1) (owed ++ trace) ∨
      ∃ n sourceTrace s', 0 < n ∧ Segment (resumeStep low) s n sourceTrace s' ∧
        eraseRuntimeEvents sourceTrace = eraseRuntimeEvents (owed ++ trace) ∧ R m' s'
  /-- A middle end in flight is matched by a source run ending in the same result, emitting what
  was owed and the end's events. -/
  ends : ∀ {m s k owed}, Rin m s k owed → ∀ {output final}, midEnds m output final →
    ∃ n before last s', Segment (resumeStep low) s n before s' ∧ resumeStep low s' = .done last final ∧
      eraseRuntimeEvents (before ++ last) = eraseRuntimeEvents (owed ++ output)
  /-- What an instance in flight owes, the source emits from `s` (a tail BIF call: the source
  step at `s` is the `.done` emitting the BIF event and the return). -/
  realize : ∀ {m s k owed}, Rin m s k owed → owed ≠ [] →
    Realized (stepEdge (resumeStep low)) (stepEnds (resumeStep low)) s owed

namespace TemplateSim

variable {M S : Type} {midEdge : M → Trace → M → Prop} {midEnds : M → Trace → Final → Prop}
  {low : StepFn S} {R : M → S → Prop} {Rin : M → S → Nat → Trace → Prop} {bound : S → Nat}

/-- How far the current instance has run: the greatest `k` in flight (bounded by `bound s`). -/
noncomputable def depth (Rin : M → S → Nat → Trace → Prop) (bound : S → Nat) (m : M) (s : S)
    (owed : Trace) : Nat := by
  classical
  exact Nat.findGreatest (fun k => Rin m s k owed) (bound s)

theorem depth_spec (h : TemplateSim midEdge midEnds low R Rin bound) {m : M} {s : S} {k : Nat}
    {owed : Trace} (hk : Rin m s k owed) :
    Rin m s (depth Rin bound m s owed) owed ∧ k ≤ depth Rin bound m s owed := by
  classical
  have le : k ≤ bound s := Nat.le_of_lt (h.bounded hk)
  exact ⟨Nat.findGreatest_spec (P := fun k => Rin m s k owed) le hk, Nat.le_findGreatest le hk⟩

/-- **The ranked simulation of a template hop**, lagging by what the instance in flight owes. -/
noncomputable def sim (h : TemplateSim midEdge midEnds low R Rin bound) :
    RankedSimulationRel midEdge midEnds (stepEdge (resumeStep low)) (stepEnds (resumeStep low)) where
  related m s owed := ∃ k, Rin m s k owed
  Rank := Nat
  lt := (· < ·)
  wf := Nat.lt_wfRel.wf
  trans := Nat.lt_trans
  total := Nat.lt_trichotomy
  rank m s owed := bound s - depth Rin bound m s owed
  continuing := by
    intro m s owed related _ trace m' executed
    obtain ⟨k, hk⟩ := related
    obtain ⟨deep, _⟩ := h.depth_spec hk
    rcases h.step deep executed with inFlight | ⟨n, sourceTrace, s', positive, segment, events, boundary⟩
    · refine ⟨0, [], s, owed ++ trace, .nil s, ⟨_, inFlight⟩, by simp, fun _ => ?_⟩
      obtain ⟨_, deeper⟩ := h.depth_spec inFlight
      have below := h.bounded inFlight
      have below' := h.bounded (h.depth_spec inFlight).1
      show bound s - depth Rin bound m' s (owed ++ trace) < bound s - depth Rin bound m s owed
      omega
    · exact ⟨n, sourceTrace, s', [], segment.toRelSeg, ⟨0, h.enter boundary⟩,
        by simpa using events.symm, fun zero => absurd zero (by omega)⟩
  finished := by
    intro m s owed related _ output final executed
    obtain ⟨k, hk⟩ := related
    obtain ⟨n, before, last, s', segment, done, events⟩ := h.ends hk executed
    exact ⟨n, before, s', last, segment.toRelSeg, done, events⟩
  realize := by
    intro m s owed related _ owes
    obtain ⟨k, hk⟩ := related
    exact h.realize hk owes

/-- A boundary is related, owing nothing. -/
theorem sim_related (h : TemplateSim midEdge midEnds low R Rin bound) {m : M} {s : S}
    (boundary : R m s) : h.sim.related m s [] :=
  ⟨0, h.enter boundary⟩

/-- **Dead ends.** If an in-flight middle state that neither steps, nor ends, nor is at a permitted
middle terminal (`midStop`) sits over a source state that is stuck now or after one step, the dead
end is matched by a stuck source run (the `deadEnd` premise of `progress_of_hops`). -/
theorem deadEnd (h : TemplateSim midEdge midEnds low R Rin bound) (midStop : M → Prop)
    (stuckLocal : ∀ {m s k owed}, Rin m s k owed → (¬ ∃ trace m', midEdge m trace m') →
      (¬ ∃ last final, midEnds m last final) → ¬ midStop m →
      low s = .stuck ∨ ∃ trace s', resumeStep low s = .next trace s' ∧ low s' = .stuck)
    {m : M} {s : S} {owed : Trace} (related : h.sim.related m s owed)
    (noStep : ¬ ∃ trace m', midEdge m trace m') (noEnd : ¬ ∃ last final, midEnds m last final)
    (noStop : ¬ midStop m) :
    ∃ n trace s', Segment (resumeStep low) s n trace s' ∧ low s' = .stuck := by
  obtain ⟨k, hk⟩ := related
  rcases stuckLocal hk noStep noEnd noStop with now | ⟨trace, s', next, later⟩
  · exact ⟨0, [], s, .nil s, now⟩
  · exact ⟨1, trace ++ [], s', .cons next (.nil s'), later⟩

end TemplateSim

end BeamcProofs.Top
