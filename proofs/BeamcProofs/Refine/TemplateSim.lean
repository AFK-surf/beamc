/-
# Template simulations: a relational semantics refining a resumed step function template by template

The second backend hop matches each lowered `FullSsa` instruction (or straight-line run of them) by
a template instance: a bounded sequence of `MachEv` steps during which the source does not move,
whose last step completes the instance together with one or more source steps. This file builds
the `RankedSimulation` of such a hop from per-step facts, independently of `MachEv`:

* `R m s` — the boundary relation, between template instances (`MachRel`);
* `Rin m s k` — in flight: `k` middle steps into the current instance, the source still at `s`;
* `bound s` — no instance started at source state `s` runs `bound s` middle steps in flight.

`TemplateSim` collects the hypotheses: entering an instance at a boundary (`enter`), each middle
step in flight either staying in flight with no language-level events or completing the instance
with a source segment of at least one step (`step`), the bound (`bounded`), and middle ends
(`ends`). `TemplateSim.sim` is the ranked simulation (`related := ∃ k, Rin m s k`, rank
`bound s - k` for the greatest such `k`); `TemplateSim.deadEnd` gives the dead-end matching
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
    (R : M → S → Prop) (Rin : M → S → Nat → Prop) (bound : S → Nat) : Prop where
  /-- At a boundary an instance starts. -/
  enter : ∀ {m s}, R m s → Rin m s 0
  /-- In flight, an instance has run fewer than `bound s` middle steps. -/
  bounded : ∀ {m s k}, Rin m s k → k < bound s
  /-- A middle step in flight stays in flight without language-level events, or completes the
  instance with at least one source step and the same language-level events. -/
  step : ∀ {m s k}, Rin m s k → ∀ {trace m'}, midEdge m trace m' →
    (Rin m' s (k + 1) ∧ eraseRuntimeEvents trace = []) ∨
      ∃ n sourceTrace s', 0 < n ∧ Segment (resumeStep low) s n sourceTrace s' ∧
        eraseRuntimeEvents sourceTrace = eraseRuntimeEvents trace ∧ R m' s'
  /-- A middle end in flight is matched by a source run ending in the same result. -/
  ends : ∀ {m s k}, Rin m s k → ∀ {output final}, midEnds m output final →
    ∃ n before last s', Segment (resumeStep low) s n before s' ∧ resumeStep low s' = .done last final ∧
      eraseRuntimeEvents (before ++ last) = eraseRuntimeEvents output

namespace TemplateSim

variable {M S : Type} {midEdge : M → Trace → M → Prop} {midEnds : M → Trace → Final → Prop}
  {low : StepFn S} {R : M → S → Prop} {Rin : M → S → Nat → Prop} {bound : S → Nat}

/-- How far the current instance has run: the greatest `k` in flight (bounded by `bound s`). -/
noncomputable def depth (Rin : M → S → Nat → Prop) (bound : S → Nat) (m : M) (s : S) : Nat := by
  classical
  exact Nat.findGreatest (fun k => Rin m s k) (bound s)

theorem depth_spec (h : TemplateSim midEdge midEnds low R Rin bound) {m : M} {s : S} {k : Nat}
    (hk : Rin m s k) : Rin m s (depth Rin bound m s) ∧ k ≤ depth Rin bound m s := by
  classical
  have le : k ≤ bound s := Nat.le_of_lt (h.bounded hk)
  exact ⟨Nat.findGreatest_spec (P := fun k => Rin m s k) le hk, Nat.le_findGreatest le hk⟩

/-- **The ranked simulation of a template hop.** -/
noncomputable def sim (h : TemplateSim midEdge midEnds low R Rin bound) :
    RankedSimulation midEdge midEnds (resumeStep low) where
  related m s := ∃ k, Rin m s k
  Rank := Nat
  lt := (· < ·)
  wf := Nat.lt_wfRel.wf
  trans := Nat.lt_trans
  total := Nat.lt_trichotomy
  rank m s := bound s - depth Rin bound m s
  continuing := by
    intro m s related trace m' executed
    obtain ⟨k, hk⟩ := related
    obtain ⟨deep, _⟩ := h.depth_spec hk
    rcases h.step deep executed with ⟨inFlight, silent⟩ | ⟨n, sourceTrace, s', positive, segment, events, boundary⟩
    · refine ⟨0, [], s, .nil s, ⟨_, inFlight⟩, by rw [silent]; rfl, fun _ => ?_⟩
      obtain ⟨_, deeper⟩ := h.depth_spec inFlight
      have below := h.bounded inFlight
      have below' := h.bounded (h.depth_spec inFlight).1
      show bound s - depth Rin bound m' s < bound s - depth Rin bound m s
      omega
    · exact ⟨n, sourceTrace, s', segment, ⟨0, h.enter boundary⟩, events, fun zero => absurd zero (by omega)⟩
  finished := by
    intro m s related output final executed
    obtain ⟨k, hk⟩ := related
    exact h.ends hk executed

/-- A boundary is related. -/
theorem sim_related (h : TemplateSim midEdge midEnds low R Rin bound) {m : M} {s : S}
    (boundary : R m s) : h.sim.related m s :=
  ⟨0, h.enter boundary⟩

/-- **Dead ends.** If an in-flight middle state that neither steps nor ends sits over a source
state that is stuck now or after one step, the dead end is matched by a stuck source run (the
`deadEnd` premise of `progress_of_hops`). -/
theorem deadEnd (h : TemplateSim midEdge midEnds low R Rin bound)
    (stuckLocal : ∀ {m s k}, Rin m s k → (¬ ∃ trace m', midEdge m trace m') →
      (¬ ∃ last final, midEnds m last final) →
      low s = .stuck ∨ ∃ trace s', resumeStep low s = .next trace s' ∧ low s' = .stuck)
    {m : M} {s : S} (related : h.sim.related m s) (noStep : ¬ ∃ trace m', midEdge m trace m')
    (noEnd : ¬ ∃ last final, midEnds m last final) :
    ∃ n trace s', Segment (resumeStep low) s n trace s' ∧ low s' = .stuck := by
  obtain ⟨k, hk⟩ := related
  rcases stuckLocal hk noStep noEnd with now | ⟨trace, s', next, later⟩
  · exact ⟨0, [], s, .nil s, now⟩
  · exact ⟨1, trace ++ [], s', .cons next (.nil s'), later⟩

end TemplateSim

end BeamcProofs.Top
