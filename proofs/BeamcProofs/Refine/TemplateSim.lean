/-
# Template simulations: a relational semantics refining a resumed step function template by template

The second backend hop matches each lowered `FullSsa` instruction (or straight-line run of them) by
a template instance: a bounded sequence of `MachEv` steps during which the source does not move,
whose last step completes the instance together with one or more source steps. This file builds
the `RankedSimulationRel` of such a hop from per-step facts, independently of `MachEv`:

* `R m s` — the boundary relation, between template instances (`MachRel`);
* `Rin m s owed` — in flight: inside the current instance, the source still at `s`, the instance
  having emitted `owed` that the source has not (a tail BIF call emits the BIF event at the call,
  the source with the return);
* `remaining m s owed` — a measure of the in-flight state, in a well-founded total order `lt`,
  that every in-flight middle step decreases. It depends on the middle state, not only on `s` (a
  yield cold path taken or not changes it), and need not be a `Nat` (past a runtime call or a
  frame entry the middle relation branches infinitely, so a lexicographic `Nat × Nat` measure).

`TemplateSim` collects the hypotheses: entering an instance at a boundary (`enter`), each middle
step in flight either staying in flight (owing its events, `remaining` dropping) or completing the
instance with a source segment of at least one step emitting what is owed (`step`), middle ends
(`ends`, up to exit stack traces: `EndsUpTo`), and the source emitting what is owed (`realize`). `TemplateSim.sim` is the ranked
simulation (`related := Rin`, rank `remaining`, order `lt`); `TemplateSim.deadEnd` gives the dead-end matching
`progress_of_hops` asks of the second hop, from a local fact about stuck in-flight states.

F0 ledger row 21 (the first vertical slice, `proofs/F0.md`).
-/
import BeamcProofs.Refine.Compose
import BeamcProofs.Refine.EndsUpTo

namespace BeamcProofs.Top

open BeamcProofs.Spec FullMachine
open BeamcProofs.Opt.FullPassSound (StepFn Segment eraseInternalEvents)

/-- **The hypotheses of a template simulation.** -/
structure TemplateSim {M S : Type} (midEdge : M → Trace → M → Prop)
    (midEnds : M → Trace → Final → Prop) (low : StepFn S)
    (R : M → S → Prop) (Rin : M → S → Trace → Prop) {ρ : Type} (lt : ρ → ρ → Prop)
    (remaining : M → S → Trace → ρ) : Prop where
  /-- The order of the measure: well-founded, transitive and total. -/
  wf : WellFounded lt
  trans : ∀ {a b c}, lt a b → lt b c → lt a c
  total : ∀ a b, lt a b ∨ a = b ∨ lt b a
  /-- At a boundary an instance starts, owing nothing. -/
  enter : ∀ {m s}, R m s → Rin m s []
  /-- A middle step in flight stays in flight, owing its events too, with less `remaining`, or
  completes the instance with at least one source step emitting what was owed and the step's
  events. -/
  step : ∀ {m s owed}, Rin m s owed → ∀ {trace m'}, midEdge m trace m' →
    (Rin m' s (owed ++ trace) ∧ lt (remaining m' s (owed ++ trace)) (remaining m s owed)) ∨
      ∃ n sourceTrace s', 0 < n ∧ Segment (resumeStep low) s n sourceTrace s' ∧
        eraseInternalEvents sourceTrace = eraseInternalEvents (owed ++ trace) ∧ R m' s'
  /-- A middle end in flight is matched by a source run ending in the same result up to exit
  stack traces (`EndsUpTo`, `SCOPE-STACKTRACE`), emitting what was owed and the end's events. Only
  the end is compared up to stack traces: the events before it are matched exactly. -/
  ends : ∀ {m s owed}, Rin m s owed → ∀ {output final}, midEnds m output final →
    ∃ n before last s', Segment (resumeStep low) s n before s' ∧
      EndsUpTo (stepEnds (resumeStep low)) s' last final ∧
      eraseInternalEvents (before ++ last) = eraseInternalEvents (owed ++ output)
  /-- What an instance in flight owes, the source emits from `s` (a tail BIF call: the source
  step at `s` is the `.done` emitting the BIF event and the return). -/
  realize : ∀ {m s owed}, Rin m s owed → owed ≠ [] →
    Realized (stepEdge (resumeStep low)) (stepEnds (resumeStep low)) s owed

namespace TemplateSim

variable {M S : Type} {midEdge : M → Trace → M → Prop} {midEnds : M → Trace → Final → Prop}
  {low : StepFn S} {R : M → S → Prop} {Rin : M → S → Trace → Prop} {ρ : Type}
  {lt : ρ → ρ → Prop} {remaining : M → S → Trace → ρ}

/-- **The ranked simulation of a template hop**, lagging by what the instance in flight owes. -/
def sim (h : TemplateSim midEdge midEnds low R Rin lt remaining) :
    RankedSimulationRel midEdge midEnds (stepEdge (resumeStep low))
      (EndsUpTo (stepEnds (resumeStep low))) where
  related := Rin
  Rank := ρ
  lt := lt
  wf := h.wf
  trans := h.trans
  total := h.total
  rank := remaining
  continuing := by
    intro m s owed related _ trace m' executed
    rcases h.step related executed with ⟨inFlight, lower⟩ | ⟨n, sourceTrace, s', positive, segment, events, boundary⟩
    · exact ⟨0, [], s, owed ++ trace, .nil s, inFlight, by simp, fun _ => lower⟩
    · exact ⟨n, sourceTrace, s', [], segment.toRelSeg, h.enter boundary,
        by simpa using events.symm, fun zero => absurd zero (by omega)⟩
  finished := by
    intro m s owed related _ output final executed
    obtain ⟨n, before, last, s', segment, done, events⟩ := h.ends related executed
    exact ⟨n, before, s', last, segment.toRelSeg, done, events⟩
  realize := by
    intro m s owed related _ owes
    obtain ⟨k, trace, s', path, covered | ⟨last, final, done, covered⟩⟩ := h.realize related owes
    · exact ⟨k, trace, s', path, .inl covered⟩
    · exact ⟨k, trace, s', path, .inr ⟨last, final, EndsUpTo.exact done, covered⟩⟩

/-- A boundary is related, owing nothing. -/
theorem sim_related (h : TemplateSim midEdge midEnds low R Rin lt remaining) {m : M} {s : S}
    (boundary : R m s) : h.sim.related m s [] :=
  h.enter boundary

/-- **Dead ends.** If an in-flight middle state that neither steps, nor ends, nor is at a permitted
middle terminal (`midStop`) sits over a source state that is stuck now or after one step, the dead
end is matched by a stuck source run (the `deadEnd` premise of `progress_of_hops`). -/
theorem deadEnd (h : TemplateSim midEdge midEnds low R Rin lt remaining) (midStop : M → Prop)
    (stuckLocal : ∀ {m s owed}, Rin m s owed → (¬ ∃ trace m', midEdge m trace m') →
      (¬ ∃ last final, midEnds m last final) → ¬ midStop m →
      low s = .stuck ∨ ∃ trace s', resumeStep low s = .next trace s' ∧ low s' = .stuck)
    {m : M} {s : S} {owed : Trace} (related : h.sim.related m s owed)
    (noStep : ¬ ∃ trace m', midEdge m trace m') (noEnd : ¬ ∃ last final, midEnds m last final)
    (noStop : ¬ midStop m) :
    ∃ n trace s', Segment (resumeStep low) s n trace s' ∧ low s' = .stuck := by
  rcases stuckLocal related noStep noEnd noStop with now | ⟨trace, s', next, later⟩
  · exact ⟨0, [], s, .nil s, now⟩
  · exact ⟨1, trace ++ [], s', .cons next (.nil s'), later⟩

end TemplateSim

end BeamcProofs.Top
