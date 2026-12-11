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
(`ends`), and the source emitting what is owed (`realize`).

**Ends are matched up to the stack traces of exits** (`SCOPE-STACKTRACE`, `Refine/Strip.lean`):
the source run ends with the same result once both exits' stack traces are dropped (`DoneUpTo`),
since beamrt records the real frames and the source the raise operand. So the hop is a simulation
between the stripped semantics: `TemplateSim.simUpTo` is the ranked simulation with exact middle
steps and the source's ends up to the stack trace (`related := Rin`, rank `remaining`, order
`lt`), and `TemplateSim.sim` is it stripped (`RankedSimulationRel.strip`), between
`stripEdge midEdge` / `stripEnds midEnds` and the resumed `stripStep low`. `TemplateSim.deadEnd`
gives the dead-end matching `progress_of_hops` asks of the second hop, from a local fact about
stuck in-flight states.

F0 ledger row 21 (the first vertical slice, `proofs/F0.md`).
-/
import BeamcProofs.Refine.Compose
import BeamcProofs.Refine.Strip

namespace BeamcProofs.Top

open BeamcProofs.Spec FullMachine
open BeamcProofs.Opt.FullPassSound (StepFn Segment eraseRuntimeEvents)

/-- **A source state ends up to the stack traces of exits**: `step s` is `.done` with the same
events and final result once every exit's stack trace is dropped (`Event.strip`, `Final.strip`). -/
def DoneUpTo {S : Type} (step : StepFn S) (s : S) (last : Trace) (final : Final) : Prop :=
  ∃ last' final', step s = .done last' final' ∧ last.map Event.strip = last'.map Event.strip ∧
    final.strip = final'.strip

theorem DoneUpTo.exact {S : Type} {step : StepFn S} {s : S} {last : Trace} {final : Final}
    (done : step s = .done last final) : DoneUpTo step s last final :=
  ⟨last, final, done, rfl, rfl⟩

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
        eraseRuntimeEvents sourceTrace = eraseRuntimeEvents (owed ++ trace) ∧ R m' s'
  /-- A middle end in flight is matched by a source run ending in the same result up to the stack
  traces of exits (`DoneUpTo`), emitting what was owed and the end's events. -/
  ends : ∀ {m s owed}, Rin m s owed → ∀ {output final}, midEnds m output final →
    ∃ n before last s', Segment (resumeStep low) s n before s' ∧ DoneUpTo (resumeStep low) s' last final ∧
      eraseRuntimeEvents (before ++ last) = eraseRuntimeEvents (owed ++ output)
  /-- What an instance in flight owes, the source emits from `s` (a tail BIF call: the source
  step at `s` is the `.done` emitting the BIF event and the return). -/
  realize : ∀ {m s owed}, Rin m s owed → owed ≠ [] →
    Realized (stepEdge (resumeStep low)) (stepEnds (resumeStep low)) s owed

namespace TemplateSim

variable {M S : Type} {midEdge : M → Trace → M → Prop} {midEnds : M → Trace → Final → Prop}
  {low : StepFn S} {R : M → S → Prop} {Rin : M → S → Trace → Prop} {ρ : Type}
  {lt : ρ → ρ → Prop} {remaining : M → S → Trace → ρ}

/-- **The ranked simulation of a template hop**, lagging by what the instance in flight owes, with
the source's ends up to the stack traces of exits. -/
def simUpTo (h : TemplateSim midEdge midEnds low R Rin lt remaining) :
    RankedSimulationRel midEdge midEnds (stepEdge (resumeStep low)) (DoneUpTo (resumeStep low)) where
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
    · exact ⟨k, trace, s', path, .inr ⟨last, final, DoneUpTo.exact done, covered⟩⟩

/-- **The template hop between the stripped semantics**: `simUpTo` stripped
(`RankedSimulationRel.strip`), into the resumed `stripStep low`. Related: an exact lag in flight,
stripped. -/
noncomputable def sim (h : TemplateSim midEdge midEnds low R Rin lt remaining) :
    RankedSimulationRel (stripEdge midEdge) (stripEnds midEnds)
      (stepEdge (resumeStep (stripStep low))) (stepEnds (resumeStep (stripStep low))) :=
  (RankedSimulationRel.strip h.simUpTo).mono id id
    (fun {_ _ _} executed => by
      rw [resumeStep_stripStep, stepEdge_stripStep]
      exact executed)
    (fun {_ _ _} ended => by
      obtain ⟨raw, f, ⟨last', final', done, hl, hf⟩, rfl, rfl⟩ := ended
      show resumeStep (stripStep low) _ = _
      rw [resumeStep_stripStep]
      exact stripStep_done.mpr ⟨last', final', done, hl, hf⟩)

/-- A boundary is related, owing nothing. -/
theorem sim_related (h : TemplateSim midEdge midEnds low R Rin lt remaining) {m : M} {s : S}
    (boundary : R m s) : h.sim.related m s [] :=
  ⟨[], h.enter boundary, rfl⟩

/-- **Dead ends.** If an in-flight middle state that neither steps, nor ends, nor is at a permitted
middle terminal (`midStop`) sits over a source state that is stuck now or after one step, the dead
end is matched by a stuck source run (the `deadEnd` premise of `progress_of_hops`). -/
theorem deadEnd (h : TemplateSim midEdge midEnds low R Rin lt remaining) (midStop : M → Prop)
    (stuckLocal : ∀ {m s owed}, Rin m s owed → (¬ ∃ trace m', midEdge m trace m') →
      (¬ ∃ last final, midEnds m last final) → ¬ midStop m →
      low s = .stuck ∨ ∃ trace s', resumeStep low s = .next trace s' ∧ low s' = .stuck)
    {m : M} {s : S} {owed : Trace} (related : h.sim.related m s owed)
    (noStep : ¬ ∃ trace m', stripEdge midEdge m trace m')
    (noEnd : ¬ ∃ last final, stripEnds midEnds m last final) (noStop : ¬ midStop m) :
    ∃ n trace s', Segment (resumeStep (stripStep low)) s n trace s' ∧ stripStep low s' = .stuck := by
  obtain ⟨raw, related, -⟩ := related
  rcases stuckLocal related (fun ⟨trace, m', e⟩ => noStep ⟨_, m', trace, e, rfl⟩)
      (fun ⟨last, final, e⟩ => noEnd ⟨_, _, last, final, e, rfl, rfl⟩) noStop with
    now | ⟨trace, s', next, later⟩
  · exact ⟨0, [], s, .nil s, stripStep_stuck.mpr now⟩
  · refine ⟨1, trace.map Event.strip ++ [], s', .cons ?_ (.nil s'), stripStep_stuck.mpr later⟩
    rw [resumeStep_stripStep]
    exact stripStep_next.mpr ⟨trace, next, rfl⟩

end TemplateSim

end BeamcProofs.Top
