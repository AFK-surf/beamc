import BeamcProofs.Refine.Strip

/-!
# Ends up to exit stack traces

`EndsUpTo ends` is the relation analog of `DoneUpTo` (`Refine/TemplateSim.lean`): an end of `ends`
whose events and final agree with the given ones once exit stack traces are dropped
(`Event.strip`, `Final.strip`, `SCOPE-STACKTRACE`). The x86-64 first hop (`x86FirstHop`) maps a
native exit at the return landing to such an end: beamrt's exit carries the stack trace it decoded,
which `MachEv` does not pin down. Stripping forgets the difference (`stripEnds_endsUpTo`), so the
composition through the stripped first hop (`f0_simulates`, `f0_progress`) is unchanged.
-/

namespace BeamcProofs.Top

open BeamcProofs.Spec FullMachine
open BeamcProofs.Opt.FullPassSound (StepFn)

/-- An end of `ends` up to exit stack traces. -/
def EndsUpTo {T : Type} (ends : T → Trace → Final → Prop) : T → Trace → Final → Prop :=
  fun t last final => ∃ last' final', ends t last' final' ∧
    last.map Event.strip = last'.map Event.strip ∧ final.strip = final'.strip

theorem EndsUpTo.exact {T : Type} {ends : T → Trace → Final → Prop} {t : T} {last : Trace}
    {final : Final} (h : ends t last final) : EndsUpTo ends t last final :=
  ⟨last, final, h, rfl, rfl⟩

/-- **Stripping forgets the difference**: a stripped end up to stack traces is a stripped end. -/
theorem stripEnds_endsUpTo {T : Type} {ends : T → Trace → Final → Prop} {t : T} {output : Trace}
    {final : Final} (h : stripEnds (EndsUpTo ends) t output final) : stripEnds ends t output final := by
  obtain ⟨raw, f, ⟨raw', f', e, hr, hf⟩, rfl, rfl⟩ := h
  exact ⟨raw', f', e, hr, hf⟩

/-- **A hop whose source ends are up to exit stack traces, stripped**: a ranked simulation into the
resumed `low` whose ends are `EndsUpTo` of `low`'s (the template hops, `TemplateSim.sim`) gives an
exact one between the stripped semantics, into the stripped resumed `low` (as
`RankedSimulationRel.strip` does for an exact hop). The relation is the stripped one. -/
noncomputable def RankedSimulationRel.stripUpTo {M S : Type} {midEdge : M → Trace → M → Prop}
    {midEnds : M → Trace → Final → Prop} {low : StepFn S} {guard : S → Prop}
    (hop : RankedSimulationRel midEdge midEnds (stepEdge (resumeStep low))
      (EndsUpTo (stepEnds (resumeStep low))) guard) :
    RankedSimulationRel (stripEdge midEdge) (stripEnds midEnds)
      (stepEdge (resumeStep (stripStep low))) (stepEnds (resumeStep (stripStep low))) guard :=
  (RankedSimulationRel.strip hop).mono (fun h => h) (fun h => h)
    (fun h => by rw [resumeStep_stripStep, stepEdge_stripStep]; exact h)
    (fun h => by rw [resumeStep_stripStep, stepEnds_stripStep]; exact stripEnds_endsUpTo h)

theorem RankedSimulationRel.stripUpTo_related {M S : Type} {midEdge : M → Trace → M → Prop}
    {midEnds : M → Trace → Final → Prop} {low : StepFn S} {guard : S → Prop}
    (hop : RankedSimulationRel midEdge midEnds (stepEdge (resumeStep low))
      (EndsUpTo (stepEnds (resumeStep low))) guard) {m : M} {s : S}
    (related : hop.related m s []) : hop.stripUpTo.related m s [] :=
  ⟨[], related, rfl⟩

end BeamcProofs.Top
