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

open BeamcProofs.Spec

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

end BeamcProofs.Top
