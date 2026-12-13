import BeamcProofs.Sim.BeamToSsa.LiftReverse

/-! **The boot prefix (Front C, G2b).** The linked entry of an exported function does not start on
the label block: it runs a quiet landing prefix (the synthetic entry row's reduction check and its
jump with the formal arguments) before it stands where the source's entry label is placed. A
coupled coverage from the landed pair extends to the booted pair: the booted pair is related on its
own, its first source step is matched by the prefix followed by the landed pair's own step, and
every later pair is one the landed coverage relates (with its target reachable from the landed
target). -/

namespace BeamcProofs.Sim.BeamToSsa.LiftReverse

open BeamcProofs.Spec FullMachine
open BeamcProofs.Opt.Extracted.ProgramSimulation (Steps Reachable)
open BeamcProofs.Opt.FullPassSound (eraseRuntimeEvents eraseRuntimeEvents_append)
open LiftMixed

variable {World : Type}

/-- A stop site behind a quiet target prefix. -/
theorem StopSite.behindPrefix {runtime : Runtime World} {target : LiftSsaExt.Program} {booted landed : State World}
    {prefixEvents : Trace} (prefixSteps : Steps (LiftSsaExt.step runtime target) booted prefixEvents landed)
    (quiet : eraseRuntimeEvents prefixEvents = []) {outcome : TracedStep (State World)}
    (stop : StopSite runtime target landed outcome) : StopSite runtime target booted outcome := by
  cases stop with
  | stuck prelude silent stops =>
    exact .stuck (prefixSteps.append prelude) (by rw [eraseRuntimeEvents_append, quiet, silent]; rfl) stops
  | done prelude silent last same =>
    exact .done (prefixSteps.append prelude) (by rw [eraseRuntimeEvents_append, quiet, silent]; rfl) last same
  | blocked prelude silent last same =>
    exact .blocked (prefixSteps.append prelude) (by rw [eraseRuntimeEvents_append, quiet, silent]; rfl) last same

/-- A local span behind a quiet target prefix. -/
theorem LocalSpan.behindPrefix {source : LiftGuard.SourceProgram} {targetStep : State World → TracedStep (State World)}
    {s next booted landed finish : State World} {prefixEvents events : Trace}
    (prefixSteps : Steps targetStep booted prefixEvents landed) (quiet : eraseRuntimeEvents prefixEvents = [])
    (span : LocalSpan source targetStep s next landed events finish) :
    LocalSpan source targetStep s next booted (prefixEvents ++ events) finish := by
  cases span with
  | erased advance =>
    cases prefixSteps with
    | refl => exact .erased advance
    | next first rest =>
      rw [eraseRuntimeEvents_append] at quiet
      exact .emitted (by simpa only [List.append_nil] using
        EmissionSpan.emit first rest (List.append_eq_nil_iff.mp quiet).2)
  | emitted emission => exact .emitted (.before prefixSteps quiet emission)

/-- **A coupled coverage behind a quiet target prefix.** -/
def CoupledCoverage.behindPrefix {core : BeamcCore.Opt.ssa.SsaProgram} [ProgOf core] {runtime : Runtime World}
    {source : LiftGuard.SourceProgram} {target : LiftSsaExt.Program} {start booted landed : State World}
    (landedCoverage : CoupledCoverage core runtime source target start landed)
    {prefixEvents : Trace} (prefixSteps : Steps (LiftSsaExt.step runtime target) booted prefixEvents landed)
    (quiet : eraseRuntimeEvents prefixEvents = []) :
    CoupledCoverage core runtime source target start booted where
  related s t := (landedCoverage.related s t ∧ Reachable (LiftSsaExt.step runtime target) landed t) ∨
    (s = start ∧ t = booted)
  initial := .inr ⟨rfl, rfl⟩
  fallbackFree := landedCoverage.fallbackFree
  continuing := by
    intro s t s' events reached _ related moves
    rcases related with ⟨related, fromLanded⟩ | ⟨rfl, rfl⟩
    · obtain ⟨raw, t', observed, span, related'⟩ :=
        landedCoverage.continuing s t s' events reached fromLanded related moves
      obtain ⟨trace, toT⟩ := fromLanded
      exact ⟨raw, t', observed, span, .inl ⟨related', ⟨_, toT.append observed.runs.2⟩⟩⟩
    · obtain ⟨raw, t', observed, span, related'⟩ :=
        landedCoverage.continuing s landed s' events reached ⟨[], .refl _⟩ landedCoverage.initial moves
      have prefixObserved : ObservedSteps core runtime source target s t [] prefixEvents s landed :=
        .ordinary (.refl _) prefixSteps (by rw [quiet]; rfl)
      refine ⟨prefixEvents ++ raw, t', by simpa only [List.nil_append] using prefixObserved.append observed,
        ?_, .inl ⟨related', ⟨_, observed.runs.2⟩⟩⟩
      exact LocalSpan.behindPrefix prefixSteps quiet span
  stops := by
    intro s t reached _ related notNext
    rcases related with ⟨related, fromLanded⟩ | ⟨rfl, rfl⟩
    · exact landedCoverage.stops s t reached fromLanded related notNext
    · exact StopSite.behindPrefix prefixSteps quiet
        (landedCoverage.stops s landed reached ⟨[], .refl _⟩ landedCoverage.initial notNext)

end BeamcProofs.Sim.BeamToSsa.LiftReverse
