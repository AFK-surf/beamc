/-
**The narrow lift hop, assembled (Front C).** `liftHop_f0`: for every real lifter output under the
allowlist (`F0Only`), the full-form translation refines its canonical source from every booted
export. It is `liftHop_of_all` with `CoverageF0` in place of `CoverageAll`. `coverageF0_of` builds
`CoverageF0` from the families (`FamilySitesF0`, any width: `coupledOfSites` couples them through
`ContinuingSite.simulate_span`), with the coverage's own named inputs: the agreement of the booted
entry pair (`EntryAgreeF0`), the stop sites (`StopsF0`), no `apply` fallback (`F0NoApply`, E1's
fail-closed check) and no suspension (`NeverBlocksF0`: F0 has no receive).
-/
import BeamcProofs.Top.LiftHopF0Jump
import BeamcProofs.Top.LiftHopF0Boot
import BeamcProofs.Sim.BeamToSsa.LiftTailHop

namespace BeamcProofs.Top.LiftHopGeneric

open Aeneas Aeneas.Std
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Opt.FullPassSound (ExportedCall)
open BeamcProofs.Opt.Extracted.ProgramSimulation (Reachable)

/-- **A coupled coverage from continuing sites of any width.** The relation is `StatesAgree`; each
continuing step is simulated by `ContinuingSite.simulate_span`, whatever its width. -/
def coupledOfSites {World : Type} {runtime : Runtime World} {core : BeamcCore.Opt.ssa.SsaProgram} [LiftMixed.ProgOf core]
    {source : LiftGuard.SourceProgram} {target : LiftSsaExt.Program} {entry linkedEntry : State World}
    (agreement : LiftMixed.StatesAgree core target entry linkedEntry)
    (noFallback : LiftReverse.FallbackFree core runtime source target entry)
    (sites : ∀ s t s' events,
      Reachable (LiftGuard.sourceStep runtime source) entry s →
      Reachable (LiftSsaExt.step runtime target) linkedEntry t →
      LiftMixed.StatesAgree core target s t → LiftGuard.sourceStep runtime source s = .next events s' →
      ∃ width, LiftMixed.ContinuingSite runtime source target core s t width)
    (stops : ∀ s t,
      Reachable (LiftGuard.sourceStep runtime source) entry s →
      Reachable (LiftSsaExt.step runtime target) linkedEntry t →
      LiftMixed.StatesAgree core target s t → (∀ events s', LiftGuard.sourceStep runtime source s ≠ .next events s') →
      LiftReverse.StopSite runtime target t (LiftGuard.sourceStep runtime source s)) :
    LiftReverse.CoupledCoverage core runtime source target entry linkedEntry where
  related := LiftMixed.StatesAgree core target
  initial := agreement
  fallbackFree := noFallback
  continuing := by
    intro s t s' events reached targetReached agrees step
    obtain ⟨width, site⟩ := sites s t s' events reached targetReached agrees step
    obtain ⟨raw, after, observed, span, related, _⟩ := site.simulate_span agrees step
    exact ⟨raw, after, observed, span, related⟩
  stops := stops

/-- `CoverageAll` on F0 programs. -/
def CoverageF0 : Prop :=
  ∀ {World : Type} (runtime : Runtime World) (core : BeamcCore.Opt.ssa.SsaProgram) [LiftMixed.ProgOf core]
    (real : RealLift core) (lifted : LiftSsaExt.Program)
    (folded : LiftGuard.SourceProgram),
    Setting runtime core real lifted folded → F0Only real → F0NoApply real → F0NoFallthrough real →
    F0TailBif real → F0CodeFits real → ∀ input, Opt.Extracted.CoreToFullSsa.programExt core (linkExternal real.link) = some input →
    ∀ call (process : Process World) start s,
      SourceBoot real.canonical call process start →
      call.entry input = some s →
      SafeFrom (LiftGuard.sourceStep runtime folded) start →
      ∃ rc : LiftResumable.ResumableCoverage core runtime folded lifted,
        rc.Entry start (State.initial s process call.args)

/-- G2b (Front C): the booted entry pair agrees after the target's quiet landing prefix. The
linked export starts on the synthetic entry row (its reduction check and its jump with the formal
arguments to the entry label's block), not on the label block, so the booted states are related
through the state the target lands in. The entry placement it builds must supply
`FramePlacement.contextOrigin` (the reference context of the booted module, `LIFT-PLACEMENT-ORIGIN`). -/
def EntryAgreeF0 : Prop :=
  ∀ {World : Type} (runtime : Runtime World) (core : BeamcCore.Opt.ssa.SsaProgram) [LiftMixed.ProgOf core]
    (real : RealLift core) (lifted : LiftSsaExt.Program) (folded : LiftGuard.SourceProgram),
    Setting runtime core real lifted folded → F0Only real → F0CodeFits real →
    ∀ input, Opt.Extracted.CoreToFullSsa.programExt core (linkExternal real.link) = some input →
    ∀ call (process : Process World) start s,
      SourceBoot real.canonical call process start → call.entry input = some s →
      ∃ events landed, Opt.Extracted.ProgramSimulation.Steps (LiftSsaExt.step runtime lifted)
          (State.initial s process call.args) events landed ∧
        BeamcProofs.Opt.FullPassSound.eraseRuntimeEvents events = [] ∧
        LiftMixed.StatesAgree core lifted start landed

/-- G5 (Front C): a reachable agreeing pair whose source does not continue is a stop site. -/
def StopsF0 : Prop :=
  ∀ {World : Type} (runtime : Runtime World) (core : BeamcCore.Opt.ssa.SsaProgram) [LiftMixed.ProgOf core]
    (real : RealLift core) (lifted : LiftSsaExt.Program) (folded : LiftGuard.SourceProgram)
    (entry linkedEntry : State World),
    Setting runtime core real lifted folded → F0Only real → F0NoApply real → F0NoFallthrough real → F0TailBif real →
    entry.frame.handlers = [] → entry.frame.caught = none → entry.stack = [] →
    SafeFrom (LiftGuard.sourceStep runtime folded) entry →
    LiftMixed.StatesAgree core lifted entry linkedEntry →
    ∀ s t, Reachable (LiftGuard.sourceStep runtime folded) entry s →
      Reachable (LiftSsaExt.step runtime lifted) linkedEntry t →
      LiftMixed.StatesAgree core lifted s t →
      (∀ events s', LiftGuard.sourceStep runtime folded s ≠ .next events s') →
      LiftReverse.StopSite runtime lifted t (LiftGuard.sourceStep runtime folded s)

/-- G3 (Front C): no `apply` fallback on F0 programs, from `F0NoApply`. -/
theorem fallbackFreeF0 {World : Type} {runtime : Runtime World} {core : BeamcCore.Opt.ssa.SsaProgram} [LiftMixed.ProgOf core]
    {real : RealLift core} {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram}
    (setting : Setting runtime core real lifted folded) (noApply : F0NoApply real) (entry : State World) :
    LiftReverse.FallbackFree core runtime folded lifted entry := by
  intro _ _ t _ _ _ _ _ modOperand funOperand operands targetMode _ _ _ _
  exact noApply lifted setting.links t.frame.point modOperand funOperand operands targetMode

/-- G6 (Front C): an F0 source never suspends (no receive). -/
def NeverBlocksF0 : Prop :=
  ∀ {World : Type} (runtime : Runtime World) (core : BeamcCore.Opt.ssa.SsaProgram) [LiftMixed.ProgOf core]
    (real : RealLift core) (lifted : LiftSsaExt.Program) (folded : LiftGuard.SourceProgram)
    (entry : State World),
    Setting runtime core real lifted folded → F0Only real →
    ∀ s, Reachable (LiftGuard.sourceStep runtime folded) entry s →
      ∀ events s', LiftGuard.sourceStep runtime folded s ≠ .blocked events s'

/-- The booted state has no handler, nothing caught and an empty stack. -/
theorem sourceBoot_clear {World : Type} {source : LiftGuard.SourceProgram} {call : ExportedCall}
    {process : Process World} {start : State World} (boot : SourceBoot source call process start) :
    start.frame.handlers = [] ∧ start.frame.caught = none ∧ start.stack = [] := by
  obtain ⟨_, _, rfl⟩ := boot
  exact ⟨rfl, rfl, rfl⟩

/-- **`CoverageF0` from the families and the coverage parts.** -/
theorem coverageF0_of (bridge : PlacementDecodesF0) (pending : PendingDecodesF0)
    (families : ∀ fam, FamilySitesF0 fam) (entries : EntryAgreeF0) (stopsF0 : StopsF0)
    (neverBlocks : NeverBlocksF0) : CoverageF0 := by
  intro World runtime core _ real lifted folded setting allowed noApply noFall tailBif codeFits input projected call process start s boot
    entry safe
  obtain ⟨prefixEvents, linked, prefixSteps, quiet, agreement⟩ :=
    entries runtime core real lifted folded setting allowed codeFits input projected call process start s boot entry
  obtain ⟨noHandlers, uncaught, empty⟩ := sourceBoot_clear boot
  have coupled := coupledOfSites (target := lifted) (runtime := runtime) (source := folded)
    agreement (fallbackFreeF0 setting noApply start)
    (fun u v u' events reached targetReached agrees step =>
      continuing_of_familiesF0 bridge pending families setting allowed noApply noFall tailBif noHandlers uncaught empty safe agreement
        u v u' events reached targetReached agrees step)
    (stopsF0 runtime core real lifted folded start linked setting allowed noApply noFall tailBif noHandlers uncaught empty safe agreement)
  exact ⟨LiftResumable.ResumableCoverage.ofNoSuspension (coupled.behindPrefix prefixSteps quiet)
    (neverBlocks runtime core real lifted folded start setting allowed), rfl, rfl⟩

/-- G7 closure-tail folding from #1253's `folded_resumableHop`. -/
theorem foldedHopAll : FoldedHopAll :=
  fun runtime selected source start safe =>
    LiftTailSource.folded_resumableHop runtime selected source start safe

/-- **The narrow lift hop.** `liftHop_generic` with `CoverageF0`: a real lifter output under the
allowlist refines its canonical source from every booted export, given the facts about this output
the narrow closure supplies: its linked program `lifted` (G8a), representable (G1), projecting to the
full-form translation (G8b), with an entry for every booted export (G2a). -/
theorem liftHop_f0 (coverage : CoverageF0)
    {World : Type} (runtime : Runtime World) {core : BeamcCore.Opt.ssa.SsaProgram}
    (real : RealLift core) (allowed : F0Only real) (noApply : F0NoApply real) (noFall : F0NoFallthrough real)
    (tailBif : F0TailBif real) (codeFits : F0CodeFits real)
    (atoms : RuntimeAtomsAgree real.link.names runtime) {lifted : LiftSsaExt.Program}
    (linked : LiftSsaExt.program core (linkExternal real.link) = some lifted)
    (representable : LiftVertical.Representable lifted)
    (projected : Opt.Extracted.CoreToFullSsa.programExt core (linkExternal real.link) =
      some (LiftVertical.project lifted))
    (entries : ∀ call (process : Process World) start, SourceBoot real.canonical call process start →
      call.args.all (CallRep.accepts .term) = true → ∃ s, call.entry (LiftVertical.project lifted) = some s) :
    ∃ input, Opt.Extracted.CoreToFullSsa.programExt core (linkExternal real.link) = some input ∧
      ∃ lifted, LiftSsaExt.program core (linkExternal real.link) = some lifted ∧
        LiftVertical.project lifted = input ∧
        ∀ call (process : Process World) start,
          SourceBoot real.canonical call process start →
          call.args.all (CallRep.accepts .term) = true →
          ∃ s, call.entry input = some s ∧
            SafeHop (FullSsa.step runtime input) (LiftGuard.sourceStep runtime real.canonical)
              (State.initial s process call.args) start := by
  letI : LiftMixed.ProgOf core := real.progOf
  have setting : Setting runtime core real lifted real.folded := ⟨linked, rfl, atoms, rfl⟩
  let parts : LiftHopParts runtime core real.link real.raw real.names (LiftVertical.project lifted) := {
    lifted := lifted
    links := linked
    representable := representable
    projects := rfl
    entry := entries
    folded := real.folded
    foldedHop := fun start safe => foldedHopAll runtime real.tailSites real.canonical start safe
    coverage := fun call process start s boot entry safe =>
      coverage runtime core real lifted real.folded setting allowed noApply noFall tailBif codeFits _ projected call process
        start s boot entry safe }
  exact ⟨LiftVertical.project lifted, projected, liftHop_generic parts⟩

end BeamcProofs.Top.LiftHopGeneric
