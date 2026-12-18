import BeamcProofs.RouteB.Checker.CutCompose
import BeamcProofs.CertCheck.CutChecked

/-!
# `CutPremises.step_glue` for the cut hop's `Checked` instance (LV)

`CutCompose.StepOb` and `CutChecked.StepOb` are the same statement; `stepGlue_cut` gives
`CutPremises.step_glue` for `cutChecked` from `stepOb_cut` (its named premises `GcGrows`,
`StepHop`, `StepSrc`), whatever the five source propositions are.
-/

namespace BeamcProofs.RouteB.Checker.CutStepGlue

open BeamcProofs.CertCheck.CutChecked
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.Spec FullMachine

variable {World : Type}

theorem stepGlue_cut {X : CutCtx World}
    {mabi : BeamcProofs.Sim.MachEv.Abi} {paths : List BeamcProofs.RouteB.Checker.CPath}
    {M : Nat} {cutRank : Nat → Nat}
    {Exit : State World → BeamcProofs.Sim.MachEv.State World → Prop}
    (gcG : GcGrows) (hop : StepHop X mabi paths)
    (src : StepSrc X mabi paths Exit)
    {WalkCoh Barrier SrcWalk Decide Segprod Callee : Prop} :
    WalkCoh → Barrier → SrcWalk → Decide → Segprod → Callee →
      BeamcProofs.RouteB.Checker.CutCompose.StepOb (cutChecked X mabi paths M cutRank Exit) :=
  fun _ _ _ _ _ _ => stepOb_cut gcG hop src

end BeamcProofs.RouteB.Checker.CutStepGlue

namespace BeamcProofs.RouteB.Checker.CutStepGlue

open BeamcProofs.RouteB.Checker.CutCompose
open BeamcProofs.CertCheck.CutChecked
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.Spec FullMachine

variable {World : Type}

/-- **`CutPremises` for the cut hop** with `step_glue` discharged by `stepGlue_cut`: every other
field is still an explicit argument (the open rows of the 12-17 premise table; none is assumed
proved). -/
theorem cutPremises_cut {X : CutCtx World} {mabi : BeamcProofs.Sim.MachEv.Abi}
    {paths : List BeamcProofs.RouteB.Checker.CPath} {M : Nat} {cutRank : Nat → Nat}
    {Exit : State World → BeamcProofs.Sim.MachEv.State World → Prop}
    {accepted : Prop} {cert : BeamcProofs.Sim.MachRel.Cert}
    {WalkCoh Barrier SrcWalk Decide Segprod Callee : Prop}
    (gcG : GcGrows) (hop : StepHop X mabi paths) (src : StepSrc X mabi paths Exit)
    (rank : accepted → RankOb (cutChecked X mabi paths M cutRank Exit))
    (determined : accepted → DeterminedOb (cutChecked X mabi paths M cutRank Exit))
    (start : accepted → StartOb (cutChecked X mabi paths M cutRank Exit))
    (walk_coh : accepted → WalkCoh) (barrier : accepted → Barrier) (src_walk : accepted → SrcWalk)
    (decide : accepted → Decide) (segprod : accepted → Segprod) (callee : accepted → Callee)
    (exit_final : accepted → ExitFinalOb (cutChecked X mabi paths M cutRank Exit))
    (ends : accepted → EndsOb X.arch mabi X.prog X.tbl X.runtime X.code
      (cutChecked X mabi paths M cutRank Exit))
    (boot : accepted → BootOb X.arch mabi X.prog X.tbl X.runtime X.code cert
      (cutChecked X mabi paths M cutRank Exit))
    (dead : accepted → DeadOb X.arch mabi X.prog X.tbl X.runtime X.code
      (cutChecked X mabi paths M cutRank Exit))
    (guard : accepted → GuardOb X.arch mabi X.prog X.tbl X.runtime X.code
      (cutChecked X mabi paths M cutRank Exit)) :
    CutPremises accepted X.arch mabi X.prog X.tbl X.runtime X.code cert
      (cutChecked X mabi paths M cutRank Exit) WalkCoh Barrier SrcWalk Decide Segprod Callee :=
  ⟨rank, determined, start, walk_coh, barrier, src_walk, decide, segprod, callee,
    stepGlue_cut gcG hop src, exit_final, ends, boot, dead, guard⟩

/-- **`CutSound` for the cut hop** from `cutPremises_cut` (`cutSound_of`). -/
theorem cutSound_cut {X : CutCtx World} {mabi : BeamcProofs.Sim.MachEv.Abi}
    {paths : List BeamcProofs.RouteB.Checker.CPath} {M : Nat} {cutRank : Nat → Nat}
    {Exit : State World → BeamcProofs.Sim.MachEv.State World → Prop}
    {accepted : Prop} {cert : BeamcProofs.Sim.MachRel.Cert}
    {WalkCoh Barrier SrcWalk Decide Segprod Callee : Prop}
    (P : CutPremises accepted X.arch mabi X.prog X.tbl X.runtime X.code cert
      (cutChecked X mabi paths M cutRank Exit) WalkCoh Barrier SrcWalk Decide Segprod Callee) :
    CutSound accepted X.arch mabi X.prog X.tbl X.runtime X.code cert :=
  cutSound_of P

/-- **Rule 10, an exit is final on the tgt side** (`exit_final`): every `MachEv` edge leaves a
running state, so an exit relation that only relates stopped target states (returned, raised,
exited) has no target step after it. -/
theorem exitFinal_cut {X : CutCtx World} {mabi : BeamcProofs.Sim.MachEv.Abi}
    {paths : List BeamcProofs.RouteB.Checker.CPath} {M : Nat} {cutRank : Nat → Nat}
    {Exit : State World → BeamcProofs.Sim.MachEv.State World → Prop}
    (stopped : ∀ σs σt, Exit σs σt → σt.outcome ≠ .running) :
    ExitFinalOb (cutChecked X mabi paths M cutRank Exit) := by
  intro σs σt ev σt' hx hs
  apply stopped _ _ hx
  cases hs <;> assumption

end BeamcProofs.RouteB.Checker.CutStepGlue
