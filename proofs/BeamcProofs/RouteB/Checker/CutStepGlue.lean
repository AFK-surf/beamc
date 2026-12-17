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
