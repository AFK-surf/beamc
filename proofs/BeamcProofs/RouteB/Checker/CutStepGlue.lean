import BeamcProofs.RouteB.Checker.CutCompose
import BeamcProofs.CertCheck.CutChecked
import BeamcProofs.CertCheck.WalkGcStep
import BeamcProofs.CertCheck.ApplyGcSpec

/-!
# `CutPremises.step` for the cut hop's `Checked` instance (LV)

`CutCompose.StepOb` and `CutChecked.StepOb` are the same statement. `stepGlue_cut` gives
`CutPremises.step` for `cutChecked` from `stepOb_cut`, whose named premises are `GcGrows`,
`StepHop` and `StepSrc`. `GcGrows` is proved here (`gcGrows`, from V2's `applyGc_grow` and
`gcBoundary_grow`); `StepHop` and `StepSrc` are the rows CUT-P-STEP-HOP / CUT-P-STEP-SRC
(`proofs/scoreboard/CUT_COMPOSE_PREMISES.jsonl`), and nothing else is assumed for the step.
-/

namespace BeamcProofs.RouteB.Checker.CutStepGlue

open BeamcProofs.CertCheck.CutChecked
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.Spec FullMachine

variable {World : Type}

/-- Some machine reads; `applyGc_grow` / `gcBoundary_grow` hold for any. -/
private def reads0 : BeamcProofs.SsaSym.W.Reads := ⟨fun _ => 0, fun _ => 0, none, none, none⟩

/-- **`GcGrows` holds** (closes BARRIER-GC-GROWS): a collection (`apply_gc`) and a collection
boundary (`gc_boundary`) only grow the arena, by `WalkGcStep.applyGc_grow` and
`ApplyGcSpec.gcBoundary_grow` (main). -/
theorem gcGrows : GcGrows :=
  ⟨fun _ _ _ _ _ _ _ _ h => BeamcProofs.CertCheck.WalkGcStep.applyGc_grow reads0 h,
   fun _ _ _ _ _ _ _ _ h =>
     have g := BeamcProofs.CertCheck.ApplyGcSpec.gcBoundary_grow reads0 h
     ⟨g.1, g.2⟩⟩

/-- **The step obligation of the cut hop** from `StepHop` and `StepSrc` (`stepOb_cut` with
`gcGrows`). `pfI` (`PendFreeIter`, a silent walk step keeps `PendFree`) is LV's `pendFree_iter`,
a sub-item of CUT-P-STEP-HOP (12-20 12:00 UTC); it reads the checker's step only and becomes `pendFree_iter`
here like `gcGrows`. -/
theorem stepGlue_cut {X : CutCtx World}
    {mabi : BeamcProofs.Sim.MachEv.Abi} {paths : List BeamcProofs.RouteB.Checker.CPath}
    {M : Nat} {cutRank : Nat → Nat} {T : BeamcProofs.CertCheck.CutChecked.MTrace X mabi} {B Cut : Nat → Prop} {E : Nat → Nat} {W : BeamcProofs.CertCheck.CutWalk.SegCalls}
    {cm : Nat → Aeneas.Std.Usize → Nat → Nat → Option BeamcProofs.Sim.Memory}
    {ma : Nat → Aeneas.Std.Usize → Nat → Option BeamcProofs.Sim.Memory}
    {pw : Nat → Aeneas.Std.Usize → Nat → Option (BitVec 64)}
    {Exit : State World → BeamcProofs.Sim.MachEv.State World → Prop}
    (pfI : BeamcProofs.CertCheck.CutWalk.PendFreeIter X) (hCB : ∀ j, Cut j → B j)
    (hop : StepHop X mabi T B Cut E W cm ma pw paths) (src : StepSrc X mabi T B Cut E W cm ma pw paths Exit) :
    BeamcProofs.RouteB.Checker.CutCompose.StepOb (cutChecked X mabi paths M cutRank T B Cut E W cm ma pw Exit) :=
  stepOb_cut gcGrows pfI hCB hop src

end BeamcProofs.RouteB.Checker.CutStepGlue

namespace BeamcProofs.RouteB.Checker.CutStepGlue

open BeamcProofs.RouteB.Checker.CutCompose
open BeamcProofs.CertCheck.CutChecked
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.Spec FullMachine

variable {World : Type}

/-! `CutPremises` / `CutSound` are stated on `machSem` (one `Checked` over all `MachEv` states);
`cutChecked` is on the fixed-trace `semOfTrace X mabi T B E` (lead ruling 12-19 14:09), so they are
not assembled here. The bridge from the per-trace instances to `CutSound` (prefix `T_k` supplies
`guard`, the whole `T` replays through `certSimM_of_obligations`) is V5 / LV's `ComposeCut`; it
uses `stepGlue_cut` and `exitFinal_cut` below. -/

/-- **Rule 10, an exit is final on the tgt side** (`exit_final`): every `MachEv` edge leaves a
running state, so an exit relation that only relates stopped target states (returned, raised,
exited) has no target step after it. -/
theorem exitFinal_cut {X : CutCtx World} {mabi : BeamcProofs.Sim.MachEv.Abi}
    {paths : List BeamcProofs.RouteB.Checker.CPath} {M : Nat} {cutRank : Nat → Nat} {T : BeamcProofs.CertCheck.CutChecked.MTrace X mabi} {B Cut : Nat → Prop} {E : Nat → Nat} {W : BeamcProofs.CertCheck.CutWalk.SegCalls}
    {cm : Nat → Aeneas.Std.Usize → Nat → Nat → Option BeamcProofs.Sim.Memory}
    {ma : Nat → Aeneas.Std.Usize → Nat → Option BeamcProofs.Sim.Memory}
    {pw : Nat → Aeneas.Std.Usize → Nat → Option (BitVec 64)}
    {Exit : State World → BeamcProofs.Sim.MachEv.State World → Prop}
    (stopped : ∀ σs σt, Exit σs σt → σt.outcome ≠ .running) :
    ExitFinalOb (cutChecked X mabi paths M cutRank T B Cut E W cm ma pw Exit) := by
  intro σs σt ev σt' hx hs
  apply stopped _ _ hx
  have running : ∀ {a : BeamcProofs.Sim.MachEv.State World} {e b},
      (semOf X mabi).tgtStep a e b → a.outcome = .running := by
    intro a e b h
    cases h <;> assumption
  have hs' : T.astep B E σt ev σt' := hs
  rcases hs' with hs' | ⟨kr, ⟨-, hlt, -, -, -, hlen⟩, -, -⟩
  · unfold BeamcProofs.CertCheck.CutChecked.MTrace.hop at hs'
    rcases hs' with ⟨-, -, -, hrun⟩ | ⟨-, -, hlt, -, -, hlen, -⟩
    · exact hrun
    exact running (T.step σt.1 (hlen σt.1 hlt))
  · exact running (T.step σt.1 (hlen σt.1 (by omega)))

end BeamcProofs.RouteB.Checker.CutStepGlue
