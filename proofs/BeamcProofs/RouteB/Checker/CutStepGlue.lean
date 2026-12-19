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
`gcGrows`). -/
theorem stepGlue_cut {X : CutCtx World}
    {mabi : BeamcProofs.Sim.MachEv.Abi} {paths : List BeamcProofs.RouteB.Checker.CPath}
    {M : Nat} {cutRank : Nat → Nat} {T : BeamcProofs.CertCheck.CutChecked.MTrace X mabi} {B : Nat → Prop}
    {cm : Aeneas.Std.Usize → Nat → Nat → Option BeamcProofs.Sim.Memory}
    {ma : Aeneas.Std.Usize → Nat → Option BeamcProofs.Sim.Memory}
    {Exit : State World → BeamcProofs.Sim.MachEv.State World → Prop}
    (hop : StepHop X mabi T B cm ma paths) (src : StepSrc X mabi T B cm ma paths Exit) :
    BeamcProofs.RouteB.Checker.CutCompose.StepOb (cutChecked X mabi paths M cutRank T B cm ma Exit) :=
  stepOb_cut gcGrows hop src

end BeamcProofs.RouteB.Checker.CutStepGlue

namespace BeamcProofs.RouteB.Checker.CutStepGlue

open BeamcProofs.RouteB.Checker.CutCompose
open BeamcProofs.CertCheck.CutChecked
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.Spec FullMachine

variable {World : Type}

/-- **`CutPremises` for the cut hop** with `step` discharged by `stepGlue_cut`: its only inputs
for the step are `StepHop` and `StepSrc` (rows CUT-P-STEP-HOP / CUT-P-STEP-SRC); every other
field is still an explicit argument (the open rows of the premise table; none is assumed proved). -/
theorem cutPremises_cut {X : CutCtx World} {mabi : BeamcProofs.Sim.MachEv.Abi}
    {paths : List BeamcProofs.RouteB.Checker.CPath} {M : Nat} {cutRank : Nat → Nat} {T : BeamcProofs.CertCheck.CutChecked.MTrace X mabi} {B : Nat → Prop}
    {cm : Aeneas.Std.Usize → Nat → Nat → Option BeamcProofs.Sim.Memory}
    {ma : Aeneas.Std.Usize → Nat → Option BeamcProofs.Sim.Memory}
    {Exit : State World → BeamcProofs.Sim.MachEv.State World → Prop}
    {accepted : Prop} {cert : BeamcProofs.Sim.MachRel.Cert}
    (hop : accepted → StepHop X mabi T B cm ma paths) (src : accepted → StepSrc X mabi T B cm ma paths Exit)
    (rank : accepted → RankOb (cutChecked X mabi paths M cutRank T B cm ma Exit))
    (determined : accepted → DeterminedOb (cutChecked X mabi paths M cutRank T B cm ma Exit))
    (start : accepted → StartOb (cutChecked X mabi paths M cutRank T B cm ma Exit))
    (exit_final : accepted → ExitFinalOb (cutChecked X mabi paths M cutRank T B cm ma Exit))
    (ends : accepted → EndsOb X.arch mabi X.prog X.tbl X.runtime X.code
      (cutChecked X mabi paths M cutRank T B cm ma Exit))
    (boot : accepted → BootOb X.arch mabi X.prog X.tbl X.runtime X.code cert
      (cutChecked X mabi paths M cutRank T B cm ma Exit))
    (dead : accepted → DeadOb X.arch mabi X.prog X.tbl X.runtime X.code
      (cutChecked X mabi paths M cutRank T B cm ma Exit))
    (guard : accepted → GuardOb X.arch mabi X.prog X.tbl X.runtime X.code
      (cutChecked X mabi paths M cutRank T B cm ma Exit)) :
    CutPremises accepted X.arch mabi X.prog X.tbl X.runtime X.code cert
      (cutChecked X mabi paths M cutRank T B cm ma Exit) :=
  ⟨rank, determined, start, fun acc => stepGlue_cut (hop acc) (src acc), exit_final, ends, boot,
    dead, guard⟩

/-- **`CutSound` for the cut hop** from `cutPremises_cut` (`cutSound_of`). -/
theorem cutSound_cut {X : CutCtx World} {mabi : BeamcProofs.Sim.MachEv.Abi}
    {paths : List BeamcProofs.RouteB.Checker.CPath} {M : Nat} {cutRank : Nat → Nat} {T : BeamcProofs.CertCheck.CutChecked.MTrace X mabi} {B : Nat → Prop}
    {cm : Aeneas.Std.Usize → Nat → Nat → Option BeamcProofs.Sim.Memory}
    {ma : Aeneas.Std.Usize → Nat → Option BeamcProofs.Sim.Memory}
    {Exit : State World → BeamcProofs.Sim.MachEv.State World → Prop}
    {accepted : Prop} {cert : BeamcProofs.Sim.MachRel.Cert}
    (P : CutPremises accepted X.arch mabi X.prog X.tbl X.runtime X.code cert
      (cutChecked X mabi paths M cutRank T B cm ma Exit)) :
    CutSound accepted X.arch mabi X.prog X.tbl X.runtime X.code cert :=
  cutSound_of P

/-- **Rule 10, an exit is final on the tgt side** (`exit_final`): every `MachEv` edge leaves a
running state, so an exit relation that only relates stopped target states (returned, raised,
exited) has no target step after it. -/
theorem exitFinal_cut {X : CutCtx World} {mabi : BeamcProofs.Sim.MachEv.Abi}
    {paths : List BeamcProofs.RouteB.Checker.CPath} {M : Nat} {cutRank : Nat → Nat} {T : BeamcProofs.CertCheck.CutChecked.MTrace X mabi} {B : Nat → Prop}
    {cm : Aeneas.Std.Usize → Nat → Nat → Option BeamcProofs.Sim.Memory}
    {ma : Aeneas.Std.Usize → Nat → Option BeamcProofs.Sim.Memory}
    {Exit : State World → BeamcProofs.Sim.MachEv.State World → Prop}
    (stopped : ∀ σs σt, Exit σs σt → σt.outcome ≠ .running) :
    ExitFinalOb (cutChecked X mabi paths M cutRank T B cm ma Exit) := by
  intro σs σt ev σt' hx hs
  apply stopped _ _ hx
  obtain ⟨hlt, -, -, hlen, -⟩ := hs
  have st := T.step σt (hlen σt hlt)
  cases st <;> assumption

end BeamcProofs.RouteB.Checker.CutStepGlue
