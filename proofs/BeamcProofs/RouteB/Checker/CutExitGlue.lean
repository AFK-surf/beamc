import BeamcProofs.RouteB.Checker.CutStepGlue

/-!
# The cut hop's exit relation: `exit_final` and `ends` (LV, CUT-P-EXIT-FINAL / CUT-P-ENDS)

`cutChecked X mabi paths M cutRank T B Cut E W cm ma pw Exit` leaves the exit relation `Exit` open. This file fixes it:
`ExitRel X mabi σs σt` holds when the target has stopped (`σt.outcome ≠ .running`) and every
`MachEv` end of `σt` is matched by the lowered source from `σs` up to exit stack traces
(`EndsMatched`, the per-state form of `CutCompose.EndsOb`).

With this relation:
* **`exit_final`** (CUT-P-EXIT-FINAL) is proved outright: `exitFinal_exitRel`, by
  `CutStepGlue.exitFinal_cut` on the first conjunct.
* **`ends`** at the exit index is the second conjunct; `endsOb_exitRel` reduces `EndsObT` (`EndsOb` on the
  trajectory `T`) to `EndsAtRunning`, the ends of the other related states (a path's index and a cut's contract).
* What establishing `ExitRel` costs is in the step: `StepSrc`'s last-index clause must give
  `ExitRel` after a path's exit step. That is rule 10's word layer (`ExitWords.exit_ok_sound` /
  `raise_ok_sound`, R3's port of #1845) with the target's stopping step (`retTop` / `xretTop`) and
  the lowered source's return or raise. A `Return` into a caller frame (`ret`) or a tail call into
  another function (`tailFunc` / `tailInd`) leaves the target running, so it is not an `ExitRel`;
  such a path end needs a contract of the whole-program instance (CUT-SELHOP).

Nothing imports this file yet.
-/

namespace BeamcProofs.RouteB.Checker.CutExitGlue

open BeamcProofs.RouteB.Checker.CutCompose
open BeamcProofs.CertCheck.CutChecked
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim
open BeamcProofs.Top
open BeamcProofs.RouteB.Checker
open BeamcProofs.Opt.FullPassSound (eraseInternalEvents)

variable {World : Type}

/-- Every `MachEv` end of `σt` is matched by lowered steps from `σs` to a lowered end, up to exit
stack traces (`CutCompose.EndsOb` for one pair of states). -/
def EndsMatched (X : CutCtx World) (mabi : MachEv.Abi) (σs : State World)
    (σt : MachEv.State World) : Prop :=
  ∀ output final, MachEv.Ends X.arch mabi X.prog X.tbl σt output final →
    ∃ k before σs' last, RelSeg (stepEdge (low X.runtime X.code)) σs k before σs' ∧
      EndsUpTo (stepEnds (low X.runtime X.code)) σs' last final ∧
      eraseInternalEvents (before ++ last) = eraseInternalEvents output

/-- **The cut hop's exit relation**: the target has stopped and its ends are matched. -/
def ExitRel (X : CutCtx World) (mabi : MachEv.Abi) (σs : State World)
    (σt : MachEv.State World) : Prop :=
  σt.outcome ≠ .running ∧ EndsMatched X mabi σs σt

/-- **CUT-P-EXIT-FINAL**: with `ExitRel`, an exit is final on the target side. -/
theorem exitFinal_exitRel {X : CutCtx World} {mabi : MachEv.Abi} {paths : List CPath} {M : Nat}
    {cutRank : Nat → Nat} {T : MTrace X mabi} {B : Nat → Prop} {Cut : Nat × Nat → Prop} {E : Nat → Nat} {W : SegCalls}
    {cm : Nat → Aeneas.Std.Usize → BeamcProofs.CertCheck.PendPin.PathCm}
    {ma : Nat → Aeneas.Std.Usize → BeamcProofs.CertCheck.PendPin.PathMa}
    {pw : Nat → Aeneas.Std.Usize → BeamcProofs.CertCheck.PendPin.PathRets} :
    ExitFinalOb (cutChecked X mabi paths M cutRank T B Cut E W cm ma pw (ExitRel X mabi)) :=
  BeamcProofs.RouteB.Checker.CutStepGlue.exitFinal_cut (fun _ _ h => h.1)

/-- **`EndsOb` on the trajectory `T`**: at every related pair `(σs, k)` the `MachEv` ends of the
machine state `T.st k.1` are matched (`CutCompose.EndsOb` read through `semOfTrace`; the bridge to
`CutSound` is COMPOSE-CUT-TRACE). -/
def EndsObT {X : CutCtx World} {mabi : MachEv.Abi} {T : MTrace X mabi} {B : Nat → Prop}
    {E : Nat → Nat} (C : Checked (semOfTrace X mabi T B E)) : Prop :=
  ∀ x σs (k : Nat × Nat), RelI C x σs k → EndsMatched X mabi σs (T.st k.1)

/-- The ends of the related states other than an exit: a path index (`Inv`) and a cut's contract.
(Named premise of `endsOb_exitRel`; its parts are listed in `RULES.md` under CUT-P-ENDS.) -/
def EndsAtRunning (X : CutCtx World) (mabi : MachEv.Abi) (paths : List CPath) (M : Nat)
    (cutRank : Nat → Nat) (T : MTrace X mabi) (B : Nat → Prop) (Cut : Nat × Nat → Prop) (E : Nat → Nat) (W : SegCalls)
    (cm : Nat → Aeneas.Std.Usize → BeamcProofs.CertCheck.PendPin.PathCm)
    (ma : Nat → Aeneas.Std.Usize → BeamcProofs.CertCheck.PendPin.PathMa)
    (pw : Nat → Aeneas.Std.Usize → BeamcProofs.CertCheck.PendPin.PathRets) : Prop :=
  ∀ x σs (k : Nat × Nat), RelI (cutChecked X mabi paths M cutRank T B Cut E W cm ma pw (ExitRel X mabi)) x σs k →
    x ≠ .exit → EndsMatched X mabi σs (T.st k.1)

/-- **`ends` from `EndsAtRunning`**: at the exit index the ends are `ExitRel`'s own. -/
theorem endsOb_exitRel {X : CutCtx World} {mabi : MachEv.Abi} {paths : List CPath} {M : Nat}
    {cutRank : Nat → Nat} {T : MTrace X mabi} {B : Nat → Prop} {Cut : Nat × Nat → Prop} {E : Nat → Nat} {W : SegCalls}
    {cm : Nat → Aeneas.Std.Usize → BeamcProofs.CertCheck.PendPin.PathCm}
    {ma : Nat → Aeneas.Std.Usize → BeamcProofs.CertCheck.PendPin.PathMa}
    {pw : Nat → Aeneas.Std.Usize → BeamcProofs.CertCheck.PendPin.PathRets}
    (h : EndsAtRunning X mabi paths M cutRank T B Cut E W cm ma pw) :
    EndsObT (cutChecked X mabi paths M cutRank T B Cut E W cm ma pw (ExitRel X mabi)) := by
  intro x σs k hx
  by_cases hxe : x = .exit
  · subst hxe
    exact (show ExitRel X mabi σs (T.st k.1) from hx).2
  · exact h x σs k hx hxe

end BeamcProofs.RouteB.Checker.CutExitGlue
