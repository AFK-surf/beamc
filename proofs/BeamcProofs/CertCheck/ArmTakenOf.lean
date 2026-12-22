import BeamcProofs.CertCheck.CutChecked
import BeamcProofs.CertCheck.SegprodBranch

/-!
# `ArmTaken` from the machine's condition (V2's half of the branch direction)

`ArmTaken` (`CutChecked.lean`) asks that the choice the walk takes next has the polarity of the
step's condition in the machine's state. For a segment `segprod` produced, `armTaken_of` reduces it
to one fact of the machine state: at a `Branch` step (a `Jcc` call also pushes the `Float` / `Gc`
steps of a cold stub and the `Edge` after the branch, of which nothing is asked), the flags define the condition of the branch's `Jcc`,
and it is true exactly when the choice is `0`. A failure choice cannot arise (`step_fails_none`).
That fact is the path selection's (`HopSel`, P4) from the machine's step (`branch_arm`), or, at an
empty step, from the boundary's count `E` (LV).
-/

namespace BeamcProofs.CertCheck.CutChecked

open Aeneas Aeneas.Std Result
open BeamcCore.CertCheck
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.CertCheck.CutWalk

variable {World : Type}

theorem armTaken_of {X : CutCtx World} {entryCsr : Nat → BitVec 64} {pin : EntryPin}
    {σt : BeamcProofs.Sim.MachEv.State World} {s : opt_verify.seg.Segment} {choices : Slice Std.U32}
    {y : BeamcProofs.RouteB.Checker.Walk.WState}
    {mf : BeamcCore.Mach.mach.PhysMachFunction} {sigs : Slice (Std.U32 × Std.U32)}
    {atoms : Slice String} {p0 : mach_verify.segprod.Prod}
    {arF : BeamcCore.Opt.ssa_sym.sym.Arena} {C : Nat → Option (SegprodTrace.Call mf sigs atoms)}
    (I : SegprodTrace.Inv mf sigs atoms p0 s.steps.val arF C) (no : arF.overflow = false)
    (pre : arF.nodes.val <+: y.1.nodes.val)
    (hc : ∀ stp cd th el c cond l ch, s.steps.val[y.2.2.1.step.val]? = some stp →
      stp.kind = .Branch cd th el → C y.2.2.1.step.val = some c → c.op = .Jcc cond l →
      choices.val[y.2.2.1.choice.val]? = some ch →
      σt.m.condition cond = some (decide (ch.val = 0))) :
    ArmTaken X entryCsr pin σt s choices y := by
  intro stp ch hs hch Zn E ρ φ _ _
  refine ⟨fun cd th el hk => ?_, fun _ hf => ?_⟩
  · obtain ⟨c, cond, l, hC, hop, hw⟩ := SegprodTrace.branch_evalC I no hs hk pre
    rw [hw E ρ σt.m, hc stp cd th el c cond l ch hs hk hC hop hch]
    rfl
  · have e : opt_verify.seg.NONE = ssa_sym.sym.NONE := by
      simp only [opt_verify.seg.NONE, ssa_sym.sym.NONE]
    exact absurd ((SegprodTrace.step_fails_none I hs).trans e) hf

end BeamcProofs.CertCheck.CutChecked
