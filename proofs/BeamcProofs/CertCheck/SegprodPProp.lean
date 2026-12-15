import BeamcProofs.CertCheck.SegprodSound
import BeamcProofs.RouteB.Checker.PProp

/-!
# T11 / E2-PPROP: the producer's fold against the machine

`jcc_goto` (SegprodSound) says a folded exception check stands before the exact propagation block
`PropBlock` (non-cut labels allowed between its ops). Here: the machine side of those labels
(`step_label`: no event, only the pc moves) and the block's ops as `Prog.opAt` facts, the shape
LV's `pprop_framed` / `pprop_frameless` take.
-/

namespace BeamcProofs.CertCheck.SegprodPProp

open Aeneas.Std
open BeamcCore.CertCheck
open BeamcProofs.Spec BeamcProofs.Sim BeamcProofs.Sim.MachEv
open BeamcProofs.RouteB.Checker.MachStepEffect
open BeamcProofs.RouteB.Checker.PProp
open BeamcProofs.CertCheck.SegprodSound (NCL PropBlock)

variable {W : Type} {arch : Arch} {abi : Abi} {prog : Prog} {tbl : AbiTable W}
  {runtime : Runtime W} {s s' : State W} {tr : Trace}

/-- **`Label l`**: a local step, no event, only the pc moves. -/
theorem step_label {l} (e : MachEvStep arch abi prog tbl runtime s tr s')
    (hop : prog.opAt s.func s.m.pc = some (.Label l)) :
    tr = [] ∧ s' = { s with m := s.m.adv } := by
  cases e
  case localOp ops m' _ hf ms _ => exact ⟨rfl, by rw [label_post (ops_of_opAt hf hop) ms]⟩
  case rtCall c _ hc _ _ =>
    rw [calleeAt_none hop (by simp) (by simp) (by simp)] at hc; cases hc
  all_goals refute_op hop

theorem opAt_of {f : Nat} {ops : List beamc_core.mach.MachOp} (hf : prog.funcs[f]? = some ops)
    {j : Nat} {op : beamc_core.mach.MachOp} (h : ops[j]? = some op) : prog.opAt f j = some op := by
  simp [Prog.opAt, hf, h]

/-- The non-cut labels of the producer's view are labels of the program's function. -/
theorem ncl_opAt {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {f a b : Nat} (hf : prog.funcs[f]? = some mf.ops.val) (n : NCL p mf a b) :
    ∀ j, a < j → j < b → ∃ x, prog.opAt f j = some (.Label x) := by
  intro j h1 h2
  obtain ⟨x, hx, -⟩ := n j h1 h2
  exact ⟨x, opAt_of hf hx⟩

/-- **The propagation block in the program**: after label position `lp`, `MovRI cret,
THE_NON_VALUE` at `i0`, the function's `FrameExit f` at `i1` (framed) and `Ret` at `i2`, every
other op between `lp` and `i2` a label. -/
theorem propBlock_opAt {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {f lp : Nat} (hf : prog.funcs[f]? = some mf.ops.val) (pb : PropBlock p mf lp) :
    ∃ i0 i2, lp < i0 ∧ i0 < i2 ∧
      prog.opAt f i0 = some (.MovRI p.ri.cret BeamcCore.CertCheck.abi.TERM_THE_NON_VALUE) ∧
      prog.opAt f i2 = some .Ret ∧
      (∀ j, lp < j → j < i0 → ∃ x, prog.opAt f j = some (.Label x)) ∧
      ((p.frame = none ∧ ∀ j, i0 < j → j < i2 → ∃ x, prog.opAt f j = some (.Label x)) ∨
        ∃ fr i1, p.frame = some fr ∧ i0 < i1 ∧ i1 < i2 ∧ prog.opAt f i1 = some (.FrameExit fr) ∧
          (∀ j, i0 < j → j < i1 → ∃ x, prog.opAt f j = some (.Label x)) ∧
          (∀ j, i1 < j → j < i2 → ∃ x, prog.opAt f j = some (.Label x))) := by
  obtain ⟨i0, i2, a0, a2, h0, n0, h2, rest⟩ := pb
  refine ⟨i0, i2, a0, a2, opAt_of hf h0, opAt_of hf h2, ncl_opAt hf n0, ?_⟩
  rcases rest with ⟨fn, n⟩ | ⟨fr, i1, hfr, b1, b2, h1, n1, n2⟩
  · exact .inl ⟨fn, ncl_opAt hf n⟩
  · exact .inr ⟨fr, i1, hfr, b1, b2, opAt_of hf h1, ncl_opAt hf n1, ncl_opAt hf n2⟩

end BeamcProofs.CertCheck.SegprodPProp
