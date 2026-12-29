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
THE_NON_VALUE` at `i0`, optionally one tail-merged `Jmp`, the function's `FrameExit f` at `i1`
(framed) and `Ret` at `i2`, every other op in the segments a label. -/
theorem propBlock_opAt {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {f lp : Nat} (hf : prog.funcs[f]? = some mf.ops.val) (pb : PropBlock p mf lp) :
    ∃ i0 i2, lp < i0 ∧
      prog.opAt f i0 = some (.MovRI p.ri.cret BeamcCore.CertCheck.abi.TERM_THE_NON_VALUE) ∧
      prog.opAt f i2 = some .Ret ∧
      (∀ j, lp < j → j < i0 → ∃ x, prog.opAt f j = some (.Label x)) ∧
      ((p.frame = none ∧ ∃ hp,
          (if hp = true then ∃ j l tgt, i0 < j ∧ prog.opAt f j = some (beamc_core.mach.MachOp.Jmp l) ∧
              (∀ k, i0 < k → k < j → ∃ x, prog.opAt f k = some (beamc_core.mach.MachOp.Label x)) ∧
              (∀ k, tgt < k → k < i2 → ∃ x, prog.opAt f k = some (beamc_core.mach.MachOp.Label x))
            else i0 < i2 ∧ ∀ k, i0 < k → k < i2 → ∃ x, prog.opAt f k = some (beamc_core.mach.MachOp.Label x))) ∨
        ∃ fr i1 h1 h2, p.frame = some fr ∧ (h1 && h2) = false ∧
          prog.opAt f i1 = some (beamc_core.mach.MachOp.FrameExit fr) ∧
          (if h1 = true then ∃ j l tgt, i0 < j ∧ prog.opAt f j = some (beamc_core.mach.MachOp.Jmp l) ∧
              (∀ k, i0 < k → k < j → ∃ x, prog.opAt f k = some (beamc_core.mach.MachOp.Label x)) ∧
              (∀ k, tgt < k → k < i1 → ∃ x, prog.opAt f k = some (beamc_core.mach.MachOp.Label x))
            else i0 < i1 ∧ ∀ k, i0 < k → k < i1 → ∃ x, prog.opAt f k = some (beamc_core.mach.MachOp.Label x)) ∧
          (if h2 = true then ∃ j l tgt, i1 < j ∧ prog.opAt f j = some (beamc_core.mach.MachOp.Jmp l) ∧
              (∀ k, i1 < k → k < j → ∃ x, prog.opAt f k = some (beamc_core.mach.MachOp.Label x)) ∧
              (∀ k, tgt < k → k < i2 → ∃ x, prog.opAt f k = some (beamc_core.mach.MachOp.Label x))
            else i1 < i2 ∧ ∀ k, i1 < k → k < i2 → ∃ x, prog.opAt f k = some (beamc_core.mach.MachOp.Label x))) := by
  have segOp : ∀ {a b : Nat} {hp : Bool}, BeamcProofs.CertCheck.SegprodSound.PropSeg p mf a b hp →
      (if hp = true then ∃ j l tgt, a < j ∧ prog.opAt f j = some (beamc_core.mach.MachOp.Jmp l) ∧
          (∀ k, a < k → k < j → ∃ x, prog.opAt f k = some (beamc_core.mach.MachOp.Label x)) ∧
          (∀ k, tgt < k → k < b → ∃ x, prog.opAt f k = some (beamc_core.mach.MachOp.Label x))
        else a < b ∧ ∀ k, a < k → k < b → ∃ x, prog.opAt f k = some (beamc_core.mach.MachOp.Label x)) := by
    intro a b hp s
    cases hp
    · exact ⟨s.1, ncl_opAt hf s.2⟩
    · obtain ⟨j, l, tgt, h1, -, h3, -, -, -, -, -, n1, n2⟩ := s
      exact ⟨j, l, tgt.val, h1, opAt_of hf h3, ncl_opAt hf n1, ncl_opAt hf n2⟩
  obtain ⟨i0, i2, a0, h0, n0, h2, rest⟩ := pb
  refine ⟨i0, i2, a0, opAt_of hf h0, opAt_of hf h2, ncl_opAt hf n0, ?_⟩
  rcases rest with ⟨fn, hp, s⟩ | ⟨fr, i1, h1, h2, hfr, hh, hfe, s1, s2⟩
  · exact .inl ⟨fn, hp, segOp s⟩
  · exact .inr ⟨fr, i1, h1, h2, hfr, hh, opAt_of hf hfe, segOp s1, segOp s2⟩

/-- `n` `MachEv` steps in a row and their trace. -/
inductive StepsN (arch : Arch) (abi : Abi) (prog : Prog) (tbl : AbiTable W) (runtime : Runtime W) :
    Nat → State W → Trace → State W → Prop where
  | zero (s : State W) : StepsN arch abi prog tbl runtime 0 s [] s
  | succ {n s tr s' tr' s''} : MachEvStep arch abi prog tbl runtime s tr s' →
      StepsN arch abi prog tbl runtime n s' tr' s'' →
      StepsN arch abi prog tbl runtime (n + 1) s (tr ++ tr') s''

/-- **A run of labels**: `n` steps over `n` labels emit nothing and only move the pc by `n`. -/
theorem skip_labels {n : Nat} {s s' : State W} {tr : Trace}
    (r : StepsN arch abi prog tbl runtime n s tr s') :
    (∀ j, s.m.pc ≤ j → j < s.m.pc + n → ∃ x, prog.opAt s.func j = some (.Label x)) →
    tr = [] ∧ s' = { s with m := { s.m with pc := s.m.pc + n } } := by
  induction r with
  | zero s => intro _; exact ⟨rfl, by simp⟩
  | @succ n s₀ _ _ _ _ e _ ih =>
    intro hl
    obtain ⟨x, hx⟩ := hl s₀.m.pc (Nat.le_refl _) (by omega)
    obtain ⟨rfl, rfl⟩ := step_label e hx
    obtain ⟨rfl, rfl⟩ := ih (fun j a b => hl j (by simp [MState.adv] at a; omega)
      (by simp [MState.adv] at b; omega))
    have hn : s₀.m.pc + 1 + n = s₀.m.pc + (n + 1) := by omega
    exact ⟨rfl, by simp [MState.adv, hn]⟩

/-- **The framed propagation block with labels between its ops** (`PropBlock`'s shape, see
`propBlock_opAt`): labels, `MovRI cret, imm`, labels, `FrameExit frame`, labels, `Ret`. No event,
memory unchanged, and either a return to the caller with `cret = imm` (the frame popped) or the
outcome `returned imm` (LV's `pprop_framed`, labels allowed). -/
theorem pprop_labels_framed {s0 sA sB sC sD sE sF : State W} {t0 tA t1 tC t2 tE : Trace}
    {cret imm frame} {n0 n1 n2 : Nat}
    (hcret : cret.val = arch.retReg) (hsp : arch.retReg ≠ arch.spReg)
    (hsaved : arch.retReg ∉ prog.saved arch s0.func)
    (hlr : ∀ lr slot, arch.lr = some (lr, slot) → arch.retReg ≠ lr)
    (hhv : arch.retReg ∉ arch.havoc)
    (l0 : ∀ j, s0.m.pc ≤ j → j < s0.m.pc + n0 → ∃ x, prog.opAt s0.func j = some (.Label x))
    (h0 : prog.opAt s0.func (s0.m.pc + n0) = some (.MovRI cret imm))
    (l1 : ∀ j, s0.m.pc + n0 + 1 ≤ j → j < s0.m.pc + n0 + 1 + n1 →
      ∃ x, prog.opAt s0.func j = some (.Label x))
    (h1 : prog.opAt s0.func (s0.m.pc + n0 + 1 + n1) = some (.FrameExit frame)) (hfr : frame.val ≠ 0)
    (l2 : ∀ j, s0.m.pc + n0 + 1 + n1 + 1 ≤ j → j < s0.m.pc + n0 + 1 + n1 + 1 + n2 →
      ∃ x, prog.opAt s0.func j = some (.Label x))
    (h2 : prog.opAt s0.func (s0.m.pc + n0 + 1 + n1 + 1 + n2) = some .Ret)
    (r0 : StepsN arch abi prog tbl runtime n0 s0 t0 sA)
    (eA : MachEvStep arch abi prog tbl runtime sA tA sB)
    (r1 : StepsN arch abi prog tbl runtime n1 sB t1 sC)
    (eC : MachEvStep arch abi prog tbl runtime sC tC sD)
    (r2 : StepsN arch abi prog tbl runtime n2 sD t2 sE)
    (eE : MachEvStep arch abi prog tbl runtime sE tE sF) :
    t0 ++ tA ++ t1 ++ tC ++ t2 ++ tE = [] ∧ sF.m.mem = s0.m.mem ∧
      ((sF.outcome = s0.outcome ∧ sF.m.regs arch.retReg = imm.bv ∧
          ∃ fr, s0.frames = fr :: sF.frames) ∨
        sF.outcome = .returned imm.bv) := by
  obtain ⟨rfl, rfl⟩ := skip_labels r0 l0
  obtain ⟨rfl, rfl⟩ := step_movRI eA (by exact h0)
  obtain ⟨rfl, rfl⟩ := skip_labels r1 (fun j a b => l1 j a b)
  obtain ⟨rfl, hf2, hfs2, ho2, post⟩ := step_frameExit eC (by exact h1) hfr
  obtain ⟨_, _, _, keep, hmem2, hpc2, -⟩ := post
  obtain ⟨rfl, rfl⟩ := skip_labels r2 (by rw [hf2, hpc2]; exact l2)
  have r2v : sD.m.regs arch.retReg = imm.bv := by
    rw [keep _ hsp hsaved hlr]
    simp [MState.adv, MState.set, ← hcret]
  have hop3 : prog.opAt sD.func (sD.m.pc + n2) = some .Ret := by
    rw [hf2, hpc2]; exact h2
  obtain ⟨rfl, h3⟩ := step_ret eE hop3
  rcases h3 with ⟨fr, rest, hfr2, hrest, ho3, rpost⟩ | ⟨hm3, ho3⟩
  · obtain ⟨-, rkeep, rmem, -⟩ := rpost
    refine ⟨rfl, by rw [rmem]; exact hmem2, .inl ⟨by rw [ho3]; exact ho2, ?_, fr, ?_⟩⟩
    · rw [rkeep _ hhv hsp]; exact r2v
    · rw [hrest, ← hfr2]; exact hfs2.symm
  · exact ⟨rfl, by rw [hm3]; exact hmem2, .inr (by rw [ho3]; exact congrArg _ r2v)⟩

/-- **The frameless propagation block with labels**: labels, `MovRI cret, imm`, labels, `Ret`
(LV's `pprop_frameless`, labels allowed). -/
theorem pprop_labels_frameless {s0 sA sB sC sD : State W} {t0 tA t1 tC : Trace}
    {cret imm} {n0 n1 : Nat}
    (hcret : cret.val = arch.retReg) (hsp : arch.retReg ≠ arch.spReg)
    (hhv : arch.retReg ∉ arch.havoc)
    (l0 : ∀ j, s0.m.pc ≤ j → j < s0.m.pc + n0 → ∃ x, prog.opAt s0.func j = some (.Label x))
    (h0 : prog.opAt s0.func (s0.m.pc + n0) = some (.MovRI cret imm))
    (l1 : ∀ j, s0.m.pc + n0 + 1 ≤ j → j < s0.m.pc + n0 + 1 + n1 →
      ∃ x, prog.opAt s0.func j = some (.Label x))
    (h1 : prog.opAt s0.func (s0.m.pc + n0 + 1 + n1) = some .Ret)
    (r0 : StepsN arch abi prog tbl runtime n0 s0 t0 sA)
    (eA : MachEvStep arch abi prog tbl runtime sA tA sB)
    (r1 : StepsN arch abi prog tbl runtime n1 sB t1 sC)
    (eC : MachEvStep arch abi prog tbl runtime sC tC sD) :
    t0 ++ tA ++ t1 ++ tC = [] ∧ sD.m.mem = s0.m.mem ∧
      ((sD.outcome = s0.outcome ∧ sD.m.regs arch.retReg = imm.bv ∧
          ∃ fr, s0.frames = fr :: sD.frames) ∨
        sD.outcome = .returned imm.bv) := by
  obtain ⟨rfl, rfl⟩ := skip_labels r0 l0
  obtain ⟨rfl, rfl⟩ := step_movRI eA (by exact h0)
  obtain ⟨rfl, rfl⟩ := skip_labels r1 (fun j a b => l1 j a b)
  obtain ⟨rfl, h2⟩ := step_ret eC (by exact h1)
  rcases h2 with ⟨fr, rest, hfr2, hrest, ho3, rpost⟩ | ⟨hm3, ho3⟩
  · obtain ⟨-, rkeep, rmem, -⟩ := rpost
    refine ⟨rfl, by rw [rmem]; rfl, .inl ⟨ho3, ?_, fr, ?_⟩⟩
    · rw [rkeep _ hhv hsp]; simp [MState.adv, MState.set, ← hcret]
    · rw [hrest, ← hfr2]
  · exact ⟨rfl, by rw [hm3]; rfl, .inr (by rw [ho3]; simp [MState.adv, MState.set, ← hcret])⟩

end BeamcProofs.CertCheck.SegprodPProp
