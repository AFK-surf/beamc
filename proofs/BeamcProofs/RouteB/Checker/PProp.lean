import BeamcProofs.RouteB.Checker.MachStepEffect

/-!
# E2-PPROP, the machine side (LV 12-14)

P1's ruling (B) for V1b (12-13 23:45): after a call, `CmpRI cret, k; Jcc Eq L` with `L` exactly the
propagation block `MovRI cret, THE_NON_VALUE; FrameExit{frame}; Ret` (frameless:
`MovRI cret, THE_NON_VALUE; Ret`) is folded into the call's barrier with `exit = NONE`. The
translation lemma owed for it: once the exception arm is taken, the target runs the block to its
return with `cret = THE_NON_VALUE` and **no memory written** (so the `ctx` exception fields, and
everything else in memory, are what the call left), emitting no event.

Here: one `MachEvStep` at each op of the block (`step_movRI`, `step_frameExit`, `step_ret`), and the
block (`pprop_framed`, `pprop_frameless`).
-/

namespace BeamcProofs.RouteB.Checker.PProp

open Aeneas.Std
open BeamcProofs.Spec BeamcProofs.Sim BeamcProofs.Sim.MachEv
open BeamcProofs.RouteB.Checker.MachStepEffect

variable {W : Type} {arch : Arch} {abi : Abi} {prog : Prog} {tbl : AbiTable W}
  {runtime : Runtime W} {s s' : State W} {tr : Trace}

theorem calleeAt_none {f pc : Nat} {op : beamc_core.mach.MachOp} (h : prog.opAt f pc = some op)
    (h1 : ∀ sym n, op ≠ .CallRt sym n) (h2 : ∀ fr, op ≠ .GrowStack fr)
    (h3 : ∀ g n, op ≠ .CallFunc g n) : tbl.calleeAt prog f pc = none := by
  unfold AbiTable.calleeAt; rw [h]
  cases op
  case CallRt sym n => exact absurd rfl (h1 sym n)
  case GrowStack fr => exact absurd rfl (h2 fr)
  case CallFunc g n => exact absurd rfl (h3 g n)
  all_goals rfl

theorem ops_of_opAt {f pc : Nat} {ops : List beamc_core.mach.MachOp}
    {op : beamc_core.mach.MachOp} (hf : prog.funcs[f]? = some ops)
    (h : prog.opAt f pc = some op) : ops[pc]? = some op := by
  simpa [Prog.opAt, hf] using h

/-- The edges whose op differs from `op` (`hop`) are refuted. -/
macro "refute_op" hop:ident : tactic =>
  `(tactic| first
    | (have h := ‹Prog.opAt _ _ _ = some _›; rw [$hop:ident] at h; simp at h; done)
    | (rcases ‹_ ∨ _› with h | h <;> (rw [$hop:ident] at h; simp at h); done))

/-- **`MovRI d imm`**: a local step, no event, `d := imm`, memory unchanged. -/
theorem step_movRI {d imm} (e : MachEvStep arch abi prog tbl runtime s tr s')
    (hop : prog.opAt s.func s.m.pc = some (.MovRI d imm)) :
    tr = [] ∧ s' = { s with m := (s.m.set d.val imm.bv).adv } := by
  cases e
  case localOp ops m' _ hf ms _ => exact ⟨rfl, by rw [movRI_post (ops_of_opAt hf hop) ms]⟩
  case rtCall c _ hc _ _ =>
    rw [calleeAt_none hop (by simp) (by simp) (by simp)] at hc; cases hc
  all_goals refute_op hop

/-- **`FrameExit frame`** (`frame ≠ 0`): no event, memory unchanged, registers outside SP and the
saved CSRs unchanged; `func` and `frames` unchanged. -/
theorem step_frameExit {frame} (e : MachEvStep arch abi prog tbl runtime s tr s')
    (hop : prog.opAt s.func s.m.pc = some (.FrameExit frame)) (hfr : frame.val ≠ 0) :
    tr = [] ∧ s'.func = s.func ∧ s'.frames = s.frames ∧ s'.outcome = s.outcome ∧
      FrameExitPost arch (prog.saved arch s.func) frame.val s.m s'.m := by
  cases e
  case localOp ops m' _ hf ms _ =>
    have h := ops_of_opAt hf hop
    cases ms <;> simp_all
  case rtCall c _ hc _ _ =>
    rw [calleeAt_none hop (by simp) (by simp) (by simp)] at hc; cases hc
  case frameNop frame' _ hor h0 =>
    rcases hor with h | h <;> rw [hop] at h <;> simp at h
    exact absurd (h ▸ h0) hfr
  case frameExit frame' _ h _ post =>
    rw [hop] at h; simp at h; subst h; exact ⟨rfl, rfl, rfl, rfl, post⟩
  all_goals refute_op hop

/-- **`Ret`**: no event; memory unchanged; either a return to the caller (`RetPost`: registers
outside SP kept on x86-64, `havoc = []`) or, from the entry function, the outcome
`returned (retReg)`. -/
theorem step_ret (e : MachEvStep arch abi prog tbl runtime s tr s')
    (hop : prog.opAt s.func s.m.pc = some .Ret) :
    tr = [] ∧
      ((∃ fr rest, s.frames = fr :: rest ∧ s'.frames = rest ∧ s'.outcome = s.outcome ∧
          RetPost arch s.m (prog.consts fr.func) fr.retOp s'.m) ∨
        (s'.m = s.m ∧ s'.outcome = .returned (s.m.regs arch.retReg))) := by
  cases e
  case localOp ops m' _ hf ms _ =>
    have h := ops_of_opAt hf hop
    cases ms <;> simp_all
  case rtCall c _ hc _ _ =>
    rw [calleeAt_none hop (by simp) (by simp) (by simp)] at hc; cases hc
  case ret fr rest m' _ _ hfr _ _ post => exact ⟨rfl, .inl ⟨fr, rest, hfr, rfl, rfl, post⟩⟩
  case retTop _ _ _ _ => exact ⟨rfl, .inr ⟨rfl, rfl⟩⟩
  all_goals refute_op hop

/-- **The framed propagation block** `MovRI cret, imm; FrameExit frame; Ret` (`cret` the return
register, not a saved CSR): three edges, no event, **memory unchanged**, and either a return to the
caller with `cret = imm` (the frame popped) or, from the entry function, the outcome
`returned imm`. -/
theorem pprop_framed {s0 s1 s2 s3 : State W} {t1 t2 t3 : Trace} {cret imm frame}
    (hcret : cret.val = arch.retReg) (hsp : arch.retReg ≠ arch.spReg)
    (hsaved : arch.retReg ∉ prog.saved arch s0.func)
    (hlr : ∀ lr slot, arch.lr = some (lr, slot) → arch.retReg ≠ lr)
    (hhv : arch.retReg ∉ arch.havoc)
    (h0 : prog.opAt s0.func s0.m.pc = some (.MovRI cret imm))
    (h1 : prog.opAt s0.func (s0.m.pc + 1) = some (.FrameExit frame)) (hfr : frame.val ≠ 0)
    (h2 : prog.opAt s0.func (s0.m.pc + 2) = some .Ret)
    (e1 : MachEvStep arch abi prog tbl runtime s0 t1 s1)
    (e2 : MachEvStep arch abi prog tbl runtime s1 t2 s2)
    (e3 : MachEvStep arch abi prog tbl runtime s2 t3 s3) :
    t1 = [] ∧ t2 = [] ∧ t3 = [] ∧ s3.m.mem = s0.m.mem ∧
      ((s3.outcome = s0.outcome ∧ s3.m.regs arch.retReg = imm.bv ∧
          ∃ fr, s0.frames = fr :: s3.frames) ∨
        s3.outcome = .returned imm.bv) := by
  obtain ⟨rfl, rfl⟩ := step_movRI e1 h0
  obtain ⟨rfl, hf2, hfs2, ho2, post⟩ := step_frameExit e2 h1 hfr
  obtain ⟨_, _, _, keep, hmem2, hpc2, -⟩ := post
  have r2 : s2.m.regs arch.retReg = imm.bv := by
    rw [keep _ hsp hsaved hlr]
    simp [MState.adv, MState.set, ← hcret]
  have hop3 : prog.opAt s2.func s2.m.pc = some .Ret := by
    rw [hf2, hpc2]; exact h2
  obtain ⟨rfl, h3⟩ := step_ret e3 hop3
  refine ⟨rfl, rfl, rfl, ?_⟩
  rcases h3 with ⟨fr, rest, hfr2, hrest, ho3, rpost⟩ | ⟨hm3, ho3⟩
  · obtain ⟨-, rkeep, rmem, -⟩ := rpost
    refine ⟨by rw [rmem, hmem2]; rfl, .inl ⟨by rw [ho3, ho2], ?_, fr, ?_⟩⟩
    · rw [rkeep _ hhv hsp, r2]
    · rw [hrest, ← hfr2, hfs2]
  · refine ⟨by rw [hm3, hmem2]; rfl, .inr (by rw [ho3, r2])⟩

/-- **The frameless propagation block** `MovRI cret, imm; Ret`. -/
theorem pprop_frameless {s0 s1 s2 : State W} {t1 t2 : Trace} {cret imm}
    (hcret : cret.val = arch.retReg) (hsp : arch.retReg ≠ arch.spReg)
    (hhv : arch.retReg ∉ arch.havoc)
    (h0 : prog.opAt s0.func s0.m.pc = some (.MovRI cret imm))
    (h1 : prog.opAt s0.func (s0.m.pc + 1) = some .Ret)
    (e1 : MachEvStep arch abi prog tbl runtime s0 t1 s1)
    (e2 : MachEvStep arch abi prog tbl runtime s1 t2 s2) :
    t1 = [] ∧ t2 = [] ∧ s2.m.mem = s0.m.mem ∧
      ((s2.outcome = s0.outcome ∧ s2.m.regs arch.retReg = imm.bv ∧
          ∃ fr, s0.frames = fr :: s2.frames) ∨
        s2.outcome = .returned imm.bv) := by
  obtain ⟨rfl, rfl⟩ := step_movRI e1 h0
  obtain ⟨rfl, h2⟩ := step_ret e2 h1
  refine ⟨rfl, rfl, ?_⟩
  have r1 : (s0.m.set cret.val imm.bv).adv.regs arch.retReg = imm.bv := by
    simp [MState.adv, MState.set, ← hcret]
  rcases h2 with ⟨fr, rest, hfr2, hrest, ho3, rpost⟩ | ⟨hm3, ho3⟩
  · obtain ⟨-, rkeep, rmem, -⟩ := rpost
    refine ⟨by rw [rmem]; rfl, .inl ⟨ho3, ?_, fr, ?_⟩⟩
    · rw [rkeep _ hhv hsp, r1]
    · rw [hrest, ← hfr2]
  · refine ⟨by rw [hm3]; rfl, .inr (by rw [ho3, r1])⟩

end BeamcProofs.RouteB.Checker.PProp
