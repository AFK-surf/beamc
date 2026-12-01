/- A decoded x86 instruction implements the corresponding straight-line Mach operation. -/
import BeamcProofs.Sim.MachToIsa.X86Isa
import BeamcProofs.Sim.MachToIsa.Effects

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim

open beamc_core BeamcProofs BeamcProofs.X86 BeamcProofs.Spec.Mach

def RegsRelX86 (m : MState) (s : X86St) : Prop :=
  (∀ r, r < 16 → s.r r = m.regs r) ∧
  (∀ a b, m.flags = some (a, b) → s.flags = x86SubFlags a b)

def BlockX86 (bs : List Std.U8) (eff : MState → MState) : Prop :=
  ∀ code (s : X86St) m, X86BytesAt code s.pc bs → RegsRelX86 m s →
    ∃ s', (x86LTS code).step s none s' ∧ s'.pc = s.pc + bs.length ∧ RegsRelX86 (eff m) s'

theorem x86_reg4 (d : Std.U8) (hd : d.val < 16) : (d.bv.setWidth 4).toNat = d.val := by
  rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt hd

private theorem x86_write_regs {m s} (h : RegsRelX86 m s) (d : Std.U8) (v : BitVec 64)
    (hd : d.val < 16) (r : Nat) (hr : r < 16) :
    (s.write (d.bv.setWidth 4) v).r r = (m.set d.val v).regs r := by
  simp only [X86St.write, MState.set, x86_reg4 d hd]
  by_cases hrd : r = d.val <;> simp [Function.update, hrd, h.1 r hr]

theorem x86_step {code s s' bs i}
    (hf : X86BytesAt code s.pc bs) (hd : decodeX86 (bs.map (·.bv)) = some i)
    (hx : ExecX86 bs.length s i s') : (x86LTS code).step s none s' :=
  ⟨rfl, bs, i, hf, hd, hx⟩

theorem x86_movRR_block {bs d r} (hd : d.val < 16) (hr : r.val < 16)
    (hdec : decodeX86 (bs.map (·.bv)) = some ⟨0, true, [0x89], r.bv.setWidth 4,
      some (.reg (d.bv.setWidth 4)), []⟩) :
    BlockX86 bs (effOp (.MovRR d r)) := by
  intro code s m hf hm
  refine ⟨_, x86_step hf hdec ExecX86.movRR, rfl, ?_, ?_⟩
  · intro k hk
    simpa only [X86St.adv, effOp, x86_reg4 r hr, hm.1 r.val hr] using
      x86_write_regs hm d (m.regs r.val) hd k hk
  · exact hm.2

theorem x86_movRI_block {bs i d v} (hd : d.val < 16)
    (hdec : decodeX86 (bs.map (·.bv)) = some i) (hpfx : i.pfx = 0)
    (himm : movImm i = some (d.bv.setWidth 4, v.bv)) :
    BlockX86 bs (effOp (.MovRI d v)) := by
  intro code s m hf hm
  exact ⟨_, x86_step hf hdec (ExecX86.movRI hpfx himm), rfl,
    x86_write_regs hm d v.bv hd, hm.2⟩

private theorem x86_alu_rel {m s} (h : RegsRelX86 m s) (op : mach.AluOp)
    (d : Std.U8) (hd : d.val < 16) (b : BitVec 64) (n : Nat) :
    RegsRelX86 ((m.set d.val (aluVal op (m.regs d.val) b)).setFlags
      (aluFlags op (m.regs d.val) b)) ((s.alu op (d.bv.setWidth 4) b).adv n) := by
  constructor
  · intro r hr
    simpa only [MState.setFlags, X86St.adv, X86St.alu, x86_reg4 d hd, h.1 d.val hd] using
      x86_write_regs h d (aluVal op (m.regs d.val) b) hd r hr
  · intro a z hz
    change aluFlags op (m.regs d.val) b = some (a, z) at hz
    cases op <;> simp only [aluFlags, reduceCtorEq, Option.some.injEq] at hz
    obtain ⟨rfl, rfl⟩ := hz
    simp only [X86St.adv, X86St.alu, x86AluFlags, x86_reg4 d hd, h.1 d.val hd]

theorem x86_aluRR_block {bs op d r} (hd : d.val < 16) (hr : r.val < 16)
    (hdec : decodeX86 (bs.map (·.bv)) = some (x86RegAlu op (d.bv.setWidth 4) (r.bv.setWidth 4))) :
    BlockX86 bs (effOp (.AluRR op d r)) := by
  intro code s m hf hm
  refine ⟨_, x86_step hf hdec ExecX86.aluRR, rfl, ?_⟩
  rw [x86_reg4 r hr, hm.1 r.val hr]
  exact x86_alu_rel hm op d hd (m.regs r.val) _

theorem x86_aluRI_block {bs op d imm opcode bytes} (hd : d.val < 16) (hop : op ≠ .Mul)
    (hdec : decodeX86 (bs.map (·.bv)) = some
      ⟨0, true, [opcode], (aluDigit op).bv.setWidth 4, some (.reg (d.bv.setWidth 4)), bytes⟩)
    (himm : x86Imm opcode bytes = some (imm.bv.signExtend 64)) :
    BlockX86 bs (effOp (.AluRI op d imm)) := by
  intro code s m hf hm
  exact ⟨_, x86_step hf hdec (ExecX86.aluRI hop himm), rfl, x86_alu_rel hm op d hd _ _⟩

theorem x86_imulRI_block {bs d imm bytes} (hd : d.val < 16)
    (hdec : decodeX86 (bs.map (·.bv)) = some
      ⟨0, true, [0x69], d.bv.setWidth 4, some (.reg (d.bv.setWidth 4)), bytes⟩)
    (himm : x86Imm 0x69 bytes = some (imm.bv.signExtend 64)) :
    BlockX86 bs (effOp (.AluRI .Mul d imm)) := by
  intro code s m hf hm
  exact ⟨_, x86_step hf hdec (ExecX86.imulRI himm), rfl, x86_alu_rel hm .Mul d hd _ _⟩

private theorem x86_cmp_rel {m s} (h : RegsRelX86 m s) (a : Std.U8)
    (ha : a.val < 16) (b : BitVec 64) (n : Nat) :
    RegsRelX86 (effCmp a.val b m)
      (({ s with flags := x86SubFlags (s.r (a.bv.setWidth 4).toNat) b }).adv n) := by
  refine ⟨h.1, ?_⟩
  intro u v hv
  change some (m.regs a.val, b) = some (u, v) at hv
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hv)
  simp only [X86St.adv, x86_reg4 a ha, h.1 a.val ha]

theorem x86_cmpRR_block {bs a b} (ha : a.val < 16) (hb : b.val < 16)
    (hdec : decodeX86 (bs.map (·.bv)) = some ⟨0, true, [0x39], b.bv.setWidth 4,
      some (.reg (a.bv.setWidth 4)), []⟩) :
    BlockX86 bs (effOp (.CmpRR a b)) := by
  intro code s m hf hm
  refine ⟨_, x86_step hf hdec ExecX86.cmpRR, rfl, ?_⟩
  rw [x86_reg4 b hb, hm.1 b.val hb]
  exact x86_cmp_rel hm a ha _ _

theorem x86_cmpRI_block {bs a imm opcode bytes} (ha : a.val < 16)
    (hdec : decodeX86 (bs.map (·.bv)) = some
      ⟨0, true, [opcode], 7, some (.reg (a.bv.setWidth 4)), bytes⟩)
    (himm : x86Imm opcode bytes = some (imm.bv.signExtend 64)) :
    BlockX86 bs (effOp (.CmpRI a imm)) := by
  intro code s m hf hm
  exact ⟨_, x86_step hf hdec (ExecX86.cmpRI himm), rfl, x86_cmp_rel hm a ha _ _⟩

theorem x86_imm32 (opcode : BitVec 8) (h : opcode = 0x81 ∨ opcode = 0x69) (w : BitVec 32) :
    x86Imm opcode ((le32 w).map (·.bv)) = some (w.signExtend 64) := by
  rcases h with rfl | rfl <;> simpa [x86Imm, le32] using congrArg
    (fun x : BitVec 32 => some (x.signExtend 64)) (le32val_le32 w)

theorem x86_immForm (imm : Std.I32) :
    x86Imm (immForm imm).1 (immForm imm).2 = some (imm.bv.signExtend 64) := by
  by_cases h : fitsI8 imm
  · simp only [immForm, ite_eq_left h, x86Imm, ite_true]
    congr 1
    apply BitVec.toInt_inj.mp
    rw [BitVec.toInt_signExtend_of_le (by decide), BitVec.toInt_signExtend_of_le (by decide)]
    rw [← BitVec.signExtend_eq_setWidth_of_le (I32.bv imm) (show 8 ≤ 32 by decide),
      BitVec.toInt_signExtend_eq_toInt_bmod_of_le _ (by decide)]
    show imm.val.bmod 256 = imm.val
    exact Int.bmod_eq_of_le (by exact h.1) (by have := h.2; omega)
  · simpa only [immForm, ite_eq_right h] using x86_imm32 0x81 (Or.inl rfl) imm.bv

end BeamcProofs.Sim
