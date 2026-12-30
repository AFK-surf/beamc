/- A decoded x86 instruction implements the corresponding straight-line Mach operation. -/
import BeamcProofs.Sim.MachToIsa.X86Isa
import BeamcProofs.Sim.MachToIsa.Effects

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim

open beamc_core BeamcProofs BeamcProofs.X86 BeamcProofs.Spec.Mach

def X86Fpr (r : Nat) : Prop := 32 ≤ r ∧ r < 48

def X86Tracked (r : Nat) : Prop := r < 16 ∨ X86Fpr r

/-- The flags a non-compare flag source leaves on x86-64. -/
def X86FlagSrcAgree : FlagSrc → X86Flags → Prop
  | .add a b, f => f.zf = some (decide (a + b = 0)) ∧
      f.overflow = some (decide ((a + b).toInt ≠ a.toInt + b.toInt))
  | .zero r, f => f.zf = some (decide (r = 0))
  | .fcmp order, f => f = x86FloatFlags order
  | .mul ov, f => f.overflow = some ov

/-- The register file, flags and memory of an x86-64 state agree with the Mach state on the
tracked registers, memory and every flag reading the Mach state defines. -/
structure RegsRelX86Core (mregs : Nat → BitVec 64) (mflags : Option (BitVec 64 × BitVec 64))
    (mmem : Memory) (movf : Option Bool) (mx : Option FlagSrc)
    (regs : Nat → BitVec 64) (flags : X86Flags) (memory : Memory) : Prop where
  tracked : ∀ r, X86Tracked r → regs r = mregs r
  cmp : ∀ a b, mflags = some (a, b) → flags = x86SubFlags a b
  mem : memory = mmem
  overflow : ∀ ov, movf = some ov → flags.overflow = some ov
  xflags : ∀ src, mx = some src → X86FlagSrcAgree src flags

/-- The relation reads only the registers, flags and memory of both states (never the
program counters), so it is stable under `adv`/`goto` by definitional unfolding. -/
def RegsRelX86 (m : MState) (s : X86St) : Prop :=
  RegsRelX86Core m.regs m.flags m.mem m.mulOverflow m.xflags s.r s.flags s.mem

theorem RegsRelX86.tracked {m s} (h : RegsRelX86 m s) (r : Nat) (hr : X86Tracked r) :
    s.r r = m.regs r := RegsRelX86Core.tracked h r hr

theorem RegsRelX86.cmp {m s} (h : RegsRelX86 m s) (a b : BitVec 64) (hab : m.flags = some (a, b)) :
    s.flags = x86SubFlags a b := RegsRelX86Core.cmp h a b hab

theorem RegsRelX86.mem {m s} (h : RegsRelX86 m s) : s.mem = m.mem := RegsRelX86Core.mem h

theorem RegsRelX86.overflow {m s} (h : RegsRelX86 m s) (ov : Bool) (hov : m.mulOverflow = some ov) :
    s.flags.overflow = some ov := RegsRelX86Core.overflow h ov hov

theorem RegsRelX86.xflags {m s} (h : RegsRelX86 m s) (src : FlagSrc) (hs : m.xflags = some src) :
    X86FlagSrcAgree src s.flags := RegsRelX86Core.xflags h src hs

theorem RegsRelX86.regs {m s} (h : RegsRelX86 m s) (r : Nat) (hr : r < 16) :
    s.r r = m.regs r := h.tracked r (.inl hr)

def BlockX86 (bs : List Std.U8) (eff : MState → MState)
    (enabled : MState → Prop := fun _ => True) : Prop :=
  ∀ code (s : X86St) m, X86BytesAt code s.pc bs → RegsRelX86 m s → enabled m →
    ∃ s', Star (x86LTS code) s [] s' ∧ s'.pc = s.pc + bs.length ∧ RegsRelX86 (eff m) s'

theorem x86_reg4 (d : Std.U8) (hd : d.val < 16) : (d.bv.setWidth 4).toNat = d.val := by
  rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt hd

theorem x86_write_regs {m s} (h : RegsRelX86 m s) (d : Std.U8) (v : BitVec 64)
    (hd : d.val < 16) (r : Nat) (hr : X86Tracked r) :
    (s.write (d.bv.setWidth 4) v).r r = (m.set d.val v).regs r := by
  simp only [X86St.write, MState.set, x86_reg4 d hd]
  by_cases hrd : r = d.val <;> simp [Function.update, hrd, h.tracked r hr]

theorem x86_step {code s s' bs i}
    (hf : X86BytesAt code s.pc bs) (hd : decodeX86 (bs.map (·.bv)) = some i)
    (hx : ExecX86 bs.length s i s') : (x86LTS code).step s none s' :=
  ⟨rfl, bs, i, hf, hd, hx⟩

theorem x86_run_one {code s s' bs i}
    (hf : X86BytesAt code s.pc bs) (hd : decodeX86 (bs.map (·.bv)) = some i)
    (hx : ExecX86 bs.length s i s') : Star (x86LTS code) s [] s' := by
  simpa using Star.single (x86_step hf hd hx)

theorem x86_movRR_block {bs d r} (hd : d.val < 16) (hr : r.val < 16)
    (hdec : decodeX86 (bs.map (·.bv)) = some ⟨0, true, [0x89], r.bv.setWidth 4,
      some (.reg (d.bv.setWidth 4)), []⟩) :
    BlockX86 bs (effOp (.MovRR d r)) := by
  intro code s m hf hm _
  refine ⟨_, x86_run_one hf hdec ExecX86.movRR, rfl, ?_, ?_, hm.mem, hm.overflow, hm.xflags⟩
  · intro k hk
    simpa only [X86St.adv, effOp, x86_reg4 r hr, hm.regs r.val hr] using
      x86_write_regs hm d (m.regs r.val) hd k hk
  · exact hm.cmp

theorem x86_movRI_block {bs i d v} (hd : d.val < 16)
    (hdec : decodeX86 (bs.map (·.bv)) = some i) (hpfx : i.pfx = 0)
    (himm : movImm i = some (d.bv.setWidth 4, v.bv)) :
    BlockX86 bs (effOp (.MovRI d v)) := by
  intro code s m hf hm _
  exact ⟨_, x86_run_one hf hdec (ExecX86.movRI hpfx himm), rfl,
    x86_write_regs hm d v.bv hd, hm.cmp, hm.mem, hm.overflow, hm.xflags⟩

/-- x86-64 `and`/`or`/`xor` leave exactly the flags of `cmp r, 0`. -/
theorem x86_logic_flags (op : mach.AluOp) (hop : op = .And ∨ op = .Or ∨ op = .Xor) (a b : BitVec 64) :
    x86AluFlags op a b = x86SubFlags (aluVal op a b) 0 := by
  have hc : (subFlags (aluVal op a b) 0).c = true := by
    rw [subFlags_c]; simp
  have hv : (subFlags (aluVal op a b) 0).v = false := by
    rw [subFlags_v]; simp
  have hz := subFlags_z (aluVal op a b) 0
  have hn := subFlags_zero_n (aluVal op a b)
  rcases hop with rfl | rfl | rfl <;>
    simp only [x86AluFlags, x86SubFlags, hc, hv, hz, hn, Bool.not_true]

theorem x86_alu_rel {m s} (h : RegsRelX86 m s) (op : mach.AluOp)
    (d : Std.U8) (hd : d.val < 16) (b : BitVec 64) (n : Nat) :
    RegsRelX86 (m.alu op d.val (m.regs d.val) b) ((s.alu op (d.bv.setWidth 4) b).adv n) := by
  have regs : ∀ r, X86Tracked r →
      ((s.alu op (d.bv.setWidth 4) b).adv n).r r = (m.set d.val (aluVal op (m.regs d.val) b)).regs r := by
    intro r hr
    simpa only [X86St.adv, X86St.alu, x86_reg4 d hd, h.regs d.val hd] using
      x86_write_regs h d (aluVal op (m.regs d.val) b) hd r hr
  have hflags : ((s.alu op (d.bv.setWidth 4) b).adv n).flags = x86AluFlags op (m.regs d.val) b := by
    simp only [X86St.adv, X86St.alu, x86_reg4 d hd, h.regs d.val hd]
  have logic (hop : op = .And ∨ op = .Or ∨ op = .Xor) :
      RegsRelX86 (m.alu op d.val (m.regs d.val) b) ((s.alu op (d.bv.setWidth 4) b).adv n) := by
    have hf : aluFlags op (m.regs d.val) b = none := by rcases hop with rfl | rfl | rfl <;> rfl
    have hm : m.alu op d.val (m.regs d.val) b =
        if m.env.logicFlags then ((m.set d.val (aluVal op (m.regs d.val) b)).setFlags none).setFlags
          (some (aluVal op (m.regs d.val) b, 0))
        else (m.set d.val (aluVal op (m.regs d.val) b)).setFlags none := by
      rw [← hf]; rcases hop with rfl | rfl | rfl <;> rfl
    rw [hm]
    split
    · refine ⟨regs, ?_, h.mem, by simp [MState.setFlags], by simp [MState.setFlags]⟩
      intro a z hz
      simp only [MState.setFlags, Option.some.injEq, Prod.mk.injEq] at hz
      obtain ⟨rfl, rfl⟩ := hz
      rw [hflags, x86_logic_flags op hop]
    · exact ⟨regs, by simp [MState.setFlags], h.mem, by simp [MState.setFlags], by simp [MState.setFlags]⟩
  cases op with
  | Add =>
    refine ⟨regs, by simp [MState.alu, MState.setFlags, aluFlags], h.mem,
      by simp [MState.alu, MState.setFlags], ?_⟩
    intro src hsrc
    simp only [MState.alu, MState.setFlags, Option.some.injEq] at hsrc
    subst hsrc
    rw [hflags]
    exact ⟨by simp [x86AluFlags, addFlags_z], by simp [x86AluFlags, addFlags_v]⟩
  | Sub =>
    refine ⟨regs, ?_, h.mem, by simp [MState.alu, MState.setFlags], by simp [MState.alu, MState.setFlags]⟩
    intro a z hz
    simp only [MState.alu, MState.setFlags, aluFlags, Option.some.injEq, Prod.mk.injEq] at hz
    obtain ⟨rfl, rfl⟩ := hz
    rw [hflags]; rfl
  | Mul =>
    exact ⟨regs, by simp [MState.alu, MState.setFlags, aluFlags], h.mem,
      by simp [MState.alu, MState.setFlags], by simp [MState.alu, MState.setFlags]⟩
  | And => exact logic (.inl rfl)
  | Or => exact logic (.inr (.inl rfl))
  | Xor => exact logic (.inr (.inr rfl))

theorem x86_aluRR_block {bs op d r} (hd : d.val < 16) (hr : r.val < 16)
    (hdec : decodeX86 (bs.map (·.bv)) = some (x86RegAlu op (d.bv.setWidth 4) (r.bv.setWidth 4))) :
    BlockX86 bs (effOp (.AluRR op d r)) := by
  intro code s m hf hm _
  refine ⟨_, x86_run_one hf hdec ExecX86.aluRR, rfl, ?_⟩
  rw [x86_reg4 r hr, hm.regs r.val hr]
  exact x86_alu_rel hm op d hd (m.regs r.val) _

theorem x86_aluRI_block {bs op d imm opcode bytes} (hd : d.val < 16) (hop : op ≠ .Mul)
    (hdec : decodeX86 (bs.map (·.bv)) = some
      ⟨0, true, [opcode], (aluDigit op).bv.setWidth 4, some (.reg (d.bv.setWidth 4)), bytes⟩)
    (himm : x86Imm opcode bytes = some (imm.bv.signExtend 64)) :
    BlockX86 bs (effOp (.AluRI op d imm)) := by
  intro code s m hf hm _
  exact ⟨_, x86_run_one hf hdec (ExecX86.aluRI hop himm), rfl, x86_alu_rel hm op d hd _ _⟩

theorem x86_imulRI_block {bs d imm bytes} (hd : d.val < 16)
    (hdec : decodeX86 (bs.map (·.bv)) = some
      ⟨0, true, [0x69], d.bv.setWidth 4, some (.reg (d.bv.setWidth 4)), bytes⟩)
    (himm : x86ImulImm bytes = some (imm.bv.signExtend 64)) :
    BlockX86 bs (effOp (.AluRI .Mul d imm)) := by
  intro code s m hf hm _
  exact ⟨_, x86_run_one hf hdec (ExecX86.imulRI himm), rfl, x86_alu_rel hm .Mul d hd _ _⟩

theorem x86_cmp_rel {m s} (h : RegsRelX86 m s) (a : Std.U8)
    (ha : a.val < 16) (b : BitVec 64) (n : Nat) :
    RegsRelX86 (effCmp a.val b m)
      (({ s with flags := x86SubFlags (s.r (a.bv.setWidth 4).toNat) b }).adv n) := by
  refine ⟨h.tracked, ?_, h.mem, by simp [effCmp, MState.setFlags], by simp [effCmp, MState.setFlags]⟩
  intro u v hv
  change some (m.regs a.val, b) = some (u, v) at hv
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hv)
  simp only [X86St.adv, x86_reg4 a ha, h.regs a.val ha]

theorem x86_cmpRR_block {bs a b} (ha : a.val < 16) (hb : b.val < 16)
    (hdec : decodeX86 (bs.map (·.bv)) = some ⟨0, true, [0x39], b.bv.setWidth 4,
      some (.reg (a.bv.setWidth 4)), []⟩) :
    BlockX86 bs (effOp (.CmpRR a b)) := by
  intro code s m hf hm _
  refine ⟨_, x86_run_one hf hdec ExecX86.cmpRR, rfl, ?_⟩
  rw [x86_reg4 b hb, hm.regs b.val hb]
  exact x86_cmp_rel hm a ha _ _

theorem x86_cmpRI_block {bs a imm opcode bytes} (ha : a.val < 16)
    (hdec : decodeX86 (bs.map (·.bv)) = some
      ⟨0, true, [opcode], 7, some (.reg (a.bv.setWidth 4)), bytes⟩)
    (himm : x86Imm opcode bytes = some (imm.bv.signExtend 64)) :
    BlockX86 bs (effOp (.CmpRI a imm)) := by
  intro code s m hf hm _
  exact ⟨_, x86_run_one hf hdec (ExecX86.cmpRI himm), rfl, x86_cmp_rel hm a ha _ _⟩

theorem x86_imm32 (w : BitVec 32) :
    x86Imm 0x81 ((le32 w).map (·.bv)) = some (w.signExtend 64) := by
  simpa [x86Imm, le32] using congrArg
    (fun x : BitVec 32 => some (x.signExtend 64)) (le32val_le32 w)

theorem x86_imulImm32 (w : BitVec 32) :
    x86ImulImm ((le32 w).map (·.bv)) = some (w.signExtend 64) := by
  simpa [x86ImulImm, le32] using congrArg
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
  · simpa only [immForm, ite_eq_right h] using x86_imm32 imm.bv

end BeamcProofs.Sim
