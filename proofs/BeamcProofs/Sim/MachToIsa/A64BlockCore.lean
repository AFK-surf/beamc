/-
Per-op blocks of the AArch64 backend: for each `MachOp` of the integer fragment, the words the
emitter appends, run on the ISA model from a state that agrees with the machine state, end in a
state that agrees with the machine state after the op (`BlockA64`).
-/
import BeamcProofs.Sim.MachToIsa.A64Run
import BeamcProofs.Sim.MachToIsa.Effects

open Aeneas Aeneas.Std Result

namespace BeamcProofs.Sim

open beamc_core BeamcProofs BeamcProofs.A64 BeamcProofs.Spec.Mach

/-- Registers the integer fragment may name on AArch64: `x0..x30` except the scratch `x16`/`x17`
(`IP0`/`IP1`, used by the encoder to materialise immediates). -/
def A64Reg (r : Nat) : Prop := r < 31 ∧ r ≠ 16 ∧ r ≠ 17

/-- The ISA state agrees on fragment registers, SP and byte-addressed memory.
NZCV records a readable comparison, or NE records the checked multiplication result. -/
def A64Fpr (r : Nat) : Prop := 32 ≤ r ∧ r < 64

def A64Tracked (r : Nat) : Prop := A64Reg r ∨ A64Fpr r

/-- The NZCV flags a non-compare flag source leaves on AArch64. -/
def A64FlagSrcAgree : FlagSrc → NZCV → Prop
  | .add a b, f => f.z = decide (a + b = 0) ∧ f.v = decide ((a + b).toInt ≠ a.toInt + b.toInt)
  | .zero r, f => f.z = decide (r = 0)
  | .fcmp order, f => f = a64FloatFlags order

structure RegsRelCore (mregs : Nat → BitVec 64) (mflags : Option (BitVec 64 × BitVec 64))
    (mmem : Memory) (movf : Option Bool) (mx : Option FlagSrc) (menv : MachConsts)
    (regs : Nat → BitVec 64) (nzcv : NZCV) (stack : BitVec 64) (memory : Memory) : Prop where
  tracked : ∀ r, A64Tracked r → regs r = mregs r
  cmp : ∀ a b, mflags = some (a, b) → nzcv = subFlags a b
  sp : stack = mregs 31
  mem : memory = mmem
  overflow : ∀ ov, movf = some ov → (!nzcv.z) = ov
  xflags : ∀ src, mx = some src → A64FlagSrcAgree src nzcv
  /-- `x17` (S0) is tracked as well: only the encoder's private `x16` and the fixed roles are
  not. Cross-function branches may pass a veneer that clobbers both; havocking them across such
  edges will be `MachEv`'s responsibility. -/
  x17 : regs 17 = mregs 17
  /-- The Mach state uses AArch64's flag behaviour: `and`/`orr`/`eor` and the `ubfm`/`sbfm`
  shifts leave NZCV alone, so neither records a flag source. -/
  flagless : menv.logicFlags = false ∧ menv.shiftFlags = false

/-- The relation reads only registers, flags, SP and memory (never the program counters). -/
def RegsRel (m : MState) (s : A64St) : Prop :=
  RegsRelCore m.regs m.flags m.mem m.mulOverflow m.xflags m.env s.x s.nzcv s.sp s.mem

theorem RegsRel.tracked {m s} (h : RegsRel m s) (r : Nat) (hr : A64Tracked r) :
    s.x r = m.regs r := RegsRelCore.tracked h r hr

theorem RegsRel.cmp {m s} (h : RegsRel m s) (a b : BitVec 64) (hab : m.flags = some (a, b)) :
    s.nzcv = subFlags a b := RegsRelCore.cmp h a b hab

theorem RegsRel.sp {m s} (h : RegsRel m s) : s.sp = m.regs 31 := RegsRelCore.sp h

theorem RegsRel.mem {m s} (h : RegsRel m s) : s.mem = m.mem := RegsRelCore.mem h

theorem RegsRel.overflow {m s} (h : RegsRel m s) (ov : Bool) (hov : m.mulOverflow = some ov) :
    (!s.nzcv.z) = ov := RegsRelCore.overflow h ov hov

theorem RegsRel.xflags {m s} (h : RegsRel m s) (src : FlagSrc) (hs : m.xflags = some src) :
    A64FlagSrcAgree src s.nzcv := RegsRelCore.xflags h src hs

theorem RegsRel.x17 {m s} (h : RegsRel m s) : s.x 17 = m.regs 17 := RegsRelCore.x17 h

theorem RegsRel.flagless {m s} (h : RegsRel m s) :
    m.env.logicFlags = false ∧ m.env.shiftFlags = false := RegsRelCore.flagless h

theorem RegsRel.regs {m s} (h : RegsRel m s) (r : Nat) (hr : A64Reg r) :
    s.x r = m.regs r := h.tracked r (.inl hr)

/-- Running the words `ws` from any related state at their address ends right after them, in a
state related to `eff m` (the op's effect on registers and flags). -/
def BlockA64 (ws : List (BitVec 32)) (eff : MState → MState)
    (enabled : MState → Prop := fun _ => True) : Prop :=
  ∀ code p (s : A64St) m, CodeAt code p ws → s.pc = p → RegsRel m s → enabled m →
    ∃ s', Star (a64LTS code) s [] s' ∧ s'.pc = p + 4 * ws.length ∧ RegsRel (eff m) s'

/-! ## Register plumbing -/

theorem r5_toNat (d : Std.U8) (h : d.val < 32) : (d.bv.setWidth 5).toNat = d.val := by
  rw [BitVec.toNat_setWidth]; show d.val % 2 ^ 5 = d.val; omega

theorem r5_ne31 (d : Std.U8) (h : d.val < 31) : d.bv.setWidth 5 ≠ 31 := by
  intro h'; have := congrArg BitVec.toNat h'; rw [r5_toNat d (by omega)] at this
  simp at this; omega

theorem rz_r5 (s : A64St) (d : Std.U8) (h : d.val < 31) : s.rz (d.bv.setWidth 5) = s.x d.val := by
  unfold A64St.rz; rw [ite_eq_right (r5_ne31 d h), r5_toNat d (by omega)]

theorem rel_reg {m s} (h : RegsRel m s) {d : Std.U8} (hd : A64Reg d.val) :
    s.rz (d.bv.setWidth 5) = m.regs d.val := by
  rw [rz_r5 s d hd.1]; exact h.regs _ hd

/-- A fragment register or `x17` (`S0`): the registers an op may name when its encoding borrows
only `x16` (`Lea`, `CmpRR`; PROBE-SCRATCH-A64). `x17` is tracked by `RegsRel` (`x17`). -/
def A64RegS (r : Nat) : Prop := A64Reg r ∨ r = 17

theorem rel_regS {m s} (h : RegsRel m s) {d : Std.U8} (hd : A64RegS d.val) :
    s.rz (d.bv.setWidth 5) = m.regs d.val := by
  rcases hd with hd | hd
  · exact rel_reg h hd
  · rw [rz_r5 s d (by omega), hd]; exact h.x17

/-- Writing `x17` on both sides keeps the relation. -/
theorem rel_write_x17 {m s} (h : RegsRel m s) (v : BitVec 64) :
    RegsRel (m.set 17 v) { s with x := Function.update s.x 17 v } := by
  refine ⟨fun r hr => ?_, h.cmp, ?_, h.mem, h.overflow, h.xflags, ?_, h.flagless⟩
  · have hne : r ≠ 17 := by
      rcases hr with hg | hf
      · exact hg.2.2
      · have := hf.1
        omega
    simp [MState.set, Function.update, hne, h.tracked r hr]
  · simp [MState.set, Function.update, h.sp]
  · simp [MState.set, Function.update]

/-- Writing a fragment register (and possibly the flags) on both sides keeps the relation. -/
theorem rel_write {m s} (h : RegsRel m s) {d : Nat} (hd : A64Reg d) (v : BitVec 64)
    (f : Option (BitVec 64 × BitVec 64)) (nz : NZCV)
    (hf : ∀ a b, f = some (a, b) → nz = subFlags a b) :
    RegsRel ((m.set d v).setFlags f) { s with x := Function.update s.x d v, nzcv := nz } := by
  refine ⟨fun r hr => ?_, hf, ?_, h.mem, by simp [MState.setFlags], by simp [MState.setFlags], ?_,
    h.flagless⟩
  · by_cases hrd : r = d
    · subst hrd; simp [MState.set, MState.setFlags]
    · simp [MState.set, MState.setFlags, Function.update, hrd, h.tracked r hr]
  · have hne : 31 ≠ d := by have := hd.1; omega
    simp [MState.set, MState.setFlags, Function.update, hne, h.sp]
  · have hne : 17 ≠ d := fun e => hd.2.2 e.symm
    simp [MState.set, MState.setFlags, Function.update, hne, h.x17]

/-- What the NZCV after an AArch64 ALU expansion must satisfy for `MState.alu`: `Add` leaves
Z/V of `a + b`, `Sub` the full flags of `cmp a, b`; logical ops and `Mul` record no flags
(`RegsRel.flagless`). -/
def A64AluFlagsOk (op : mach.AluOp) (a b : BitVec 64) (nz : NZCV) : Prop :=
  match op with
  | .Add => nz.z = decide (a + b = 0) ∧ nz.v = decide ((a + b).toInt ≠ a.toInt + b.toInt)
  | .Sub => nz = subFlags a b
  | _ => True

theorem addFlags_ok (a b : BitVec 64) : A64AluFlagsOk .Add a b (addFlags a b) :=
  ⟨addFlags_z a b, addFlags_v a b⟩

theorem rel_alu {m s} (h : RegsRel m s) {d : Nat} (hd : A64Reg d) (op : mach.AluOp)
    (a b : BitVec 64) (nz : NZCV) (hnz : A64AluFlagsOk op a b nz) :
    RegsRel (m.alu op d a b) { s with x := Function.update s.x d (aluVal op a b), nzcv := nz } := by
  have base := rel_write h hd (aluVal op a b) none nz (by simp)
  have plain : RegsRel ((m.set d (aluVal op a b)).setFlags (aluFlags op a b))
      { s with x := Function.update s.x d (aluVal op a b), nzcv := nz } := by
    cases op
    case Sub =>
      exact rel_write h hd _ _ nz (by
        intro x y hxy; simp only [aluFlags, Option.some.injEq, Prod.mk.injEq] at hxy
        obtain ⟨rfl, rfl⟩ := hxy; exact hnz)
    all_goals exact base
  have hl := h.flagless.1
  cases op
  case Add =>
    exact ⟨RegsRelCore.tracked base, RegsRelCore.cmp base, RegsRelCore.sp base, RegsRelCore.mem base,
      RegsRelCore.overflow base, fun src hs => by
        simp only [MState.alu, Option.some.injEq] at hs
        subst hs; exact hnz, RegsRelCore.x17 base, h.flagless⟩
  case And | Or | Xor => simpa only [MState.alu, hl, Bool.false_eq_true, ite_false] using plain
  all_goals exact plain

theorem rel_write_keep {m s} (h : RegsRel m s) {d : Nat} (hd : A64Tracked d) (v : BitVec 64) :
    RegsRel (m.set d v) { s with x := Function.update s.x d v } := by
  refine ⟨fun r hr => ?_, h.cmp, ?_, h.mem, h.overflow, h.xflags, ?_, h.flagless⟩
  · by_cases hrd : r = d
    · subst hrd; simp [MState.set]
    · simp [MState.set, Function.update, hrd, h.tracked r hr]
  · have hne : 31 ≠ d := by
      rcases hd with hg | hf
      · have := hg.1
        omega
      · have := hf.1
        omega
    simp [MState.set, Function.update, hne, h.sp]
  · have hne : 17 ≠ d := by
      rcases hd with hg | hf
      · exact fun e => hg.2.2 e.symm
      · have := hf.1
        omega
    simp [MState.set, Function.update, hne, h.x17]

/-- Writes to a non-fragment register (the scratch `x16`) keep the relation. -/
theorem rel_scratch {m s} (h : RegsRel m s) {d : Nat} (hd : ¬ A64Reg d) (hd31 : d < 31)
    (v : BitVec 64) (hd17 : d ≠ 17 := by decide) :
    RegsRel m { s with x := Function.update s.x d v } := by
  refine ⟨fun r hr => ?_, h.cmp, h.sp, h.mem, h.overflow, h.xflags,
    by simp [Function.update, Ne.symm hd17, h.x17], h.flagless⟩
  have : r ≠ d := by
    intro e
    rcases hr with hg | hf
    · exact hd (e ▸ hg)
    · have := hf.1
      omega
  simp [Function.update, this, h.tracked r hr]

theorem rel_congr {m s1 s2} (h : RegsRel m s1) (hx : s2.x = s1.x) (hn : s2.nzcv = s1.nzcv)
    (hsp : s2.sp = s1.sp := by rfl) (hm : s2.mem = s1.mem := by rfl) : RegsRel m s2 := by
  refine ⟨fun r hr => ?_, fun a b hab => ?_, hsp.trans h.sp, hm.trans h.mem, fun ov hov => ?_,
    fun src hs => ?_, ?_, h.flagless⟩
  · rw [hx]; exact h.tracked r hr
  · rw [hn]; exact h.cmp a b hab
  · rw [hn]; exact h.overflow ov hov
  · rw [hn]; exact h.xflags src hs
  · rw [hx]; exact h.x17

/-! ## One-word blocks -/

theorem block_one_when {w : BitVec 32} {i : Inst} (hd : decodeA64 w = some i)
    {eff : MState → MState} {enabled : MState → Prop}
    (hex : ∀ (s : A64St) m, RegsRel m s → enabled m → ∃ s', ExecA64 s i s' ∧ s'.pc = s.pc + 4 ∧
      RegsRel (eff m) s') : BlockA64 [w] eff enabled := by
  intro code p s m hc hp hr hen
  obtain ⟨s', hx, hpc, hr'⟩ := hex s m hr hen
  exact ⟨s', star_one (a64_step (hp ▸ codeAt_head hc) hd hx), by rw [hpc, hp]; rfl, hr'⟩

theorem block_one {w : BitVec 32} {i : Inst} (hd : decodeA64 w = some i) {eff : MState → MState}
    (hex : ∀ (s : A64St) m, RegsRel m s → ∃ s', ExecA64 s i s' ∧ s'.pc = s.pc + 4 ∧
      RegsRel (eff m) s') : BlockA64 [w] eff :=
  block_one_when hd (fun s m h _ => hex s m h)

theorem wz_r5 (s : A64St) (d : Std.U8) (h : d.val < 31) (v : BitVec 64) :
    s.wz (d.bv.setWidth 5) v = { s with x := Function.update s.x d.val v } := by
  unfold A64St.wz; rw [ite_eq_right (r5_ne31 d h), r5_toNat d (by omega)]

theorem shiftReg_zero (v : BitVec 64) : shiftReg 0 v 0 = v := by
  simp [shiftReg]

/-! ## Blocks that materialise an immediate in `x16` first -/

theorem block_append {ws1 ws2 : List (BitVec 32)} {f g : MState → MState} (h1 : BlockA64 ws1 f)
    (h2 : BlockA64 ws2 g) : BlockA64 (ws1 ++ ws2) (g ∘ f) := by
  intro code p s m hc hp hr _
  obtain ⟨hc1, hc2⟩ := codeAt_append hc
  obtain ⟨s1, hs1, hp1, hr1⟩ := h1 code p s m hc1 hp hr trivial
  obtain ⟨s2, hs2, hp2, hr2⟩ := h2 code _ s1 (f m) hc2 hp1 hr1 trivial
  refine ⟨s2, star_trans0 hs1 hs2, by rw [hp2, List.length_append]; ring, hr2⟩

/-- `mov_imm x16, sext(imm)` followed by one instruction that reads `x16`. -/
theorem large_block {r : Result encode.aarch64.A64Emitter} {e : encode.aarch64.A64Emitter}
    {v : BitVec 64} {inst : Inst} {eff : MState → MState} (hL : LargeValEmit r e v inst)
    (hex : ∀ (s : A64St) m, RegsRel m s → s.x 16 = v → ∃ s', ExecA64 s inst s' ∧
      s'.pc = s.pc + 4 ∧ RegsRel (eff m) s') :
    ∃ e' ws, r = ok e' ∧ e'.buf.val = e.buf.val ++ (ws.map le32).flatten ∧ ws.length ≤ 5 ∧
      BlockA64 ws eff := by
  obtain ⟨e', ws, insts, w, hr, hb, hl, hdec, hrd, hrun, hdw⟩ := hL
  refine ⟨e', ws ++ [w], hr, by simp [hb], by simp; omega, ?_⟩
  intro code p s m hc hp hrel _
  obtain ⟨hc1, hc2⟩ := codeAt_append hc
  have h16 : (16#5 : Reg) ≠ 31 := by decide
  have hrun1 := movrun_exec code 16#5 h16 ws insts s v (hp ▸ hc1) hdec hrd ((hrun (s.x 16)).1)
  set s1 : A64St := { s with pc := s.pc + 4 * ws.length, x := Function.update s.x 16 v }
  have hr1 : RegsRel m s1 := rel_scratch hrel (by simp [A64Reg]) (by omega) v
  have hx1 : s1.x 16 = v := by simp [s1]
  obtain ⟨s2, hx2, hp2, hr2⟩ := hex s1 m hr1 hx1
  have hp1 : s1.pc = p + 4 * ws.length := by simp [s1, hp]
  refine ⟨s2, star_trans0 hrun1 (star_one (a64_step (hp1 ▸ codeAt_head hc2) hdw hx2)), ?_, hr2⟩
  rw [hp2, hp1]; simp; ring

theorem large_block_off {r : Result encode.aarch64.A64Emitter} {e : encode.aarch64.A64Emitter}
    {imm : Std.I32} {inst : Inst} {eff : MState → MState} (hL : LargeOffEmit r e imm inst)
    (hex : ∀ (s : A64St) m, RegsRel m s → s.x 16 = imm.bv.signExtend 64 → ∃ s', ExecA64 s inst s' ∧
      s'.pc = s.pc + 4 ∧ RegsRel (eff m) s') :
    ∃ e' ws, r = ok e' ∧ e'.buf.val = e.buf.val ++ (ws.map le32).flatten ∧ ws.length ≤ 5 ∧
      BlockA64 ws eff := large_block hL hex

/-! ## Immediates -/

theorem sext_val (imm : Std.I32) : (imm.bv.signExtend 64).toInt = imm.val := by
  rw [BitVec.toInt_signExtend_of_le (by decide)]; rfl

theorem sext_eq_of_toInt (imm : Std.I32) (x : BitVec 64) (h : x.toInt = imm.val) :
    x = imm.bv.signExtend 64 := by
  apply BitVec.toInt_inj.mp; rw [h, sext_val]

theorem imm12_pos (imm : Std.I32) (h0 : 0 ≤ imm.val) (h1 : imm.val < 4096) :
    (imm.bv.setWidth 12).setWidth 64 = imm.bv.signExtend 64 := by
  apply sext_eq_of_toInt
  have hv : imm.bv.toNat = imm.val.toNat := by
    have : imm.bv.toInt = imm.val := rfl
    have c := BitVec.toInt_eq_toNat_cond imm.bv
    have b := imm.bv.isLt
    split at c <;> omega
  rw [BitVec.toInt_eq_toNat_cond]
  simp only [BitVec.toNat_setWidth, hv]
  split <;> omega

theorem imm12_neg (imm : Std.I32) (h0 : imm.val < 0) (h1 : -4096 < imm.val) :
    (BitVec.ofNat 12 (-imm.val).toNat).setWidth 64 = -(imm.bv.signExtend 64) := by
  have hy : (imm.bv.signExtend 64).toNat = (2 ^ 64 + imm.val).toNat := by
    have t := sext_val imm
    have c := BitVec.toInt_eq_toNat_cond (imm.bv.signExtend 64)
    have b := (imm.bv.signExtend 64).isLt
    split at c <;> omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_neg, hy]
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

theorem rsp_r5 (s : A64St) (d : Std.U8) (h : d.val < 31) : s.rsp (d.bv.setWidth 5) = s.x d.val := by
  unfold A64St.rsp; rw [ite_eq_right (r5_ne31 d h), r5_toNat d (by omega)]

theorem wsp_r5 (s : A64St) (d : Std.U8) (h : d.val < 31) (v : BitVec 64) :
    s.wsp (d.bv.setWidth 5) v = { s with x := Function.update s.x d.val v } := by
  unfold A64St.wsp; rw [ite_eq_right (r5_ne31 d h), r5_toNat d (by omega)]

theorem rz16 (s : A64St) : s.rz 16#5 = s.x 16 := by simp [A64St.rz]

end BeamcProofs.Sim
