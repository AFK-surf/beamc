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

/-- The ISA state agrees with the machine state: every fragment register, and NZCV is the
flags of `subs _, a, b` whenever the machine knows the last comparison was `a` vs `b`. -/
def RegsRel (m : MState) (s : A64St) : Prop :=
  (∀ r, A64Reg r → s.x r = m.regs r) ∧ (∀ a b, m.flags = some (a, b) → s.nzcv = subFlags a b)

/-- Running the words `ws` from any related state at their address ends right after them, in a
state related to `eff m` (the op's effect on registers and flags). -/
def BlockA64 (ws : List (BitVec 32)) (eff : MState → MState) : Prop :=
  ∀ code p (s : A64St) m, CodeAt code p ws → s.pc = p → RegsRel m s →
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
  rw [rz_r5 s d hd.1]; exact h.1 _ hd

/-- Writing a fragment register (and possibly the flags) on both sides keeps the relation. -/
theorem rel_write {m s} (h : RegsRel m s) {d : Nat} (hd : A64Reg d) (v : BitVec 64)
    (f : Option (BitVec 64 × BitVec 64)) (nz : NZCV)
    (hf : ∀ a b, f = some (a, b) → nz = subFlags a b) :
    RegsRel ((m.set d v).setFlags f) { s with x := Function.update s.x d v, nzcv := nz } := by
  refine ⟨fun r hr => ?_, fun a b hab => hf a b hab⟩
  by_cases hrd : r = d
  · subst hrd; simp [MState.set, MState.setFlags]
  · simp [MState.set, MState.setFlags, Function.update, hrd, h.1 r hr]

theorem rel_write_keep {m s} (h : RegsRel m s) {d : Nat} (hd : A64Reg d) (v : BitVec 64) :
    RegsRel (m.set d v) { s with x := Function.update s.x d v } := by
  refine ⟨fun r hr => ?_, fun a b hab => h.2 a b hab⟩
  by_cases hrd : r = d
  · subst hrd; simp [MState.set]
  · simp [MState.set, Function.update, hrd, h.1 r hr]

/-- Writes to a non-fragment register (the scratch `x16`) keep the relation. -/
theorem rel_scratch {m s} (h : RegsRel m s) {d : Nat} (hd : ¬ A64Reg d) (hd31 : d < 31)
    (v : BitVec 64) : RegsRel m { s with x := Function.update s.x d v } := by
  refine ⟨fun r hr => ?_, h.2⟩
  have : r ≠ d := fun e => hd (e ▸ hr)
  simp [Function.update, this, h.1 r hr]

theorem rel_congr {m s1 s2} (h : RegsRel m s1) (hx : s2.x = s1.x) (hn : s2.nzcv = s1.nzcv) :
    RegsRel m s2 := by
  refine ⟨fun r hr => ?_, fun a b hab => ?_⟩
  · rw [hx]; exact h.1 r hr
  · rw [hn]; exact h.2 a b hab

/-! ## One-word blocks -/

theorem block_one {w : BitVec 32} {i : Inst} (hd : decodeA64 w = some i) {eff : MState → MState}
    (hex : ∀ (s : A64St) m, RegsRel m s → ∃ s', ExecA64 s i s' ∧ s'.pc = s.pc + 4 ∧
      RegsRel (eff m) s') : BlockA64 [w] eff := by
  intro code p s m hc hp hr
  obtain ⟨s', hx, hpc, hr'⟩ := hex s m hr
  exact ⟨s', star_one (a64_step (hp ▸ codeAt_head hc) hd hx), by rw [hpc, hp]; rfl, hr'⟩

theorem wz_r5 (s : A64St) (d : Std.U8) (h : d.val < 31) (v : BitVec 64) :
    s.wz (d.bv.setWidth 5) v = { s with x := Function.update s.x d.val v } := by
  unfold A64St.wz; rw [ite_eq_right (r5_ne31 d h), r5_toNat d (by omega)]

theorem shiftReg_zero (v : BitVec 64) : shiftReg 0 v 0 = v := by
  simp [shiftReg]

/-- `AluRR op d, s` (`d = d op s`): `adds`/`subs`/`and`/`orr`/`eor`/`madd .., xzr`. -/
theorem alu_rr_block (e : encode.aarch64.A64Emitter) (op : mach.AluOp) (d sr : Std.U8)
    (hd : A64Reg d.val) (hs : A64Reg sr.val) (h : e.buf.val.length + 4 ≤ U32.max) :
    ∃ e' ws, encode.aarch64.A64Emitter.alu_rr e op d sr = ok e' ∧
      e'.buf.val = e.buf.val ++ (ws.map le32).flatten ∧ ws.length = 1 ∧
      BlockA64 ws (effAluRR op d.val sr.val) := by
  obtain ⟨e', w, he, hb, hdw⟩ := alu_rr_spec e op d sr h
  refine ⟨e', [w], he, by simp [hb], rfl, block_one hdw fun s m hr => ?_⟩
  have ra := rel_reg hr hd
  have rb := rel_reg hr hs
  cases op
  · refine ⟨_, ExecA64.addSubReg (by decide), ?_, ?_⟩
    · simp [A64St.adv, A64St.setF, wz_r5 s d hd.1]
    · simp only [A64St.adv, A64St.setF, wz_r5 s d hd.1, ↓reduceIte, Bool.false_eq_true,
        shiftReg_zero]
      rw [ra, rb]
      exact rel_congr (rel_write hr hd _ none (addFlags (m.regs d.val) (m.regs sr.val))
        (by simp [aluFlags])) rfl rfl
  · refine ⟨_, ExecA64.addSubReg (by decide), ?_, ?_⟩
    · simp [A64St.adv, A64St.setF, wz_r5 s d hd.1]
    · simp only [A64St.adv, A64St.setF, wz_r5 s d hd.1, ↓reduceIte, shiftReg_zero]
      rw [ra, rb]
      exact rel_congr (rel_write hr hd _ _ (subFlags (m.regs d.val) (m.regs sr.val))
        (by simp [aluFlags])) rfl rfl
  · refine ⟨_, ExecA64.logicReg, ?_, ?_⟩
    · simp [A64St.adv, wz_r5 s d hd.1]
    · simp only [A64St.adv, wz_r5 s d hd.1, shiftReg_zero, show ((0 : BitVec 2) = 3) = False by decide,
        ↓reduceIte, ite_false]
      rw [ra, rb]
      exact rel_congr (rel_write hr hd _ none s.nzcv (by simp [aluFlags])) (by simp [logicOp, aluVal]) rfl
  · refine ⟨_, ExecA64.logicReg, ?_, ?_⟩
    · simp [A64St.adv, wz_r5 s d hd.1]
    · simp only [A64St.adv, wz_r5 s d hd.1, shiftReg_zero, show ((1 : BitVec 2) = 3) = False by decide,
        ↓reduceIte, ite_false]
      rw [ra, rb]
      exact rel_congr (rel_write hr hd _ none s.nzcv (by simp [aluFlags])) (by simp [logicOp, aluVal]) rfl
  · refine ⟨_, ExecA64.logicReg, ?_, ?_⟩
    · simp [A64St.adv, wz_r5 s d hd.1]
    · simp only [A64St.adv, wz_r5 s d hd.1, shiftReg_zero, show ((2 : BitVec 2) = 3) = False by decide,
        ↓reduceIte, ite_false]
      rw [ra, rb]
      exact rel_congr (rel_write hr hd _ none s.nzcv (by simp [aluFlags])) (by simp [logicOp, aluVal]) rfl
  · refine ⟨_, ExecA64.mulAdd, ?_, ?_⟩
    · simp [A64St.adv, wz_r5 s d hd.1]
    · simp only [A64St.adv, wz_r5 s d hd.1, ↓reduceIte, Bool.false_eq_true]
      have h31 : s.rz 31 = 0 := by simp [A64St.rz]
      rw [ra, rb, h31]
      exact rel_congr (rel_write hr hd _ none s.nzcv (by simp [aluFlags])) (by simp [aluVal]) rfl

/-! ## Blocks that materialise an immediate in `x16` first -/

theorem block_append {ws1 ws2 : List (BitVec 32)} {f g : MState → MState} (h1 : BlockA64 ws1 f)
    (h2 : BlockA64 ws2 g) : BlockA64 (ws1 ++ ws2) (g ∘ f) := by
  intro code p s m hc hp hr
  obtain ⟨hc1, hc2⟩ := codeAt_append hc
  obtain ⟨s1, hs1, hp1, hr1⟩ := h1 code p s m hc1 hp hr
  obtain ⟨s2, hs2, hp2, hr2⟩ := h2 code _ s1 (f m) hc2 hp1 hr1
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
  intro code p s m hc hp hrel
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

/-- `adds`/`subs d, d, #imm12` executed from a related state. -/
theorem exec_addsub_imm (s : A64St) (m : MState) (hr : RegsRel m s) (sub : Bool) (d : Std.U8)
    (hd : A64Reg d.val) (imm12 : BitVec 12) :
    ∃ s', ExecA64 s (.addSubImm sub true false (d.bv.setWidth 5) (d.bv.setWidth 5) imm12) s' ∧
      s'.pc = s.pc + 4 ∧ s'.x = Function.update s.x d.val
        (if sub then m.regs d.val - imm12.setWidth 64 else m.regs d.val + imm12.setWidth 64) ∧
      s'.nzcv = (if sub then subFlags (m.regs d.val) (imm12.setWidth 64)
        else addFlags (m.regs d.val) (imm12.setWidth 64)) := by
  refine ⟨_, ExecA64.addSubImm, ?_, ?_, ?_⟩ <;>
    simp [A64St.adv, A64St.setF, wz_r5 s d hd.1, rsp_r5 s d hd.1, hr.1 _ hd]

theorem rz16 (s : A64St) : s.rz 16#5 = s.x 16 := by simp [A64St.rz]

/-- `AluRI Add|Sub d, imm` on AArch64 (all three encodings: `imm12`, negated `imm12`, and
`mov_imm x16` + register form). -/
theorem alu_ri_addsub_block (e : encode.aarch64.A64Emitter) (sub : Bool) (d : Std.U8)
    (imm : Std.I32) (hd : A64Reg d.val) (h : e.buf.val.length + 20 ≤ U32.max) :
    ∃ e' ws, encode.aarch64.A64Emitter.alu_ri e (addSubOp sub) d imm = ok e' ∧
      e'.buf.val = e.buf.val ++ (ws.map le32).flatten ∧ ws.length ≤ 5 ∧
      BlockA64 ws (effAluRI (addSubOp sub) d.val imm) := by
  have hfl : ∀ (m : MState) (a : BitVec 64),
      ∀ x y, aluFlags (addSubOp sub) (m.regs d.val) a = some (x, y) →
        (if sub then subFlags (m.regs d.val) a else addFlags (m.regs d.val) a) = subFlags x y := by
    intro m a x y hxy; cases sub <;> simp_all [aluFlags, addSubOp]
  by_cases hp : 0 ≤ imm.val ∧ imm.val < 4096
  · obtain ⟨e', w, he, hb, hdw⟩ := alu_ri_addsub_spec e sub d imm hp.1 hp.2 (by omega)
    refine ⟨e', [w], he, by simp [hb], by simp, block_one hdw fun s m hr => ?_⟩
    obtain ⟨s', hx, hpc, hxs, hn⟩ := exec_addsub_imm s m hr sub d hd (imm.bv.setWidth 12)
    rw [imm12_pos imm hp.1 hp.2] at hxs hn
    refine ⟨s', hx, hpc, rel_congr (rel_write hr hd _ _ s'.nzcv ?_) ?_ rfl⟩
    · intro x y hxy; rw [hn]; exact hfl m _ x y hxy
    · rw [hxs]; cases sub <;> simp [aluVal, addSubOp]
  by_cases hn : imm.val < 0 ∧ -4096 < imm.val
  · obtain ⟨e', w, he, hb, hdw⟩ := alu_ri3_addsub_neg_spec e sub d d imm hn.1 hn.2 (by omega)
    refine ⟨e', [w], he, by simp [hb], by simp, block_one hdw fun s m hr => ?_⟩
    obtain ⟨s', hx, hpc, hxs, hnz⟩ := exec_addsub_imm s m hr (!sub) d hd
      (BitVec.ofNat 12 (-imm.val).toNat)
    have hk := imm12_neg imm hn.1 hn.2
    have hkn : ((BitVec.ofNat 12 (-imm.val).toNat).setWidth 64).toNat = (-imm.val).toNat := by
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
    rw [hk] at hxs hnz
    refine ⟨s', hx, hpc, rel_congr (rel_write hr hd _ _ s'.nzcv ?_) ?_ rfl⟩
    · intro x y hxy; rw [hnz]
      cases sub
      · simp [aluFlags, addSubOp] at hxy
      · simp only [aluFlags, addSubOp, Option.some.injEq, Prod.mk.injEq] at hxy
        obtain ⟨rfl, rfl⟩ := hxy
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        rw [addFlags_eq_subFlags_neg _ _ (by rw [← hk, hkn]; omega) (by rw [← hk, hkn]; omega),
          BitVec.neg_neg]
    · rw [hxs]; cases sub <;> simp [aluVal, addSubOp, BitVec.sub_eq_add_neg]
  · obtain ⟨e', ws, hr, hb, hl, hblk⟩ := large_block_off
      (eff := effAluRI (addSubOp sub) d.val imm)
      (alu_ri3_addsub_large_spec e sub d d imm (by omega) h) (fun s m hr h16 => by
        refine ⟨_, ExecA64.addSubReg (by decide), ?_, ?_⟩
        · simp [A64St.adv, A64St.setF, wz_r5 s d hd.1]
        · simp only [A64St.adv, A64St.setF, wz_r5 s d hd.1, ↓reduceIte, shiftReg_zero, rz16,
            h16, rel_reg hr hd]
          exact rel_congr (rel_write hr hd _ _ _ (fun x y hxy => hfl m _ x y hxy))
            (by cases sub <;> simp [aluVal, addSubOp]) rfl)
    exact ⟨e', ws, by unfold encode.aarch64.A64Emitter.alu_ri; exact hr, hb, hl, hblk⟩

theorem wsp_r5 (s : A64St) (d : Std.U8) (h : d.val < 31) (v : BitVec 64) :
    s.wsp (d.bv.setWidth 5) v = { s with x := Function.update s.x d.val v } := by
  unfold A64St.wsp; rw [ite_eq_right (r5_ne31 d h), r5_toNat d (by omega)]

theorem logicOp_of (op : mach.AluOp) (opc : BitVec 2) (hop : logicOpc op = some opc)
    (a b : BitVec 64) : logicOp opc a b = aluVal op a b ∧ opc ≠ 3 ∧ aluFlags op a b = none := by
  cases op <;> simp [logicOpc] at hop <;> subst hop <;> simp [logicOp, aluVal, aluFlags] <;> decide

/-- `AluRI And|Or|Xor d, imm`: a logical immediate (Arm `DecodeBitMasks` = `sext(imm)`) or
`mov_imm x16` + the register form. -/
theorem alu_ri_logic_block (e : encode.aarch64.A64Emitter) (op : mach.AluOp) (opc : BitVec 2)
    (hop : logicOpc op = some opc) (d : Std.U8) (imm : Std.I32) (hd : A64Reg d.val)
    (h : e.buf.val.length + 20 ≤ U32.max) :
    ∃ e' ws, encode.aarch64.A64Emitter.alu_ri e op d imm = ok e' ∧
      e'.buf.val = e.buf.val ++ (ws.map le32).flatten ∧ ws.length ≤ 5 ∧
      BlockA64 ws (effAluRI op d.val imm) := by
  have hri : encode.aarch64.A64Emitter.alu_ri e op d imm =
      encode.aarch64.A64Emitter.alu_ri3 e op d d imm := rfl
  rw [hri]
  rcases alu_ri3_logic_spec e op opc hop d d imm h with ⟨e', w, bm, he, hb, hdw, hbm⟩ | hL
  · refine ⟨e', [w], he, by simp [hb], by simp, block_one hdw fun s m hr => ?_⟩
    obtain ⟨hlo, h3, hf⟩ := logicOp_of op opc hop (m.regs d.val) (imm.bv.signExtend 64)
    refine ⟨_, ExecA64.logicImm hbm, ?_, ?_⟩
    · rw [ite_eq_right h3]; simp [A64St.adv, wsp_r5 s d hd.1]
    · simp only [A64St.adv, h3, ↓reduceIte, wsp_r5 s d hd.1, rel_reg hr hd, hlo]
      exact rel_congr (rel_write hr hd _ _ s.nzcv (by simp [hf])) rfl rfl
  · exact large_block_off hL fun s m hr h16 => by
      obtain ⟨hlo, h3, hf⟩ := logicOp_of op opc hop (m.regs d.val) (imm.bv.signExtend 64)
      refine ⟨_, ExecA64.logicReg, ?_, ?_⟩
      · rw [ite_eq_right h3]; simp [A64St.adv, wz_r5 s d hd.1]
      · simp only [A64St.adv, h3, ↓reduceIte, wz_r5 s d hd.1, rel_reg hr hd, shiftReg_zero, rz16,
          h16, hlo]
        exact rel_congr (rel_write hr hd _ _ s.nzcv (by simp [hf])) rfl rfl

/-- `AluRI Mul d, imm`: `mov_imm x16, sext(imm)` + `madd d, d, x16, xzr`. -/
theorem alu_ri_mul_block (e : encode.aarch64.A64Emitter) (d : Std.U8) (imm : Std.I32)
    (hd : A64Reg d.val) (h : e.buf.val.length + 20 ≤ U32.max) :
    ∃ e' ws, encode.aarch64.A64Emitter.alu_ri e .Mul d imm = ok e' ∧
      e'.buf.val = e.buf.val ++ (ws.map le32).flatten ∧ ws.length ≤ 5 ∧
      BlockA64 ws (effAluRI .Mul d.val imm) :=
  large_block_off (alu_ri3_mul_spec e d d imm h) fun s m hr h16 => by
    refine ⟨_, ExecA64.mulAdd, ?_, ?_⟩
    · simp [A64St.adv, wz_r5 s d hd.1]
    · simp only [A64St.adv, Bool.false_eq_true, ↓reduceIte, wz_r5 s d hd.1, rel_reg hr hd, rz16,
        h16]
      have h31 : s.rz 31 = 0 := by simp [A64St.rz]
      rw [h31]
      exact rel_congr (rel_write hr hd _ _ s.nzcv (by simp [aluFlags])) (by simp [aluVal]) rfl

/-! ## Compares and moves -/

theorem cmp_ri_neg_spec (e : encode.aarch64.A64Emitter) (a : Std.U8) (imm : Std.I32)
    (h0 : imm.val < 0) (h1 : -4096 < imm.val) (h : e.buf.val.length + 4 ≤ U32.max) :
    ∃ e' w, encode.aarch64.A64Emitter.cmp_ri e a imm = ok e' ∧
      e'.buf.val = e.buf.val ++ le32 w ∧
      decodeA64 w = some (.addSubImm false true false 31 (a.bv.setWidth 5)
        (BitVec.ofNat 12 (-imm.val).toNat)) := by
  have c1 : ¬ imm >= 0#i32 := by scalar_tac
  have c2 : imm < 0#i32 := by scalar_tac
  have c3 : imm > (-4096)#i32 := by scalar_tac
  obtain ⟨ni, hni, hniv⟩ := ineg_ok imm (by simp [IScalar.inBounds, I32.min_eq, I32.max_eq]; omega)
  have hv := hcast_nonneg_val ni (by omega)
  obtain ⟨w, hw, hd⟩ := addsub_imm_spec false true encode.aarch64.XZR a (IScalar.hcast .U32 ni) false
  obtain ⟨e', he', hb'⟩ := w_spec e w h
  unfold encode.aarch64.A64Emitter.cmp_ri
  rw [ite_eq_right c1, ite_eq_left c2, ite_eq_left c3]
  refine ⟨e', w.bv, by simp only [hni, lift, bind_ok, hw, he'], hb', ?_⟩
  rw [hd, show (encode.aarch64.XZR.bv.setWidth 5 : Reg) = 31 by rw [encode.aarch64.XZR]; decide]
  congr 2
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  show (IScalar.hcast .U32 ni).val % 2 ^ 12 = _
  rw [hv, hniv]

theorem cmp_ri_large_spec (e : encode.aarch64.A64Emitter) (a : Std.U8) (imm : Std.I32)
    (hl : imm.val ≤ -4096 ∨ 4096 ≤ imm.val) (h : e.buf.val.length + 20 ≤ U32.max) :
    LargeOffEmit (encode.aarch64.A64Emitter.cmp_ri e a imm) e imm
      (.addSubReg true true 0 31 (a.bv.setWidth 5) 16#5 0) := by
  obtain ⟨w, hw, hd⟩ := addsub_reg_spec true true encode.aarch64.XZR a encode.aarch64.IP0 0#u32
    0#u32 (by decide)
  have tail := off_tail e imm _ w hw (by
    rw [hd, ip0_5, show (encode.aarch64.XZR.bv.setWidth 5 : Reg) = 31 by
      rw [encode.aarch64.XZR]; decide]) h
  unfold encode.aarch64.A64Emitter.cmp_ri
  split_ifs <;> first | exact tail | (exfalso; scalar_tac)

theorem wz31 (s : A64St) (v : BitVec 64) : s.wz 31 v = s := by simp [A64St.wz]

/-- `CmpRI a, imm`: `cmp a, #imm12`, `cmn a, #-imm`, or `mov_imm x16` + `cmp a, x16`; NZCV ends
as the flags of `a - sext(imm)`. -/
theorem cmp_ri_block (e : encode.aarch64.A64Emitter) (a : Std.U8) (imm : Std.I32)
    (ha : A64Reg a.val) (h : e.buf.val.length + 20 ≤ U32.max) :
    ∃ e' ws, encode.aarch64.A64Emitter.cmp_ri e a imm = ok e' ∧
      e'.buf.val = e.buf.val ++ (ws.map le32).flatten ∧ ws.length ≤ 5 ∧
      BlockA64 ws (effCmp a.val (imm.bv.signExtend 64)) := by
  by_cases hp : 0 ≤ imm.val ∧ imm.val < 4096
  · obtain ⟨e', w, he, hb, hdw⟩ := cmp_ri_spec e a imm hp.1 hp.2 (by omega)
    refine ⟨e', [w], he, by simp [hb], by simp, block_one hdw fun s m hr => ?_⟩
    refine ⟨_, ExecA64.addSubImm, by simp [A64St.adv, A64St.setF, A64St.wz], ?_⟩
    simp only [A64St.adv, A64St.setF, A64St.wz, ↓reduceIte, rsp_r5 s a ha.1, hr.1 _ ha,
      Bool.false_eq_true, BitVec.shiftLeft_zero, imm12_pos imm hp.1 hp.2]
    exact ⟨hr.1, fun x y hxy => by simp [effCmp, MState.setFlags] at hxy; rw [← hxy.1, ← hxy.2]⟩
  by_cases hn : imm.val < 0 ∧ -4096 < imm.val
  · obtain ⟨e', w, he, hb, hdw⟩ := cmp_ri_neg_spec e a imm hn.1 hn.2 (by omega)
    refine ⟨e', [w], he, by simp [hb], by simp, block_one hdw fun s m hr => ?_⟩
    have hk := imm12_neg imm hn.1 hn.2
    have hkn : ((BitVec.ofNat 12 (-imm.val).toNat).setWidth 64).toNat = (-imm.val).toNat := by
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
    refine ⟨_, ExecA64.addSubImm, by simp [A64St.adv, A64St.setF, A64St.wz], ?_⟩
    simp only [A64St.adv, A64St.setF, A64St.wz, ↓reduceIte, rsp_r5 s a ha.1, hr.1 _ ha,
      Bool.false_eq_true, BitVec.shiftLeft_zero]
    refine ⟨hr.1, fun x y hxy => ?_⟩
    simp [effCmp, MState.setFlags] at hxy
    rw [← hxy.1, ← hxy.2, addFlags_eq_subFlags_neg _ _ (by omega) (by omega), hk, BitVec.neg_neg]
  · exact large_block_off (cmp_ri_large_spec e a imm (by omega) h) fun s m hr h16 => by
      refine ⟨_, ExecA64.addSubReg (by decide), by simp [A64St.adv, A64St.setF, A64St.wz], ?_⟩
      simp only [A64St.adv, A64St.setF, A64St.wz, ↓reduceIte, shiftReg_zero, rz16, h16, rel_reg hr ha]
      exact ⟨hr.1, fun x y hxy => by simp [effCmp, MState.setFlags] at hxy; rw [← hxy.1, ← hxy.2]⟩

/-- `CmpRR a, b`: `subs xzr, a, b`. -/
theorem cmp_rr_block (e : encode.aarch64.A64Emitter) (a b : Std.U8) (ha : A64Reg a.val)
    (hb : A64Reg b.val) (h : e.buf.val.length + 4 ≤ U32.max) :
    ∃ e' ws, (do
        let i1 ← encode.aarch64.addsub_reg true true encode.aarch64.XZR a b 0#u32 0#u32
        encode.aarch64.A64Emitter.w e i1) = ok e' ∧
      e'.buf.val = e.buf.val ++ (ws.map le32).flatten ∧ ws.length = 1 ∧
      BlockA64 ws (fun m => effCmp a.val (m.regs b.val) m) := by
  obtain ⟨w, hw, hdw⟩ := addsub_reg_spec true true encode.aarch64.XZR a b 0#u32 0#u32 (by decide)
  obtain ⟨e', he', hb'⟩ := w_spec e w h
  refine ⟨e', [w.bv], by simp only [hw, he', bind_ok], by simp [hb'], rfl,
    block_one hdw fun s m hr => ?_⟩
  refine ⟨_, ExecA64.addSubReg (by decide), by simp [A64St.adv, A64St.setF, A64St.wz,
    encode.aarch64.XZR], ?_⟩
  have hx : (encode.aarch64.XZR.bv.setWidth 5 : Reg) = 31 := by rw [encode.aarch64.XZR]; decide
  simp only [A64St.adv, A64St.setF, hx, A64St.wz, ↓reduceIte, shiftReg_zero,
    show ((0#u32 : Std.U32).bv.setWidth 2 : BitVec 2) = 0 from rfl,
    show ((0#u32 : Std.U32).bv.setWidth 6 : BitVec 6) = 0 from rfl, rel_reg hr ha, rel_reg hr hb]
  exact ⟨hr.1, fun x y hxy => by simp [effCmp, MState.setFlags] at hxy; rw [← hxy.1, ← hxy.2]⟩

/-- `MovRR d, s` (GPRs, not fused): `orr d, xzr, s`. -/
theorem mov_rr_block (e : encode.aarch64.A64Emitter) (d sr : Std.U8) (hd : A64Reg d.val)
    (hs : A64Reg sr.val) (h : e.buf.val.length + 4 ≤ U32.max) :
    ∃ e' ws, (do
        let i3 ← encode.aarch64.mov_reg d sr
        encode.aarch64.A64Emitter.w e i3) = ok e' ∧
      e'.buf.val = e.buf.val ++ (ws.map le32).flatten ∧ ws.length = 1 ∧
      BlockA64 ws (fun m => m.set d.val (m.regs sr.val)) := by
  obtain ⟨w, hw, hdw⟩ := mov_reg_spec d sr
  obtain ⟨e', he', hb'⟩ := w_spec e w h
  refine ⟨e', [w.bv], by simp only [hw, he', bind_ok], by simp [hb'], rfl,
    block_one hdw fun s m hr => ?_⟩
  refine ⟨_, ExecA64.logicReg, ?_, ?_⟩
  · rw [ite_eq_right (by decide)]; simp [A64St.adv, wz_r5 s d hd.1]
  · rw [ite_eq_right (by decide)]
    simp only [A64St.adv, wz_r5 s d hd.1, shiftReg_zero, rel_reg hr hs]
    have h31 : s.rz 31 = 0 := by simp [A64St.rz]
    rw [h31]
    exact rel_congr (rel_write_keep hr hd _) (by simp [logicOp]) rfl

/-- `MovRI d, imm`: the `mov_imm` sequence. -/
theorem mov_ri_block (e : encode.aarch64.A64Emitter) (d : Std.U8) (imm : Std.U64)
    (hd : A64Reg d.val) (h : e.buf.val.length + 16 ≤ U32.max) :
    ∃ e' ws, encode.aarch64.A64Emitter.mov_imm e d imm = ok e' ∧
      e'.buf.val = e.buf.val ++ (ws.map le32).flatten ∧ ws.length ≤ 4 ∧
      BlockA64 ws (fun m => m.set d.val imm.bv) := by
  obtain ⟨e', ws, insts, he, hb, hl, hdec, hrd, hrun⟩ := mov_imm_spec e d imm h
  refine ⟨e', ws, he, hb, hl, fun code p s m hc hp hr => ?_⟩
  have hd5 := r5_ne31 d hd.1
  have := movrun_exec code (d.bv.setWidth 5) hd5 ws insts s imm.bv (hp ▸ hc) hdec hrd
    ((hrun (s.x (d.bv.setWidth 5).toNat)).1)
  rw [r5_toNat d (by have := hd.1; omega)] at this
  exact ⟨_, this, by simp [hp], rel_congr (rel_write_keep hr hd _) rfl rfl⟩

end BeamcProofs.Sim
