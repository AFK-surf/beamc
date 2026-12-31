import BeamcProofs.Sim.MachToIsa.A64BlockCore

open Aeneas Aeneas.Std Result

namespace BeamcProofs.Sim

open beamc_core BeamcProofs BeamcProofs.A64 BeamcProofs.Spec.Mach

/-- `d = n op s`: `adds`/`subs`/`and`/`orr`/`eor`/`madd .., xzr`. -/
theorem alu_rr3_block (e : encode.aarch64.A64Emitter) (op : mach.AluOp) (d n sr : Std.U8)
    (hd : A64Reg d.val) (hn : A64Reg n.val) (hs : A64Reg sr.val) (h : e.buf.val.length + 4 ≤ U32.max) :
    ∃ e' ws, encode.aarch64.A64Emitter.alu_rr3 e op d n sr = ok e' ∧
      e'.buf.val = e.buf.val ++ (ws.map le32).flatten ∧ ws.length = 1 ∧
      BlockA64 ws (effAluRR3 op d.val n.val sr.val) := by
  obtain ⟨e', w, he, hb, hdw⟩ := alu_rr3_spec e op d n sr h
  refine ⟨e', [w], he, by simp [hb], rfl, block_one hdw fun s m hr => ?_⟩
  have ra := rel_reg hr hn
  have rb := rel_reg hr hs
  cases op
  · refine ⟨_, ExecA64.addSubReg (by decide), ?_, ?_⟩
    · simp [A64St.adv, A64St.setF, wz_r5 s d hd.1]
    · simp only [A64St.adv, A64St.setF, wz_r5 s d hd.1, ↓reduceIte, Bool.false_eq_true,
        shiftReg_zero]
      rw [ra, rb]
      exact rel_congr (rel_alu hr hd .Add _ _ _ (addFlags_ok _ _)) rfl rfl
  · refine ⟨_, ExecA64.addSubReg (by decide), ?_, ?_⟩
    · simp [A64St.adv, A64St.setF, wz_r5 s d hd.1]
    · simp only [A64St.adv, A64St.setF, wz_r5 s d hd.1, ↓reduceIte, shiftReg_zero]
      rw [ra, rb]
      exact rel_congr (rel_write hr hd _ _ (subFlags (m.regs n.val) (m.regs sr.val))
        (by simp [aluFlags])) rfl rfl
  · refine ⟨_, ExecA64.logicReg, ?_, ?_⟩
    · simp [A64St.adv, wz_r5 s d hd.1]
    · simp only [A64St.adv, wz_r5 s d hd.1, shiftReg_zero, show ((0 : BitVec 2) = 3) = False by decide,
        ↓reduceIte, ite_false]
      rw [ra, rb]
      exact rel_congr (rel_alu hr hd _ _ _ s.nzcv trivial) (by simp [logicOp, aluVal]) rfl
  · refine ⟨_, ExecA64.logicReg, ?_, ?_⟩
    · simp [A64St.adv, wz_r5 s d hd.1]
    · simp only [A64St.adv, wz_r5 s d hd.1, shiftReg_zero, show ((1 : BitVec 2) = 3) = False by decide,
        ↓reduceIte, ite_false]
      rw [ra, rb]
      exact rel_congr (rel_alu hr hd _ _ _ s.nzcv trivial) (by simp [logicOp, aluVal]) rfl
  · refine ⟨_, ExecA64.logicReg, ?_, ?_⟩
    · simp [A64St.adv, wz_r5 s d hd.1]
    · simp only [A64St.adv, wz_r5 s d hd.1, shiftReg_zero, show ((2 : BitVec 2) = 3) = False by decide,
        ↓reduceIte, ite_false]
      rw [ra, rb]
      exact rel_congr (rel_alu hr hd _ _ _ s.nzcv trivial) (by simp [logicOp, aluVal]) rfl
  · refine ⟨_, ExecA64.mulAdd, ?_, ?_⟩
    · simp [A64St.adv, wz_r5 s d hd.1]
    · simp only [A64St.adv, wz_r5 s d hd.1, ↓reduceIte, Bool.false_eq_true]
      have h31 : s.rz 31 = 0 := by simp [A64St.rz]
      rw [ra, rb, h31]
      exact rel_congr (rel_write hr hd _ none s.nzcv (by simp [aluFlags])) (by simp [aluVal]) rfl

/-- `adds`/`subs d, n, #imm12` executed from a related state. -/
theorem exec_addsub_imm3 (s : A64St) (m : MState) (hr : RegsRel m s) (sub : Bool) (d n : Std.U8)
    (hd : A64Reg d.val) (hn : A64Reg n.val) (imm12 : BitVec 12) :
    ∃ s', ExecA64 s (.addSubImm sub true false (d.bv.setWidth 5) (n.bv.setWidth 5) imm12) s' ∧
      s'.pc = s.pc + 4 ∧ s'.x = Function.update s.x d.val
        (if sub then m.regs n.val - imm12.setWidth 64 else m.regs n.val + imm12.setWidth 64) ∧
      s'.nzcv = (if sub then subFlags (m.regs n.val) (imm12.setWidth 64)
        else addFlags (m.regs n.val) (imm12.setWidth 64)) ∧ s'.sp = s.sp ∧ s'.mem = s.mem := by
  refine ⟨_, ExecA64.addSubImm, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [A64St.adv, A64St.setF, wz_r5 s d hd.1, rsp_r5 s n hn.1, hr.regs _ hn]

/-- `AluRI Add|Sub d, imm` on AArch64 (all three encodings: `imm12`, negated `imm12`, and
`mov_imm x16` + register form). -/
theorem alu_ri3_addsub_block (e : encode.aarch64.A64Emitter) (sub : Bool) (d n : Std.U8)
    (imm : Std.I32) (hd : A64Reg d.val) (hnreg : A64Reg n.val) (h : e.buf.val.length + 20 ≤ U32.max) :
    ∃ e' ws, encode.aarch64.A64Emitter.alu_ri3 e (addSubOp sub) d n imm = ok e' ∧
      e'.buf.val = e.buf.val ++ (ws.map le32).flatten ∧ ws.length ≤ 5 ∧
      BlockA64 ws (effAluRI3 (addSubOp sub) d.val n.val imm) := by
  have hfl : ∀ (m : MState) (a : BitVec 64),
      ∀ x y, aluFlags (addSubOp sub) (m.regs n.val) a = some (x, y) →
        (if sub then subFlags (m.regs n.val) a else addFlags (m.regs n.val) a) = subFlags x y := by
    intro m a x y hxy; cases sub <;> simp_all [aluFlags, addSubOp]
  by_cases hp : 0 ≤ imm.val ∧ imm.val < 4096
  · obtain ⟨e', w, he, hb, hdw⟩ := alu_ri3_addsub_spec e sub d n imm hp.1 hp.2 (by omega)
    refine ⟨e', [w], he, by simp [hb], by simp, block_one hdw fun s m hr => ?_⟩
    obtain ⟨s', hx, hpc, hxs, hn, hsp, hmem⟩ := exec_addsub_imm3 s m hr sub d n hd hnreg (imm.bv.setWidth 12)
    rw [imm12_pos imm hp.1 hp.2] at hxs hn
    refine ⟨s', hx, hpc, rel_congr (rel_alu hr hd (addSubOp sub) _ _ s'.nzcv ?_) ?_ rfl hsp hmem⟩
    · rw [hn]; cases sub
      · exact addFlags_ok _ _
      · rfl
    · rw [hxs]; cases sub <;> simp [aluVal, addSubOp]
  by_cases hn : imm.val < 0 ∧ -4096 < imm.val
  · obtain ⟨e', w, he, hb, hdw⟩ := alu_ri3_addsub_neg_spec e sub d n imm hn.1 hn.2 (by omega)
    refine ⟨e', [w], he, by simp [hb], by simp, block_one hdw fun s m hr => ?_⟩
    obtain ⟨s', hx, hpc, hxs, hnz, hsp, hmem⟩ := exec_addsub_imm3 s m hr (!sub) d n hd hnreg
      (BitVec.ofNat 12 (-imm.val).toNat)
    have hk := imm12_neg imm hn.1 hn.2
    have hkn : ((BitVec.ofNat 12 (-imm.val).toNat).setWidth 64).toNat = (-imm.val).toNat := by
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
    rw [hk] at hxs hnz
    refine ⟨s', hx, hpc, rel_congr (rel_alu hr hd (addSubOp sub) _ _ s'.nzcv ?_) ?_ rfl hsp hmem⟩
    · rw [hnz]
      have k0 : 0 < (-(imm.bv.signExtend 64)).toNat := by rw [← hk, hkn]; omega
      have k1 : (-(imm.bv.signExtend 64)).toNat < 2 ^ 63 := by rw [← hk, hkn]; omega
      cases sub
      · simp only [Bool.not_false, ↓reduceIte, addSubOp]
        generalize imm.bv.signExtend 64 = x at k0 k1
        have hxmin : x ≠ BitVec.intMin 64 := by
          intro e; subst e
          have : (-(BitVec.intMin 64)).toNat = 2 ^ 63 := by decide
          omega
        have hneg : (-x).toInt = - x.toInt := BitVec.toInt_neg_of_ne_intMin hxmin
        refine ⟨?_, ?_⟩
        · rw [subFlags_z]
          congr 1
          apply propext
          constructor
          · intro e; rw [e]; simp
          · intro e; exact eq_neg_of_add_eq_zero_left e
        · rw [subFlags_v, hneg, sub_neg_eq_add]
          congr 1
          apply propext
          constructor <;> intro e <;> omega
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, addSubOp]
        show addFlags _ _ = subFlags _ _
        rw [addFlags_eq_subFlags_neg _ _ k0 k1, BitVec.neg_neg]
    · rw [hxs]; cases sub <;> simp [aluVal, addSubOp, BitVec.sub_eq_add_neg]
  · obtain ⟨e', ws, hr, hb, hl, hblk⟩ := large_block_off
      (eff := effAluRI3 (addSubOp sub) d.val n.val imm)
      (alu_ri3_addsub_large_spec e sub d n imm (by omega) h) (fun s m hr h16 => by
        refine ⟨_, ExecA64.addSubReg (by decide), ?_, ?_⟩
        · simp [A64St.adv, A64St.setF, wz_r5 s d hd.1]
        · simp only [A64St.adv, A64St.setF, wz_r5 s d hd.1, ↓reduceIte, shiftReg_zero, rz16,
            h16, rel_reg hr hnreg]
          exact rel_congr (rel_alu hr hd (addSubOp sub) _ _ _ (by
              cases sub
              · exact addFlags_ok _ _
              · rfl))
            (by cases sub <;> simp [aluVal, addSubOp]) rfl)
    exact ⟨e', ws, hr, hb, hl, hblk⟩

theorem logicOp_of (op : mach.AluOp) (opc : BitVec 2) (hop : logicOpc op = some opc)
    (a b : BitVec 64) : logicOp opc a b = aluVal op a b ∧ opc ≠ 3 ∧ aluFlags op a b = none := by
  cases op <;> simp [logicOpc] at hop <;> subst hop <;> simp [logicOp, aluVal, aluFlags] <;> decide

/-- `AluRI And|Or|Xor d, imm`: a logical immediate (Arm `DecodeBitMasks` = `sext(imm)`) or
`mov_imm x16` + the register form. -/
theorem alu_ri3_logic_block (e : encode.aarch64.A64Emitter) (op : mach.AluOp) (opc : BitVec 2)
    (hop : logicOpc op = some opc) (d n : Std.U8) (imm : Std.I32) (hd : A64Reg d.val) (hn : A64Reg n.val)
    (h : e.buf.val.length + 20 ≤ U32.max) :
    ∃ e' ws, encode.aarch64.A64Emitter.alu_ri3 e op d n imm = ok e' ∧
      e'.buf.val = e.buf.val ++ (ws.map le32).flatten ∧ ws.length ≤ 5 ∧
      BlockA64 ws (effAluRI3 op d.val n.val imm) := by
  rcases alu_ri3_logic_spec e op opc hop d n imm h with ⟨e', w, bm, he, hb, hdw, hbm⟩ | hL
  · refine ⟨e', [w], he, by simp [hb], by simp, block_one hdw fun s m hr => ?_⟩
    obtain ⟨hlo, h3, hf⟩ := logicOp_of op opc hop (m.regs n.val) (imm.bv.signExtend 64)
    refine ⟨_, ExecA64.logicImm hbm, ?_, ?_⟩
    · rw [ite_eq_right h3]; simp [A64St.adv, wsp_r5 s d hd.1]
    · simp only [A64St.adv, h3, ↓reduceIte, wsp_r5 s d hd.1, rel_reg hr hn, hlo]
      exact rel_congr (rel_alu hr hd op _ _ s.nzcv (by
        cases op <;> simp [logicOpc] at hop <;> trivial)) rfl rfl
  · exact large_block_off hL fun s m hr h16 => by
      obtain ⟨hlo, h3, hf⟩ := logicOp_of op opc hop (m.regs n.val) (imm.bv.signExtend 64)
      refine ⟨_, ExecA64.logicReg, ?_, ?_⟩
      · rw [ite_eq_right h3]; simp [A64St.adv, wz_r5 s d hd.1]
      · simp only [A64St.adv, h3, ↓reduceIte, wz_r5 s d hd.1, rel_reg hr hn, shiftReg_zero, rz16,
          h16, hlo]
        exact rel_congr (rel_alu hr hd op _ _ s.nzcv (by
        cases op <;> simp [logicOpc] at hop <;> trivial)) rfl rfl

/-- `AluRI Mul d, imm`: `mov_imm x16, sext(imm)` + `madd d, d, x16, xzr`. -/
theorem alu_ri3_mul_block (e : encode.aarch64.A64Emitter) (d n : Std.U8) (imm : Std.I32)
    (hd : A64Reg d.val) (hn : A64Reg n.val) (h : e.buf.val.length + 20 ≤ U32.max) :
    ∃ e' ws, encode.aarch64.A64Emitter.alu_ri3 e .Mul d n imm = ok e' ∧
      e'.buf.val = e.buf.val ++ (ws.map le32).flatten ∧ ws.length ≤ 5 ∧
      BlockA64 ws (effAluRI3 .Mul d.val n.val imm) :=
  large_block_off (alu_ri3_mul_spec e d n imm h) fun s m hr h16 => by
    refine ⟨_, ExecA64.mulAdd, ?_, ?_⟩
    · simp [A64St.adv, wz_r5 s d hd.1]
    · simp only [A64St.adv, Bool.false_eq_true, ↓reduceIte, wz_r5 s d hd.1, rel_reg hr hn, rz16,
        h16]
      have h31 : s.rz 31 = 0 := by simp [A64St.rz]
      rw [h31]
      exact rel_congr (rel_write hr hd _ _ s.nzcv (by simp [aluFlags])) (by simp [aluVal]) rfl

theorem alu_rr_block (e : encode.aarch64.A64Emitter) (op : mach.AluOp) (d sr : Std.U8)
    (hd : A64Reg d.val) (hs : A64Reg sr.val) (h : e.buf.val.length + 4 ≤ U32.max) :
    ∃ e' ws, encode.aarch64.A64Emitter.alu_rr e op d sr = ok e' ∧
      e'.buf.val = e.buf.val ++ (ws.map le32).flatten ∧ ws.length = 1 ∧
      BlockA64 ws (effAluRR op d.val sr.val) :=
  alu_rr3_block e op d d sr hd hd hs h

theorem alu_ri_addsub_block (e : encode.aarch64.A64Emitter) (sub : Bool) (d : Std.U8)
    (imm : Std.I32) (hd : A64Reg d.val) (h : e.buf.val.length + 20 ≤ U32.max) :
    ∃ e' ws, encode.aarch64.A64Emitter.alu_ri e (addSubOp sub) d imm = ok e' ∧
      e'.buf.val = e.buf.val ++ (ws.map le32).flatten ∧ ws.length ≤ 5 ∧
      BlockA64 ws (effAluRI (addSubOp sub) d.val imm) :=
  alu_ri3_addsub_block e sub d d imm hd hd h

theorem alu_ri_logic_block (e : encode.aarch64.A64Emitter) (op : mach.AluOp) (opc : BitVec 2)
    (hop : logicOpc op = some opc) (d : Std.U8) (imm : Std.I32) (hd : A64Reg d.val)
    (h : e.buf.val.length + 20 ≤ U32.max) :
    ∃ e' ws, encode.aarch64.A64Emitter.alu_ri e op d imm = ok e' ∧
      e'.buf.val = e.buf.val ++ (ws.map le32).flatten ∧ ws.length ≤ 5 ∧
      BlockA64 ws (effAluRI op d.val imm) :=
  alu_ri3_logic_block e op opc hop d d imm hd hd h

theorem alu_ri_mul_block (e : encode.aarch64.A64Emitter) (d : Std.U8) (imm : Std.I32)
    (hd : A64Reg d.val) (h : e.buf.val.length + 20 ≤ U32.max) :
    ∃ e' ws, encode.aarch64.A64Emitter.alu_ri e .Mul d imm = ok e' ∧
      e'.buf.val = e.buf.val ++ (ws.map le32).flatten ∧ ws.length ≤ 5 ∧
      BlockA64 ws (effAluRI .Mul d.val imm) :=
  alu_ri3_mul_block e d d imm hd hd h

end BeamcProofs.Sim
