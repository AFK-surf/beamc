import BeamcProofs.Sim.MachToIsa.A64BlockAlu

open Aeneas Aeneas.Std Result

namespace BeamcProofs.Sim

open beamc_core BeamcProofs BeamcProofs.A64 BeamcProofs.Spec.Mach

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
    simp only [A64St.adv, A64St.setF, A64St.wz, ↓reduceIte, rsp_r5 s a ha.1, hr.regs _ ha,
      Bool.false_eq_true, BitVec.shiftLeft_zero, imm12_pos imm hp.1 hp.2]
    exact ⟨hr.tracked, (fun x y hxy => by simp [effCmp, MState.setFlags] at hxy; rw [← hxy.1, ← hxy.2]), hr.sp, hr.mem, by simp [effCmp, MState.setFlags], by simp [effCmp, MState.setFlags],
      by simpa [A64St.adv, A64St.setF, A64St.wz, effCmp, MState.setFlags] using hr.x17, hr.flagless⟩
  by_cases hn : imm.val < 0 ∧ -4096 < imm.val
  · obtain ⟨e', w, he, hb, hdw⟩ := cmp_ri_neg_spec e a imm hn.1 hn.2 (by omega)
    refine ⟨e', [w], he, by simp [hb], by simp, block_one hdw fun s m hr => ?_⟩
    have hk := imm12_neg imm hn.1 hn.2
    have hkn : ((BitVec.ofNat 12 (-imm.val).toNat).setWidth 64).toNat = (-imm.val).toNat := by
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
    refine ⟨_, ExecA64.addSubImm, by simp [A64St.adv, A64St.setF, A64St.wz], ?_⟩
    simp only [A64St.adv, A64St.setF, A64St.wz, ↓reduceIte, rsp_r5 s a ha.1, hr.regs _ ha,
      Bool.false_eq_true, BitVec.shiftLeft_zero]
    refine ⟨hr.tracked, (fun x y hxy => ?_), hr.sp, hr.mem, by simp [effCmp, MState.setFlags], by simp [effCmp, MState.setFlags],
      by simpa [A64St.adv, A64St.setF, A64St.wz, effCmp, MState.setFlags] using hr.x17, hr.flagless⟩
    simp [effCmp, MState.setFlags] at hxy
    rw [← hxy.1, ← hxy.2, addFlags_eq_subFlags_neg _ _ (by omega) (by omega), hk, BitVec.neg_neg]
  · exact large_block_off (cmp_ri_large_spec e a imm (by omega) h) fun s m hr h16 => by
      refine ⟨_, ExecA64.addSubReg (by decide), by simp [A64St.adv, A64St.setF, A64St.wz], ?_⟩
      simp only [A64St.adv, A64St.setF, A64St.wz, ↓reduceIte, shiftReg_zero, rz16, h16, rel_reg hr ha]
      exact ⟨hr.tracked, (fun x y hxy => by simp [effCmp, MState.setFlags] at hxy; rw [← hxy.1, ← hxy.2]), hr.sp, hr.mem, by simp [effCmp, MState.setFlags], by simp [effCmp, MState.setFlags],
      by simpa [A64St.adv, A64St.setF, A64St.wz, effCmp, MState.setFlags] using hr.x17, hr.flagless⟩

/-- `CmpRR a, b`: `subs xzr, a, b`. -/
theorem cmp_rr_block (e : encode.aarch64.A64Emitter) (a b : Std.U8) (ha : A64RegS a.val)
    (hb : A64RegS b.val) (h : e.buf.val.length + 4 ≤ U32.max) :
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
    show ((0#u32 : Std.U32).bv.setWidth 6 : BitVec 6) = 0 from rfl, rel_regS hr ha, rel_regS hr hb]
  exact ⟨hr.tracked, (fun x y hxy => by simp [effCmp, MState.setFlags] at hxy; rw [← hxy.1, ← hxy.2]), hr.sp, hr.mem, by simp [effCmp, MState.setFlags], by simp [effCmp, MState.setFlags],
      by simpa [A64St.adv, A64St.setF, A64St.wz, effCmp, MState.setFlags] using hr.x17, hr.flagless⟩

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
    exact rel_congr (rel_write_keep hr (.inl hd) _) (by simp [logicOp]) rfl

/-- `MovRI d, imm`: the `mov_imm` sequence. -/
theorem mov_ri_block (e : encode.aarch64.A64Emitter) (d : Std.U8) (imm : Std.U64)
    (hd : A64Reg d.val) (h : e.buf.val.length + 16 ≤ U32.max) :
    ∃ e' ws, encode.aarch64.A64Emitter.mov_imm e d imm = ok e' ∧
      e'.buf.val = e.buf.val ++ (ws.map le32).flatten ∧ ws.length ≤ 4 ∧
      BlockA64 ws (fun m => m.set d.val imm.bv) := by
  obtain ⟨e', ws, insts, he, hb, hl, hdec, hrd, hrun⟩ := mov_imm_spec e d imm h
  refine ⟨e', ws, he, hb, hl, fun code p s m hc hp hr _ => ?_⟩
  have hd5 := r5_ne31 d hd.1
  have := movrun_exec code (d.bv.setWidth 5) hd5 ws insts s imm.bv (hp ▸ hc) hdec hrd
    ((hrun (s.x (d.bv.setWidth 5).toNat)).1)
  rw [r5_toNat d (by have := hd.1; omega)] at this
  exact ⟨_, this, by simp [hp], rel_congr (rel_write_keep hr (.inl hd) _) rfl rfl⟩

end BeamcProofs.Sim
