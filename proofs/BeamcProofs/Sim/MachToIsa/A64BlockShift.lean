import BeamcProofs.Sim.MachToIsa.A64BlockCore

open Aeneas Aeneas.Std Result

namespace BeamcProofs.Sim

open beamc_core BeamcProofs BeamcProofs.A64

theorem shift3_block (e : encode.aarch64.A64Emitter) (op : mach.ShiftOp) (d n amt : Std.U8)
    (hd : A64Reg d.val) (hn : A64Reg n.val) (h : e.buf.val.length + 4 ≤ U32.max) :
    ∃ e' w, encode.aarch64.A64Emitter.shift3 e op d n amt = ok e' ∧
      e'.buf.val = e.buf.val ++ le32 w ∧
      BlockA64 [w] (fun m => m.shift op d.val n.val amt) := by
  have amount : (amt.bv.setWidth 6).toNat = amt.val % 64 := BitVec.toNat_setWidth _ _
  cases op with
  | Shl =>
    obtain ⟨e', w, he, hb, hw⟩ := shift3_lsl_spec e d n amt h
    refine ⟨e', w, he, hb, block_one hw fun s m hr => ⟨_, ExecA64.bitfieldLsl, ?_, ?_⟩⟩
    · simp [A64St.adv, wz_r5 s d hd.1]
    · simp only [A64St.adv, wz_r5 s d hd.1, rel_reg hr hn, amount, MState.shift, shiftVal, hr.flagless.2, Bool.false_eq_true, false_and, ite_false]
      exact rel_congr (rel_write hr hd _ none s.nzcv (by simp)) rfl rfl
  | Shr =>
    obtain ⟨e', w, he, hb, hw⟩ := shift3_right_spec e false d n amt h
    refine ⟨e', w, he, hb, block_one hw fun s m hr => ⟨_, ExecA64.bitfieldRight, ?_, ?_⟩⟩
    · simp [A64St.adv, wz_r5 s d hd.1]
    · simp only [A64St.adv, Bool.false_eq_true, ↓reduceIte, wz_r5 s d hd.1,
        rel_reg hr hn, amount, MState.shift, shiftVal, hr.flagless.2, Bool.false_eq_true, false_and, ite_false]
      exact rel_congr (rel_write hr hd _ none s.nzcv (by simp)) rfl rfl
  | Sar =>
    obtain ⟨e', w, he, hb, hw⟩ := shift3_right_spec e true d n amt h
    refine ⟨e', w, he, hb, block_one hw fun s m hr => ⟨_, ExecA64.bitfieldRight, ?_, ?_⟩⟩
    · simp [A64St.adv, wz_r5 s d hd.1]
    · simp only [A64St.adv, ↓reduceIte, wz_r5 s d hd.1,
        rel_reg hr hn, amount, MState.shift, shiftVal, hr.flagless.2, Bool.false_eq_true, false_and, ite_false]
      exact rel_congr (rel_write hr hd _ none s.nzcv (by simp)) rfl rfl

end BeamcProofs.Sim
