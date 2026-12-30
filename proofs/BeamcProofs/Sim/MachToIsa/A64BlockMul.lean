/- The checked signed multiply emits SMULH, the low product, and a comparison
against the sign extension of that low product. -/
import BeamcProofs.Sim.MachToIsa.A64Block

open Aeneas Aeneas.Std Result

namespace BeamcProofs.Sim

open beamc_core BeamcProofs BeamcProofs.A64 BeamcProofs.Spec.Mach
open encode.aarch64 (A64Emitter)

private theorem mul_flag (a b : BitVec 64) :
    (!(subFlags (signedHigh64 a b) ((a * b).sshiftRight 63)).z) = mulOverflow64 a b := by
  simp only [subFlags_z, mulOverflow64, ← decide_not, ne_eq]
  rw [decide_eq_decide]
  exact not_congr (signed_high_eq_sign_iff a b)

private theorem run_mul_ovf (d r : Std.U8) (hd : A64Reg d.val) (hr : A64Reg r.val)
    {w1 w2 w3 : BitVec 32}
    (h1 : decodeA64 w1 = some (.smulh 16 (d.bv.setWidth 5) (r.bv.setWidth 5)))
    (h2 : decodeA64 w2 = some (.mulAdd false (d.bv.setWidth 5) (d.bv.setWidth 5) (r.bv.setWidth 5) 31))
    (h3 : decodeA64 w3 = some (.addSubReg true true 2 31 16 (d.bv.setWidth 5) 63)) :
    BlockA64 [w1, w2, w3] (effOp (.MulOvf d r)) := by
  intro code p s m hc hp hm _
  let a := m.regs d.val
  let b := m.regs r.val
  let hi := signedHigh64 a b
  let low := a * b
  let s1 : A64St := { s with pc := s.pc + 4, x := Function.update s.x 16 hi }
  let s2 : A64St := { s1 with pc := s1.pc + 4, x := Function.update s1.x d.val low }
  let s3 : A64St := { s2 with pc := s2.pc + 4, nzcv := subFlags hi (low.sshiftRight 63) }
  have hm1 : RegsRel m s1 := rel_scratch hm (d := 16) (by simp [A64Reg]) (by omega) hi
  have hex1 : ExecA64 s (.smulh 16 (d.bv.setWidth 5) (r.bv.setWidth 5)) s1 := by
    have hw (v : BitVec 64) : s.wz (16 : Reg) v = { s with x := Function.update s.x 16 v } := rfl
    simpa only [s1, hi, a, b, A64St.adv, hw, rel_reg hm hd, rel_reg hm hr] using
        (ExecA64.smulh (s := s) (rd := 16) (rn := d.bv.setWidth 5) (rm := r.bv.setWidth 5))
  have hex2 : ExecA64 s1 (.mulAdd false (d.bv.setWidth 5) (d.bv.setWidth 5) (r.bv.setWidth 5) 31) s2 := by
    have hz : s1.rz 31#5 = 0#64 := by simp [A64St.rz]
    simpa [s2, low, a, b, A64St.adv, wz_r5 s1 d hd.1, rel_reg hm1 hd, rel_reg hm1 hr, hz] using
      (ExecA64.mulAdd (s := s1) (sub := false) (rd := d.bv.setWidth 5) (rn := d.bv.setWidth 5)
        (rm := r.bv.setWidth 5) (ra := 31#5))
  have hs16 : s2.x 16 = hi := by
    have hne : 16 ≠ d.val := Ne.symm hd.2.1
    simp [s2, s1, Function.update, hne]
  have hdval : s2.rz (d.bv.setWidth 5) = low := by rw [rz_r5 s2 d hd.1]; simp [s2]
  have hex3 : ExecA64 s2 (.addSubReg true true 2 31 16 (d.bv.setWidth 5) 63) s3 := by
    have hh : s2.rz (16 : Reg) = hi := (rz16 s2).trans hs16
    have hs : shiftReg (2 : BitVec 2) low (63 : BitVec 6) = low.sshiftRight 63 := rfl
    simpa only [A64St.adv, A64St.setF, s3, wz31, hh, hdval, hs, ↓reduceIte] using
      (ExecA64.addSubReg (s := s2) (sub := true) (flags := true) (sh := 2) (rd := 31) (rn := 16)
        (rm := d.bv.setWidth 5) (amt := 63) (by decide))
  have hpc1 : s1.pc = p + 4 := by simp [s1, hp]
  have hpc2 : s2.pc = p + 4 + 4 := by simp [s2, hpc1]
  have run1 := star_one (a64_step (hp ▸ codeAt_head hc) h1 hex1)
  have run2 := star_one (a64_step (hpc1 ▸ codeAt_head (codeAt_tail hc)) h2 hex2)
  have run3 := star_one (a64_step (hpc2 ▸ codeAt_head (codeAt_tail (codeAt_tail hc))) h3 hex3)
  refine ⟨s3, star_trans0 (star_trans0 run1 run2) run3, by simp [s3, hpc2], ?_⟩
  have hkeep := rel_write_keep hm1 (.inl hd) low
  refine ⟨hkeep.tracked, by simp [effOp, MState.mulOvf], hkeep.sp, hkeep.mem, ?_,
    by simp [effOp, MState.mulOvf], hkeep.x17, hkeep.flagless⟩
  intro ov hov
  have : mulOverflow64 a b = ov := Option.some.inj hov
  exact (mul_flag a b).trans this

theorem a64_mul_ovf_block (e : A64Emitter) (d r : Std.U8)
    (hd : A64Reg d.val) (hr : A64Reg r.val) (h : e.buf.val.length + 12 ≤ U32.max) :
    ∃ e' ws, (do
      let w ← encode.aarch64.smulh encode.aarch64.IP0 d r
      let e1 ← e.w w
      let w ← encode.aarch64.madd d d r encode.aarch64.XZR
      let e2 ← e1.w w
      let w ← encode.aarch64.addsub_reg true true encode.aarch64.XZR encode.aarch64.IP0 d 2#u32 63#u32
      e2.w w) = ok e' ∧ e'.buf.val = e.buf.val ++ (ws.map le32).flatten ∧ ws.length = 3 ∧
      BlockA64 ws (effOp (.MulOvf d r)) := by
  obtain ⟨w1, hw1, hd1⟩ := smulh_spec encode.aarch64.IP0 d r
  obtain ⟨e1, he1, hb1⟩ := w_spec e w1 (by omega)
  obtain ⟨w2, hw2, hd2⟩ := madd_spec d d r encode.aarch64.XZR
  obtain ⟨e2, he2, hb2⟩ := w_spec e1 w2 (by rw [hb1]; simp [le32]; omega)
  obtain ⟨w3, hw3, hd3⟩ := addsub_reg_spec true true encode.aarch64.XZR encode.aarch64.IP0 d
    2#u32 63#u32 (by decide)
  obtain ⟨e3, he3, hb3⟩ := w_spec e2 w3 (by rw [hb2, hb1]; simp [le32]; omega)
  have hz : encode.aarch64.XZR.bv.setWidth 5 = 31 := by rw [encode.aarch64.XZR]; decide
  rw [ip0_5] at hd1
  rw [hz] at hd2
  rw [hz, ip0_5] at hd3
  exact ⟨e3, [w1.bv, w2.bv, w3.bv], by simp only [hw1, he1, hw2, he2, hw3, he3, bind_ok],
    by simp [hb1, hb2, hb3, List.append_assoc], rfl, run_mul_ovf d r hd hr hd1 hd2 hd3⟩

end BeamcProofs.Sim
