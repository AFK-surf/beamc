/- One 64-bit memory access through any of the AArch64 offset encodings. -/
import BeamcProofs.Sim.MachToIsa.A64BlockCore

open Aeneas Aeneas.Std Result

namespace BeamcProofs.Sim

open beamc_core BeamcProofs BeamcProofs.A64
open encode.aarch64 (A64Emitter)

def A64Base (r : Nat) : Prop := A64Reg r ∨ r = 31

theorem rsp_rel {m s} (hr : RegsRel m s) (b : Std.U8) (hb : A64Base b.val) :
    s.rsp (b.bv.setWidth 5) = m.regs b.val := by
  rcases hb with hb | hb
  · rw [rsp_r5 s b hb.1]; exact hr.regs _ hb
  · have h : b.bv.setWidth 5 = 31 := BitVec.eq_of_toNat_eq
      (by rw [r5_toNat b (by omega), hb]; rfl)
    simp [h, A64St.rsp, hb, hr.sp]

private theorem scaled_sext (off : Std.I32) (hs : ScaledOff off) :
    (BitVec.ofNat 12 (off.val.toNat / 8)).setWidth 64 * 8 = off.bv.signExtend 64 := by
  obtain ⟨h0, hmod, hq⟩ := hs
  have ht : (off.val.toNat : Int) = off.val := Int.toNat_of_nonneg h0
  have hlt : off.val.toNat / 8 < 4096 := by omega
  have hnat : off.val.toNat / 8 * 8 = off.val.toNat := by omega
  apply sext_eq_of_toInt
  have hv : ((BitVec.ofNat 12 (off.val.toNat / 8)).setWidth 64 * 8).toNat = off.val.toNat := by
    simp only [BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega : off.val.toNat / 8 < 2 ^ 64)]
    change off.val.toNat / 8 * 8 % 2 ^ 64 = off.val.toNat
    omega
  rw [toInt_cond, hv]
  split <;> omega

private theorem unscaled_sext (off : Std.I32) (hu : -256 ≤ off.val ∧ off.val ≤ 255) :
    (off.bv.setWidth 9).signExtend 64 = off.bv.signExtend 64 := by
  apply sext_eq_of_toInt
  rw [BitVec.toInt_signExtend_of_le (by decide),
    ← BitVec.signExtend_eq_setWidth_of_le _ (by decide),
    BitVec.toInt_signExtend_eq_toInt_bmod_of_le _ (by decide)]
  have hn : off.bv.toInt = off.val := rfl
  rw [hn]
  exact Int.bmod_eq_of_le (m := 2 ^ 9) (by norm_num; omega) (by norm_num; omega)

def memEffect (load : Bool) (t b : Nat) (off : Std.I32) (m : MState) : MState :=
  if load then m.load64 t b off else m.store64 t b off

private theorem transfer_rel {m s} (hr : RegsRel m s) (load : Bool) (t b : Std.U8)
    (ht : A64Reg t.val) (off : Std.I32) (p : BitVec 64) (hp : p = m.addr b.val off) :
    (s.transfer64 load (t.bv.setWidth 5) p).adv.pc = s.pc + 4 ∧
      RegsRel (memEffect load t.val b.val off m) (s.transfer64 load (t.bv.setWidth 5) p).adv := by
  subst p
  cases load
  · exact ⟨rfl, hr.tracked, hr.cmp, hr.sp, by simp [MState.store64, A64St.transfer64, A64St.adv,
      memEffect, hr.mem, rel_reg hr ht], hr.overflow, hr.xflags, hr.x17, hr.flagless⟩
  · simp only [A64St.transfer64, ↓reduceIte, A64St.adv, wz_r5 s t ht.1,
      memEffect, MState.load64, hr.mem]
    obtain ⟨hgpr, hcmp, hsp, _, hmul, hx, h17, hfl⟩ := rel_write_keep hr (.inl ht) (m.mem.read64 (m.addr b.val off))
    exact ⟨trivial, hgpr, hcmp, hsp, rfl, hmul, hx, h17, hfl⟩

/-- All immediate and register-offset paths, with the same little-endian access
and no changes to comparison flags. The base may be SP. -/
theorem a64_mem_block (e : A64Emitter) (load : Bool) (t b : Std.U8) (off : Std.I32)
    (ht : A64Reg t.val) (hbase : A64Base b.val) (h : e.buf.val.length + 20 ≤ U32.max) :
    ∃ e' ws, (if load then e.load t b off else e.store t b off) = ok e' ∧
      e'.buf.val = e.buf.val ++ (ws.map le32).flatten ∧ ws.length ≤ 5 ∧
      BlockA64 ws (memEffect load t.val b.val off) := by
  have h32 : t.val < 32 := by have := ht.1; omega
  by_cases hs : ScaledOff off
  · have out : ∃ e' w, (if load then e.load t b off else e.store t b off) = ok e' ∧
        e'.buf.val = e.buf.val ++ le32 w ∧
        decodeA64 w = some (.ldStImm load false (t.bv.setWidth 5) (b.bv.setWidth 5)
          (BitVec.ofNat 12 (off.val.toNat / 8))) := by
      cases load
      · exact store_scaled_spec e t b off h32 hs (by omega)
      · exact load_scaled_spec e t b off h32 hs (by omega)
    obtain ⟨e', w, he, hb, hd⟩ := out
    exact ⟨e', [w], he, by simp [hb], by simp, block_one hd fun s m hr =>
      ⟨_, ExecA64.ldStImm, transfer_rel hr load t b ht off _ (by
        rw [rsp_rel hr b hbase, scaled_sext off hs]; rfl)⟩⟩
  by_cases hu : -256 ≤ off.val ∧ off.val ≤ 255
  · have out : ∃ e' w, (if load then e.load t b off else e.store t b off) = ok e' ∧
        e'.buf.val = e.buf.val ++ le32 w ∧
        decodeA64 w = some (.ldStUnscaled load false (t.bv.setWidth 5) (b.bv.setWidth 5)
          (off.bv.setWidth 9)) := by
      cases load
      · exact store_unscaled_spec e t b off h32 hs hu (by omega)
      · exact load_unscaled_spec e t b off h32 hs hu (by omega)
    obtain ⟨e', w, he, hb, hd⟩ := out
    exact ⟨e', [w], he, by simp [hb], by simp, block_one hd fun s m hr =>
      ⟨_, ExecA64.ldStUnscaled, transfer_rel hr load t b ht off _ (by
        rw [rsp_rel hr b hbase, unscaled_sext off hu]; rfl)⟩⟩
  · have out : LargeOffEmit (if load then e.load t b off else e.store t b off) e off
        (.ldStReg load false (t.bv.setWidth 5) (b.bv.setWidth 5) 16#5) := by
      cases load
      · exact store_large_spec e t b off h32 hs hu h
      · exact load_large_spec e t b off h32 hs hu h
    exact large_block_off out fun s m hr h16 =>
      ⟨_, ExecA64.ldStReg, transfer_rel hr load t b ht off _ (by
        rw [rsp_rel hr b hbase, rz16, h16]; rfl)⟩

theorem d_reg5 (r : Std.U8) (hr : A64Fpr r.val) :
    32 + (r.bv.setWidth 5).toNat = r.val := by
  rw [BitVec.toNat_setWidth]
  change 32 + r.val % 32 = r.val
  unfold A64Fpr at hr
  omega

theorem d_rel {m s} (h : RegsRel m s) {r : Std.U8} (hr : A64Fpr r.val) :
    s.d (r.bv.setWidth 5) = m.regs r.val := by
  rw [A64St.d, d_reg5 r hr]
  exact h.tracked _ (.inr hr)

private theorem transfer_d_rel {m s} (hr : RegsRel m s) (load : Bool) (t b : Std.U8)
    (ht : A64Fpr t.val) (off : Std.I32) (p : BitVec 64) (hp : p = m.addr b.val off) :
    (s.transferD load (t.bv.setWidth 5) p).adv.pc = s.pc + 4 ∧
      RegsRel (memEffect load t.val b.val off m) (s.transferD load (t.bv.setWidth 5) p).adv := by
  subst p
  cases load
  · exact ⟨rfl, hr.tracked, hr.cmp, hr.sp, by simp [MState.store64, A64St.transferD, A64St.adv,
      memEffect, hr.mem, d_rel hr ht], hr.overflow, hr.xflags, hr.x17, hr.flagless⟩
  · simp only [A64St.transferD, ↓reduceIte, A64St.adv, A64St.wd, d_reg5 t ht,
      memEffect, MState.load64, hr.mem]
    obtain ⟨hregs, hcmp, hsp, _, hmul, hx, h17, hfl⟩ := rel_write_keep hr (.inr ht) (m.mem.read64 (m.addr b.val off))
    exact ⟨trivial, hregs, hcmp, hsp, rfl, hmul, hx, h17, hfl⟩

/-- Floating spill and reload share the integer memory and address semantics. -/
theorem a64_mem_d_block (e : A64Emitter) (load : Bool) (t b : Std.U8) (off : Std.I32)
    (ht : A64Fpr t.val) (hbase : A64Base b.val) (h : e.buf.val.length + 20 ≤ U32.max) :
    ∃ e' ws, (if load then e.load t b off else e.store t b off) = ok e' ∧
      e'.buf.val = e.buf.val ++ (ws.map le32).flatten ∧ ws.length ≤ 5 ∧
      BlockA64 ws (memEffect load t.val b.val off) := by
  by_cases hs : ScaledOff off
  · have out : ∃ e' w, (if load then e.load t b off else e.store t b off) = ok e' ∧
        e'.buf.val = e.buf.val ++ le32 w ∧
        decodeA64 w = some (.ldStImm load true (t.bv.setWidth 5) (b.bv.setWidth 5)
          (BitVec.ofNat 12 (off.val.toNat / 8))) := by
      cases load
      · exact store_d_scaled_spec e t b off ht.1 hs (by omega)
      · exact load_d_scaled_spec e t b off ht.1 hs (by omega)
    obtain ⟨e', w, he, hb, hd⟩ := out
    exact ⟨e', [w], he, by simp [hb], by simp, block_one hd fun s m hr =>
      ⟨_, ExecA64.ldStImmD, transfer_d_rel hr load t b ht off _ (by
        rw [rsp_rel hr b hbase, scaled_sext off hs]; rfl)⟩⟩
  by_cases hu : -256 ≤ off.val ∧ off.val ≤ 255
  · have out : ∃ e' w, (if load then e.load t b off else e.store t b off) = ok e' ∧
        e'.buf.val = e.buf.val ++ le32 w ∧
        decodeA64 w = some (.ldStUnscaled load true (t.bv.setWidth 5) (b.bv.setWidth 5)
          (off.bv.setWidth 9)) := by
      cases load
      · exact store_d_unscaled_spec e t b off ht.1 hs hu (by omega)
      · exact load_d_unscaled_spec e t b off ht.1 hs hu (by omega)
    obtain ⟨e', w, he, hb, hd⟩ := out
    exact ⟨e', [w], he, by simp [hb], by simp, block_one hd fun s m hr =>
      ⟨_, ExecA64.ldStUnscaledD, transfer_d_rel hr load t b ht off _ (by
        rw [rsp_rel hr b hbase, unscaled_sext off hu]; rfl)⟩⟩
  · have out : LargeOffEmit (if load then e.load t b off else e.store t b off) e off
        (.ldStReg load true (t.bv.setWidth 5) (b.bv.setWidth 5) 16#5) := by
      cases load
      · exact store_d_large_spec e t b off ht.1 hs hu h
      · exact load_d_large_spec e t b off ht.1 hs hu h
    exact large_block_off out fun s m hr h16 =>
      ⟨_, ExecA64.ldStRegD, transfer_d_rel hr load t b ht off _ (by
        rw [rsp_rel hr b hbase, rz16, h16]; rfl)⟩

end BeamcProofs.Sim
