/- Effective addresses, including the split immediate and materialised offset forms. -/
import BeamcProofs.Sim.MachToIsa.A64BlockMemory

open Aeneas Aeneas.Std Result

namespace BeamcProofs.Sim

open beamc_core BeamcProofs BeamcProofs.A64
open encode.aarch64 (A64Emitter)

/-- A `Lea` destination or base: an `A64Base` or `x17` (`S0`, the AArch64 entry probe's
register; PROBE-SCRATCH-A64). `lea`'s large-offset form borrows only `x16`. -/
def A64LeaReg (r : Nat) : Prop := A64Base r ∨ r = 17

theorem rsp_relL {m s} (hr : RegsRel m s) (b : Std.U8) (hb : A64LeaReg b.val) :
    s.rsp (b.bv.setWidth 5) = m.regs b.val := by
  rcases hb with hb | hb
  · exact rsp_rel hr b hb
  · rw [rsp_r5 s b (by omega), hb]; exact hr.x17

theorem wsp_rel {m s} (hr : RegsRel m s) (d : Std.U8) (hd : A64Base d.val) (v : BitVec 64) :
    RegsRel (m.set d.val v) (s.wsp (d.bv.setWidth 5) v) := by
  rcases hd with hd | hd
  · rw [wsp_r5 s d hd.1]; exact rel_write_keep hr (.inl hd) v
  · have he : d.bv.setWidth 5 = 31 := BitVec.eq_of_toNat_eq
      (by rw [r5_toNat d (by omega), hd]; rfl)
    simp only [he, A64St.wsp, ↓reduceIte, hd]
    refine ⟨?_, hr.cmp, by simp [MState.set], hr.mem, hr.overflow, hr.xflags,
      by simp [MState.set, Function.update, hd, hr.x17], hr.flagless⟩
    intro r h
    have hne : r ≠ 31 := by
      rcases h with hg | hf
      · have := hg.1
        omega
      · have := hf.1
        omega
    simpa [MState.set, Function.update, hne] using hr.tracked r h

theorem wsp_relL {m s} (hr : RegsRel m s) (d : Std.U8) (hd : A64LeaReg d.val) (v : BitVec 64) :
    RegsRel (m.set d.val v) (s.wsp (d.bv.setWidth 5) v) := by
  rcases hd with hd | hd
  · exact wsp_rel hr d hd v
  · rw [wsp_r5 s d (by omega), hd]; exact rel_write_x17 hr v

private def signedMag (sub : Bool) (magnitude : BitVec 64) : BitVec 64 :=
  if sub then -magnitude else magnitude

private theorem lea_imm_block {w : BitVec 32} {sub hi : Bool} {d b : Std.U8} {imm : BitVec 12} (hd : A64LeaReg d.val) (hb : A64LeaReg b.val)
    (hdec : decodeA64 w = some (.addSubImm sub false hi (d.bv.setWidth 5) (b.bv.setWidth 5) imm)) :
    BlockA64 [w] (fun m => m.set d.val
      (m.regs b.val + signedMag sub (imm.setWidth 64 <<< (if hi then 12 else 0)))) := by
  apply block_one hdec
  intro s m hr
  refine ⟨_, ExecA64.addSubImm, ?_, ?_⟩
  · simp only [Bool.false_eq_true, ↓reduceIte, A64St.adv, A64St.wsp]
    split <;> rfl
  · simp only [Bool.false_eq_true, ↓reduceIte, rsp_relL hr b hb, A64St.adv]
    have hrel := wsp_relL hr d hd
      (m.regs b.val + signedMag sub (imm.setWidth 64 <<< (if hi then 12 else 0)))
    cases sub <;> simpa only [RegsRel, signedMag, Bool.false_eq_true, ↓reduceIte, BitVec.sub_eq_add_neg] using hrel

private theorem sext_ofInt (off : Std.I32) : off.bv.signExtend 64 = BitVec.ofInt 64 off.val := by
  apply BitVec.eq_of_toInt_eq
  rw [sext_val, BitVec.toInt_ofInt_eq_self (by decide)]
  all_goals have h := off.hBounds; change -2147483648 ≤ off.val ∧ off.val < 2147483648 at h; omega

private theorem signed_magnitude (off : Std.I32) (sub : Bool)
    (h : (if sub then -off.val else off.val) ≥ 0) :
    signedMag sub (BitVec.ofNat 64 (if sub then -off.val else off.val).toNat) = off.bv.signExtend 64 := by
  rw [sext_ofInt]
  cases sub
  · change 0 ≤ off.val at h
    change BitVec.ofNat 64 off.val.toNat = BitVec.ofInt 64 off.val
    calc
      BitVec.ofNat 64 off.val.toNat = BitVec.ofInt 64 (Int.ofNat off.val.toNat) :=
        (BitVec.ofInt_ofNat 64 _).symm
      _ = BitVec.ofInt 64 off.val := congrArg _ (Int.toNat_of_nonneg h)
  · change 0 ≤ -off.val at h
    change -BitVec.ofNat 64 (-off.val).toNat = BitVec.ofInt 64 off.val
    calc
      -BitVec.ofNat 64 (-off.val).toNat = -BitVec.ofInt 64 (Int.ofNat (-off.val).toNat) :=
        congrArg Neg.neg (BitVec.ofInt_ofNat 64 _).symm
      _ = -BitVec.ofInt 64 (-off.val) := congrArg (fun x => -BitVec.ofInt 64 x) (Int.toNat_of_nonneg h)
      _ = BitVec.ofInt 64 off.val := by rw [← BitVec.ofInt_neg, neg_neg]

private theorem limb12 (n : Nat) (h : n < 4096) : (BitVec.ofNat 12 n).setWidth 64 = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]

private theorem lea_mid_words {w : BitVec 32} {ws : List (BitVec 32)} {sub : Bool} {d b : Std.U8} {n : Nat} (hn : n < 16777216)
    (hd : A64LeaReg d.val) (hb : A64LeaReg b.val)
    (hfirst : decodeA64 w = some (.addSubImm sub false true (d.bv.setWidth 5) (b.bv.setWidth 5)
      (BitVec.ofNat 12 (n / 4096))))
    (htail : (n % 4096 = 0 ∧ ws = []) ∨
      (n % 4096 ≠ 0 ∧ ∃ w2, ws = [w2] ∧
        decodeA64 w2 = some (.addSubImm sub false false (d.bv.setWidth 5) (d.bv.setWidth 5)
          (BitVec.ofNat 12 (n % 4096))))) :
    BlockA64 (w :: ws) (fun m => m.set d.val (m.regs b.val + signedMag sub (BitVec.ofNat 64 n))) := by
  have hf := lea_imm_block hd hb hfirst
  have hi : (BitVec.ofNat 12 (n / 4096)).setWidth 64 <<< 12 = BitVec.ofNat 64 (n / 4096 * 4096) := by
    rw [limb12 _ (by omega)]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    rw [Nat.mod_eq_of_lt (by omega : n / 4096 < 2 ^ 64)]
  simp only [↓reduceIte, hi] at hf
  rcases htail with ⟨hz, rfl⟩ | ⟨_, w2, rfl, hdec⟩
  · have he : n / 4096 * 4096 = n := by omega
    rwa [he] at hf
  · have hs := lea_imm_block hd hd hdec
    simp only [Bool.false_eq_true, ↓reduceIte, BitVec.shiftLeft_zero, limb12 _ (by omega : n % 4096 < 4096)] at hs
    have run := block_append hf hs
    have hjoin : signedMag sub (BitVec.ofNat 64 (n / 4096 * 4096)) +
        signedMag sub (BitVec.ofNat 64 (n % 4096)) = signedMag sub (BitVec.ofNat 64 n) := by
      have hsum : n / 4096 * 4096 + n % 4096 = n := by omega
      cases sub
      · simp only [signedMag, Bool.false_eq_true, ↓reduceIte, BitVec.ofNat_add_ofNat, hsum]
      · simp only [signedMag, ↓reduceIte, ← BitVec.sub_eq_add_neg, ← BitVec.neg_add,
          BitVec.ofNat_add_ofNat, hsum]
    simpa only [Function.comp_def, MState.set, Function.update_self, update_update,
      BitVec.add_assoc, hjoin, List.singleton_append] using run

/-- LEA preserves flags and handles both signed immediate ranges as well as a large offset in x16. -/
theorem a64_lea_block (e : A64Emitter) (d b : Std.U8) (off : Std.I32)
    (hd : A64LeaReg d.val) (hb : A64Base b.val) (h : e.buf.val.length + 20 ≤ U32.max) :
    ∃ e' ws, e.lea d b off = ok e' ∧ e'.buf.val = e.buf.val ++ (ws.map le32).flatten ∧
      ws.length ≤ 5 ∧ BlockA64 ws (effOp (.Lea d b off)) := by
  by_cases hsmall : 0 ≤ off.val ∧ off.val < 4096
  · obtain ⟨e', w, he, hbytes, hdec⟩ := lea_small_spec e d b off hsmall.1 hsmall.2 (by omega)
    have run := lea_imm_block hd (.inl hb) hdec
    simp only [Bool.false_eq_true, ↓reduceIte, BitVec.shiftLeft_zero, signedMag,
      imm12_pos off hsmall.1 hsmall.2] at run
    exact ⟨e', [w], he, by simp [hbytes], by simp, run⟩
  by_cases hnsmall : off.val < 0 ∧ -4096 < off.val
  · obtain ⟨e', w, he, hbytes, hdec⟩ := lea_small_neg_spec e d b off hnsmall.1 hnsmall.2 (by omega)
    have run := lea_imm_block hd (.inl hb) hdec
    simp only [Bool.false_eq_true, ↓reduceIte, BitVec.shiftLeft_zero, signedMag, imm12_neg off hnsmall.1 hnsmall.2,
      BitVec.neg_neg] at run
    exact ⟨e', [w], he, by simp [hbytes], by simp, run⟩
  by_cases hmid : 4096 ≤ off.val ∧ off.val < 16777216
  · obtain ⟨e', w, ws, he, hbytes, hdec, htail⟩ := lea_mid_spec e d b off hmid.1 hmid.2 (by omega)
    have run := lea_mid_words (by omega : off.val.toNat < 16777216) hd (.inl hb) hdec htail
    rw [← show (if false then -off.val else off.val).toNat = off.val.toNat from rfl,
      signed_magnitude off false (by simp; omega)] at run
    refine ⟨e', w :: ws, he, by simp [hbytes, List.append_assoc], ?_, run⟩
    rcases htail with ⟨_, rfl⟩ | ⟨_, _, rfl, _⟩ <;> simp
  by_cases hnmid : off.val ≤ -4096 ∧ -16777216 < off.val
  · obtain ⟨e', w, ws, he, hbytes, hdec, htail⟩ := lea_mid_neg_spec e d b off hnmid.1 hnmid.2 (by omega)
    have run := lea_mid_words (by omega : (-off.val).toNat < 16777216) hd (.inl hb) hdec htail
    rw [← show (if true then -off.val else off.val).toNat = (-off.val).toNat from rfl,
      signed_magnitude off true (by simp; omega)] at run
    refine ⟨e', w :: ws, he, by simp [hbytes, List.append_assoc], ?_, run⟩
    rcases htail with ⟨_, rfl⟩ | ⟨_, _, rfl, _⟩ <;> simp
  · exact large_block_off (lea_large_spec e d b off (by omega) h) fun s m hr h16 => by
      refine ⟨_, ExecA64.addExt, ?_, ?_⟩
      · simp only [A64St.adv, A64St.wsp]; split <;> rfl
      · simp only [A64St.adv, rsp_rel hr b hb, rz16, h16]
        exact wsp_relL hr d hd (m.addr b.val off)

end BeamcProofs.Sim
