/-
AArch64 logical immediates: the straight-line `decode_bitmask` model of `aarch64.rs` agrees,
bit by bit, with the Arm ARM pseudocode `DecodeBitMasks(immN, imms, immr, immediate = TRUE)` for
64-bit registers; hence every `Some bm` returned by the validating `encode_bitmask` denotes
exactly the requested immediate.
-/
import BeamcProofs.EncodeAArch64
import Mathlib.Tactic.IntervalCases

open Aeneas Aeneas.Std Result
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

namespace BeamcProofs.A64

open beamc_core BeamcProofs

/-- Arm `DecodeBitMasks` (immediate form, `M = 64`) for the 13-bit field `N:immr:imms` (as the
natural number `bm`): `len = HighestSetBit(N:NOT(imms))` must be at least 1, `S = imms mod e`
(`e = 2^len`) must not be `e - 1`, and the value is `Replicate(ROR(Ones(S+1), R))`, whose bit
`j` is bit `(j mod e + R) mod e` of the element `Ones(S+1)`. -/
def ArmBitMask (bm : Nat) (v : BitVec 64) : Prop :=
  ∃ len, 1 ≤ len ∧ len ≤ 6 ∧
    2 ^ len ≤ bm / 4096 % 2 * 64 + (63 - bm % 64) ∧
    bm / 4096 % 2 * 64 + (63 - bm % 64) < 2 ^ (len + 1) ∧
    bm % 64 % 2 ^ len ≠ 2 ^ len - 1 ∧
    ∀ j < 64, v.getLsbD j =
      decide ((j % 2 ^ len + bm / 64 % 64 % 2 ^ len) % 2 ^ len ≤ bm % 64 % 2 ^ len)

theorem ushl_lit' {ty} (x : UScalar ty) (k : Nat) (h) (hk : k < ty.numBits) (hk' : k < 2 ^ 31) :
    (x <<< (I32.ofInt (no_index (OfNat.ofNat k : Int)) h)) = ok ⟨x.bv <<< (OfNat.ofNat k : Nat)⟩ :=
  ushl_lit x k h hk hk'

theorem ushr_lit' {ty} (x : UScalar ty) (k : Nat) (h) (hk : k < ty.numBits) (hk' : k < 2 ^ 31) :
    (x >>> (I32.ofInt (no_index (OfNat.ofNat k : Int)) h)) = ok ⟨x.bv >>> (OfNat.ofNat k : Nat)⟩ :=
  ushr_lit x k h hk hk'

theorem u64_max_bv : core.num.U64.MAX.bv = BitVec.allOnes 64 := by decide

theorem u32_lits : (0#u32 : Std.U32).val = 0 ∧ (2#u32 : Std.U32).val = 2 ∧ (4#u32 : Std.U32).val = 4 ∧ (8#u32 : Std.U32).val = 8 ∧ (16#u32 : Std.U32).val = 16 ∧ (32#u32 : Std.U32).val = 32 ∧ (48#u32 : Std.U32).val = 48 ∧ (56#u32 : Std.U32).val = 56 ∧ (60#u32 : Std.U32).val = 60 ∧ (62#u32 : Std.U32).val = 62 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- One replication step `X ||| X << m` of an `e`-periodic pattern defined below `m`. -/
theorem rep_step (X Y : BitVec 64) (m e : Nat) (P : Nat → Bool) (hem : e ∣ m) (_he : 0 < e)
    (h2m : 2 * m ≤ 64) (hY : Y = X <<< m) (hX : ∀ t, X.getLsbD t = (decide (t < m) && P (t % e))) :
    ∀ t, (X ||| Y).getLsbD t = (decide (t < 2 * m) && P (t % e)) := by
  intro t
  by_cases ht : t < 64
  · subst hY
    rw [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, hX, hX]
    obtain ⟨c, rfl⟩ := hem
    by_cases h1 : t < e * c
    · simp [h1]; omega
    · have hm : (t - e * c) % e = t % e := by
        conv => rhs; rw [show t = (t - e * c) + e * c by omega, Nat.add_mul_mod_self_left]
      simp [h1, hm, ht]
      have : decide (t - e * c < e * c) = decide (t < 2 * (e * c)) := by
        apply decide_eq_decide.mpr; omega
      rw [this]
  · rw [BitVec.getLsbD_of_ge _ _ (by omega)]
    simp; omega

theorem u32_ge_iff (x y : Std.U32) : x ≥ y ↔ y.val ≤ x.val := Iff.rfl

theorem decode_bitmask_sound (bm : Std.U32) :
    ∃ r, encode.aarch64.decode_bitmask bm = ok r ∧ ∀ v, r = some v → ArmBitMask bm.val v.bv := by
  unfold encode.aarch64.decode_bitmask
  simp (disch := decide) only [ushl_lit', ushr_lit', lift, bind_ok]
  have v63 : (63#u32 : Std.U32).val = 2 ^ 6 - 1 := rfl
  have v1 : (1#u32 : Std.U32).val = 2 ^ 1 - 1 := rfl
  have vs : (bm &&& 63#u32).val = bm.val % 64 := by
    rw [UScalar.val_and, v63, Nat.and_two_pow_sub_one_eq_mod]
  have vn : (⟨bm.bv >>> 12⟩ &&& 1#u32 : Std.U32).val = bm.val / 4096 % 2 := by
    rw [UScalar.val_and, v1, Nat.and_two_pow_sub_one_eq_mod]
    show (bm.bv >>> 12).toNat % 2 = _
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; rfl
  have vr : (⟨bm.bv >>> 6⟩ &&& 63#u32 : Std.U32).val = bm.val / 64 % 64 := by
    rw [UScalar.val_and, v63, Nat.and_two_pow_sub_one_eq_mod]
    show (bm.bv >>> 6).toNat % 64 = _
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; rfl
  generalize hs : (bm &&& 63#u32) = imms at vs
  generalize hn : (⟨bm.bv >>> 12⟩ &&& 1#u32 : Std.U32) = nn at vn
  generalize hr : (⟨bm.bv >>> 6⟩ &&& 63#u32 : Std.U32) = immr at vr
  have vl : ((⟨nn.bv <<< 6⟩ : Std.U32) ||| (~~~imms &&& 63#u32)).val =
      nn.val * 64 + (63 - imms.val) := by
    have hn2 : nn.val < 2 := by omega
    have hi : imms.val < 64 := by omega
    rw [UScalar.val_or, UScalar.val_and, v63, Nat.and_two_pow_sub_one_eq_mod]
    have e1 : (⟨nn.bv <<< 6⟩ : Std.U32).val = nn.val * 64 := by
      show (nn.bv <<< 6).toNat = _
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
      have : nn.bv.toNat = nn.val := rfl
      rw [this]; simp; omega
    have e2 : (~~~imms).val % 2 ^ 6 = 63 - imms.val := by
      show (~~~imms.bv).toNat % 64 = _
      rw [BitVec.toNat_not]
      have : imms.bv.toNat = imms.val := rfl
      rw [this]; simp; omega
    rw [e1, e2, show nn.val * 64 = 2 ^ 6 * nn.val by ring,
      ← Nat.two_pow_add_eq_or_of_lt (by omega)]
  generalize hl : ((⟨nn.bv <<< 6⟩ : Std.U32) ||| (~~~imms &&& 63#u32)) = l at vl
  clear hs hn hr hl
  have hge : ∀ c : Std.U32, (l ≥ c) ↔ c.val ≤ l.val := fun _ => Iff.rfl
  simp only [hge]
  have hnn : nn.val < 2 := by omega
  have him : imms.val < 64 := by omega
  have hir : immr.val < 64 := by omega
  unfold ArmBitMask
  rw [show bm.val / 4096 % 2 = nn.val by omega, show bm.val % 64 = imms.val by omega,
    show bm.val / 64 % 64 = immr.val by omega]
  by_cases c64 : 64 ≤ l.val
  · simp only [show (64#u32 : Std.U32).val = 64 from rfl, c64, ite_true, ite_false, bind_ok]
    simp (config := {decide := true}) only [ite_true, ite_false, bind_ok,
      show (64#u32 - 1#u32 : Result Std.U32) = ok 63#u32 from rfl,
      show (64#u32 - 64#u32 : Result Std.U32) = ok 0#u32 from rfl]
    by_cases hS : imms &&& 63#u32 = 63#u32
    · simp only [hS, ite_true]
      exact ⟨none, rfl, by simp⟩
    · simp only [hS, ite_false]
      have vS : (imms &&& 63#u32).val = imms.val % 64 := by
        rw [UScalar.val_and, show (63#u32 : Std.U32).val = 2 ^ 6 - 1 from rfl,
          Nat.and_two_pow_sub_one_eq_mod]
      have vR : (immr &&& 63#u32).val = immr.val % 64 := by
        rw [UScalar.val_and, show (63#u32 : Std.U32).val = 2 ^ 6 - 1 from rfl,
          Nat.and_two_pow_sub_one_eq_mod]
      have hS' : imms.val % 64 ≠ 63 := by
        intro hc; apply hS; apply UScalar.eq_of_val_eq; rw [vS, hc]; rfl
      generalize (imms &&& 63#u32) = sx at vS hS ⊢
      generalize (immr &&& 63#u32) = rx at vR ⊢
      obtain ⟨i5, h5, v5⟩ := usub_ok (63#u32 : Std.U32) sx (by simp; omega)
      obtain ⟨i8, h8, v8⟩ := usub_ok (64#u32 : Std.U32) rx (by simp; omega)
      simp at v5 v8
      obtain ⟨welem, hw1, hw2⟩ : ∃ w, (core.num.U64.MAX >>> i5 : Result Std.U64) = ok w ∧
          w.bv = BitVec.allOnes 64 >>> i5.val :=
        ⟨_, ushr_u_ok _ i5 (by simp; omega), by show core.num.U64.MAX.bv >>> i5.val = _; rw [u64_max_bv]⟩
      obtain ⟨emask, hm1, hm2⟩ : ∃ w, (core.num.U64.MAX >>> (0#u32 : Std.U32) : Result Std.U64) = ok w ∧
          w.bv = BitVec.allOnes 64 >>> 0 :=
        ⟨_, ushr_u_ok core.num.U64.MAX (0#u32 : Std.U32) (by decide), by show core.num.U64.MAX.bv >>> _ = _; rw [u64_max_bv]; rfl⟩
      obtain ⟨i7, h71, h72⟩ : ∃ w, (welem >>> rx : Result Std.U64) = ok w ∧ w.bv = welem.bv >>> rx.val :=
        ⟨_, ushr_u_ok _ rx (by simp; omega), rfl⟩
      simp only [h5, h8, bind_ok, hw1, hm1, h71]
      generalize helem : ((i7 ||| core.num.U64.wrapping_shl welem i8) &&& emask) = elem
      have bE : ∀ t, elem.bv.getLsbD t =
          (decide (t < 64) && decide ((t % 64 + immr.val % 64) % 64 ≤ imms.val % 64)) := by
        intro t
        rw [← helem]
        simp only [core.num.U64.wrapping_shl, UScalar.wrapping_shl, UScalar.bv_or,
          UScalar.bv_and, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight,
          BitVec.getLsbD_shiftLeft, BitVec.getLsbD_allOnes, UScalarTy.U64_numBits_eq,
          BitVec.shiftLeft_eq, hw2, hm2, h72, v5, v8, vS, vR]
        rw [Bool.eq_iff_iff]
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
          decide_eq_false_iff_not]
        have hSb : imms.val % 64 < 64 := Nat.mod_lt _ (by decide)
        have hRb : immr.val % 64 < 64 := Nat.mod_lt _ (by decide)
        generalize imms.val % 64 = S at *
        generalize immr.val % 64 = R at *
        omega
      refine ⟨_, rfl, ?_⟩
      intro v hv
      obtain rfl := Option.some.inj hv
      refine ⟨6, by decide, by decide, by omega, by omega, by simp; omega, ?_⟩
      intro j hj
      rw [bE j]
      simp [hj]
  · simp only [show (64#u32 : Std.U32).val = 64 from rfl, c64, ite_false]
    by_cases c32 : 32 ≤ l.val
    · simp only [show (32#u32 : Std.U32).val = 32 from rfl, c32, ite_true, ite_false, bind_ok]
      simp (config := {decide := true}) only [ite_true, ite_false, bind_ok,
        show (32#u32 - 1#u32 : Result Std.U32) = ok 31#u32 from rfl,
        show (64#u32 - 32#u32 : Result Std.U32) = ok 32#u32 from rfl]
      by_cases hS : imms &&& 31#u32 = 31#u32
      · simp only [hS, ite_true]
        exact ⟨none, rfl, by simp⟩
      · simp only [hS, ite_false]
        have vS : (imms &&& 31#u32).val = imms.val % 32 := by
          rw [UScalar.val_and, show (31#u32 : Std.U32).val = 2 ^ 5 - 1 from rfl,
            Nat.and_two_pow_sub_one_eq_mod]
        have vR : (immr &&& 31#u32).val = immr.val % 32 := by
          rw [UScalar.val_and, show (31#u32 : Std.U32).val = 2 ^ 5 - 1 from rfl,
            Nat.and_two_pow_sub_one_eq_mod]
        have hS' : imms.val % 32 ≠ 31 := by
          intro hc; apply hS; apply UScalar.eq_of_val_eq; rw [vS, hc]; rfl
        generalize (imms &&& 31#u32) = sx at vS hS ⊢
        generalize (immr &&& 31#u32) = rx at vR ⊢
        obtain ⟨i5, h5, v5⟩ := usub_ok (63#u32 : Std.U32) sx (by simp; omega)
        obtain ⟨i8, h8, v8⟩ := usub_ok (32#u32 : Std.U32) rx (by simp; omega)
        simp at v5 v8
        obtain ⟨welem, hw1, hw2⟩ : ∃ w, (core.num.U64.MAX >>> i5 : Result Std.U64) = ok w ∧
            w.bv = BitVec.allOnes 64 >>> i5.val :=
          ⟨_, ushr_u_ok _ i5 (by simp; omega), by show core.num.U64.MAX.bv >>> i5.val = _; rw [u64_max_bv]⟩
        obtain ⟨emask, hm1, hm2⟩ : ∃ w, (core.num.U64.MAX >>> (32#u32 : Std.U32) : Result Std.U64) = ok w ∧
            w.bv = BitVec.allOnes 64 >>> 32 :=
          ⟨_, ushr_u_ok core.num.U64.MAX (32#u32 : Std.U32) (by decide), by show core.num.U64.MAX.bv >>> _ = _; rw [u64_max_bv]; rfl⟩
        obtain ⟨i7, h71, h72⟩ : ∃ w, (welem >>> rx : Result Std.U64) = ok w ∧ w.bv = welem.bv >>> rx.val :=
          ⟨_, ushr_u_ok _ rx (by simp; omega), rfl⟩
        simp only [h5, h8, bind_ok, hw1, hm1, h71]
        generalize helem : ((i7 ||| core.num.U64.wrapping_shl welem i8) &&& emask) = elem
        have bE : ∀ t, elem.bv.getLsbD t =
            (decide (t < 32) && decide ((t % 32 + immr.val % 32) % 32 ≤ imms.val % 32)) := by
          intro t
          rw [← helem]
          simp only [core.num.U64.wrapping_shl, UScalar.wrapping_shl, UScalar.bv_or,
            UScalar.bv_and, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight,
            BitVec.getLsbD_shiftLeft, BitVec.getLsbD_allOnes, UScalarTy.U64_numBits_eq,
            BitVec.shiftLeft_eq, hw2, hm2, h72, v5, v8, vS, vR]
          rw [Bool.eq_iff_iff]
          simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
            decide_eq_false_iff_not]
          have hSb : imms.val % 32 < 32 := Nat.mod_lt _ (by decide)
          have hRb : immr.val % 32 < 32 := Nat.mod_lt _ (by decide)
          generalize imms.val % 32 = S at *
          generalize immr.val % 32 = R at *
          omega
        obtain ⟨y1, hy11, hy12⟩ : ∃ w, (elem <<< (32#u32 : Std.U32) : Result Std.U64) = ok w ∧
            w.bv = elem.bv <<< 32 := ⟨_, ushl_u_ok _ _ (by decide), rfl⟩
        simp only [hy11, bind_ok]
        generalize hx1 : (elem ||| y1) = x1
        have bx1 : ∀ t, x1.bv.getLsbD t =
            (decide (t < 64) && decide ((t % 32 + immr.val % 32) % 32 ≤ imms.val % 32)) := by
          intro t; rw [← hx1, UScalar.bv_or]
          exact rep_step _ _ 32 32 (fun u => decide ((u + immr.val % 32) % 32 ≤ imms.val % 32))
            (by decide) (by decide) (by decide) hy12 bE t
        refine ⟨_, rfl, ?_⟩
        intro v hv
        obtain rfl := Option.some.inj hv
        refine ⟨5, by decide, by decide, by omega, by omega, by simp; omega, ?_⟩
        intro j hj
        rw [bx1 j]
        simp [hj]
    · simp only [show (32#u32 : Std.U32).val = 32 from rfl, c32, ite_false]
      by_cases c16 : 16 ≤ l.val
      · simp only [show (16#u32 : Std.U32).val = 16 from rfl, c16, ite_true, ite_false, bind_ok]
        simp (config := {decide := true}) only [ite_true, ite_false, bind_ok,
          show (16#u32 - 1#u32 : Result Std.U32) = ok 15#u32 from rfl,
          show (64#u32 - 16#u32 : Result Std.U32) = ok 48#u32 from rfl,
          show (2#u32 * 16#u32 : Result Std.U32) = ok 32#u32 from rfl]
        by_cases hS : imms &&& 15#u32 = 15#u32
        · simp only [hS, ite_true]
          exact ⟨none, rfl, by simp⟩
        · simp only [hS, ite_false]
          have vS : (imms &&& 15#u32).val = imms.val % 16 := by
            rw [UScalar.val_and, show (15#u32 : Std.U32).val = 2 ^ 4 - 1 from rfl,
              Nat.and_two_pow_sub_one_eq_mod]
          have vR : (immr &&& 15#u32).val = immr.val % 16 := by
            rw [UScalar.val_and, show (15#u32 : Std.U32).val = 2 ^ 4 - 1 from rfl,
              Nat.and_two_pow_sub_one_eq_mod]
          have hS' : imms.val % 16 ≠ 15 := by
            intro hc; apply hS; apply UScalar.eq_of_val_eq; rw [vS, hc]; rfl
          generalize (imms &&& 15#u32) = sx at vS hS ⊢
          generalize (immr &&& 15#u32) = rx at vR ⊢
          obtain ⟨i5, h5, v5⟩ := usub_ok (63#u32 : Std.U32) sx (by simp; omega)
          obtain ⟨i8, h8, v8⟩ := usub_ok (16#u32 : Std.U32) rx (by simp; omega)
          simp at v5 v8
          obtain ⟨welem, hw1, hw2⟩ : ∃ w, (core.num.U64.MAX >>> i5 : Result Std.U64) = ok w ∧
              w.bv = BitVec.allOnes 64 >>> i5.val :=
            ⟨_, ushr_u_ok _ i5 (by simp; omega), by show core.num.U64.MAX.bv >>> i5.val = _; rw [u64_max_bv]⟩
          obtain ⟨emask, hm1, hm2⟩ : ∃ w, (core.num.U64.MAX >>> (48#u32 : Std.U32) : Result Std.U64) = ok w ∧
              w.bv = BitVec.allOnes 64 >>> 48 :=
            ⟨_, ushr_u_ok core.num.U64.MAX (48#u32 : Std.U32) (by decide), by show core.num.U64.MAX.bv >>> _ = _; rw [u64_max_bv]; rfl⟩
          obtain ⟨i7, h71, h72⟩ : ∃ w, (welem >>> rx : Result Std.U64) = ok w ∧ w.bv = welem.bv >>> rx.val :=
            ⟨_, ushr_u_ok _ rx (by simp; omega), rfl⟩
          simp only [h5, h8, bind_ok, hw1, hm1, h71]
          generalize helem : ((i7 ||| core.num.U64.wrapping_shl welem i8) &&& emask) = elem
          have bE : ∀ t, elem.bv.getLsbD t =
              (decide (t < 16) && decide ((t % 16 + immr.val % 16) % 16 ≤ imms.val % 16)) := by
            intro t
            rw [← helem]
            simp only [core.num.U64.wrapping_shl, UScalar.wrapping_shl, UScalar.bv_or,
              UScalar.bv_and, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight,
              BitVec.getLsbD_shiftLeft, BitVec.getLsbD_allOnes, UScalarTy.U64_numBits_eq,
              BitVec.shiftLeft_eq, hw2, hm2, h72, v5, v8, vS, vR]
            rw [Bool.eq_iff_iff]
            simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
              decide_eq_false_iff_not]
            have hSb : imms.val % 16 < 16 := Nat.mod_lt _ (by decide)
            have hRb : immr.val % 16 < 16 := Nat.mod_lt _ (by decide)
            generalize imms.val % 16 = S at *
            generalize immr.val % 16 = R at *
            omega
          obtain ⟨y1, hy11, hy12⟩ : ∃ w, (elem <<< (16#u32 : Std.U32) : Result Std.U64) = ok w ∧
              w.bv = elem.bv <<< 16 := ⟨_, ushl_u_ok _ _ (by decide), rfl⟩
          simp only [hy11, bind_ok]
          generalize hx1 : (elem ||| y1) = x1
          have bx1 : ∀ t, x1.bv.getLsbD t =
              (decide (t < 32) && decide ((t % 16 + immr.val % 16) % 16 ≤ imms.val % 16)) := by
            intro t; rw [← hx1, UScalar.bv_or]
            exact rep_step _ _ 16 16 (fun u => decide ((u + immr.val % 16) % 16 ≤ imms.val % 16))
              (by decide) (by decide) (by decide) hy12 bE t
          obtain ⟨y2, hy21, hy22⟩ : ∃ w, (x1 <<< (32#u32 : Std.U32) : Result Std.U64) = ok w ∧
              w.bv = x1.bv <<< 32 := ⟨_, ushl_u_ok _ _ (by decide), rfl⟩
          simp only [hy21, bind_ok]
          generalize hx2 : (x1 ||| y2) = x2
          have bx2 : ∀ t, x2.bv.getLsbD t =
              (decide (t < 64) && decide ((t % 16 + immr.val % 16) % 16 ≤ imms.val % 16)) := by
            intro t; rw [← hx2, UScalar.bv_or]
            exact rep_step _ _ 32 16 (fun u => decide ((u + immr.val % 16) % 16 ≤ imms.val % 16))
              (by decide) (by decide) (by decide) hy22 bx1 t
          refine ⟨_, rfl, ?_⟩
          intro v hv
          obtain rfl := Option.some.inj hv
          refine ⟨4, by decide, by decide, by omega, by omega, by simp; omega, ?_⟩
          intro j hj
          rw [bx2 j]
          simp [hj]
      · simp only [show (16#u32 : Std.U32).val = 16 from rfl, c16, ite_false]
        by_cases c8 : 8 ≤ l.val
        · simp only [show (8#u32 : Std.U32).val = 8 from rfl, c8, ite_true, ite_false, bind_ok]
          simp (config := {decide := true}) only [ite_true, ite_false, bind_ok,
            show (8#u32 - 1#u32 : Result Std.U32) = ok 7#u32 from rfl,
            show (64#u32 - 8#u32 : Result Std.U32) = ok 56#u32 from rfl,
            show (2#u32 * 8#u32 : Result Std.U32) = ok 16#u32 from rfl,
            show (4#u32 * 8#u32 : Result Std.U32) = ok 32#u32 from rfl]
          by_cases hS : imms &&& 7#u32 = 7#u32
          · simp only [hS, ite_true]
            exact ⟨none, rfl, by simp⟩
          · simp only [hS, ite_false]
            have vS : (imms &&& 7#u32).val = imms.val % 8 := by
              rw [UScalar.val_and, show (7#u32 : Std.U32).val = 2 ^ 3 - 1 from rfl,
                Nat.and_two_pow_sub_one_eq_mod]
            have vR : (immr &&& 7#u32).val = immr.val % 8 := by
              rw [UScalar.val_and, show (7#u32 : Std.U32).val = 2 ^ 3 - 1 from rfl,
                Nat.and_two_pow_sub_one_eq_mod]
            have hS' : imms.val % 8 ≠ 7 := by
              intro hc; apply hS; apply UScalar.eq_of_val_eq; rw [vS, hc]; rfl
            generalize (imms &&& 7#u32) = sx at vS hS ⊢
            generalize (immr &&& 7#u32) = rx at vR ⊢
            obtain ⟨i5, h5, v5⟩ := usub_ok (63#u32 : Std.U32) sx (by simp; omega)
            obtain ⟨i8, h8, v8⟩ := usub_ok (8#u32 : Std.U32) rx (by simp; omega)
            simp at v5 v8
            obtain ⟨welem, hw1, hw2⟩ : ∃ w, (core.num.U64.MAX >>> i5 : Result Std.U64) = ok w ∧
                w.bv = BitVec.allOnes 64 >>> i5.val :=
              ⟨_, ushr_u_ok _ i5 (by simp; omega), by show core.num.U64.MAX.bv >>> i5.val = _; rw [u64_max_bv]⟩
            obtain ⟨emask, hm1, hm2⟩ : ∃ w, (core.num.U64.MAX >>> (56#u32 : Std.U32) : Result Std.U64) = ok w ∧
                w.bv = BitVec.allOnes 64 >>> 56 :=
              ⟨_, ushr_u_ok core.num.U64.MAX (56#u32 : Std.U32) (by decide), by show core.num.U64.MAX.bv >>> _ = _; rw [u64_max_bv]; rfl⟩
            obtain ⟨i7, h71, h72⟩ : ∃ w, (welem >>> rx : Result Std.U64) = ok w ∧ w.bv = welem.bv >>> rx.val :=
              ⟨_, ushr_u_ok _ rx (by simp; omega), rfl⟩
            simp only [h5, h8, bind_ok, hw1, hm1, h71]
            generalize helem : ((i7 ||| core.num.U64.wrapping_shl welem i8) &&& emask) = elem
            have bE : ∀ t, elem.bv.getLsbD t =
                (decide (t < 8) && decide ((t % 8 + immr.val % 8) % 8 ≤ imms.val % 8)) := by
              intro t
              rw [← helem]
              simp only [core.num.U64.wrapping_shl, UScalar.wrapping_shl, UScalar.bv_or,
                UScalar.bv_and, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight,
                BitVec.getLsbD_shiftLeft, BitVec.getLsbD_allOnes, UScalarTy.U64_numBits_eq,
                BitVec.shiftLeft_eq, hw2, hm2, h72, v5, v8, vS, vR]
              rw [Bool.eq_iff_iff]
              simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
                decide_eq_false_iff_not]
              have hSb : imms.val % 8 < 8 := Nat.mod_lt _ (by decide)
              have hRb : immr.val % 8 < 8 := Nat.mod_lt _ (by decide)
              generalize imms.val % 8 = S at *
              generalize immr.val % 8 = R at *
              omega
            obtain ⟨y1, hy11, hy12⟩ : ∃ w, (elem <<< (8#u32 : Std.U32) : Result Std.U64) = ok w ∧
                w.bv = elem.bv <<< 8 := ⟨_, ushl_u_ok _ _ (by decide), rfl⟩
            simp only [hy11, bind_ok]
            generalize hx1 : (elem ||| y1) = x1
            have bx1 : ∀ t, x1.bv.getLsbD t =
                (decide (t < 16) && decide ((t % 8 + immr.val % 8) % 8 ≤ imms.val % 8)) := by
              intro t; rw [← hx1, UScalar.bv_or]
              exact rep_step _ _ 8 8 (fun u => decide ((u + immr.val % 8) % 8 ≤ imms.val % 8))
                (by decide) (by decide) (by decide) hy12 bE t
            obtain ⟨y2, hy21, hy22⟩ : ∃ w, (x1 <<< (16#u32 : Std.U32) : Result Std.U64) = ok w ∧
                w.bv = x1.bv <<< 16 := ⟨_, ushl_u_ok _ _ (by decide), rfl⟩
            simp only [hy21, bind_ok]
            generalize hx2 : (x1 ||| y2) = x2
            have bx2 : ∀ t, x2.bv.getLsbD t =
                (decide (t < 32) && decide ((t % 8 + immr.val % 8) % 8 ≤ imms.val % 8)) := by
              intro t; rw [← hx2, UScalar.bv_or]
              exact rep_step _ _ 16 8 (fun u => decide ((u + immr.val % 8) % 8 ≤ imms.val % 8))
                (by decide) (by decide) (by decide) hy22 bx1 t
            obtain ⟨y3, hy31, hy32⟩ : ∃ w, (x2 <<< (32#u32 : Std.U32) : Result Std.U64) = ok w ∧
                w.bv = x2.bv <<< 32 := ⟨_, ushl_u_ok _ _ (by decide), rfl⟩
            simp only [hy31, bind_ok]
            generalize hx3 : (x2 ||| y3) = x3
            have bx3 : ∀ t, x3.bv.getLsbD t =
                (decide (t < 64) && decide ((t % 8 + immr.val % 8) % 8 ≤ imms.val % 8)) := by
              intro t; rw [← hx3, UScalar.bv_or]
              exact rep_step _ _ 32 8 (fun u => decide ((u + immr.val % 8) % 8 ≤ imms.val % 8))
                (by decide) (by decide) (by decide) hy32 bx2 t
            refine ⟨_, rfl, ?_⟩
            intro v hv
            obtain rfl := Option.some.inj hv
            refine ⟨3, by decide, by decide, by omega, by omega, by simp; omega, ?_⟩
            intro j hj
            rw [bx3 j]
            simp [hj]
        · simp only [show (8#u32 : Std.U32).val = 8 from rfl, c8, ite_false]
          by_cases c4 : 4 ≤ l.val
          · simp only [show (4#u32 : Std.U32).val = 4 from rfl, c4, ite_true, ite_false, bind_ok]
            simp (config := {decide := true}) only [ite_true, ite_false, bind_ok,
              show (4#u32 - 1#u32 : Result Std.U32) = ok 3#u32 from rfl,
              show (64#u32 - 4#u32 : Result Std.U32) = ok 60#u32 from rfl,
              show (2#u32 * 4#u32 : Result Std.U32) = ok 8#u32 from rfl,
              show (4#u32 * 4#u32 : Result Std.U32) = ok 16#u32 from rfl,
              show (8#u32 * 4#u32 : Result Std.U32) = ok 32#u32 from rfl]
            by_cases hS : imms &&& 3#u32 = 3#u32
            · simp only [hS, ite_true]
              exact ⟨none, rfl, by simp⟩
            · simp only [hS, ite_false]
              have vS : (imms &&& 3#u32).val = imms.val % 4 := by
                rw [UScalar.val_and, show (3#u32 : Std.U32).val = 2 ^ 2 - 1 from rfl,
                  Nat.and_two_pow_sub_one_eq_mod]
              have vR : (immr &&& 3#u32).val = immr.val % 4 := by
                rw [UScalar.val_and, show (3#u32 : Std.U32).val = 2 ^ 2 - 1 from rfl,
                  Nat.and_two_pow_sub_one_eq_mod]
              have hS' : imms.val % 4 ≠ 3 := by
                intro hc; apply hS; apply UScalar.eq_of_val_eq; rw [vS, hc]; rfl
              generalize (imms &&& 3#u32) = sx at vS hS ⊢
              generalize (immr &&& 3#u32) = rx at vR ⊢
              obtain ⟨i5, h5, v5⟩ := usub_ok (63#u32 : Std.U32) sx (by simp; omega)
              obtain ⟨i8, h8, v8⟩ := usub_ok (4#u32 : Std.U32) rx (by simp; omega)
              simp at v5 v8
              obtain ⟨welem, hw1, hw2⟩ : ∃ w, (core.num.U64.MAX >>> i5 : Result Std.U64) = ok w ∧
                  w.bv = BitVec.allOnes 64 >>> i5.val :=
                ⟨_, ushr_u_ok _ i5 (by simp; omega), by show core.num.U64.MAX.bv >>> i5.val = _; rw [u64_max_bv]⟩
              obtain ⟨emask, hm1, hm2⟩ : ∃ w, (core.num.U64.MAX >>> (60#u32 : Std.U32) : Result Std.U64) = ok w ∧
                  w.bv = BitVec.allOnes 64 >>> 60 :=
                ⟨_, ushr_u_ok core.num.U64.MAX (60#u32 : Std.U32) (by decide), by show core.num.U64.MAX.bv >>> _ = _; rw [u64_max_bv]; rfl⟩
              obtain ⟨i7, h71, h72⟩ : ∃ w, (welem >>> rx : Result Std.U64) = ok w ∧ w.bv = welem.bv >>> rx.val :=
                ⟨_, ushr_u_ok _ rx (by simp; omega), rfl⟩
              simp only [h5, h8, bind_ok, hw1, hm1, h71]
              generalize helem : ((i7 ||| core.num.U64.wrapping_shl welem i8) &&& emask) = elem
              have bE : ∀ t, elem.bv.getLsbD t =
                  (decide (t < 4) && decide ((t % 4 + immr.val % 4) % 4 ≤ imms.val % 4)) := by
                intro t
                rw [← helem]
                simp only [core.num.U64.wrapping_shl, UScalar.wrapping_shl, UScalar.bv_or,
                  UScalar.bv_and, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight,
                  BitVec.getLsbD_shiftLeft, BitVec.getLsbD_allOnes, UScalarTy.U64_numBits_eq,
                  BitVec.shiftLeft_eq, hw2, hm2, h72, v5, v8, vS, vR]
                rw [Bool.eq_iff_iff]
                simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
                  decide_eq_false_iff_not]
                have hSb : imms.val % 4 < 4 := Nat.mod_lt _ (by decide)
                have hRb : immr.val % 4 < 4 := Nat.mod_lt _ (by decide)
                generalize imms.val % 4 = S at *
                generalize immr.val % 4 = R at *
                omega
              obtain ⟨y1, hy11, hy12⟩ : ∃ w, (elem <<< (4#u32 : Std.U32) : Result Std.U64) = ok w ∧
                  w.bv = elem.bv <<< 4 := ⟨_, ushl_u_ok _ _ (by decide), rfl⟩
              simp only [hy11, bind_ok]
              generalize hx1 : (elem ||| y1) = x1
              have bx1 : ∀ t, x1.bv.getLsbD t =
                  (decide (t < 8) && decide ((t % 4 + immr.val % 4) % 4 ≤ imms.val % 4)) := by
                intro t; rw [← hx1, UScalar.bv_or]
                exact rep_step _ _ 4 4 (fun u => decide ((u + immr.val % 4) % 4 ≤ imms.val % 4))
                  (by decide) (by decide) (by decide) hy12 bE t
              obtain ⟨y2, hy21, hy22⟩ : ∃ w, (x1 <<< (8#u32 : Std.U32) : Result Std.U64) = ok w ∧
                  w.bv = x1.bv <<< 8 := ⟨_, ushl_u_ok _ _ (by decide), rfl⟩
              simp only [hy21, bind_ok]
              generalize hx2 : (x1 ||| y2) = x2
              have bx2 : ∀ t, x2.bv.getLsbD t =
                  (decide (t < 16) && decide ((t % 4 + immr.val % 4) % 4 ≤ imms.val % 4)) := by
                intro t; rw [← hx2, UScalar.bv_or]
                exact rep_step _ _ 8 4 (fun u => decide ((u + immr.val % 4) % 4 ≤ imms.val % 4))
                  (by decide) (by decide) (by decide) hy22 bx1 t
              obtain ⟨y3, hy31, hy32⟩ : ∃ w, (x2 <<< (16#u32 : Std.U32) : Result Std.U64) = ok w ∧
                  w.bv = x2.bv <<< 16 := ⟨_, ushl_u_ok _ _ (by decide), rfl⟩
              simp only [hy31, bind_ok]
              generalize hx3 : (x2 ||| y3) = x3
              have bx3 : ∀ t, x3.bv.getLsbD t =
                  (decide (t < 32) && decide ((t % 4 + immr.val % 4) % 4 ≤ imms.val % 4)) := by
                intro t; rw [← hx3, UScalar.bv_or]
                exact rep_step _ _ 16 4 (fun u => decide ((u + immr.val % 4) % 4 ≤ imms.val % 4))
                  (by decide) (by decide) (by decide) hy32 bx2 t
              obtain ⟨y4, hy41, hy42⟩ : ∃ w, (x3 <<< (32#u32 : Std.U32) : Result Std.U64) = ok w ∧
                  w.bv = x3.bv <<< 32 := ⟨_, ushl_u_ok _ _ (by decide), rfl⟩
              simp only [hy41, bind_ok]
              generalize hx4 : (x3 ||| y4) = x4
              have bx4 : ∀ t, x4.bv.getLsbD t =
                  (decide (t < 64) && decide ((t % 4 + immr.val % 4) % 4 ≤ imms.val % 4)) := by
                intro t; rw [← hx4, UScalar.bv_or]
                exact rep_step _ _ 32 4 (fun u => decide ((u + immr.val % 4) % 4 ≤ imms.val % 4))
                  (by decide) (by decide) (by decide) hy42 bx3 t
              refine ⟨_, rfl, ?_⟩
              intro v hv
              obtain rfl := Option.some.inj hv
              refine ⟨2, by decide, by decide, by omega, by omega, by simp; omega, ?_⟩
              intro j hj
              rw [bx4 j]
              simp [hj]
          · simp only [show (4#u32 : Std.U32).val = 4 from rfl, c4, ite_false]
            by_cases c2 : 2 ≤ l.val
            · simp only [show (2#u32 : Std.U32).val = 2 from rfl, c2, ite_true, ite_false, bind_ok]
              simp (config := {decide := true}) only [ite_true, ite_false, bind_ok,
                show (2#u32 - 1#u32 : Result Std.U32) = ok 1#u32 from rfl,
                show (64#u32 - 2#u32 : Result Std.U32) = ok 62#u32 from rfl,
                show (2#u32 * 2#u32 : Result Std.U32) = ok 4#u32 from rfl,
                show (4#u32 * 2#u32 : Result Std.U32) = ok 8#u32 from rfl,
                show (8#u32 * 2#u32 : Result Std.U32) = ok 16#u32 from rfl,
                show (16#u32 * 2#u32 : Result Std.U32) = ok 32#u32 from rfl]
              by_cases hS : imms &&& 1#u32 = 1#u32
              · simp only [hS, ite_true]
                exact ⟨none, rfl, by simp⟩
              · simp only [hS, ite_false]
                have vS : (imms &&& 1#u32).val = imms.val % 2 := by
                  rw [UScalar.val_and, show (1#u32 : Std.U32).val = 2 ^ 1 - 1 from rfl,
                    Nat.and_two_pow_sub_one_eq_mod]
                have vR : (immr &&& 1#u32).val = immr.val % 2 := by
                  rw [UScalar.val_and, show (1#u32 : Std.U32).val = 2 ^ 1 - 1 from rfl,
                    Nat.and_two_pow_sub_one_eq_mod]
                have hS' : imms.val % 2 ≠ 1 := by
                  intro hc; apply hS; apply UScalar.eq_of_val_eq; rw [vS, hc]; rfl
                generalize (imms &&& 1#u32) = sx at vS hS ⊢
                generalize (immr &&& 1#u32) = rx at vR ⊢
                obtain ⟨i5, h5, v5⟩ := usub_ok (63#u32 : Std.U32) sx (by simp; omega)
                obtain ⟨i8, h8, v8⟩ := usub_ok (2#u32 : Std.U32) rx (by simp; omega)
                simp at v5 v8
                obtain ⟨welem, hw1, hw2⟩ : ∃ w, (core.num.U64.MAX >>> i5 : Result Std.U64) = ok w ∧
                    w.bv = BitVec.allOnes 64 >>> i5.val :=
                  ⟨_, ushr_u_ok _ i5 (by simp; omega), by show core.num.U64.MAX.bv >>> i5.val = _; rw [u64_max_bv]⟩
                obtain ⟨emask, hm1, hm2⟩ : ∃ w, (core.num.U64.MAX >>> (62#u32 : Std.U32) : Result Std.U64) = ok w ∧
                    w.bv = BitVec.allOnes 64 >>> 62 :=
                  ⟨_, ushr_u_ok core.num.U64.MAX (62#u32 : Std.U32) (by decide), by show core.num.U64.MAX.bv >>> _ = _; rw [u64_max_bv]; rfl⟩
                obtain ⟨i7, h71, h72⟩ : ∃ w, (welem >>> rx : Result Std.U64) = ok w ∧ w.bv = welem.bv >>> rx.val :=
                  ⟨_, ushr_u_ok _ rx (by simp; omega), rfl⟩
                simp only [h5, h8, bind_ok, hw1, hm1, h71]
                generalize helem : ((i7 ||| core.num.U64.wrapping_shl welem i8) &&& emask) = elem
                have bE : ∀ t, elem.bv.getLsbD t =
                    (decide (t < 2) && decide ((t % 2 + immr.val % 2) % 2 ≤ imms.val % 2)) := by
                  intro t
                  rw [← helem]
                  simp only [core.num.U64.wrapping_shl, UScalar.wrapping_shl, UScalar.bv_or,
                    UScalar.bv_and, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight,
                    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_allOnes, UScalarTy.U64_numBits_eq,
                    BitVec.shiftLeft_eq, hw2, hm2, h72, v5, v8, vS, vR]
                  rw [Bool.eq_iff_iff]
                  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
                    decide_eq_false_iff_not]
                  have hSb : imms.val % 2 < 2 := Nat.mod_lt _ (by decide)
                  have hRb : immr.val % 2 < 2 := Nat.mod_lt _ (by decide)
                  generalize imms.val % 2 = S at *
                  generalize immr.val % 2 = R at *
                  omega
                obtain ⟨y1, hy11, hy12⟩ : ∃ w, (elem <<< (2#u32 : Std.U32) : Result Std.U64) = ok w ∧
                    w.bv = elem.bv <<< 2 := ⟨_, ushl_u_ok _ _ (by decide), rfl⟩
                simp only [hy11, bind_ok]
                generalize hx1 : (elem ||| y1) = x1
                have bx1 : ∀ t, x1.bv.getLsbD t =
                    (decide (t < 4) && decide ((t % 2 + immr.val % 2) % 2 ≤ imms.val % 2)) := by
                  intro t; rw [← hx1, UScalar.bv_or]
                  exact rep_step _ _ 2 2 (fun u => decide ((u + immr.val % 2) % 2 ≤ imms.val % 2))
                    (by decide) (by decide) (by decide) hy12 bE t
                obtain ⟨y2, hy21, hy22⟩ : ∃ w, (x1 <<< (4#u32 : Std.U32) : Result Std.U64) = ok w ∧
                    w.bv = x1.bv <<< 4 := ⟨_, ushl_u_ok _ _ (by decide), rfl⟩
                simp only [hy21, bind_ok]
                generalize hx2 : (x1 ||| y2) = x2
                have bx2 : ∀ t, x2.bv.getLsbD t =
                    (decide (t < 8) && decide ((t % 2 + immr.val % 2) % 2 ≤ imms.val % 2)) := by
                  intro t; rw [← hx2, UScalar.bv_or]
                  exact rep_step _ _ 4 2 (fun u => decide ((u + immr.val % 2) % 2 ≤ imms.val % 2))
                    (by decide) (by decide) (by decide) hy22 bx1 t
                obtain ⟨y3, hy31, hy32⟩ : ∃ w, (x2 <<< (8#u32 : Std.U32) : Result Std.U64) = ok w ∧
                    w.bv = x2.bv <<< 8 := ⟨_, ushl_u_ok _ _ (by decide), rfl⟩
                simp only [hy31, bind_ok]
                generalize hx3 : (x2 ||| y3) = x3
                have bx3 : ∀ t, x3.bv.getLsbD t =
                    (decide (t < 16) && decide ((t % 2 + immr.val % 2) % 2 ≤ imms.val % 2)) := by
                  intro t; rw [← hx3, UScalar.bv_or]
                  exact rep_step _ _ 8 2 (fun u => decide ((u + immr.val % 2) % 2 ≤ imms.val % 2))
                    (by decide) (by decide) (by decide) hy32 bx2 t
                obtain ⟨y4, hy41, hy42⟩ : ∃ w, (x3 <<< (16#u32 : Std.U32) : Result Std.U64) = ok w ∧
                    w.bv = x3.bv <<< 16 := ⟨_, ushl_u_ok _ _ (by decide), rfl⟩
                simp only [hy41, bind_ok]
                generalize hx4 : (x3 ||| y4) = x4
                have bx4 : ∀ t, x4.bv.getLsbD t =
                    (decide (t < 32) && decide ((t % 2 + immr.val % 2) % 2 ≤ imms.val % 2)) := by
                  intro t; rw [← hx4, UScalar.bv_or]
                  exact rep_step _ _ 16 2 (fun u => decide ((u + immr.val % 2) % 2 ≤ imms.val % 2))
                    (by decide) (by decide) (by decide) hy42 bx3 t
                obtain ⟨y5, hy51, hy52⟩ : ∃ w, (x4 <<< (32#u32 : Std.U32) : Result Std.U64) = ok w ∧
                    w.bv = x4.bv <<< 32 := ⟨_, ushl_u_ok _ _ (by decide), rfl⟩
                simp only [hy51, bind_ok]
                generalize hx5 : (x4 ||| y5) = x5
                have bx5 : ∀ t, x5.bv.getLsbD t =
                    (decide (t < 64) && decide ((t % 2 + immr.val % 2) % 2 ≤ imms.val % 2)) := by
                  intro t; rw [← hx5, UScalar.bv_or]
                  exact rep_step _ _ 32 2 (fun u => decide ((u + immr.val % 2) % 2 ≤ imms.val % 2))
                    (by decide) (by decide) (by decide) hy52 bx4 t
                refine ⟨_, rfl, ?_⟩
                intro v hv
                obtain rfl := Option.some.inj hv
                refine ⟨1, by decide, by decide, by omega, by omega, by simp; omega, ?_⟩
                intro j hj
                rw [bx5 j]
                simp [hj]
            · simp only [show (2#u32 : Std.U32).val = 2 from rfl, c2, ite_false]
              simp (config := {decide := true}) only [ite_true, ite_false, bind_ok]
              exact ⟨none, rfl, by simp⟩

end BeamcProofs.A64

namespace BeamcProofs.A64

open beamc_core BeamcProofs

/-! ## `encode_bitmask` is total and validated -/

/-- The `while n < 64 && cond { …; n += 1 }` loops of `ctz` / `cto` / `clo` terminate. -/
theorem ctz_loop_total : ∀ k (n : Std.U32) (v : Std.U64), n.val + k = 64 →
    ∃ r, encode.aarch64.ctz_loop n v = ok r := by
  intro k
  induction k with
  | zero =>
    intro n v hn
    unfold encode.aarch64.ctz_loop; rw [loop]
    have : ¬ (n < 64#u32) := by intro hc; have : n.val < (64#u32 : Std.U32).val := hc; simp at this; omega
    simp only [encode.aarch64.ctz_loop.body, this, ite_false, bind_ok]
    exact ⟨_, rfl⟩
  | succ k ih =>
    intro n v hn
    unfold encode.aarch64.ctz_loop; rw [loop]
    have hlt : n < 64#u32 := by show n.val < (64#u32 : Std.U32).val; simp; omega
    simp only [encode.aarch64.ctz_loop.body, hlt, ite_true, lift, bind_ok]
    split
    · obtain ⟨n1, h1, v1⟩ := uadd_ok n 1#u32 (by rw [UScalar.max_UScalarTy_U32_eq, U32.max_eq]; simp; omega)
      rw [ushr_lit _ 1 _ (by decide) (by decide), bind_ok, h1, bind_ok]
      obtain ⟨r, hr⟩ := ih n1 _ (by simp at v1; omega)
      unfold encode.aarch64.ctz_loop at hr
      simp only [encode.aarch64.ctz_loop.body, lift, bind_ok] at hr
      exact ⟨r, by simpa using hr⟩
    · exact ⟨n, by simp only [bind_ok]⟩

theorem cto_loop_total : ∀ k (n : Std.U32) (v : Std.U64), n.val + k = 64 →
    ∃ r, encode.aarch64.cto_loop n v = ok r := by
  intro k
  induction k with
  | zero =>
    intro n v hn
    unfold encode.aarch64.cto_loop; rw [loop]
    have : ¬ (n < 64#u32) := by intro hc; have : n.val < (64#u32 : Std.U32).val := hc; simp at this; omega
    simp only [encode.aarch64.cto_loop.body, this, ite_false, bind_ok]
    exact ⟨_, rfl⟩
  | succ k ih =>
    intro n v hn
    unfold encode.aarch64.cto_loop; rw [loop]
    have hlt : n < 64#u32 := by show n.val < (64#u32 : Std.U32).val; simp; omega
    simp only [encode.aarch64.cto_loop.body, hlt, ite_true, lift, bind_ok]
    split
    · obtain ⟨n1, h1, v1⟩ := uadd_ok n 1#u32 (by rw [UScalar.max_UScalarTy_U32_eq, U32.max_eq]; simp; omega)
      rw [ushr_lit _ 1 _ (by decide) (by decide), bind_ok, h1, bind_ok]
      obtain ⟨r, hr⟩ := ih n1 _ (by simp at v1; omega)
      unfold encode.aarch64.cto_loop at hr
      simp only [encode.aarch64.cto_loop.body, lift, bind_ok] at hr
      exact ⟨r, by simpa using hr⟩
    · exact ⟨n, by simp only [bind_ok]⟩

theorem clo_loop_total : ∀ k (n : Std.U32) (v : Std.U64), n.val + k = 64 →
    ∃ r, encode.aarch64.clo_loop n v = ok r := by
  intro k
  induction k with
  | zero =>
    intro n v hn
    unfold encode.aarch64.clo_loop; rw [loop]
    have : ¬ (n < 64#u32) := by intro hc; have : n.val < (64#u32 : Std.U32).val := hc; simp at this; omega
    simp only [encode.aarch64.clo_loop.body, this, ite_false, bind_ok]
    exact ⟨_, rfl⟩
  | succ k ih =>
    intro n v hn
    unfold encode.aarch64.clo_loop; rw [loop]
    have hlt : n < 64#u32 := by show n.val < (64#u32 : Std.U32).val; simp; omega
    simp only [encode.aarch64.clo_loop.body, hlt, ite_true, lift, bind_ok]
    rw [ushr_lit _ 63 _ (by decide) (by decide), bind_ok]
    split
    · obtain ⟨n1, h1, v1⟩ := uadd_ok n 1#u32 (by rw [UScalar.max_UScalarTy_U32_eq, U32.max_eq]; simp; omega)
      rw [ushl_lit _ 1 _ (by decide) (by decide), bind_ok, h1, bind_ok]
      obtain ⟨r, hr⟩ := ih n1 _ (by simp at v1; omega)
      unfold encode.aarch64.clo_loop at hr
      simp only [encode.aarch64.clo_loop.body, lift, bind_ok] at hr
      exact ⟨r, by simpa using hr⟩
    · exact ⟨n, by simp only [bind_ok]⟩

theorem u32_div2 (x : Std.U32) : ∃ q, x / 2#u32 = ok q ∧ q.val = x.val / 2 := by
  refine ⟨⟨x.bv / 2#32⟩, ?_, ?_⟩
  · show UScalar.div x 2#u32 = _
    unfold UScalar.div
    have h2 : (2#u32 : Std.U32).bv = 2#32 := by decide
    simp [h2]
  · show (x.bv / 2#32).toNat = x.bv.toNat / 2
    rw [BitVec.toNat_udiv]; rfl

theorem size_loop_step (imm : Std.U64) (size : Std.U32) (searching : Bool) :
    encode.aarch64.encode_bitmask_loop imm size searching =
      (do
        let r ← encode.aarch64.encode_bitmask_loop.body imm size searching
        match r with
        | ControlFlow.cont x => encode.aarch64.encode_bitmask_loop imm x.1 x.2
        | ControlFlow.done x => ok x) := by
  unfold encode.aarch64.encode_bitmask_loop
  rw [loop]
  congr 1
  funext r
  rcases r with x | x
  · rfl
  · rfl

/-- The element-size search of `encode_bitmask` terminates (the size halves while searching). -/
theorem size_loop_total (imm : Std.U64) : ∀ k (size : Std.U32) (searching : Bool),
    size.val ≤ k → ∃ r, encode.aarch64.encode_bitmask_loop imm size searching = ok r := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro size searching hk
    rw [size_loop_step]
    by_cases hs : searching = true
    · subst hs
      by_cases h2 : size > 2#u32
      · obtain ⟨half, hh, vh⟩ := u32_div2 size
        have h2' : 2 < size.val := h2
        simp only [encode.aarch64.encode_bitmask_loop.body, ite_true, h2, hh, bind_ok, lift]
        split
        · simp only [bind_ok]
          rw [size_loop_step]
          simp only [encode.aarch64.encode_bitmask_loop.body, Bool.false_eq_true, ite_false,
            bind_ok]
          exact ⟨size, rfl⟩
        · simp only [bind_ok]
          exact ih half.val (by omega) half true le_rfl
      · simp only [encode.aarch64.encode_bitmask_loop.body, ite_true, h2, ite_false, bind_ok]
        exact ⟨size, rfl⟩
    · simp at hs; subst hs
      simp only [encode.aarch64.encode_bitmask_loop.body, Bool.false_eq_true, ite_false, bind_ok]
      exact ⟨size, rfl⟩

/-- Results of the total helper loops, as opaque functions. -/
noncomputable def decodeV (bm : Std.U32) : Option Std.U64 := Classical.choose (decode_bitmask_sound bm)
noncomputable def ctzV (x : Std.U64) : Std.U32 := Classical.choose (ctz_loop_total 64 0#u32 x (by simp))
noncomputable def ctoV (x : Std.U64) : Std.U32 := Classical.choose (cto_loop_total 64 0#u32 x (by simp))
noncomputable def cloV (x : Std.U64) : Std.U32 := Classical.choose (clo_loop_total 64 0#u32 x (by simp))
noncomputable def sizeV (imm : Std.U64) : Std.U32 :=
  Classical.choose (size_loop_total imm 64 64#u32 true (by simp))

theorem decode_bitmask_ok (bm : Std.U32) : encode.aarch64.decode_bitmask bm = ok (decodeV bm) :=
  (Classical.choose_spec (decode_bitmask_sound bm)).1

theorem decodeV_some (bm : Std.U32) (v : Std.U64) (h : decodeV bm = some v) :
    ArmBitMask bm.val v.bv :=
  (Classical.choose_spec (decode_bitmask_sound bm)).2 v h

theorem ctz_ok (x : Std.U64) : encode.aarch64.ctz x = ok (ctzV x) :=
  Classical.choose_spec (ctz_loop_total 64 0#u32 x (by simp))
theorem cto_ok (x : Std.U64) : encode.aarch64.cto x = ok (ctoV x) :=
  Classical.choose_spec (cto_loop_total 64 0#u32 x (by simp))
theorem clo_ok (x : Std.U64) : encode.aarch64.clo x = ok (cloV x) :=
  Classical.choose_spec (clo_loop_total 64 0#u32 x (by simp))
theorem size_loop_ok (imm : Std.U64) :
    encode.aarch64.encode_bitmask_loop imm 64#u32 true = ok (sizeV imm) :=
  Classical.choose_spec (size_loop_total imm 64 64#u32 true (by simp))

theorem is_shifted_mask_total (x : Std.U64) : ∃ b, encode.aarch64.is_shifted_mask x = ok b := by
  unfold encode.aarch64.is_shifted_mask encode.aarch64.is_mask
  simp only [lift, bind_ok]
  split
  · split <;> exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

noncomputable def isSMV (x : Std.U64) : Bool := Classical.choose (is_shifted_mask_total x)

theorem is_shifted_mask_ok (x : Std.U64) : encode.aarch64.is_shifted_mask x = ok (isSMV x) :=
  Classical.choose_spec (is_shifted_mask_total x)

theorem bind_ite_r {α β} (c : Prop) [Decidable c] (a b : Result α) (f : α → Result β) :
    Std.bind (if c then a else b) f = if c then Std.bind a f else Std.bind b f := by
  split <;> rfl

theorem ex_ite {P : Option Std.U32 → Prop} {c : Prop} [Decidable c] {a b : Result (Option Std.U32)}
    (ha : c → ∃ r, a = ok r ∧ P r) (hb : ¬ c → ∃ r, b = ok r ∧ P r) :
    ∃ r, (if c then a else b) = ok r ∧ P r := by
  split
  · exact ha (by assumption)
  · exact hb (by assumption)

/-- The validating tail of `encode_bitmask` (after the `bm < 8192` test succeeded). -/
theorem validate_tail (bm : Std.U32) (imm : Std.U64) (h8 : bm < 8192#u32) :
    ∃ r, (do
        let valid ← (match decodeV bm with
             | none => ok false
             | some v => ok (decide (v = imm)))
        if valid = true then ok (some bm) else ok none : Result (Option Std.U32)) = ok r ∧
      ∀ b, r = some b → b.val < 8192 ∧ decodeV b = some imm := by
  cases hd : decodeV bm with
  | none => exact ⟨none, by simp, fun b hb => by simp at hb⟩
  | some v =>
    by_cases hv : v = imm
    · subst hv
      refine ⟨some bm, by simp, fun b hb => ?_⟩
      simp at hb; subst hb
      exact ⟨by have : bm.val < (8192#u32 : Std.U32).val := h8; simpa using this, hd⟩
    · exact ⟨none, by simp [hv], fun b hb => by simp at hb⟩

/-- `encode_bitmask` never fails, and every encoding it returns is a 13-bit field that
`decode_bitmask` maps back to the requested immediate (the validation it performs). -/
theorem encode_bitmask_spec (imm : Std.U64) :
    ∃ r, encode.aarch64.encode_bitmask imm = ok r ∧ ∀ bm, r = some bm →
      bm.val < 8192 ∧ decodeV bm = some imm := by
  unfold encode.aarch64.encode_bitmask
  simp (config := {maxSteps := 4000000}) (disch := decide) only [ctz_ok, cto_ok, clo_ok,
    size_loop_ok, decode_bitmask_ok, lift,
    bind_ok, is_shifted_mask_ok, ushl_lit, ushr_lit, bind_ite_r]
  repeat (first
    | exact ⟨_, rfl, fun bm h => by simp at h⟩
    | exact validate_tail _ imm (by assumption)
    | (apply ex_ite <;> intro _))

end BeamcProofs.A64
