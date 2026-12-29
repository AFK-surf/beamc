/-
# L2 representation rules on small integers (no Rust user on main yet; `RULES.md`'s `AX_SMALL_ORD` cites `rule_term_order`)

The word facts (proof-side rule names `R_TERM_ADD`, ...) about the small-integer encoding
`encodeSmall n = (n << 4) | 0xF` (`abi::encode_small`), stated on machine words (`BitVec 64`) and
lifted to `FullRepr` where the result is a term:

* `R_TERM_ADD` / `R_TERM_SUB`: `a + b - 15` and `a - b + 15` are the words of `a + b` / `a - b`
  (`smallWord_add`, `smallWord_sub`: modular identities, no overflow premise); the result is a
  term only when the sum is a fixnum (`rule_term_add`, `rule_term_sub`), which the checker gets
  from the overflow flag.
* `R_TERM_ORDER`: between smalls, the term order is the signed word order (`rule_term_order`).
* `R_UNBOX`: arithmetic shift right by 4 of a small is its integer (`rule_unbox`).
* `R_BOX_SMALL`: an `i64` that survives `(x << 4) >> 4` is a fixnum and `(x << 4) | 15` is its
  small (`rule_box_small`).
* `R_BOOL_TERM`: `(b << 6) | 0x0B` is the atom `false` / `true` (`rule_bool_term`; atom ids 0 / 1,
  `abi::ATOM_FALSE` / `ATOM_TRUE`).

Bridges for a word checker, on the tagged words `wa = smallWord a`,
`wb = smallWord b`:

* the result word is `wa + (wb - 15)` / `wa - (wb - 15)`, and the no-overflow fact the checker reads
  from the flags (L1) is `¬ saddOverflow wa (wb - 15)` / `¬ ssubOverflow wa (wb - 15)`; with both
  operands fixnums it makes the result a fixnum and the word its small (`small_add_noOvf`,
  `small_sub_noOvf`, lifted to `FullRepr` by `rule_term_add_noOvf`, `rule_term_sub_noOvf`);
* the double-AND small test `((x & y) & 15) == 15` gives both tags (`small_tag_and_and`).
-/
import BeamcProofs.Sim.FullRepr

namespace BeamcProofs.Sim.ReprRules

open BeamcProofs.Spec BeamcProofs.Sim

/-- The machine word of the small integer `n`. -/
def smallWord (n : Int) : BitVec 64 := BitVec.ofNat 64 (encodeSmall n).toNat

theorem toNat_smallWord (n : Int) : ((smallWord n).toNat : Int) = (n * 16 + 15) % 2 ^ 64 := by
  unfold smallWord encodeSmall UInt64.ofInt
  rw [BitVec.toNat_ofNat, UInt64.toNat_ofNat']
  have h0 : 0 ≤ (n * 16 + 15) % 2 ^ 64 := Int.emod_nonneg _ (by decide)
  have h1 : (n * 16 + 15) % 2 ^ 64 < 2 ^ 64 := Int.emod_lt_of_pos _ (by decide)
  have e : (((n * 16 + 15) % 2 ^ 64).toNat : Int) = (n * 16 + 15) % 2 ^ 64 :=
    Int.toNat_of_nonneg h0
  omega

theorem smallWord_eq_ofInt (n : Int) : smallWord n = BitVec.ofInt 64 (n * 16 + 15) := by
  apply BitVec.eq_of_toNat_eq
  have h := toNat_smallWord n
  have h' : ((BitVec.ofInt 64 (n * 16 + 15)).toNat : Int) = (n * 16 + 15) % 2 ^ 64 := by
    rw [BitVec.toNat_ofInt]
    have h0 : 0 ≤ (n * 16 + 15) % 2 ^ 64 := Int.emod_nonneg _ (by decide)
    simp only [Nat.cast_pow, Nat.cast_ofNat]
    exact Int.toNat_of_nonneg h0
  omega

/-- `R_TERM_ADD`, the word identity. -/
theorem smallWord_add (a b : Int) : smallWord a + smallWord b - 15#64 = smallWord (a + b) := by
  apply BitVec.eq_of_toNat_eq
  have ha := toNat_smallWord a
  have hb := toNat_smallWord b
  have hab := toNat_smallWord (a + b)
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- `R_TERM_SUB`, the word identity. -/
theorem smallWord_sub (a b : Int) : smallWord a - smallWord b + 15#64 = smallWord (a - b) := by
  apply BitVec.eq_of_toNat_eq
  have ha := toNat_smallWord a
  have hb := toNat_smallWord b
  have hab := toNat_smallWord (a - b)
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- `R_TERM_ADD`: the sum word represents the sum when it is a fixnum. -/
theorem rule_term_add {h : HeapView} {a b : Int} (hab : IsFixnum (a + b)) :
    FullRepr h (smallWord a + smallWord b - 15#64) (.int (a + b)) := by
  rw [smallWord_add]; exact fullRepr_small hab

/-- `R_TERM_SUB`: the difference word represents the difference when it is a fixnum. -/
theorem rule_term_sub {h : HeapView} {a b : Int} (hab : IsFixnum (a - b)) :
    FullRepr h (smallWord a - smallWord b + 15#64) (.int (a - b)) := by
  rw [smallWord_sub]; exact fullRepr_small hab

theorem toInt_smallWord {n : Int} (hn : IsFixnum n) : (smallWord n).toInt = n * 16 + 15 := by
  rw [smallWord_eq_ofInt, BitVec.toInt_ofInt]
  unfold IsFixnum fixMin fixMax at hn
  unfold Int.bmod
  dsimp only
  push_cast
  split <;> omega

/-- `R_TERM_ORDER`: between smalls, the signed word order is the integer order. -/
theorem rule_term_order {a b : Int} (ha : IsFixnum a) (hb : IsFixnum b) :
    (smallWord a).slt (smallWord b) = decide (a < b) := by
  rw [BitVec.slt, toInt_smallWord ha, toInt_smallWord hb]
  by_cases h : a < b <;> simp [h]

/-- `R_UNBOX`: the arithmetic shift right by 4 of a small is its integer. -/
theorem rule_unbox {n : Int} (hn : IsFixnum n) :
    (smallWord n).sshiftRight 4 = BitVec.ofInt 64 n := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_sshiftRight, toInt_smallWord hn, BitVec.toInt_ofInt]
  unfold IsFixnum fixMin fixMax at hn
  rw [Int.shiftRight_eq_div_pow]
  unfold Int.bmod
  dsimp only
  push_cast
  split <;> omega

/-- `(x << 4) | 15 = (x << 4) + 15`: the low four bits of `x << 4` are zero. -/
theorem shl4_or15 (x : BitVec 64) : (x <<< 4 ||| 15#64) = x <<< 4 + 15#64 := by
  have hz : x <<< 4 &&& 15#64 = 0#64 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat]
    by_cases h4 : i < 4
    · simp [h4]
    · have : Nat.testBit 15 i = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 15 < 2 ^ 4)
          (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt h4)))
      simp [this]
  exact (BitVec.add_eq_or_of_and_eq_zero _ _ hz).symm

/-- `R_BOX_SMALL`: when the shift round trip keeps `x`, `x` is a fixnum and the tagged word is
its small. -/
theorem rule_box_small {x : BitVec 64} (keep : (x <<< 4).sshiftRight 4 = x) :
    IsFixnum x.toInt ∧ (x <<< 4 ||| 15#64) = smallWord x.toInt := by
  have hi : x.toInt = (x <<< 4).toInt >>> 4 := by
    conv => lhs; rw [← keep]
    rw [BitVec.toInt_sshiftRight]
  have lo := BitVec.le_toInt (x <<< 4)
  have hi' : (x <<< 4).toInt < 2 ^ (64 - 1) := BitVec.toInt_lt
  rw [Int.shiftRight_eq_div_pow] at hi
  have fx : IsFixnum x.toInt := by
    unfold IsFixnum fixMin fixMax
    push_cast at hi lo hi'
    omega
  refine ⟨fx, ?_⟩
  have orAdd := shl4_or15 x
  rw [orAdd]
  apply BitVec.eq_of_toNat_eq
  have hs := toNat_smallWord x.toInt
  have hx := BitVec.toInt_eq_toNat_cond x
  have fx' := fx
  unfold IsFixnum fixMin fixMax at fx'
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  have xl := x.isLt
  split at hx <;> push_cast at hx <;> omega

/-- `R_BOOL_TERM`: `(b << 6) | 0x0B` represents the atom of the boolean. -/
theorem rule_bool_term {h : HeapView} (b : Bool) :
    FullRepr h (BitVec.ofNat 64 b.toNat <<< 6 ||| 0x0B#64)
      (.atom (if b then atomTrue else atomFalse)) := by
  have e : (BitVec.ofNat 64 b.toNat <<< 6 ||| 0x0B#64) =
      BitVec.ofNat 64 (encodeAtom (if b then atomTrue else atomFalse)).toNat := by
    cases b <;> rfl
  rw [e]
  exact fullRepr_atom (by cases b <;> decide)

/-- Add without signed overflow: two fixnums whose tagged words add without overflow (after
untagging the second) give a fixnum, and the word is its small. -/
theorem small_add_noOvf {a b : Int} (ha : IsFixnum a) (hb : IsFixnum b)
    (novf : (smallWord a).saddOverflow (smallWord b - 15#64) = false) :
    IsFixnum (a + b) ∧ smallWord a + (smallWord b - 15#64) = smallWord (a + b) := by
  have na := toNat_smallWord a
  have nb := toNat_smallWord b
  have nab := toNat_smallWord (a + b)
  have ia := BitVec.toInt_eq_toNat_cond (smallWord a)
  have ib := BitVec.toInt_eq_toNat_cond (smallWord b - 15#64)
  have sb : (smallWord b - 15#64).toNat = ((smallWord b).toNat + (2 ^ 64 - 15)) % 2 ^ 64 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  unfold IsFixnum fixMin fixMax at ha hb
  rw [BitVec.saddOverflow] at novf
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at novf
  refine ⟨?_, ?_⟩
  · unfold IsFixnum fixMin fixMax
    split at ia <;> split at ib <;> omega
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add]
    omega

/-- Subtract without signed overflow, as `small_add_noOvf`. -/
theorem small_sub_noOvf {a b : Int} (ha : IsFixnum a) (hb : IsFixnum b)
    (novf : (smallWord a).ssubOverflow (smallWord b - 15#64) = false) :
    IsFixnum (a - b) ∧ smallWord a - (smallWord b - 15#64) = smallWord (a - b) := by
  have na := toNat_smallWord a
  have nb := toNat_smallWord b
  have nab := toNat_smallWord (a - b)
  have ia := BitVec.toInt_eq_toNat_cond (smallWord a)
  have ib := BitVec.toInt_eq_toNat_cond (smallWord b - 15#64)
  have sb : (smallWord b - 15#64).toNat = ((smallWord b).toNat + (2 ^ 64 - 15)) % 2 ^ 64 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  unfold IsFixnum fixMin fixMax at ha hb
  rw [BitVec.ssubOverflow] at novf
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at novf
  refine ⟨?_, ?_⟩
  · unfold IsFixnum fixMin fixMax
    split at ia <;> split at ib <;> omega
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega

/-- `small_add_noOvf` as a representation fact. -/
theorem rule_term_add_noOvf {h : HeapView} {a b : Int} (ha : IsFixnum a) (hb : IsFixnum b)
    (novf : (smallWord a).saddOverflow (smallWord b - 15#64) = false) :
    FullRepr h (smallWord a + (smallWord b - 15#64)) (.int (a + b)) := by
  obtain ⟨fx, e⟩ := small_add_noOvf ha hb novf
  rw [e]; exact fullRepr_small fx

/-- `small_sub_noOvf` as a representation fact. -/
theorem rule_term_sub_noOvf {h : HeapView} {a b : Int} (ha : IsFixnum a) (hb : IsFixnum b)
    (novf : (smallWord a).ssubOverflow (smallWord b - 15#64) = false) :
    FullRepr h (smallWord a - (smallWord b - 15#64)) (.int (a - b)) := by
  obtain ⟨fx, e⟩ := small_sub_noOvf ha hb novf
  rw [e]; exact fullRepr_small fx

/-- A checked term multiply of two smalls (`(a >>a 4) * (b - 15)`) whose signed 64-bit product
does not overflow gives a fixnum product and its tagged word `p | 15`. -/
theorem small_mul_noOvf {a b : Int} (ha : IsFixnum a) (hb : IsFixnum b)
    (novf : decide ((((smallWord a).sshiftRight 4) * (smallWord b - 15#64)).toInt ≠
      ((smallWord a).sshiftRight 4).toInt * (smallWord b - 15#64).toInt) = false) :
    IsFixnum (a * b) ∧
      (((smallWord a).sshiftRight 4) * (smallWord b - 15#64)) ||| 15#64 = smallWord (a * b) := by
  have h1 : (smallWord a).sshiftRight 4 = BitVec.ofInt 64 a := rule_unbox ha
  have h2 : smallWord b - 15#64 = BitVec.ofInt 64 (b * 16) := by
    apply BitVec.eq_of_toNat_eq
    have hbn := toNat_smallWord b
    have h2' : ((BitVec.ofInt 64 (b * 16)).toNat : Int) = (b * 16) % 2 ^ 64 := by
      rw [BitVec.toNat_ofInt]
      have h0 : 0 ≤ (b * 16) % 2 ^ 64 := Int.emod_nonneg _ (by decide)
      simp only [Nat.cast_pow, Nat.cast_ofNat]
      exact Int.toNat_of_nonneg h0
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  have ht1 : ((smallWord a).sshiftRight 4).toInt = a := by
    rw [h1, BitVec.toInt_ofInt]
    unfold IsFixnum fixMin fixMax at ha
    unfold Int.bmod; dsimp only; push_cast; split <;> omega
  have ht2 : (smallWord b - 15#64).toInt = b * 16 := by
    rw [h2, BitVec.toInt_ofInt]
    unfold IsFixnum fixMin fixMax at hb
    unfold Int.bmod; dsimp only; push_cast; split <;> omega
  have hprod : (((smallWord a).sshiftRight 4) * (smallWord b - 15#64)).toInt = (a * b) * 16 := by
    rw [ht1, ht2] at novf
    simp only [decide_eq_false_iff_not, ne_eq, not_not] at novf
    linarith
  have hlo := BitVec.le_toInt (((smallWord a).sshiftRight 4) * (smallWord b - 15#64))
  have hhi := BitVec.toInt_lt (x := ((smallWord a).sshiftRight 4) * (smallWord b - 15#64))
  rw [hprod] at hlo hhi
  have hfx : IsFixnum (a * b) := by
    unfold IsFixnum fixMin fixMax
    omega
  refine ⟨hfx, ?_⟩
  have hmul : ((smallWord a).sshiftRight 4) * (smallWord b - 15#64) = (BitVec.ofInt 64 (a * b)) <<< 4 := by
    apply BitVec.eq_of_toInt_eq
    rw [hprod, BitVec.toInt_shiftLeft, BitVec.toNat_ofInt]
    unfold IsFixnum fixMin fixMax at hfx
    have h0 : 0 ≤ (a * b) % 2 ^ 64 := Int.emod_nonneg _ (by decide)
    have he0 : (((a * b) % 2 ^ 64).toNat : Int) = (a * b) % 2 ^ 64 := Int.toNat_of_nonneg h0
    rw [Nat.shiftLeft_eq]
    unfold Int.bmod; dsimp only; push_cast at he0 ⊢; split <;> omega
  rw [hmul, shl4_or15, smallWord_eq_ofInt]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofInt, BitVec.toNat_ofInt,
    show (15#64 : BitVec 64).toNat = 15 by decide]
  unfold IsFixnum fixMin fixMax at hfx
  have h0 : 0 ≤ (a * b) % 2 ^ 64 := Int.emod_nonneg _ (by decide)
  have h1' : 0 ≤ ((a * b) * 16 + 15) % 2 ^ 64 := Int.emod_nonneg _ (by decide)
  have he0 : (((a * b) % 2 ^ 64).toNat : Int) = (a * b) % 2 ^ 64 := Int.toNat_of_nonneg h0
  have he1 : ((((a * b) * 16 + 15) % 2 ^ 64).toNat : Int) = ((a * b) * 16 + 15) % 2 ^ 64 :=
    Int.toNat_of_nonneg h1'
  simp only [Nat.cast_pow, Nat.cast_ofNat] at he0 he1 ⊢
  rw [Nat.shiftLeft_eq]
  omega

/-- `small_mul_noOvf` as a representation fact. -/
theorem rule_term_mul_noOvf {h : HeapView} {a b : Int} (ha : IsFixnum a) (hb : IsFixnum b)
    (novf : decide ((((smallWord a).sshiftRight 4) * (smallWord b - 15#64)).toInt ≠
      ((smallWord a).sshiftRight 4).toInt * (smallWord b - 15#64).toInt) = false) :
    FullRepr h ((((smallWord a).sshiftRight 4) * (smallWord b - 15#64)) ||| 15#64) (.int (a * b)) := by
  obtain ⟨fx, e⟩ := small_mul_noOvf ha hb novf
  rw [e]; exact fullRepr_small fx

/-- The double-AND small test: `((x & y) & 15) == 15` puts the small tag on both words. -/
theorem small_tag_and_and {x y : BitVec 64} (h : (x &&& y) &&& 15#64 = 15#64) :
    x &&& 15#64 = 15#64 ∧ y &&& 15#64 = 15#64 := by
  have hb : ∀ i, ((x &&& y) &&& 15#64).getLsbD i = (15#64).getLsbD i :=
    fun i => congrArg (fun v => BitVec.getLsbD v i) h
  constructor <;>
  · apply BitVec.eq_of_getLsbD_eq
    intro i _
    have hi := hb i
    simp only [BitVec.getLsbD_and] at hi ⊢
    cases hx : x.getLsbD i <;> cases hy : y.getLsbD i <;> cases h15 : (15#64).getLsbD i <;>
      simp_all

end BeamcProofs.Sim.ReprRules
