/-
# L2 representation rules on small integers (`mach_verify/check.rs`)

The word facts the selection checker uses about the small-integer encoding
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
  have orAdd : (x <<< 4 ||| 15#64) = x <<< 4 + 15#64 := by bv_decide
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

end BeamcProofs.Sim.ReprRules
