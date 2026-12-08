import BeamcProofs.Opt.FullPassSound.Fold.FactRanges

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok)
open FactsProofs (gamma)
open Spec (FullVal fixMin fixMax)

/-- Two's-complement arbitrary-precision bitwise AND on `Int` (Erlang `band`). -/
def intLand : Int → Int → Int
  | .ofNat m, .ofNat n => .ofNat (m &&& n)
  | .ofNat m, .negSucc n => .ofNat (Nat.ldiff m n)
  | .negSucc m, .ofNat n => .ofNat (Nat.ldiff n m)
  | .negSucc m, .negSucc n => .negSucc (m ||| n)

/-- Two's-complement arbitrary-precision bitwise OR on `Int` (Erlang `bor`). -/
def intLor : Int → Int → Int
  | .ofNat m, .ofNat n => .ofNat (m ||| n)
  | .ofNat m, .negSucc n => .negSucc (Nat.ldiff n m)
  | .negSucc m, .ofNat n => .negSucc (Nat.ldiff m n)
  | .negSucc m, .negSucc n => .negSucc (m &&& n)

/-- Two's-complement arbitrary-precision bitwise XOR on `Int` (Erlang `bxor`). -/
def intXor : Int → Int → Int
  | .ofNat m, .ofNat n => .ofNat (m ^^^ n)
  | .ofNat m, .negSucc n => .negSucc (m ^^^ n)
  | .negSucc m, .ofNat n => .negSucc (m ^^^ n)
  | .negSucc m, .negSucc n => .ofNat (m ^^^ n)

/-- Two's-complement bitwise NOT on `Int` (Erlang `bnot`). -/
def intBnot (x : Int) : Int := -x - 1

/-- Exact Erlang integer shift semantics (`bsl`): positive shifts multiply by
`2^k`, negative shifts floor-divide by `2^(-k)` (arithmetic shift right). -/
def erlangShiftLeft (x k : Int) : Int :=
  if 0 ≤ k then x * (2 : Int) ^ k.toNat
  else x.fdiv ((2 : Int) ^ (-k).toNat)

/-- Exactly the tags whose production fact transfer depends on the
successful returned value's class. -/
def UsesBuiltinResultFact : ssa.InlineBif → Prop
  | .TupleSize | .ByteSize | .BitSize | .MathSqrt
  | .Band | .Bor | .Bxor | .Bsl | .Bsr | .Bnot => True
  | _ => False

/-- Successful inline BIF return relation used by Fold's fact transfer.
For `TupleSize`/`ByteSize`/`BitSize`/`MathSqrt`, this is definitionally equal
to the argument-independent `BifFactResult` predicate. -/
def BifCallResult (intrinsic : ssa.InlineBif) (arguments : List FullVal) (value : FullVal) : Prop :=
  match intrinsic with
  | .TupleSize | .ByteSize | .BitSize => ∃ n, value = .int n ∧ 0 ≤ n ∧ n ≤ fixMax
  | .MathSqrt => ∃ bits, value = .floatBits bits
  | .Band => ∃ x y : Int, arguments = [.int x, .int y] ∧ value = .int (intLand x y)
  | .Bor => ∃ x y : Int, arguments = [.int x, .int y] ∧ value = .int (intLor x y)
  | .Bxor => ∃ x y : Int, arguments = [.int x, .int y] ∧ value = .int (intXor x y)
  | .Bnot => ∃ x : Int, arguments = [.int x] ∧ value = .int (intBnot x)
  | .Bsl => ∃ x k : Int, arguments = [.int x, .int k] ∧ value = .int (erlangShiftLeft x k)
  | .Bsr => ∃ x k : Int, arguments = [.int x, .int k] ∧ value = .int (erlangShiftLeft x (-k))
  | _ => True

/-! ### Bitwise arithmetic helpers on `Nat`, `Int`, and `I64` -/

private theorem nat_and_le_right (a b : Nat) : a &&& b ≤ b := by
  have h : ∀ n a b : Nat, b < 2 ^ n → a &&& b ≤ b := by
    intro n
    induction n with
    | zero => intro a b hb; have : b = 0 := by omega
              subst this; simp
    | succ n ih =>
      intro a b hb
      have hdiv : (a &&& b) / 2 = (a / 2) &&& (b / 2) := by
        simpa [Nat.pow_one] using Nat.and_div_two_pow (a := a) (b := b) (n := 1)
      have hmod : (a &&& b) % 2 = (a % 2) &&& (b % 2) := by
        simpa [Nat.pow_one] using Nat.and_mod_two_pow (a := a) (b := b) (n := 1)
      have hsub := ih (a / 2) (b / 2) (by rw [Nat.pow_succ] at hb; omega)
      have hbit : (a % 2) &&& (b % 2) ≤ b % 2 := by
        have ha2 : a % 2 = 0 ∨ a % 2 = 1 := by omega
        have hb2 : b % 2 = 0 ∨ b % 2 = 1 := by omega
        rcases ha2 with ha2 | ha2 <;> rcases hb2 with hb2 | hb2 <;> rw [ha2, hb2] <;> decide
      omega
  exact h b a b Nat.lt_two_pow_self

private theorem nat_ldiff_testBit (a b i : Nat) :
    (Nat.ldiff a b).testBit i = (a.testBit i && !b.testBit i) := by
  unfold Nat.ldiff
  exact Nat.testBit_bitwise (f := fun x y => x && !y) rfl a b i

private theorem nat_ldiff_le_left (a b : Nat) : Nat.ldiff a b ≤ a := by
  have h : ∀ n a b : Nat, a < 2 ^ n → Nat.ldiff a b ≤ a := by
    intro n
    induction n with
    | zero =>
      intro a b ha
      have : a = 0 := by omega
      subst this
      simp [Nat.ldiff]
    | succ n ih =>
      intro a b ha
      have hdiv : Nat.ldiff a b / 2 = Nat.ldiff (a / 2) (b / 2) := by
        apply Nat.eq_of_testBit_eq
        intro i
        rw [Nat.testBit_div_two, nat_ldiff_testBit, nat_ldiff_testBit,
          Nat.testBit_div_two, Nat.testBit_div_two]
      have hmod : Nat.ldiff a b % 2 ≤ a % 2 := by
        have hlt : Nat.ldiff a b % 2 < 2 := Nat.mod_lt _ (by decide)
        have ha2 : a % 2 < 2 := Nat.mod_lt _ (by decide)
        have htb0 := nat_ldiff_testBit a b 0
        rw [Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero] at htb0
        cases h1 : decide (a % 2 = 1) <;> cases h2 : decide (b % 2 = 1) <;>
          simp only [h1, h2, Bool.not_true, Bool.not_false, Bool.and_true, Bool.and_false] at htb0 <;>
          simp only [decide_eq_true_eq, decide_eq_false_iff_not] at h1 h2 htb0 <;> omega
      have hsub := ih (a / 2) (b / 2) (by rw [Nat.pow_succ] at ha; omega)
      omega
  exact h a a b Nat.lt_two_pow_self

private theorem intLand_comm (x y : Int) : intLand x y = intLand y x := by
  cases x <;> cases y <;> simp [intLand, Nat.and_comm, Nat.or_comm]

private theorem land_nonneg_le_right {x y : Int} (hy : 0 ≤ y) :
    0 ≤ intLand x y ∧ intLand x y ≤ y := by
  obtain ⟨ny, rfl⟩ := Int.eq_ofNat_of_zero_le hy
  cases x with
  | ofNat nx =>
    change 0 ≤ ((nx &&& ny : Nat) : Int) ∧ ((nx &&& ny : Nat) : Int) ≤ (ny : Int)
    exact ⟨Int.natCast_nonneg _, Int.ofNat_le.mpr (nat_and_le_right nx ny)⟩
  | negSucc nx =>
    change 0 ≤ ((Nat.ldiff ny nx : Nat) : Int) ∧ ((Nat.ldiff ny nx : Nat) : Int) ≤ (ny : Int)
    exact ⟨Int.natCast_nonneg _, Int.ofNat_le.mpr (nat_ldiff_le_left ny nx)⟩

private theorem land_nonneg_le_left {x y : Int} (hx : 0 ≤ x) :
    0 ≤ intLand x y ∧ intLand x y ≤ x := by
  rw [intLand_comm]
  exact land_nonneg_le_right hx

private theorem nat_le_or_left (a b : Nat) : a ≤ a ||| b := by
  have h : ∀ n a b : Nat, a < 2 ^ n → a ≤ a ||| b := by
    intro n
    induction n with
    | zero => intro a b ha; omega
    | succ n ih =>
      intro a b ha
      have hdiv : (a ||| b) / 2 = (a / 2) ||| (b / 2) := by
        simpa [Nat.pow_one] using Nat.or_div_two_pow (a := a) (b := b) (n := 1)
      have hmod : (a ||| b) % 2 = (a % 2) ||| (b % 2) := by
        simpa [Nat.pow_one] using Nat.or_mod_two_pow (a := a) (b := b) (n := 1)
      have hsub := ih (a / 2) (b / 2) (by rw [Nat.pow_succ] at ha; omega)
      have hbit : a % 2 ≤ (a % 2) ||| (b % 2) := by
        have ha2 : a % 2 = 0 ∨ a % 2 = 1 := by omega
        have hb2 : b % 2 = 0 ∨ b % 2 = 1 := by omega
        rcases ha2 with ha2 | ha2 <;> rcases hb2 with hb2 | hb2 <;> rw [ha2, hb2] <;> decide
      omega
  exact h a a b Nat.lt_two_pow_self

private theorem lor_nonneg_bounds {x y : Int} {k : Nat}
    (hx0 : 0 ≤ x) (hy0 : 0 ≤ y) (hxk : x < (2 : Int) ^ k) (hyk : y < (2 : Int) ^ k) :
    x ≤ intLor x y ∧ y ≤ intLor x y ∧ intLor x y < (2 : Int) ^ k := by
  obtain ⟨nx, rfl⟩ := Int.eq_ofNat_of_zero_le hx0
  obtain ⟨ny, rfl⟩ := Int.eq_ofNat_of_zero_le hy0
  have hnx : nx < 2 ^ k := by exact_mod_cast hxk
  have hny : ny < 2 ^ k := by exact_mod_cast hyk
  change (nx : Int) ≤ ((nx ||| ny : Nat) : Int) ∧ (ny : Int) ≤ ((nx ||| ny : Nat) : Int) ∧
    ((nx ||| ny : Nat) : Int) < (2 : Int) ^ k
  refine ⟨Int.ofNat_le.mpr (nat_le_or_left nx ny),
    Int.ofNat_le.mpr (by rw [Nat.or_comm]; exact nat_le_or_left ny nx), ?_⟩
  exact_mod_cast Nat.or_lt_two_pow hnx hny

private theorem xor_nonneg_bounds {x y : Int} {k : Nat}
    (hx0 : 0 ≤ x) (hy0 : 0 ≤ y) (hxk : x < (2 : Int) ^ k) (hyk : y < (2 : Int) ^ k) :
    0 ≤ intXor x y ∧ intXor x y < (2 : Int) ^ k := by
  obtain ⟨nx, rfl⟩ := Int.eq_ofNat_of_zero_le hx0
  obtain ⟨ny, rfl⟩ := Int.eq_ofNat_of_zero_le hy0
  have hnx : nx < 2 ^ k := by exact_mod_cast hxk
  have hny : ny < 2 ^ k := by exact_mod_cast hyk
  change 0 ≤ ((nx ^^^ ny : Nat) : Int) ∧ ((nx ^^^ ny : Nat) : Int) < (2 : Int) ^ k
  refine ⟨Int.natCast_nonneg _, ?_⟩
  exact_mod_cast Nat.xor_lt_two_pow hnx hny

private theorem fix_range_land {x y : Int} (hx : fixMin ≤ x ∧ x ≤ fixMax) (hy : fixMin ≤ y ∧ y ≤ fixMax) :
    fixMin ≤ intLand x y ∧ intLand x y ≤ fixMax := by
  have hfix1 : fixMin = -(2 ^ 59 : Int) := rfl
  have hfix2 : fixMax = 2 ^ 59 - 1 := rfl
  rw [hfix1, hfix2] at hx hy ⊢
  cases x with
  | ofNat m =>
    have hm : m < 2 ^ 59 := by change -(2 ^ 59 : Int) ≤ (m : Int) ∧ (m : Int) ≤ 2 ^ 59 - 1 at hx; omega
    cases y with
    | ofNat n =>
      have hn : n < 2 ^ 59 := by change -(2 ^ 59 : Int) ≤ (n : Int) ∧ (n : Int) ≤ 2 ^ 59 - 1 at hy; omega
      have hlt : m &&& n < 2 ^ 59 := Nat.lt_of_le_of_lt (nat_and_le_right m n) hn
      change -(2 ^ 59 : Int) ≤ ((m &&& n : Nat) : Int) ∧ ((m &&& n : Nat) : Int) ≤ 2 ^ 59 - 1
      omega
    | negSucc n =>
      have hlt : Nat.ldiff m n < 2 ^ 59 := Nat.lt_of_le_of_lt (nat_ldiff_le_left m n) hm
      change -(2 ^ 59 : Int) ≤ ((Nat.ldiff m n : Nat) : Int) ∧ ((Nat.ldiff m n : Nat) : Int) ≤ 2 ^ 59 - 1
      omega
  | negSucc m =>
    have hm : m < 2 ^ 59 := by rw [Int.negSucc_eq] at hx; omega
    cases y with
    | ofNat n =>
      have hn : n < 2 ^ 59 := by change -(2 ^ 59 : Int) ≤ (n : Int) ∧ (n : Int) ≤ 2 ^ 59 - 1 at hy; omega
      have hlt : Nat.ldiff n m < 2 ^ 59 := Nat.lt_of_le_of_lt (nat_ldiff_le_left n m) hn
      change -(2 ^ 59 : Int) ≤ ((Nat.ldiff n m : Nat) : Int) ∧ ((Nat.ldiff n m : Nat) : Int) ≤ 2 ^ 59 - 1
      omega
    | negSucc n =>
      have hn : n < 2 ^ 59 := by rw [Int.negSucc_eq] at hy; omega
      have hlt : m ||| n < 2 ^ 59 := Nat.or_lt_two_pow hm hn
      change -(2 ^ 59 : Int) ≤ Int.negSucc (m ||| n) ∧ Int.negSucc (m ||| n) ≤ 2 ^ 59 - 1
      rw [Int.negSucc_eq]; omega

private theorem fix_range_lor {x y : Int} (hx : fixMin ≤ x ∧ x ≤ fixMax) (hy : fixMin ≤ y ∧ y ≤ fixMax) :
    fixMin ≤ intLor x y ∧ intLor x y ≤ fixMax := by
  have hfix1 : fixMin = -(2 ^ 59 : Int) := rfl
  have hfix2 : fixMax = 2 ^ 59 - 1 := rfl
  rw [hfix1, hfix2] at hx hy ⊢
  cases x with
  | ofNat m =>
    have hm : m < 2 ^ 59 := by change -(2 ^ 59 : Int) ≤ (m : Int) ∧ (m : Int) ≤ 2 ^ 59 - 1 at hx; omega
    cases y with
    | ofNat n =>
      have hn : n < 2 ^ 59 := by change -(2 ^ 59 : Int) ≤ (n : Int) ∧ (n : Int) ≤ 2 ^ 59 - 1 at hy; omega
      have hlt : m ||| n < 2 ^ 59 := Nat.or_lt_two_pow hm hn
      change -(2 ^ 59 : Int) ≤ ((m ||| n : Nat) : Int) ∧ ((m ||| n : Nat) : Int) ≤ 2 ^ 59 - 1
      omega
    | negSucc n =>
      have hn : n < 2 ^ 59 := by rw [Int.negSucc_eq] at hy; omega
      have hlt : Nat.ldiff n m < 2 ^ 59 := Nat.lt_of_le_of_lt (nat_ldiff_le_left n m) hn
      change -(2 ^ 59 : Int) ≤ Int.negSucc (Nat.ldiff n m) ∧ Int.negSucc (Nat.ldiff n m) ≤ 2 ^ 59 - 1
      rw [Int.negSucc_eq]; omega
  | negSucc m =>
    have hm : m < 2 ^ 59 := by rw [Int.negSucc_eq] at hx; omega
    cases y with
    | ofNat n =>
      have hlt : Nat.ldiff m n < 2 ^ 59 := Nat.lt_of_le_of_lt (nat_ldiff_le_left m n) hm
      change -(2 ^ 59 : Int) ≤ Int.negSucc (Nat.ldiff m n) ∧ Int.negSucc (Nat.ldiff m n) ≤ 2 ^ 59 - 1
      rw [Int.negSucc_eq]; omega
    | negSucc n =>
      have hn : n < 2 ^ 59 := by rw [Int.negSucc_eq] at hy; omega
      have hlt : m &&& n < 2 ^ 59 := Nat.lt_of_le_of_lt (nat_and_le_right m n) hn
      change -(2 ^ 59 : Int) ≤ Int.negSucc (m &&& n) ∧ Int.negSucc (m &&& n) ≤ 2 ^ 59 - 1
      rw [Int.negSucc_eq]; omega

private theorem fix_range_xor {x y : Int} (hx : fixMin ≤ x ∧ x ≤ fixMax) (hy : fixMin ≤ y ∧ y ≤ fixMax) :
    fixMin ≤ intXor x y ∧ intXor x y ≤ fixMax := by
  have hfix1 : fixMin = -(2 ^ 59 : Int) := rfl
  have hfix2 : fixMax = 2 ^ 59 - 1 := rfl
  rw [hfix1, hfix2] at hx hy ⊢
  cases x with
  | ofNat m =>
    have hm : m < 2 ^ 59 := by change -(2 ^ 59 : Int) ≤ (m : Int) ∧ (m : Int) ≤ 2 ^ 59 - 1 at hx; omega
    cases y with
    | ofNat n =>
      have hn : n < 2 ^ 59 := by change -(2 ^ 59 : Int) ≤ (n : Int) ∧ (n : Int) ≤ 2 ^ 59 - 1 at hy; omega
      have hlt : m ^^^ n < 2 ^ 59 := Nat.xor_lt_two_pow hm hn
      change -(2 ^ 59 : Int) ≤ ((m ^^^ n : Nat) : Int) ∧ ((m ^^^ n : Nat) : Int) ≤ 2 ^ 59 - 1
      omega
    | negSucc n =>
      have hn : n < 2 ^ 59 := by rw [Int.negSucc_eq] at hy; omega
      have hlt : m ^^^ n < 2 ^ 59 := Nat.xor_lt_two_pow hm hn
      change -(2 ^ 59 : Int) ≤ Int.negSucc (m ^^^ n) ∧ Int.negSucc (m ^^^ n) ≤ 2 ^ 59 - 1
      rw [Int.negSucc_eq]; omega
  | negSucc m =>
    have hm : m < 2 ^ 59 := by rw [Int.negSucc_eq] at hx; omega
    cases y with
    | ofNat n =>
      have hn : n < 2 ^ 59 := by change -(2 ^ 59 : Int) ≤ (n : Int) ∧ (n : Int) ≤ 2 ^ 59 - 1 at hy; omega
      have hlt : m ^^^ n < 2 ^ 59 := Nat.xor_lt_two_pow hm hn
      change -(2 ^ 59 : Int) ≤ Int.negSucc (m ^^^ n) ∧ Int.negSucc (m ^^^ n) ≤ 2 ^ 59 - 1
      rw [Int.negSucc_eq]; omega
    | negSucc n =>
      have hn : n < 2 ^ 59 := by rw [Int.negSucc_eq] at hy; omega
      have hlt : m ^^^ n < 2 ^ 59 := Nat.xor_lt_two_pow hm hn
      change -(2 ^ 59 : Int) ≤ ((m ^^^ n : Nat) : Int) ∧ ((m ^^^ n : Nat) : Int) ≤ 2 ^ 59 - 1
      omega

private def intTestBit : Int → Nat → Bool
  | .ofNat m, i => m.testBit i
  | .negSucc m, i => !m.testBit i

private theorem intTestBit_land (x y : Int) (i : Nat) :
    intTestBit (intLand x y) i = (intTestBit x i && intTestBit y i) := by
  cases x <;> cases y <;> simp [intLand, intTestBit, Nat.testBit_and]
  · exact Bool.and_comm _ _

private theorem intTestBit_lor (x y : Int) (i : Nat) :
    intTestBit (intLor x y) i = (intTestBit x i || intTestBit y i) := by
  cases x <;> cases y <;>
    simp [intLor, intTestBit, Nat.testBit_and, Nat.testBit_or,
      Bool.not_and]
  · exact Bool.or_comm _ _

private theorem intTestBit_xor (x y : Int) (i : Nat) :
    intTestBit (intXor x y) i = (intTestBit x i != intTestBit y i) := by
  cases x <;> cases y <;> simp [intXor, intTestBit, Nat.testBit_xor]

private theorem testBit_complement64 {m i : Nat} (hm : m < 2 ^ 64) (hi : i < 64) :
    (2 ^ 64 - 1 - m).testBit i = !m.testBit i := by
  have h1 : BitVec.ofNat 64 (2 ^ 64 - 1 - m) = ~~~(BitVec.ofNat 64 m) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat, BitVec.toNat_not, Nat.mod_eq_of_lt hm,
      Nat.mod_eq_of_lt (show 2 ^ 64 - 1 - m < 2 ^ 64 by omega)]
  have h2 := congrArg (fun bv => bv.getLsbD i) h1
  simp only [BitVec.getLsbD_ofNat, BitVec.getLsbD_not, hi, decide_true, Bool.true_and] at h2
  exact h2

private theorem i64_getLsbD_eq_intTestBit (a : I64) (i : Nat) (hi : i < 64) :
    a.bv.getLsbD i = intTestBit a.val i := by
  have htoInt : a.val = a.bv.toInt := rfl
  have hcond := BitVec.toInt_eq_toNat_cond a.bv
  have hlt : a.bv.toNat < 2 ^ 64 := a.bv.isLt
  rw [htoInt]
  cases hx : a.bv.toInt with
  | ofNat m =>
    rw [hx] at hcond
    split at hcond
    · have hm : a.bv.toNat = m := by change (m : Int) = (a.bv.toNat : Int) at hcond; omega
      simp only [intTestBit, BitVec.getLsbD_eq_getElem, BitVec.getElem_eq_testBit_toNat, hi,
        hm]
    · change (m : Int) = _ at hcond; omega
  | negSucc m =>
    rw [hx] at hcond
    split at hcond
    · rw [Int.negSucc_eq] at hcond; omega
    · have hm : a.bv.toNat = 2 ^ 64 - 1 - m := by rw [Int.negSucc_eq] at hcond; omega
      have hmlt : m < 2 ^ 64 := by rw [Int.negSucc_eq] at hcond; omega
      simp only [intTestBit, BitVec.getLsbD_eq_getElem, BitVec.getElem_eq_testBit_toNat, hi,
        hm, testBit_complement64 hmlt hi]

private theorem i64_val_of_getLsbD {r : I64} {z : Int}
    (hz : fixMin ≤ z ∧ z ≤ fixMax)
    (hbits : ∀ i < 64, r.bv.getLsbD i = intTestBit z i) :
    r.val = z := by
  have hfix1 : fixMin = -(2 ^ 59 : Int) := rfl
  have hfix2 : fixMax = 2 ^ 59 - 1 := rfl
  rw [hfix1, hfix2] at hz
  let target : I64 := ⟨BitVec.ofInt 64 z⟩
  have htVal : target.val = z := by
    change (BitVec.ofInt 64 z).toInt = z
    rw [BitVec.toInt_ofInt]
    exact Int.bmod_eq_of_le (by omega) (by omega)
  have hbv : r.bv = target.bv := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [hbits i hi, i64_getLsbD_eq_intTestBit target i hi, htVal]
  change r.bv.toInt = z
  rw [hbv]
  exact htVal

private theorem i64_and_val {a c : I64} (ha : fixMin ≤ a.val ∧ a.val ≤ fixMax)
    (hc : fixMin ≤ c.val ∧ c.val ≤ fixMax) :
    (a &&& c).val = intLand a.val c.val := by
  apply i64_val_of_getLsbD (fix_range_land ha hc)
  intro i hi
  change (a.bv &&& c.bv).getLsbD i = intTestBit (intLand a.val c.val) i
  rw [BitVec.getLsbD_and, i64_getLsbD_eq_intTestBit a i hi,
    i64_getLsbD_eq_intTestBit c i hi, intTestBit_land]

private theorem i64_or_val {a c : I64} (ha : fixMin ≤ a.val ∧ a.val ≤ fixMax)
    (hc : fixMin ≤ c.val ∧ c.val ≤ fixMax) :
    (a ||| c).val = intLor a.val c.val := by
  apply i64_val_of_getLsbD (fix_range_lor ha hc)
  intro i hi
  change (a.bv ||| c.bv).getLsbD i = intTestBit (intLor a.val c.val) i
  rw [BitVec.getLsbD_or, i64_getLsbD_eq_intTestBit a i hi,
    i64_getLsbD_eq_intTestBit c i hi, intTestBit_lor]

private theorem i64_xor_val {a c : I64} (ha : fixMin ≤ a.val ∧ a.val ≤ fixMax)
    (hc : fixMin ≤ c.val ∧ c.val ≤ fixMax) :
    (a ^^^ c).val = intXor a.val c.val := by
  apply i64_val_of_getLsbD (fix_range_xor ha hc)
  intro i hi
  change (a.bv ^^^ c.bv).getLsbD i = intTestBit (intXor a.val c.val) i
  rw [BitVec.getLsbD_xor, i64_getLsbD_eq_intTestBit a i hi,
    i64_getLsbD_eq_intTestBit c i hi, intTestBit_xor]

private theorem i64_shr_val {a r : I64} {s : U32} (hs : s.val < 64) (hrun : a >>> s = ok r) :
    r.val = a.val.fdiv ((2 : Int) ^ s.val) := by
  have hspec := IScalar.ShiftRight_spec (x := a) (y := s) (by simpa using hs)
  rw [hrun, WP.spec_ok] at hspec
  have hbv : r.bv = a.bv.sshiftRight s.val := hspec.2
  change r.bv.toInt = _
  rw [hbv, BitVec.toInt_sshiftRight, Int.fdiv_eq_ediv_of_nonneg _ (by positivity)]
  exact_mod_cast Int.shiftRight_eq_div_pow a.val s.val

private theorem i64_wrapping_shl_roundtrip {a lo1 : I64} {s : U32}
    (hs : s.val < 60) (hshl : lo1 = core.num.I64.wrapping_shl a s) (hshr : lo1 >>> s = ok a) :
    lo1.val = a.val * (2 : Int) ^ s.val := by
  have hrt : a.val = lo1.val.fdiv ((2 : Int) ^ s.val) := i64_shr_val (by omega) hshr
  have hmod : lo1.val % ((2 : Int) ^ s.val) = 0 := by
    have hbv : lo1.bv = a.bv <<< (s.val % 64) := by rw [hshl]; rfl
    have hsm : s.val % 64 = s.val := Nat.mod_eq_of_lt (by omega)
    rw [hsm] at hbv
    have hnat : lo1.bv.toNat % 2 ^ s.val = 0 := by
      rw [hbv, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
      have hdvd : 2 ^ s.val ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 (by omega)
      rw [Nat.mod_mod_of_dvd _ hdvd, Nat.mul_mod_left]
    have htoInt := BitVec.toInt_eq_toNat_cond lo1.bv
    have hdvdInt : ((2 : Int) ^ s.val) ∣ ((2 : Int) ^ 64) := by
      exact_mod_cast Nat.pow_dvd_pow 2 (by omega)
    have hpos : ((2 : Int) ^ s.val) ∣ (lo1.bv.toNat : Int) :=
      Int.dvd_of_emod_eq_zero (by exact_mod_cast hnat)
    change lo1.bv.toInt % (2 : Int) ^ s.val = 0
    rw [htoInt]
    split
    · exact Int.emod_eq_zero_of_dvd hpos
    · exact Int.emod_eq_zero_of_dvd (Int.dvd_sub hpos hdvdInt)
  have hfdiv : lo1.val.fdiv ((2 : Int) ^ s.val) = lo1.val / ((2 : Int) ^ s.val) :=
    Int.fdiv_eq_ediv_of_nonneg _ (by positivity)
  rw [hfdiv] at hrt
  rw [hrt]
  exact (Int.ediv_mul_cancel (Int.dvd_of_emod_eq_zero hmod)).symm

private theorem i64_neg_val {a r : I64} (hbound : -(2 ^ 62 : Int) ≤ a.val)
    (hrun : -. a = ok r) : r.val = -a.val := by
  have hne : a.val ≠ IScalar.min .I64 := by
    intro eq
    rw [IScalar.min_IScalarTy_I64_eq, I64.min_eq] at eq
    omega
  have hstep := IScalar.neg_step a hne
  change IScalar.neg a = ok r at hrun
  rw [hrun, WP.spec_ok] at hstep
  exact hstep

/-! ### 1. `mask_above` -/

theorem mask_above_spec {hi res : I64} (_hlo : 0 ≤ hi.val) (hhi : hi.val ≤ fixMax)
    (hrun : opt.facts.mask_above hi = ok res) :
    0 ≤ res.val ∧ hi.val ≤ res.val ∧ res.val ≤ fixMax ∧ ∃ k : Nat, res.val + 1 = (2 : Int) ^ k := by
  unfold opt.facts.mask_above opt.facts.mask_above_loop at hrun
  refine Extracted.loop_partial _
    (fun m => 0 ≤ m.val ∧ m.val ≤ fixMax ∧ ∃ k : Nat, m.val + 1 = (2 : Int) ^ k)
    (fun r => 0 ≤ r.val ∧ hi.val ≤ r.val ∧ r.val ≤ fixMax ∧ ∃ k : Nat, r.val + 1 = (2 : Int) ^ k)
    ?_ _ ⟨by decide, by decide, 0, by decide⟩ _ hrun
  rintro m ⟨hm0, hmMax, k, hk⟩
  constructor
  · intro out hstop
    simp only [opt.facts.mask_above_loop.body] at hstop
    split at hstop
    · simp [bind_eq_ok] at hstop
    · rename_i hge
      cases Result.ok_injective hstop
      change ¬ m.val < hi.val at hge
      exact ⟨hm0, Int.le_of_not_gt hge, hmMax, k, hk⟩
  · intro m' hstep
    simp only [opt.facts.mask_above_loop.body] at hstep
    split at hstep
    swap
    · cases Result.ok_injective hstep
    rename_i hlt
    change m.val < hi.val at hlt
    rw [bind_eq_ok] at hstep
    obtain ⟨sh, hsh, hstep⟩ := hstep
    simp only [lift, bind_ok] at hstep
    cases Result.ok_injective hstep
    have hk59 : k < 59 := by
      have hfix : fixMax = 2 ^ 59 - 1 := rfl
      by_contra hge
      have hpow : (2 : Int) ^ 59 ≤ (2 : Int) ^ k := by
        exact_mod_cast Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hge)
      omega
    have hshVal : sh.val = m.val * 2 := by
      have hspec := I64.ShiftLeft_IScalar_spec m 1#i32 (by decide) (by decide)
      rw [hsh, WP.spec_ok] at hspec
      have hbv : sh.bv = m.bv <<< 1 := hspec.2
      have hfix : fixMax = 2 ^ 59 - 1 := rfl
      have hmBound : m.val ≤ 2 ^ 59 - 1 := hfix ▸ hmMax
      have hcond := BitVec.toInt_eq_toNat_cond m.bv
      have hmVal : m.val = m.bv.toInt := rfl
      have hmlt : m.bv.toNat < 2 ^ 64 := m.bv.isLt
      have hnat : m.bv.toNat = m.val.toNat := by
        split at hcond <;> omega
      have hshNat : sh.bv.toNat = m.bv.toNat * 2 := by
        rw [hbv, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one]
        exact Nat.mod_eq_of_lt (show m.bv.toNat * 2 < 2 ^ 64 by omega)
      have hshCond : sh.bv.toInt =
          if 2 * sh.bv.toNat < 2 ^ 64 then (sh.bv.toNat : Int) else (sh.bv.toNat : Int) - ((2 ^ 64 : Nat) : Int) :=
        BitVec.toInt_eq_toNat_cond sh.bv
      have hshValEq : sh.val = sh.bv.toInt := rfl
      split at hshCond <;> omega
    have hm1Val : (sh ||| 1#i64).val = sh.val + 1 := by
      have hshFix : fixMin ≤ sh.val ∧ sh.val ≤ fixMax := by
        have hfix1 : fixMin = -(2 ^ 59 : Int) := rfl
        have hfix2 : fixMax = 2 ^ 59 - 1 := rfl
        have hpow : (2 : Int) ^ (k + 1) ≤ (2 : Int) ^ 59 := by
          exact_mod_cast Nat.pow_le_pow_right (by decide) (by omega)
        rw [Int.pow_succ] at hpow
        omega
      rw [i64_or_val hshFix (by decide)]
      obtain ⟨nm, hnm⟩ := Int.eq_ofNat_of_zero_le hm0
      have hshN : sh.val = ((2 * nm : Nat) : Int) := by omega
      rw [hshN]
      change (((2 * nm) ||| 1 : Nat) : Int) = ((2 * nm : Nat) : Int) + 1
      have hbit : (2 * nm) ||| 1 = 2 * nm + 1 := by
        have hd : ((2 * nm) ||| 1) / 2 = nm := by
          have := Nat.or_div_two_pow (a := 2 * nm) (b := 1) (n := 1)
          simp only [Nat.pow_one] at this
          rw [this, show (1 : Nat) / 2 = 0 by decide, Nat.or_zero]; omega
        have hm : ((2 * nm) ||| 1) % 2 = 1 := by
          have := Nat.or_mod_two_pow (a := 2 * nm) (b := 1) (n := 1)
          simp only [Nat.pow_one] at this
          rw [this]; simp
        omega
      omega
    have hpow59 : (2 : Int) ^ (k + 1) ≤ (2 : Int) ^ 59 := by
      exact_mod_cast Nat.pow_le_pow_right (by decide) (by omega)
    have hfix : fixMax = 2 ^ 59 - 1 := rfl
    refine ⟨by omega, ?_, k + 1, ?_⟩
    · rw [hm1Val, hshVal, hfix]; rw [Int.pow_succ] at hpow59; omega
    · rw [hm1Val, hshVal, Int.pow_succ]; omega

/-! ### 2. `bit_binary_fact` -/

private theorem bit_binary_one_side_wf {op : U8} {lo hi : I64} {out : witness.ValFact}
    (hf : FactWellFormed (.SmallInt lo hi))
    (hrun : (let (c, d) := (lo, hi)
      if op = 0#u8 then if c ≥ 0#i64 then ok (witness.ValFact.SmallInt 0#i64 d) else ok witness.ValFact.Any
      else ok witness.ValFact.Any) = ok out) :
    FactWellFormed out := by
  change (if op = 0#u8 then if lo ≥ 0#i64 then ok (witness.ValFact.SmallInt 0#i64 hi) else ok witness.ValFact.Any
    else ok witness.ValFact.Any) = ok out at hrun
  split at hrun
  · split at hrun
    · rename_i hge0
      cases Result.ok_injective hrun
      exact ⟨by decide, by change 0 ≤ lo.val at hge0; exact le_trans hge0 hf.2.1, hf.2.2⟩
    · cases Result.ok_injective hrun; trivial
  · cases Result.ok_injective hrun; trivial

theorem bit_binary_fact_well_formed {op : U8} {l r out : witness.ValFact}
    (hl : FactWellFormed l) (hr : FactWellFormed r)
    (hrun : opt.facts.bit_binary_fact op l r = ok out) :
    FactWellFormed out := by
  unfold opt.facts.bit_binary_fact at hrun
  cases l <;> cases r <;>
    simp only [FactsProofs.int_range_eq, bind_ok] at hrun
  all_goals try (cases Result.ok_injective hrun; trivial)
  all_goals try exact bit_binary_one_side_wf hr hrun
  all_goals try exact bit_binary_one_side_wf hl hrun
  case SmallInt.SmallInt a b c d =>
    change (if a = b then _ else _) = ok out at hrun
    have ha : fixMin ≤ a.val ∧ a.val ≤ fixMax := ⟨hl.1, hl.2.1.trans hl.2.2⟩
    have hc : fixMin ≤ c.val ∧ c.val ≤ fixMax := ⟨hr.1, hr.2.1.trans hr.2.2⟩
    have h0val : (0#i64 : I64).val = 0 := rfl
    have habOrd : a.val ≤ b.val := hl.2.1
    have hcdOrd : c.val ≤ d.val := hr.2.1
    have nonSingle : ∀ {h : (if op = 0#u8 then
        if a >= 0#i64 then
          if c >= 0#i64 then
            if b < d then ok (witness.ValFact.SmallInt 0#i64 b) else ok (witness.ValFact.SmallInt 0#i64 d)
          else if a >= 0#i64 then ok (witness.ValFact.SmallInt 0#i64 b)
          else if c >= 0#i64 then ok (witness.ValFact.SmallInt 0#i64 d) else opt.facts.FIX_RANGE
        else if a >= 0#i64 then ok (witness.ValFact.SmallInt 0#i64 b)
        else if c >= 0#i64 then ok (witness.ValFact.SmallInt 0#i64 d) else opt.facts.FIX_RANGE
      else if a >= 0#i64 then
        if c >= 0#i64 then do
          let max_hi ← if b > d then ok b else ok d
          let hi ← opt.facts.mask_above max_hi
          if op = 1#u8 then
            if a > c then ok (witness.ValFact.SmallInt a hi) else ok (witness.ValFact.SmallInt c hi)
          else ok (witness.ValFact.SmallInt 0#i64 hi)
        else opt.facts.FIX_RANGE
      else opt.facts.FIX_RANGE) = ok out}, FactWellFormed out := by
      intro h
      split at h
      · split at h
        · rename_i ha0
          change 0 ≤ a.val at ha0
          split at h
          · rename_i hc0
            change 0 ≤ c.val at hc0
            split at h
            · cases Result.ok_injective h
              exact ⟨by decide, by show (0#i64 : I64).val ≤ b.val; omega, hl.2.2⟩
            · cases Result.ok_injective h
              exact ⟨by decide, by show (0#i64 : I64).val ≤ d.val; omega, hr.2.2⟩
          · cases Result.ok_injective h
            exact ⟨by decide, by show (0#i64 : I64).val ≤ b.val; omega, hl.2.2⟩
        · split at h
          · rename_i hc0
            change 0 ≤ c.val at hc0
            cases Result.ok_injective h
            exact ⟨by decide, by show (0#i64 : I64).val ≤ d.val; omega, hr.2.2⟩
          · exact fix_range_well_formed h
      · split at h
        · rename_i ha0
          change 0 ≤ a.val at ha0
          split at h
          · rename_i hc0
            change 0 ≤ c.val at hc0
            rw [bind_eq_ok] at h; obtain ⟨max_hi, hmax, h⟩ := h
            rw [bind_eq_ok] at h; obtain ⟨hi, hhi, h⟩ := h
            have hmaxBounds : 0 ≤ max_hi.val ∧ max_hi.val ≤ fixMax ∧ a.val ≤ max_hi.val ∧ c.val ≤ max_hi.val := by
              split at hmax
              · rename_i hbd
                change d.val < b.val at hbd
                cases Result.ok_injective hmax
                exact ⟨by omega, hl.2.2, habOrd, by omega⟩
              · rename_i hbd
                change ¬ d.val < b.val at hbd
                cases Result.ok_injective hmax
                exact ⟨by omega, hr.2.2, by omega, hcdOrd⟩
            have hmask := mask_above_spec hmaxBounds.1 hmaxBounds.2.1 hhi
            split at h
            · split at h
              · cases Result.ok_injective h; exact ⟨hl.1, by omega, hmask.2.2.1⟩
              · cases Result.ok_injective h; exact ⟨hr.1, by omega, hmask.2.2.1⟩
            · cases Result.ok_injective h; exact ⟨by decide, by show (0#i64 : I64).val ≤ hi.val; omega, hmask.2.2.1⟩
          · exact fix_range_well_formed h
        · exact fix_range_well_formed h
    split at hrun
    · split at hrun
      · split at hrun
        · simp only [lift, bind_ok] at hrun; cases Result.ok_injective hrun
          have hval := i64_and_val ha hc
          have hfr := fix_range_land ha hc
          exact ⟨hval ▸ hfr.1, le_rfl, hval ▸ hfr.2⟩
        · split at hrun
          · simp only [lift, bind_ok] at hrun; cases Result.ok_injective hrun
            have hval := i64_or_val ha hc
            have hfr := fix_range_lor ha hc
            exact ⟨hval ▸ hfr.1, le_rfl, hval ▸ hfr.2⟩
          · simp only [lift, bind_ok] at hrun; cases Result.ok_injective hrun
            have hval := i64_xor_val ha hc
            have hfr := fix_range_xor ha hc
            exact ⟨hval ▸ hfr.1, le_rfl, hval ▸ hfr.2⟩
      · exact nonSingle (h := hrun)
    · exact nonSingle (h := hrun)

private theorem bit_binary_right_only_sound {op : U8} {lo hi : I64} {out : witness.ValFact} {x y : Int}
    (hgy : gamma (.SmallInt lo hi) (.int y))
    (hrun : (let (c, d) := (lo, hi)
      if op = 0#u8 then if c ≥ 0#i64 then ok (witness.ValFact.SmallInt 0#i64 d) else ok witness.ValFact.Any
      else ok witness.ValFact.Any) = ok out) :
    gamma out (.int (if op = 0#u8 then intLand x y else if op = 1#u8 then intLor x y else intXor x y)) := by
  change (if op = 0#u8 then if lo ≥ 0#i64 then ok (witness.ValFact.SmallInt 0#i64 hi) else ok witness.ValFact.Any
    else ok witness.ValFact.Any) = ok out at hrun
  split at hrun
  · rename_i hop0
    split at hrun
    · rename_i hge0
      cases Result.ok_injective hrun
      simp only [hop0, ↓reduceIte]
      have hxy := land_nonneg_le_right (x := x) (y := y) (by change 0 ≤ lo.val at hge0; exact le_trans hge0 hgy.1)
      exact ⟨hxy.1, hxy.2.trans hgy.2⟩
    · cases Result.ok_injective hrun; trivial
  · cases Result.ok_injective hrun; trivial

private theorem bit_binary_left_only_sound {op : U8} {lo hi : I64} {out : witness.ValFact} {x y : Int}
    (hgx : gamma (.SmallInt lo hi) (.int x))
    (hrun : (let (a, b) := (lo, hi)
      if op = 0#u8 then if a ≥ 0#i64 then ok (witness.ValFact.SmallInt 0#i64 b) else ok witness.ValFact.Any
      else ok witness.ValFact.Any) = ok out) :
    gamma out (.int (if op = 0#u8 then intLand x y else if op = 1#u8 then intLor x y else intXor x y)) := by
  change (if op = 0#u8 then if lo ≥ 0#i64 then ok (witness.ValFact.SmallInt 0#i64 hi) else ok witness.ValFact.Any
    else ok witness.ValFact.Any) = ok out at hrun
  split at hrun
  · rename_i hop0
    split at hrun
    · rename_i hge0
      cases Result.ok_injective hrun
      simp only [hop0, ↓reduceIte]
      have hxy := land_nonneg_le_left (x := x) (y := y) (by change 0 ≤ lo.val at hge0; exact le_trans hge0 hgx.1)
      exact ⟨hxy.1, hxy.2.trans hgx.2⟩
    · cases Result.ok_injective hrun; trivial
  · cases Result.ok_injective hrun; trivial

theorem bit_binary_fact_sound {op : U8} {l r out : witness.ValFact} {x y : Int}
    (hl : FactWellFormed l) (hr : FactWellFormed r)
    (hgx : gamma l (.int x)) (hgy : gamma r (.int y))
    (hrun : opt.facts.bit_binary_fact op l r = ok out) :
    gamma out (.int (if op = 0#u8 then intLand x y else if op = 1#u8 then intLor x y else intXor x y)) := by
  unfold opt.facts.bit_binary_fact at hrun
  cases l <;> cases r <;>
    simp only [FactsProofs.int_range_eq, bind_ok] at hrun
  all_goals try (cases Result.ok_injective hrun; trivial)
  all_goals try exact bit_binary_right_only_sound hgy hrun
  all_goals try exact bit_binary_left_only_sound hgx hrun
  case SmallInt.SmallInt a b c d =>
    change (if a = b then _ else _) = ok out at hrun
    have hxFix : fixMin ≤ x ∧ x ≤ fixMax := ⟨hl.1.trans hgx.1, hgx.2.trans hl.2.2⟩
    have hyFix : fixMin ≤ y ∧ y ≤ fixMax := ⟨hr.1.trans hgy.1, hgy.2.trans hr.2.2⟩
    have hgx1 : a.val ≤ x := hgx.1
    have hgx2 : x ≤ b.val := hgx.2
    have hgy1 : c.val ≤ y := hgy.1
    have hgy2 : y ≤ d.val := hgy.2
    have fixRangeGamma : ∀ {res : witness.ValFact} {v : Int},
        opt.facts.FIX_RANGE = ok res → fixMin ≤ v ∧ v ≤ fixMax → gamma res (.int v) := by
      intro res v hfr hv
      unfold opt.facts.FIX_RANGE at hfr
      rw [bind_eq_ok] at hfr; obtain ⟨lo, hlo, hfr⟩ := hfr
      rw [bind_eq_ok] at hfr; obtain ⟨hi, hhi, hfr⟩ := hfr
      cases Result.ok_injective hfr
      have hloV := (WP.spec_ok lo).mp (hlo ▸ FactsProofs.fix_min_spec)
      have hhiV := (WP.spec_ok hi).mp (hhi ▸ FactsProofs.fix_max_spec)
      change lo.val ≤ v ∧ v ≤ hi.val
      rw [hloV, hhiV]; exact hv
    have nonSingle : ∀ {h : (if op = 0#u8 then
        if a >= 0#i64 then
          if c >= 0#i64 then
            if b < d then ok (witness.ValFact.SmallInt 0#i64 b) else ok (witness.ValFact.SmallInt 0#i64 d)
          else if a >= 0#i64 then ok (witness.ValFact.SmallInt 0#i64 b)
          else if c >= 0#i64 then ok (witness.ValFact.SmallInt 0#i64 d) else opt.facts.FIX_RANGE
        else if a >= 0#i64 then ok (witness.ValFact.SmallInt 0#i64 b)
        else if c >= 0#i64 then ok (witness.ValFact.SmallInt 0#i64 d) else opt.facts.FIX_RANGE
      else if a >= 0#i64 then
        if c >= 0#i64 then do
          let max_hi ← if b > d then ok b else ok d
          let hi ← opt.facts.mask_above max_hi
          if op = 1#u8 then
            if a > c then ok (witness.ValFact.SmallInt a hi) else ok (witness.ValFact.SmallInt c hi)
          else ok (witness.ValFact.SmallInt 0#i64 hi)
        else opt.facts.FIX_RANGE
      else opt.facts.FIX_RANGE) = ok out},
        gamma out (.int (if op = 0#u8 then intLand x y else if op = 1#u8 then intLor x y else intXor x y)) := by
      intro h
      split at h
      · rename_i hop0
        simp only [hop0, ↓reduceIte]
        split at h
        · rename_i ha0
          have hx0 : 0 ≤ x := le_trans ha0 hgx1
          split at h
          · rename_i hc0
            have hy0 : 0 ≤ y := le_trans hc0 hgy1
            split at h
            · cases Result.ok_injective h
              have hxy := land_nonneg_le_left (y := y) hx0
              exact ⟨hxy.1, hxy.2.trans hgx2⟩
            · cases Result.ok_injective h
              have hxy := land_nonneg_le_right (x := x) hy0
              exact ⟨hxy.1, hxy.2.trans hgy2⟩
          · cases Result.ok_injective h
            have hxy := land_nonneg_le_left (y := y) hx0
            exact ⟨hxy.1, hxy.2.trans hgx2⟩
        · split at h
          · rename_i hc0
            have hy0 : 0 ≤ y := le_trans hc0 hgy1
            cases Result.ok_injective h
            have hxy := land_nonneg_le_right (x := x) hy0
            exact ⟨hxy.1, hxy.2.trans hgy2⟩
          · exact fixRangeGamma h (fix_range_land hxFix hyFix)
      · rename_i hop0
        simp only [hop0, ↓reduceIte]
        split at h
        · rename_i ha0
          have hx0 : 0 ≤ x := le_trans ha0 hgx1
          split at h
          · rename_i hc0
            have hy0 : 0 ≤ y := le_trans hc0 hgy1
            rw [bind_eq_ok] at h; obtain ⟨max_hi, hmax, h⟩ := h
            rw [bind_eq_ok] at h; obtain ⟨hi, hhi, h⟩ := h
            have hmaxBounds : 0 ≤ max_hi.val ∧ max_hi.val ≤ fixMax ∧ x ≤ max_hi.val ∧ y ≤ max_hi.val := by
              change 0 ≤ a.val at ha0; change 0 ≤ c.val at hc0
              split at hmax
              · rename_i hbd
                change d.val < b.val at hbd
                cases Result.ok_injective hmax
                exact ⟨by omega, hl.2.2, hgx2, by omega⟩
              · rename_i hbd
                change ¬ d.val < b.val at hbd
                cases Result.ok_injective hmax
                exact ⟨by omega, hr.2.2, by omega, hgy2⟩
            obtain ⟨_, hle, _, k, hk⟩ := mask_above_spec hmaxBounds.1 hmaxBounds.2.1 hhi
            have hxk : x < (2 : Int) ^ k := by omega
            have hyk : y < (2 : Int) ^ k := by omega
            split at h
            · rename_i hop1
              simp only [hop1, ↓reduceIte]
              have hlor := lor_nonneg_bounds hx0 hy0 hxk hyk
              split at h <;> cases Result.ok_injective h
              · exact ⟨hgx1.trans hlor.1, by omega⟩
              · exact ⟨hgy1.trans hlor.2.1, by omega⟩
            · rename_i hop1
              simp only [hop1, ↓reduceIte]
              cases Result.ok_injective h
              have hxor := xor_nonneg_bounds hx0 hy0 hxk hyk
              exact ⟨hxor.1, by omega⟩
          · split
            · exact fixRangeGamma h (fix_range_lor hxFix hyFix)
            · exact fixRangeGamma h (fix_range_xor hxFix hyFix)
        · split
          · exact fixRangeGamma h (fix_range_lor hxFix hyFix)
          · exact fixRangeGamma h (fix_range_xor hxFix hyFix)
    split at hrun
    · rename_i hab
      split at hrun
      · rename_i hcd
        have hxEq : x = a.val := by
          have : a.val = b.val := congrArg IScalar.val hab; omega
        have hyEq : y = c.val := by
          have : c.val = d.val := congrArg IScalar.val hcd; omega
        subst hxEq; subst hyEq
        split at hrun
        · rename_i hop0
          simp only [hop0, ↓reduceIte, lift, bind_ok] at hrun ⊢
          cases Result.ok_injective hrun
          change (a &&& c).val ≤ intLand a.val c.val ∧ intLand a.val c.val ≤ (a &&& c).val
          rw [i64_and_val hxFix hyFix]
          exact ⟨le_rfl, le_rfl⟩
        · rename_i hop0
          simp only [hop0, ↓reduceIte]
          split at hrun
          · rename_i hop1
            simp only [hop1, ↓reduceIte, lift, bind_ok] at hrun ⊢
            cases Result.ok_injective hrun
            change (a ||| c).val ≤ intLor a.val c.val ∧ intLor a.val c.val ≤ (a ||| c).val
            rw [i64_or_val hxFix hyFix]
            exact ⟨le_rfl, le_rfl⟩
          · rename_i hop1
            simp only [hop1, ↓reduceIte, lift, bind_ok] at hrun ⊢
            cases Result.ok_injective hrun
            change (a ^^^ c).val ≤ intXor a.val c.val ∧ intXor a.val c.val ≤ (a ^^^ c).val
            rw [i64_xor_val hxFix hyFix]
            exact ⟨le_rfl, le_rfl⟩
      · exact nonSingle (h := hrun)
    · exact nonSingle (h := hrun)

/-! ### 3. `bnot_fact` -/

private theorem bnot_scalar_step {a b lo hi : I64}
    (hlo : fixMin ≤ a.val) (hord : a.val ≤ b.val) (hhi : b.val ≤ fixMax)
    (hrun : (do
      let i ← -. b
      let i1 ← i - 1#i64
      let i2 ← -. a
      let i3 ← i2 - 1#i64
      ok (witness.ValFact.SmallInt i1 i3)) = ok (witness.ValFact.SmallInt lo hi)) :
    lo.val = -b.val - 1 ∧ hi.val = -a.val - 1 := by
  have hfix1 : fixMin = -(2 ^ 59 : Int) := rfl
  have hfix2 : fixMax = 2 ^ 59 - 1 := rfl
  rw [bind_eq_ok] at hrun; obtain ⟨i, hi1, hrun⟩ := hrun
  rw [bind_eq_ok] at hrun; obtain ⟨i1, hi2, hrun⟩ := hrun
  rw [bind_eq_ok] at hrun; obtain ⟨i2, hi3, hrun⟩ := hrun
  rw [bind_eq_ok] at hrun; obtain ⟨i3, hi4, hrun⟩ := hrun
  have hinj := witness.ValFact.SmallInt.inj (Result.ok_injective hrun)
  obtain ⟨rfl, rfl⟩ := hinj
  have hnegB := i64_neg_val (by omega) hi1
  have hsubB := IScalar.sub_spec (x := i) (y := 1#i64) (by scalar_tac) (by scalar_tac)
  rw [hi2, WP.spec_ok] at hsubB
  have hnegA := i64_neg_val (by omega) hi3
  have hsubA := IScalar.sub_spec (x := i2) (y := 1#i64) (by scalar_tac) (by scalar_tac)
  rw [hi4, WP.spec_ok] at hsubA
  have hi1V : i1.val = i.val - 1 := hsubB
  have hi3V : i3.val = i2.val - 1 := hsubA
  exact ⟨by omega, by omega⟩

theorem bnot_fact_well_formed {x out : witness.ValFact}
    (hx : FactWellFormed x) (hrun : opt.facts.bnot_fact x = ok out) :
    FactWellFormed out := by
  unfold opt.facts.bnot_fact at hrun
  cases x <;> simp only [FactsProofs.int_range_eq, bind_ok] at hrun
  all_goals try (cases Result.ok_injective hrun; trivial)
  case SmallInt a b =>
    change (do let i ← -. b; let i1 ← i - 1#i64; let i2 ← -. a; let i3 ← i2 - 1#i64; ok (witness.ValFact.SmallInt i1 i3)) = ok out at hrun
    rw [bind_eq_ok] at hrun; obtain ⟨i, hi1, hrun⟩ := hrun
    rw [bind_eq_ok] at hrun; obtain ⟨i1, hi2, hrun⟩ := hrun
    rw [bind_eq_ok] at hrun; obtain ⟨i2, hi3, hrun⟩ := hrun
    rw [bind_eq_ok] at hrun; obtain ⟨i3, hi4, hrun⟩ := hrun
    cases Result.ok_injective hrun
    have ⟨hx1, hx2, hx3⟩ := hx
    have ⟨hv1, hv2⟩ := bnot_scalar_step (lo := i1) (hi := i3) hx1 hx2 hx3
      (by simp only [hi1, hi2, hi3, hi4, bind_ok])
    have hfix1 : fixMin = -(2 ^ 59 : Int) := rfl
    have hfix2 : fixMax = 2 ^ 59 - 1 := rfl
    show fixMin ≤ i1.val ∧ i1.val ≤ i3.val ∧ i3.val ≤ fixMax
    omega

theorem bnot_fact_sound {x out : witness.ValFact} {v : Int}
    (hx : FactWellFormed x) (hgx : gamma x (.int v))
    (hrun : opt.facts.bnot_fact x = ok out) :
    gamma out (.int (intBnot v)) := by
  unfold opt.facts.bnot_fact at hrun
  cases x <;> simp only [FactsProofs.int_range_eq, bind_ok] at hrun
  all_goals try (cases Result.ok_injective hrun; trivial)
  case SmallInt a b =>
    change (do let i ← -. b; let i1 ← i - 1#i64; let i2 ← -. a; let i3 ← i2 - 1#i64; ok (witness.ValFact.SmallInt i1 i3)) = ok out at hrun
    rw [bind_eq_ok] at hrun; obtain ⟨i, hi1, hrun⟩ := hrun
    rw [bind_eq_ok] at hrun; obtain ⟨i1, hi2, hrun⟩ := hrun
    rw [bind_eq_ok] at hrun; obtain ⟨i2, hi3, hrun⟩ := hrun
    rw [bind_eq_ok] at hrun; obtain ⟨i3, hi4, hrun⟩ := hrun
    cases Result.ok_injective hrun
    have ⟨hx1, hx2, hx3⟩ := hx
    have ⟨hg1, hg2⟩ := hgx
    have ⟨hv1, hv2⟩ := bnot_scalar_step (lo := i1) (hi := i3) hx1 hx2 hx3
      (by simp only [hi1, hi2, hi3, hi4, bind_ok])
    change i1.val ≤ -v - 1 ∧ -v - 1 ≤ i3.val
    omega

/-! ### 4. `shift_fact` -/

private theorem int_fdiv_le_fdiv {a b c : Int} (hc : 0 < c) (hab : a ≤ b) :
    a.fdiv c ≤ b.fdiv c := by
  rw [Int.fdiv_eq_ediv_of_nonneg _ hc.le, Int.fdiv_eq_ediv_of_nonneg _ hc.le]
  exact Int.ediv_le_ediv hc hab

private theorem fdiv_pow_in_fixRange {x : Int} {n : Nat}
    (hx : fixMin ≤ x ∧ x ≤ fixMax) :
    fixMin ≤ x.fdiv ((2 : Int) ^ n) ∧ x.fdiv ((2 : Int) ^ n) ≤ fixMax := by
  have hpos : (0 : Int) < (2 : Int) ^ n := by positivity
  have hge1 : (1 : Int) ≤ (2 : Int) ^ n := by omega
  have hfix1 : fixMin = -(2 ^ 59 : Int) := rfl
  have hfix2 : fixMax = 2 ^ 59 - 1 := rfl
  rw [Int.fdiv_eq_ediv_of_nonneg _ (by positivity)]
  have hlo : fixMin * (2 : Int) ^ n ≤ x := by
    have : fixMin ≤ 0 := by rw [hfix1]; omega
    nlinarith
  have hhi : x < (fixMax + 1) * (2 : Int) ^ n := by
    have : (0 : Int) < fixMax + 1 := by rw [hfix2]; omega
    nlinarith
  have hq1 := (Int.le_ediv_iff_mul_le hpos).mpr hlo
  have hq2 := (Int.ediv_lt_iff_lt_mul hpos).mpr hhi
  omega

private theorem fdiv_pow_ge60 {x : Int} {n : Nat}
    (hn : 60 ≤ n) (hx : fixMin ≤ x ∧ x ≤ fixMax) :
    x.fdiv ((2 : Int) ^ n) = if x < 0 then -1 else 0 := by
  have hpow : (2 : Int) ^ 60 ≤ (2 : Int) ^ n := by
    exact_mod_cast Nat.pow_le_pow_right (by decide) hn
  have hpos : (0 : Int) < (2 : Int) ^ n := by positivity
  have hfix1 : fixMin = -(2 ^ 59 : Int) := rfl
  have hfix2 : fixMax = 2 ^ 59 - 1 := rfl
  rw [Int.fdiv_eq_ediv_of_nonneg _ (by positivity)]
  split
  · rename_i hneg
    have h1 : (-1 : Int) * (2 : Int) ^ n ≤ x := by rw [hfix1] at hx; omega
    have h2 : x < 0 * (2 : Int) ^ n := by omega
    have hq1 := (Int.le_ediv_iff_mul_le hpos).mpr h1
    have hq2 := (Int.ediv_lt_iff_lt_mul hpos).mpr h2
    omega
  · rename_i hnonneg
    have h1 : (0 : Int) * (2 : Int) ^ n ≤ x := by omega
    have h2 : x < 1 * (2 : Int) ^ n := by rw [hfix2] at hx; omega
    have hq1 := (Int.le_ediv_iff_mul_le hpos).mpr h1
    have hq2 := (Int.ediv_lt_iff_lt_mul hpos).mpr h2
    omega

theorem shift_fact_well_formed {x k out : witness.ValFact} {isLeft : Bool}
    (hx : FactWellFormed x) (hk : FactWellFormed k)
    (hrun : opt.facts.shift_fact x k isLeft = ok out) :
    FactWellFormed out := by
  unfold opt.facts.shift_fact at hrun
  cases x <;> simp only [FactsProofs.int_range_eq, bind_ok] at hrun
  all_goals try (cases Result.ok_injective hrun; trivial)
  case SmallInt a b =>
    cases k <;> simp only [] at hrun
    all_goals try (cases Result.ok_injective hrun; trivial)
    case SmallInt lo hi =>
      have ⟨haMin, hab, hbMax⟩ := hx
      have ⟨hloMin, hlohiLe, hhiMax⟩ := hk
      change (if lo = hi then _ else ok witness.ValFact.Any) = ok out at hrun
      split at hrun
      swap
      · cases Result.ok_injective hrun; trivial
      rw [bind_eq_ok] at hrun; obtain ⟨sh, hsh, hrun⟩ := hrun
      split at hrun
      · cases Result.ok_injective hrun; exact hx
      split at hrun
      · rename_i hshNeg
        rw [bind_eq_ok] at hrun; obtain ⟨r1, hr1, hrun⟩ := hrun
        have hshBounds : -(2 ^ 59 : Int) ≤ sh.val ∧ sh.val ≤ 2 ^ 59 := by
          have hfix1 : fixMin = -(2 ^ 59 : Int) := rfl
          have hfix2 : fixMax = 2 ^ 59 - 1 := rfl
          cases isLeft
          · simp only [Bool.false_eq_true, ↓reduceIte] at hsh
            have hneg := i64_neg_val (by omega) hsh; omega
          · simp only [↓reduceIte] at hsh
            cases Result.ok_injective hsh; omega
        have hr1Val : r1.val = -sh.val := i64_neg_val (by omega) hr1
        split at hrun
        · rw [bind_eq_ok] at hrun; obtain ⟨lo1, hlo1, hrun⟩ := hrun
          have hlo1Range : lo1.val = -1 ∨ lo1.val = 0 := by
            split at hlo1 <;> cases Result.ok_injective hlo1 <;> simp
          split at hrun
          · rename_i hbNeg
            cases Result.ok_injective hrun
            have haNeg : a < 0#i64 := by change a.val < 0; change b.val < 0 at hbNeg; omega
            rw [ite_eq_left haNeg] at hlo1; cases Result.ok_injective hlo1
            show fixMin ≤ (-1 : Int) ∧ (-1 : Int) ≤ -1 ∧ (-1 : Int) ≤ fixMax; decide
          · cases Result.ok_injective hrun
            show fixMin ≤ lo1.val ∧ lo1.val ≤ 0 ∧ (0 : Int) ≤ fixMax
            rcases hlo1Range with h1 | h1 <;> rw [h1] <;> decide
        · rename_i hr1Lt
          simp only [lift, bind_ok] at hrun
          rw [bind_eq_ok] at hrun; obtain ⟨ia, hia, hrun⟩ := hrun
          rw [bind_eq_ok] at hrun; obtain ⟨ib, hib, hrun⟩ := hrun
          cases Result.ok_injective hrun
          change sh.val < 0 at hshNeg
          change ¬ r1.val ≥ 60 at hr1Lt
          have hsVal : (IScalar.hcast .U32 r1 : U32).val = r1.val.toNat := by
            rw [IScalar.hcast_val_eq, UScalarTy.U32_numBits_eq, Int.emod_eq_of_lt (by omega) (by omega)]
          have hiaV := i64_shr_val (by omega) hia
          have hibV := i64_shr_val (by omega) hib
          have haF := fdiv_pow_in_fixRange (n := (IScalar.hcast .U32 r1 : U32).val) ⟨haMin, hab.trans hbMax⟩
          have hbF := fdiv_pow_in_fixRange (n := (IScalar.hcast .U32 r1 : U32).val) ⟨haMin.trans hab, hbMax⟩
          have hord : ia.val ≤ ib.val := by
            rw [hiaV, hibV]
            exact int_fdiv_le_fdiv (by positivity) hab
          exact ⟨hiaV ▸ haF.1, hord, hibV ▸ hbF.2⟩
      · have leftTail : ∀ {h : (if sh >= 60#i64 then ok witness.ValFact.Any else do
            let s ← lift (IScalar.hcast .U32 sh)
            let lo1 ← lift (core.num.I64.wrapping_shl a s)
            let hi1 ← lift (core.num.I64.wrapping_shl b s)
            let i ← lo1 >>> s
            if i = a then
              let i1 ← hi1 >>> s
              if i1 = b then
                let o2 ← opt.facts.small lo1 hi1
                match o2 with | none => ok witness.ValFact.Any | some f => ok f
              else ok witness.ValFact.Any
            else ok witness.ValFact.Any) = ok out}, FactWellFormed out := by
          intro h
          split at h
          · cases Result.ok_injective h; trivial
          · simp only [lift, bind_ok] at h
            rw [bind_eq_ok] at h; obtain ⟨i, _, h⟩ := h
            split at h
            · rw [bind_eq_ok] at h; obtain ⟨i1, _, h⟩ := h
              split at h
              · rw [bind_eq_ok] at h; obtain ⟨o2, ho2, h⟩ := h
                cases o2 with
                | none => cases Result.ok_injective h; trivial
                | some f => cases Result.ok_injective h; exact produced_small_well_formed ho2
              · cases Result.ok_injective h; trivial
            · cases Result.ok_injective h; trivial
        split at hrun
        · split at hrun
          · cases Result.ok_injective hrun
            show fixMin ≤ (0 : Int) ∧ (0 : Int) ≤ 0 ∧ (0 : Int) ≤ fixMax; decide
          · exact leftTail (h := hrun)
        · exact leftTail (h := hrun)

theorem shift_fact_sound {x k out : witness.ValFact} {isLeft : Bool} {vx vk : Int}
    (hx : FactWellFormed x) (hk : FactWellFormed k)
    (hgx : gamma x (.int vx)) (hgk : gamma k (.int vk))
    (hrun : opt.facts.shift_fact x k isLeft = ok out) :
    gamma out (.int (erlangShiftLeft vx (if isLeft then vk else -vk))) := by
  unfold opt.facts.shift_fact at hrun
  cases x <;> simp only [FactsProofs.int_range_eq, bind_ok] at hrun
  all_goals try (cases Result.ok_injective hrun; trivial)
  case SmallInt a b =>
    cases k <;> simp only [] at hrun
    all_goals try (cases Result.ok_injective hrun; trivial)
    case SmallInt lo hi =>
      have ⟨haMin, hab, hbMax⟩ := hx
      have ⟨hloMin, hlohiLe, hhiMax⟩ := hk
      have ⟨hgx1, hgx2⟩ := hgx
      have ⟨hgk1, hgk2⟩ := hgk
      change (if lo = hi then _ else ok witness.ValFact.Any) = ok out at hrun
      split at hrun
      swap
      · cases Result.ok_injective hrun; trivial
      rename_i hlohi
      have hvkEq : vk = lo.val := by
        have : lo.val = hi.val := congrArg IScalar.val hlohi; omega
      subst hvkEq
      rw [bind_eq_ok] at hrun; obtain ⟨sh, hsh, hrun⟩ := hrun
      have hshEq : sh.val = if isLeft then lo.val else -lo.val := by
        have hfix1 : fixMin = -(2 ^ 59 : Int) := rfl
        have hfix2 : fixMax = 2 ^ 59 - 1 := rfl
        cases isLeft
        · simp only [Bool.false_eq_true, ↓reduceIte] at hsh ⊢
          exact i64_neg_val (by omega) hsh
        · simp only [↓reduceIte] at hsh ⊢
          cases Result.ok_injective hsh; rfl
      rw [← hshEq]
      split at hrun
      · rename_i hsh0
        cases Result.ok_injective hrun
        have h0 : sh.val = 0 := congrArg IScalar.val hsh0
        simpa [erlangShiftLeft, h0] using hgx
      rename_i hshNe0
      have hshValNe0 : sh.val ≠ 0 := fun h => hshNe0 (IScalar.eq_of_val_eq h)
      split at hrun
      · rename_i hshNeg
        change sh.val < 0 at hshNeg
        rw [bind_eq_ok] at hrun; obtain ⟨r1, hr1, hrun⟩ := hrun
        have hshBounds : -(2 ^ 59 : Int) ≤ sh.val ∧ sh.val ≤ 2 ^ 59 := by
          have hfix1 : fixMin = -(2 ^ 59 : Int) := rfl
          have hfix2 : fixMax = 2 ^ 59 - 1 := rfl
          cases isLeft <;> simp only [Bool.false_eq_true, ↓reduceIte] at hshEq <;> omega
        have hr1Val : r1.val = -sh.val := i64_neg_val (by omega) hr1
        have herl : erlangShiftLeft vx sh.val = vx.fdiv ((2 : Int) ^ r1.val.toNat) := by
          simp only [erlangShiftLeft, show ¬ (0 : Int) ≤ sh.val by omega, ↓reduceIte, hr1Val]
        rw [herl]
        split at hrun
        · rename_i hr1Ge
          change r1.val ≥ 60 at hr1Ge
          rw [bind_eq_ok] at hrun; obtain ⟨lo1, hlo1, hrun⟩ := hrun
          have hvxFix : fixMin ≤ vx ∧ vx ≤ fixMax := ⟨haMin.trans hgx1, hgx2.trans hbMax⟩
          have hf := fdiv_pow_ge60 (n := r1.val.toNat) (by omega) hvxFix
          rw [hf]
          split at hrun
          · rename_i hbNeg
            cases Result.ok_injective hrun
            have haNeg : a < 0#i64 := by change a.val < 0; change b.val < 0 at hbNeg; omega
            rw [ite_eq_left haNeg] at hlo1; cases Result.ok_injective hlo1
            have hvxNeg : vx < 0 := by change b.val < 0 at hbNeg; omega
            simp only [hvxNeg, ↓reduceIte]
            show (-1 : Int) ≤ -1 ∧ (-1 : Int) ≤ -1; decide
          · rename_i hbNonneg
            cases Result.ok_injective hrun
            split
            · rename_i hvxNeg
              have haNeg : a < 0#i64 := by change a.val < 0; omega
              rw [ite_eq_left haNeg] at hlo1; cases Result.ok_injective hlo1
              show (-1 : Int) ≤ -1 ∧ (-1 : Int) ≤ 0; decide
            · split at hlo1 <;> cases Result.ok_injective hlo1 <;>
                (show (_ : Int) ≤ 0 ∧ (0 : Int) ≤ 0; decide)
        · rename_i hr1Lt
          change ¬ r1.val ≥ 60 at hr1Lt
          simp only [lift, bind_ok] at hrun
          rw [bind_eq_ok] at hrun; obtain ⟨ia, hia, hrun⟩ := hrun
          rw [bind_eq_ok] at hrun; obtain ⟨ib, hib, hrun⟩ := hrun
          cases Result.ok_injective hrun
          have hsVal : (IScalar.hcast .U32 r1 : U32).val = r1.val.toNat := by
            rw [IScalar.hcast_val_eq, UScalarTy.U32_numBits_eq, Int.emod_eq_of_lt (by omega) (by omega)]
          have hiaV := i64_shr_val (by omega) hia
          have hibV := i64_shr_val (by omega) hib
          rw [hsVal] at hiaV hibV
          change ia.val ≤ vx.fdiv ((2 : Int) ^ r1.val.toNat) ∧
            vx.fdiv ((2 : Int) ^ r1.val.toNat) ≤ ib.val
          rw [hiaV, hibV]
          exact ⟨int_fdiv_le_fdiv (by positivity) hgx1, int_fdiv_le_fdiv (by positivity) hgx2⟩
      · rename_i hshNotNeg
        change ¬ sh.val < 0 at hshNotNeg
        have hshPos : 0 < sh.val := by omega
        have herl : erlangShiftLeft vx sh.val = vx * (2 : Int) ^ sh.val.toNat := by
          simp [erlangShiftLeft, show 0 ≤ sh.val by omega]
        rw [herl]
        have leftTail : ∀ {h : (if sh >= 60#i64 then ok witness.ValFact.Any else do
            let s ← lift (IScalar.hcast .U32 sh)
            let lo1 ← lift (core.num.I64.wrapping_shl a s)
            let hi1 ← lift (core.num.I64.wrapping_shl b s)
            let i ← lo1 >>> s
            if i = a then
              let i1 ← hi1 >>> s
              if i1 = b then
                let o2 ← opt.facts.small lo1 hi1
                match o2 with | none => ok witness.ValFact.Any | some f => ok f
              else ok witness.ValFact.Any
            else ok witness.ValFact.Any) = ok out},
            gamma out (.int (vx * (2 : Int) ^ sh.val.toNat)) := by
          intro h
          split at h
          · cases Result.ok_injective h; trivial
          · rename_i hshLt
            change ¬ sh.val ≥ 60 at hshLt
            simp only [lift, bind_ok] at h
            have hsVal : (IScalar.hcast .U32 sh : U32).val = sh.val.toNat := by
              rw [IScalar.hcast_val_eq, UScalarTy.U32_numBits_eq, Int.emod_eq_of_lt (by omega) (by omega)]
            rw [bind_eq_ok] at h; obtain ⟨i, hiShr, h⟩ := h
            split at h
            swap
            · cases Result.ok_injective h; trivial
            rename_i hiaEq
            rw [bind_eq_ok] at h; obtain ⟨i1, hi1Shr, h⟩ := h
            split at h
            swap
            · cases Result.ok_injective h; trivial
            rename_i hibEq
            rw [bind_eq_ok] at h; obtain ⟨o2, ho2, h⟩ := h
            cases o2 with
            | none => cases Result.ok_injective h; trivial
            | some f =>
              cases Result.ok_injective h
              have hspec := FactsProofs.small_spec
                (core.num.I64.wrapping_shl a (IScalar.hcast .U32 sh))
                (core.num.I64.wrapping_shl b (IScalar.hcast .U32 sh))
              rw [ho2, WP.spec_ok] at hspec
              obtain ⟨rfl, _⟩ := hspec out rfl
              have hloEq := i64_wrapping_shl_roundtrip (by omega) rfl (hiaEq ▸ hiShr)
              have hhiEq := i64_wrapping_shl_roundtrip (by omega) rfl (hibEq ▸ hi1Shr)
              rw [hsVal] at hloEq hhiEq
              change (core.num.I64.wrapping_shl a (IScalar.hcast .U32 sh)).val ≤ vx * (2 : Int) ^ sh.val.toNat ∧
                vx * (2 : Int) ^ sh.val.toNat ≤ (core.num.I64.wrapping_shl b (IScalar.hcast .U32 sh)).val
              rw [hloEq, hhiEq]
              have hpowPos : (0 : Int) ≤ (2 : Int) ^ sh.val.toNat := by positivity
              exact ⟨Int.mul_le_mul_of_nonneg_right hgx1 hpowPos,
                Int.mul_le_mul_of_nonneg_right hgx2 hpowPos⟩
        split at hrun
        · rename_i ha0
          split at hrun
          · rename_i hb0
            cases Result.ok_injective hrun
            have hvx0 : vx = 0 := by
              have h1 : a.val = 0 := congrArg IScalar.val ha0
              have h2 : b.val = 0 := congrArg IScalar.val hb0
              omega
            subst hvx0
            simp only [Int.zero_mul]
            show (0 : Int) ≤ 0 ∧ (0 : Int) ≤ 0; decide
          · exact leftTail (h := hrun)
        · exact leftTail (h := hrun)

end BeamcProofs.Opt.FullPassSound.Fold
