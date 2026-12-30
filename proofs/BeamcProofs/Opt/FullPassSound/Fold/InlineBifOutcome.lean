import BeamcProofs.Opt.FullPassSound.Fold.BitwiseFacts
import BeamcProofs.Spec.PureBif

/-! # Inline BIF outcomes

`inlineBifOutcome` is the reference outcome of every inline BIF (`ssa::InlineBif`) on its
argument list, success and error alike, as in OTP 29.1.2: the value it returns, or the exception
it raises. One function covers every intrinsic; the oracle contract `BuiltinReturns` asks the
runtime to agree with it.

Evidence: `scripts/specfuzz/inlinebif.sh` evaluates `inlineBifOutcome` on every OTP 29.1.2
answer of these BIFs in `SpecFuzz/corpus/bif_answers.txt` plus generated success and error edge
cases (`SpecFuzz/README.md`, "Inline-BIF outcomes") and compares each result with OTP's byte for
byte, failing on any mismatch, missing or unevaluated result. The values and exception classes
also follow OTP's source, cited below per case. Agreement outside those cases stays a trusted
clause.

- Every integer result goes through `intOutcome`: an integer term is returned, a larger one raises
  `system_limit`. That is the bignum size rule of `Spec.intFits`, shared with `+ - *`.
- `tuple_size`, `byte_size` and `bit_size` measure an object in memory, which is a fixnum
  (`sizeOutcome`).
- The exception of a wrong operand is OTP's: `badarith` for `div rem band bor bxor bnot bsl bsr`
  (`erl_arith.c`), `badarg` for `element tuple_size hd tl byte_size bit_size trunc` and for a
  non-number given to `math:sqrt`, `badarith` for a `math:sqrt` whose result is not a float
  (`erl_math.c` `math_call_1`).
- `bsl` / `bsr` are evaluated by `shiftOutcome`, which never forms `2 ^ |k|` for a shift past the
  size limit or past the operand's bit length (OTP gives `system_limit`, 0 or -1 there,
  `erl_arith.c` `erts_shift`); `shiftOutcome_eq` proves it equal to `erlangShiftLeft`.
-/

namespace BeamcProofs.Opt.FullPassSound.Fold

open BeamcCore.Opt
open Spec (FullVal BifOutcome fixMax intFits bigArityMax atomBadarg atomBadarith atomSystemLimit
  numberDouble)

export Spec (bifError intOutcome sizeOutcome shiftOutcome intBinOutcome elementOutcome
  tupleSizeOutcome hdOutcome tlOutcome byteSizeOutcome bitSizeOutcome sqrtOfDouble sqrtOutcome
  truncOutcome bnotOutcome inlineBifOutcome)

/-! ### `shiftOutcome` is `erlangShiftLeft` -/

private theorem intFits_small {n : Int} (small : n.natAbs ≤ 1) : intFits n = true :=
  Spec.intFits_of_lt (by omega)

private theorem intOutcome_small {n : Int} (small : n.natAbs ≤ 1) :
    intOutcome n = .returned (.int n) := by
  simp only [intOutcome, intFits_small small, ite_true]

private theorem fdiv_pow_of_lt {x : Int} {j : Nat} (small : x.natAbs < 2 ^ j) :
    x.fdiv ((2 : Int) ^ j) = if x < 0 then -1 else 0 := by
  have pos : (0 : Int) < (2 : Int) ^ j := Int.pow_pos (by decide)
  rw [Int.fdiv_eq_ediv_of_nonneg _ (Int.le_of_lt pos)]
  have bound : (x.natAbs : Int) < (2 : Int) ^ j := by exact_mod_cast small
  split
  · exact Int.ediv_eq_neg_one_of_neg_of_le (by omega) (by omega)
  · exact Int.ediv_eq_zero_of_lt (by omega) (by omega)

/-- The computable shift agrees with the definition the optimizer proof uses. -/
theorem shiftOutcome_eq (x k : Int) : shiftOutcome x k = intOutcome (erlangShiftLeft x k) := by
  unfold shiftOutcome erlangShiftLeft
  by_cases zero : x = 0
  · subst zero
    rw [if_pos rfl, intOutcome_small (by simp)]
    split <;> simp
  rw [if_neg zero]
  by_cases nonneg : 0 ≤ k
  · rw [if_pos nonneg, if_pos nonneg]
    split
    · rename_i large
      have big : 2 ^ (64 * bigArityMax) ≤ (x * (2 : Int) ^ k.toNat).natAbs := by
        rw [Int.natAbs_mul, Int.natAbs_pow]
        have one : 1 ≤ x.natAbs := by omega
        calc 2 ^ (64 * bigArityMax) ≤ 2 ^ k.toNat := Nat.pow_le_pow_right (by decide) large
          _ = 1 * 2 ^ k.toNat := (Nat.one_mul _).symm
          _ ≤ x.natAbs * (2 : Int).natAbs ^ k.toNat := Nat.mul_le_mul one (by simp)
      have nofit : intFits (x * (2 : Int) ^ k.toNat) = false := by
        cases h : intFits (x * (2 : Int) ^ k.toNat) with
        | false => rfl
        | true => exact absurd ((Spec.intFits_iff _).mp h) (Nat.not_lt.mpr big)
      simp only [intOutcome, nofit]
      rfl
    · rw [Int.natCast_pow]
      rfl
  · rw [if_neg nonneg, if_neg nonneg]
    split
    · rename_i short
      have small : x.natAbs < 2 ^ (-k).toNat :=
        (Nat.log2_lt (Int.natAbs_ne_zero.mpr zero)).mp short
      rw [fdiv_pow_of_lt small, intOutcome_small (by split <;> simp)]
    · rw [Int.natCast_pow]
      rfl

/-! ### Successful outcomes satisfy `BifCallResult` -/

theorem intOutcome_returned {n : Int} {value : FullVal} (h : intOutcome n = .returned value) :
    value = .int n := by
  unfold intOutcome at h
  split at h
  · exact (BifOutcome.returned.inj h).symm
  · cases h

theorem intOutcome_of_fits {n : Int} (fits : intFits n = true) :
    intOutcome n = .returned (.int n) := by
  simp only [intOutcome, fits, ite_true]

theorem sizeOutcome_returned {n : Nat} {value : FullVal} (h : sizeOutcome n = .returned value) :
    value = .int n ∧ 0 ≤ (n : Int) ∧ (n : Int) ≤ fixMax := by
  unfold sizeOutcome at h
  split at h
  · rename_i bound
    exact ⟨intOutcome_returned h, Int.natCast_nonneg n, bound⟩
  · cases h

theorem intBinOutcome_returned {f : Int → Int → BifOutcome} {arguments : List FullVal}
    {value : FullVal} (h : intBinOutcome f arguments = .returned value) :
    ∃ x y : Int, arguments = [.int x, .int y] ∧ f x y = .returned value := by
  unfold intBinOutcome at h
  split at h
  · exact ⟨_, _, rfl, h⟩
  · cases h

/-- A returned value of the reference outcome is one the optimizer's fact transfer allows. -/
theorem inlineBifOutcome_result {intrinsic : ssa.InlineBif} {arguments : List FullVal}
    {value : FullVal} (h : inlineBifOutcome intrinsic arguments = .returned value) :
    BifCallResult intrinsic arguments value := by
  cases intrinsic with
  | TupleSize =>
    simp only [inlineBifOutcome, tupleSizeOutcome] at h
    split at h
    · obtain ⟨rfl, lo, hi⟩ := sizeOutcome_returned h
      exact ⟨_, rfl, lo, hi⟩
    · cases h
  | ByteSize =>
    simp only [inlineBifOutcome, byteSizeOutcome] at h
    split at h
    · obtain ⟨rfl, lo, hi⟩ := sizeOutcome_returned h
      exact ⟨_, rfl, lo, hi⟩
    · cases h
  | BitSize =>
    simp only [inlineBifOutcome, bitSizeOutcome] at h
    split at h
    · obtain ⟨rfl, lo, hi⟩ := sizeOutcome_returned h
      exact ⟨_, rfl, lo, hi⟩
    · cases h
  | MathSqrt =>
    simp only [inlineBifOutcome, sqrtOutcome] at h
    split at h
    · split at h
      · unfold sqrtOfDouble at h
        split at h
        · exact ⟨_, (BifOutcome.returned.inj h).symm⟩
        · cases h
      · cases h
      · cases h
    · cases h
  | Rem =>
    simp only [inlineBifOutcome] at h
    obtain ⟨x, y, rfl, ran⟩ := intBinOutcome_returned h
    split at ran
    · cases ran
    · exact ⟨x, y, rfl, ‹_›, intOutcome_returned ran⟩
  | Div =>
    simp only [inlineBifOutcome] at h
    obtain ⟨x, y, rfl, ran⟩ := intBinOutcome_returned h
    split at ran
    · cases ran
    · exact ⟨x, y, rfl, ‹_›, intOutcome_returned ran⟩
  | Band | Bor | Bxor =>
    simp only [inlineBifOutcome] at h
    obtain ⟨x, y, rfl, ran⟩ := intBinOutcome_returned h
    exact ⟨x, y, rfl, intOutcome_returned ran⟩
  | Bsl | Bsr =>
    simp only [inlineBifOutcome] at h
    obtain ⟨x, k, rfl, ran⟩ := intBinOutcome_returned h
    rw [shiftOutcome_eq] at ran
    exact ⟨x, k, rfl, intOutcome_returned ran⟩
  | Bnot =>
    simp only [inlineBifOutcome, bnotOutcome] at h
    split at h
    · exact ⟨_, rfl, intOutcome_returned h⟩
    · cases h
  | Element | Hd | Tl | Trunc => trivial

end BeamcProofs.Opt.FullPassSound.Fold
