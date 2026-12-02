import BeamcProofs.Opt.FullPassSound.Fold.ArithmeticTransfer
import BeamcProofs.Opt.FullPassSound.Fold.FactRanges

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok)
open FactsProofs (gamma)
open Spec (fixMin fixMax)

private theorem quotient_nonnegative_denominator_antitone {a lo hi : Int}
    (nonnegative : 0 ≤ a) (positive : 0 < lo) (ordered : lo ≤ hi) :
    a / hi ≤ a / lo := by
  have hiPositive := positive.trans_le ordered
  have quotient := Int.ediv_nonneg nonnegative hiPositive.le
  have bound := Int.ediv_mul_le a (b := hi) (Int.ne_of_gt hiPositive)
  have smaller : a / hi * lo ≤ a / hi * hi := Int.mul_le_mul_of_nonneg_left ordered quotient
  have threshold : (a / hi * lo) / lo ≤ a / lo :=
    Int.ediv_le_ediv positive (smaller.trans bound)
  rwa [Int.mul_ediv_cancel _ (Int.ne_of_gt positive)] at threshold

private theorem quotient_in_ordered_bounds {a b c d x y : Int}
    (nonnegative : 0 ≤ a) (positive : 0 < c)
    (left : a ≤ x ∧ x ≤ b) (right : c ≤ y ∧ y ≤ d) :
    a.tdiv d ≤ x.tdiv y ∧ x.tdiv y ≤ b.tdiv c := by
  have xNonnegative := nonnegative.trans left.1
  have bNonnegative := xNonnegative.trans left.2
  have yPositive := positive.trans_le right.1
  rw [Int.tdiv_eq_ediv_of_nonneg nonnegative, Int.tdiv_eq_ediv_of_nonneg xNonnegative,
    Int.tdiv_eq_ediv_of_nonneg bNonnegative]
  exact ⟨(quotient_nonnegative_denominator_antitone nonnegative yPositive right.2).trans
      (Int.ediv_le_ediv yPositive left.1),
    (Int.ediv_le_ediv yPositive left.2).trans
      (quotient_nonnegative_denominator_antitone bNonnegative positive right.1)⟩

private theorem scalar_division_value {a b quotient : I64} (positive : 0 < b.val)
    (ran : a / b = ok quotient) : quotient.val = a.val.tdiv b.val := by
  obtain ⟨actual, divided, value⟩ := IScalar.div_spec (x := a) (y := b)
    (Int.ne_of_gt positive) (by omega)
  rw [ran] at divided
  exact Result.ok_injective divided ▸ value

private theorem absolute_cast (value : I64) :
    (if value < 0#i64 then core.num.U64.wrapping_sub 0#u64 (IScalar.hcast .U64 value)
      else IScalar.hcast .U64 value).val = value.val.natAbs := by
  have signedBound : -(2 ^ 63 : Int) ≤ value.val ∧ value.val < 2 ^ 63 := by scalar_tac
  split
  · rename_i negative
    change value.val < 0 at negative
    have cast : (IScalar.hcast .U64 value).val = (value.val + 2 ^ 64).toNat := by
      rw [IScalar.hcast_val_eq, UScalarTy.U64_numBits_eq]
      have wrapped : value.val % (2 ^ 64 : Int) = value.val + 2 ^ 64 := by
        rw [← Int.add_emod_right value.val (2 ^ 64 : Int),
          Int.emod_eq_of_lt (by omega) (by omega)]
      rw [wrapped]
    rw [core.num.U64.wrapping_sub_val_eq, cast]
    have width : UScalar.size .U64 = (2 : Nat) ^ 64 := by
      rw [UScalar.size_def, UScalarTy.U64_numBits_eq]
    rw [width]
    change (0 + (2 ^ 64 - (value.val + 2 ^ 64).toNat)) % 2 ^ 64 = value.val.natAbs
    have magnitude := Int.ofNat_natAbs_of_nonpos (Int.le_of_lt negative)
    rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
    omega
  · rename_i nonnegative
    change ¬ value.val < 0 at nonnegative
    rw [IScalar.hcast_val_eq, UScalarTy.U64_numBits_eq,
      Int.emod_eq_of_lt (by omega) (by omega)]
    have magnitude := Int.ofNat_natAbs_of_nonneg (Int.le_of_not_gt nonnegative)
    omega

private theorem signed_abs_quotient_bound {a b x y : Int} (inside : a ≤ x ∧ x ≤ b) :
    (x.tdiv y).natAbs ≤ max a.natAbs b.natAbs := by
  apply (Int.natAbs_tdiv_le_natAbs x y).trans
  by_cases fromZero : 0 ≤ x
  · have positiveRight := fromZero.trans inside.2
    have xAbs := Int.ofNat_natAbs_of_nonneg fromZero
    have bAbs := Int.ofNat_natAbs_of_nonneg positiveRight
    exact (show x.natAbs ≤ b.natAbs by omega).trans (le_max_right _ _)
  · have negativeLeft : a ≤ 0 := by omega
    have xAbs := Int.ofNat_natAbs_of_nonpos (show x ≤ 0 by omega)
    have aAbs := Int.ofNat_natAbs_of_nonpos negativeLeft
    exact (show x.natAbs ≤ a.natAbs by omega).trans (le_max_left _ _)

private def division_magnitude (value : I64) : U64 :=
  if value < 0#i64 then core.num.U64.wrapping_sub 0#u64 (IScalar.hcast .U64 value)
  else IScalar.hcast .U64 value

private def division_magnitude_run (value : I64) : Result U64 :=
  if value < 0#i64 then
    do
      let cast ← lift (IScalar.hcast .U64 value)
      ok (core.num.U64.wrapping_sub 0#u64 cast)
  else ok (IScalar.hcast .U64 value)

private theorem division_magnitude_eq (value : I64) :
    division_magnitude_run value = ok (division_magnitude value) := by
  unfold division_magnitude_run division_magnitude
  split
  · simp only [lift, bind_ok]
  · rfl

private def division_fallback (a b : I64) : Result witness.ValFact := do
  let low ← division_magnitude_run a
  let high ← division_magnitude_run b
  let m ← if low > high then ok low else ok high
  let limit ← opt.facts.FIX_MAX
  let lifted ← lift (IScalar.hcast .U64 limit)
  if m ≤ lifted then
    let real ← lift (UScalar.hcast .I64 m)
    let lower ← -. real
    let upper ← lift (UScalar.hcast .I64 m)
    ok (.SmallInt lower upper)
  else ok .Any

private theorem division_fallback_sound {a b : I64} {x y : Int} {fact : witness.ValFact}
    (inside : a.val ≤ x ∧ x ≤ b.val)
    (ran : division_fallback a b = ok fact) :
    gamma fact (.int (x.tdiv y)) ∧ FactWellFormed fact := by
  simp only [division_fallback, division_magnitude_eq, lift, bind_ok] at ran
  rw [bind_eq_ok] at ran
  obtain ⟨m, chosen, ran⟩ := ran
  have magnitude : m.val = max a.val.natAbs b.val.natAbs := by
    split at chosen
    · rename_i greater
      cases Result.ok_injective chosen
      change (division_magnitude b).val < (division_magnitude a).val at greater
      change (division_magnitude a).val = _
      simp only [division_magnitude, absolute_cast] at greater ⊢
      exact (max_eq_left greater.le).symm
    · rename_i smaller
      cases Result.ok_injective chosen
      change ¬ (division_magnitude b).val < (division_magnitude a).val at smaller
      change (division_magnitude b).val = _
      simp only [division_magnitude, absolute_cast] at smaller ⊢
      exact (max_eq_right (Nat.le_of_not_gt smaller)).symm
  rw [bind_eq_ok] at ran
  obtain ⟨limit, selected, ran⟩ := ran
  have maxValue := (WP.spec_ok limit).mp (selected ▸ FactsProofs.fix_max_spec)
  split at ran
  · rename_i within
    have castLimit : (IScalar.hcast .U64 limit).val = (2 ^ 59 : Nat) - 1 := by
      rw [IScalar.hcast_val_eq, UScalarTy.U64_numBits_eq, maxValue]
      decide
    change m.val ≤ (IScalar.hcast .U64 limit).val at within
    rw [castLimit] at within
    have castBack : (UScalar.hcast .I64 m).val = (m.val : Int) := by
      rw [UScalar.hcast_val_eq, IScalarTy.I64_numBits_eq]
      apply Int.bmod_eq_of_le
      · norm_num
      · norm_num
        omega
    rw [bind_eq_ok] at ran
    obtain ⟨lower, negated, result⟩ := ran
    cases Result.ok_injective result
    have negatable : UScalar.hcast .I64 m ≠ IScalar.min .I64 := by
      intro eq
      change (UScalar.hcast .I64 m).val = IScalar.min .I64 at eq
      rw [castBack] at eq
      rw [IScalar.min_IScalarTy_I64_eq, I64.min_eq] at eq
      omega
    have negatedValue := IScalar.neg_step (UScalar.hcast .I64 m) negatable
    change IScalar.neg (UScalar.hcast .I64 m) = ok lower at negated
    rw [negated, WP.spec_ok, castBack] at negatedValue
    have lowerValue : lower.val = -(m.val : Int) := negatedValue
    have bound := signed_abs_quotient_bound (y := y) inside
    rw [← magnitude] at bound
    constructor
    · change lower.val ≤ x.tdiv y ∧ x.tdiv y ≤ (UScalar.hcast .I64 m).val
      rw [castBack, lowerValue]
      omega
    · change fixMin ≤ lower.val ∧ lower.val ≤ (UScalar.hcast .I64 m).val ∧
        (UScalar.hcast .I64 m).val ≤ fixMax
      rw [castBack, lowerValue]
      unfold fixMin fixMax
      omega
  · cases Result.ok_injective ran
    exact ⟨trivial, trivial⟩

/-- A successful reference division meets the actual production transfer's
quotient bounds, including its signed absolute-magnitude fallback. -/
theorem reference_division_fact {left right learned : witness.ValFact} {x y : Int}
    (leftValue : gamma left (.int x)) (rightValue : gamma right (.int y))
    (run : opt.facts.div_fact left right = ok learned) :
    gamma learned (.int (x.tdiv y)) ∧ FactWellFormed learned := by
  simp only [opt.facts.div_fact, FactsProofs.int_range_eq, bind_ok] at run
  cases left <;> cases right <;> try (cases Result.ok_injective run; exact ⟨trivial, trivial⟩)
  rename_i a b c d
  change a.val ≤ x ∧ x ≤ b.val at leftValue
  change c.val ≤ y ∧ y ≤ d.val at rightValue
  change (if a ≥ 0#i64 then
    if c ≥ 1#i64 then
      (do
        let low ← a / d
        let high ← b / c
        let fitted ← opt.facts.small low high
        match fitted with
        | none => ok witness.ValFact.Any
        | some fact => ok fact)
    else division_fallback a b
  else division_fallback a b) = ok learned at run
  split at run
  swap
  · exact division_fallback_sound leftValue run
  rename_i nonnegative
  split at run
  swap
  · exact division_fallback_sound leftValue run
  rename_i positive
  have cPos : 0 < c.val := by
    change 1 ≤ c.val at positive
    omega
  have dPos : 0 < d.val := cPos.trans_le (rightValue.1.trans rightValue.2)
  obtain ⟨lower, upper⟩ := quotient_in_ordered_bounds nonnegative cPos leftValue rightValue
  rw [bind_eq_ok] at run
  obtain ⟨lo, calculatedLo, run⟩ := run
  rw [bind_eq_ok] at run
  obtain ⟨hi, calculatedHi, run⟩ := run
  rw [bind_eq_ok] at run
  obtain ⟨candidate, fitted, ended⟩ := run
  cases candidate with
  | none => cases Result.ok_injective ended; exact ⟨trivial, trivial⟩
  | some fact =>
    have wellFormed := produced_small_well_formed fitted
    have specification := FactsProofs.small_spec lo hi
    rw [fitted, WP.spec_ok] at specification
    obtain ⟨rfl, _, _, _⟩ := specification fact rfl
    cases Result.ok_injective ended
    refine ⟨?_, wellFormed⟩
    change lo.val ≤ x.tdiv y ∧ x.tdiv y ≤ hi.val
    rw [scalar_division_value dPos calculatedLo, scalar_division_value cPos calculatedHi]
    exact ⟨lower, upper⟩

end BeamcProofs.Opt.FullPassSound.Fold
