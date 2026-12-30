import BeamcProofs.Opt.FullPassSound.Fold.ArithmeticTransfer
import BeamcProofs.Opt.FullPassSound.Fold.FactRanges

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok)
open FactsProofs (gamma)

private theorem signed_remainder_bounds (x y : Int) (positive : 0 < y) :
    (min x 0 ≤ x.tmod y ∧ x.tmod y ≤ max x 0) ∧
      1 - y ≤ x.tmod y ∧ x.tmod y ≤ y - 1 := by
  have nonnegative (a : Int) (sign : 0 ≤ a) :
      0 ≤ a.tmod y ∧ a.tmod y ≤ a ∧ a.tmod y < y := by
    have quot := Int.tdiv_nonneg sign (Int.le_of_lt positive)
    have product := Int.mul_nonneg (Int.le_of_lt positive) quot
    have equation := Int.mul_tdiv_add_tmod a y
    exact ⟨Int.tmod_nonneg y sign, by omega, Int.tmod_lt_of_pos a positive⟩
  by_cases sign : 0 ≤ x
  · obtain ⟨low, high, below⟩ := nonnegative x sign
    simp only [min_eq_right sign, max_eq_left sign]
    omega
  · obtain ⟨low, high, below⟩ := nonnegative (-x) (by omega)
    rw [Int.neg_tmod] at low high below
    have nonpos : x ≤ 0 := by omega
    simp only [min_eq_left nonpos, max_eq_right nonpos]
    omega

private theorem subtracts_as_integer {a b c : I64} (ran : a - b = ok c) :
    c.val = a.val - b.val := by
  have computed := IScalar.sub_equiv a b
  rw [ran] at computed
  simp only [Result.match.ok] at computed
  scalar_tac

/-- The actual production remainder range uses truncated signed remainders.
A positive denominator bounds the magnitude, and the numerator determines
the result's sign. The fallback Any fact also covers the result. -/
theorem reference_remainder_fact {left right learned : witness.ValFact} {x y : Int}
    (leftValue : gamma left (.int x)) (rightValue : gamma right (.int y))
    (run : opt.facts.rem_fact left right = ok learned) :
    gamma learned (.int (x.tmod y)) ∧ FactWellFormed learned := by
  simp only [opt.facts.rem_fact, FactsProofs.int_range_eq, bind_ok] at run
  cases right with
  | SmallInt c d =>
    change c.val ≤ y ∧ y ≤ d.val at rightValue
    cases left with
    | SmallInt a b =>
      change a.val ≤ x ∧ x ≤ b.val at leftValue
      change (if c ≥ 1#i64 then _ else ok witness.ValFact.Any) = _ at run
      split at run
      swap
      · cases Result.ok_injective run
        exact ⟨trivial, trivial⟩
      rename_i minimum
      have cPos : 1 ≤ c.val := minimum
      have positive : 0 < y := by omega
      obtain ⟨⟨above, below⟩, lowLimit, highLimit⟩ := signed_remainder_bounds x y positive
      rw [bind_eq_ok] at run
      obtain ⟨low, calculatedLow, run⟩ := run
      rw [bind_eq_ok] at run
      obtain ⟨high, calculatedHigh, run⟩ := run
      have lower : low.val ≤ x.tmod y := by
        split at calculatedLow
        · rename_i nonnegative
          cases Result.ok_injective calculatedLow
          have isNonneg : 0 ≤ a.val := nonnegative
          have xNonneg : 0 ≤ x := by omega
          change 0 ≤ x.tmod y
          simpa only [min_eq_right xNonneg] using above
        · rename_i negative
          rw [bind_eq_ok] at calculatedLow
          obtain ⟨edge, subtract, selected⟩ := calculatedLow
          have edgeVal : edge.val = 1 - d.val := subtracts_as_integer subtract
          have fromEdge : edge.val ≤ x.tmod y := by omega
          split at selected
          · cases Result.ok_injective selected
            have aNonpos : a.val ≤ 0 := by
              change ¬ 0 ≤ a.val at negative
              omega
            have sourceLower : a.val ≤ min x 0 := le_min leftValue.1 aNonpos
            exact sourceLower.trans above
          · cases Result.ok_injective selected
            exact fromEdge
      have upper : x.tmod y ≤ high.val := by
        split at calculatedHigh
        · rename_i nonpositive
          cases Result.ok_injective calculatedHigh
          have isNonpos : b.val ≤ 0 := nonpositive
          have xNonpos : x ≤ 0 := by omega
          change x.tmod y ≤ 0
          simpa only [max_eq_right xNonpos] using below
        · rename_i positiveHigh
          have bNonneg : 0 ≤ b.val := by
            change ¬ b.val ≤ 0 at positiveHigh
            omega
          rw [bind_eq_ok] at calculatedHigh
          obtain ⟨edge, subtract, selected⟩ := calculatedHigh
          have edgeVal : edge.val = d.val - 1 := subtracts_as_integer subtract
          have fromEdge : x.tmod y ≤ edge.val := by omega
          split at selected
          · cases Result.ok_injective selected
            exact below.trans (max_le leftValue.2 bNonneg)
          · cases Result.ok_injective selected
            exact fromEdge
      rw [bind_eq_ok] at run
      obtain ⟨candidate, fitted, ended⟩ := run
      cases candidate with
      | none => cases Result.ok_injective ended; exact ⟨trivial, trivial⟩
      | some fact =>
        have wellFormed := produced_small_well_formed fitted
        have specification := FactsProofs.small_spec low high
        rw [fitted, WP.spec_ok] at specification
        obtain ⟨rfl, _, _, _⟩ := specification fact rfl
        cases Result.ok_injective ended
        exact ⟨⟨lower, upper⟩, wellFormed⟩
    | _ =>
      change (if c ≥ 1#i64 then _ else ok witness.ValFact.Any) = _ at run
      split at run
      swap
      · cases Result.ok_injective run
        exact ⟨trivial, trivial⟩
      rename_i minimum
      have cPos : 1 ≤ c.val := minimum
      have positive : 0 < y := by omega
      obtain ⟨_, lowLimit, highLimit⟩ := signed_remainder_bounds x y positive
      rw [bind_eq_ok] at run
      obtain ⟨low, subLow, run⟩ := run
      rw [bind_eq_ok] at run
      obtain ⟨high, subHigh, run⟩ := run
      have lowVal : low.val = 1 - d.val := subtracts_as_integer subLow
      have highVal : high.val = d.val - 1 := subtracts_as_integer subHigh
      rw [bind_eq_ok] at run
      obtain ⟨candidate, fitted, ended⟩ := run
      cases candidate with
      | none => cases Result.ok_injective ended; exact ⟨trivial, trivial⟩
      | some fact =>
        have wellFormed := produced_small_well_formed fitted
        have specification := FactsProofs.small_spec low high
        rw [fitted, WP.spec_ok] at specification
        obtain ⟨rfl, _, _, _⟩ := specification fact rfl
        cases Result.ok_injective ended
        exact ⟨⟨by omega, by omega⟩, wellFormed⟩
  | _ =>
    cases left <;> cases Result.ok_injective run <;> exact ⟨trivial, trivial⟩

end BeamcProofs.Opt.FullPassSound.Fold
