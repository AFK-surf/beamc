import BeamcProofs.Opt.FullPassSound.Fold.FactUpdates
import BeamcProofs.Opt.FactsCheck.Base

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok)
open FactsProofs (gamma V opInt)

theorem ValueFacts.get {realized : Nat → Nat → Spec.FullVal → Prop}
    {rows : FactRows} {fi : Nat} {row : alloc.vec.Vec witness.ValFact} {id : ssa.ValId}
    {fact : witness.ValFact} {value : Spec.FullVal}
    (sound : ValueFacts realized rows) (found : rows.val[fi]? = some row)
    (read : opt.facts.get row.deref id = ok fact) (witnessed : realized fi id.val value) :
    gamma fact (factValue value) := by
  rw [FactsCheckProofs.get_eq, FactsCheckProofs.deref_val] at read
  have exactFact := Result.ok_injective read
  unfold FactsCheckProofs.getP at exactFact
  cases selected : row.val[id.val]? with
  | some entry =>
    simp only [List.getD_eq_getElem?_getD, selected, Option.getD_some] at exactFact
    exact exactFact ▸ sound found selected witnessed
  | none =>
    simp only [List.getD_eq_getElem?_getD, selected, Option.getD_none] at exactFact
    exact exactFact ▸ trivial

theorem ValueFacts.function_fact {realized : Nat → Nat → Spec.FullVal → Prop}
    {facts : opt.facts.Facts} {fi : Usize} {id : ssa.ValId} {fact : witness.ValFact}
    {value : Spec.FullVal} (sound : ValueFacts realized facts.vals)
    (read : opt.facts.Facts.val facts fi id = ok fact) (witnessed : realized fi.val id.val value) :
    gamma fact (factValue value) := by
  unfold opt.facts.Facts.val at read
  rw [bind_eq_ok] at read
  obtain ⟨row, location, read⟩ := read
  obtain ⟨inside, stored⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ location
  exact sound.get (List.getElem?_eq_some_iff.mpr ⟨inside, stored.symm⟩) read witnessed

private theorem fix_range_valid {fact : witness.ValFact} {v : Int}
    (read : opt.facts.FIX_RANGE = ok fact)
    (fits : -(2^59) ≤ v ∧ v ≤ 2^59 - 1) : gamma fact (.int v) := by
  unfold opt.facts.FIX_RANGE at read
  rw [bind_eq_ok] at read
  obtain ⟨low, minimum, read⟩ := read
  rw [bind_eq_ok] at read
  obtain ⟨high, maximum, read⟩ := read
  have lo := (WP.spec_ok low).mp (minimum ▸ FactsProofs.fix_min_spec)
  have hi := (WP.spec_ok high).mp (maximum ▸ FactsProofs.fix_max_spec)
  cases Result.ok_injective read
  exact ⟨lo.symm ▸ fits.1, hi.symm ▸ fits.2⟩

/-- The interval returned by the production arithmetic transfer includes the
actual result. The checked-Term branch uses a fixnum bound only when the
operation has a reachable reference success at that site. -/
theorem arith_fact_sound {op : U8} {l r learned : witness.ValFact} {checkedTerm : Bool}
    {left right : Int}
    (leftValue : gamma l (.int left)) (rightValue : gamma r (.int right))
    (success : checkedTerm = true → -(2^59) ≤ opInt op left right ∧ opInt op left right ≤ 2^59 - 1)
    (transfer : opt.facts.arith_fact op l r checkedTerm = ok learned) :
    gamma learned (.int (opInt op left right)) := by
  unfold opt.facts.arith_fact at transfer
  rw [bind_eq_ok] at transfer
  obtain ⟨proven, computation, transfer⟩ := transfer
  cases proven with
  | some fact =>
    have conclusion := FactsProofs.arith_proven_small_sound op l r
    rw [computation, WP.spec_ok] at conclusion
    obtain ⟨lo, hi, rfl, _, _, _, bounds⟩ := conclusion fact rfl
    cases Result.ok_injective transfer
    exact bounds left right leftValue rightValue
  | none =>
    cases checkedTerm
    · cases Result.ok_injective transfer
      trivial
    · have known := success rfl
      simp only [ite_true, FactsProofs.int_range_eq, bind_ok] at transfer
      cases l <;> cases r <;> try exact fix_range_valid transfer known
      rename_i a b c d
      rw [bind_eq_ok] at transfer
      obtain ⟨interval, computed, transfer⟩ := transfer
      cases interval with
      | none => exact fix_range_valid transfer known
      | some bounds =>
        obtain ⟨lower, upper⟩ := bounds
        have order := FactsProofs.arith_interval_sound op a b c d
        rw [computed, WP.spec_ok] at order
        have contained := order lower upper rfl left right
          leftValue.1 leftValue.2 rightValue.1 rightValue.2
        change (do
          let minimum ← opt.facts.FIX_MIN
          let floor ← if lower < minimum then ok minimum else ok lower
          let maximum ← opt.facts.FIX_MAX
          let ceil ← if upper > maximum then ok maximum else ok upper
          let clipped ← opt.facts.small floor ceil
          match clipped with
          | none => opt.facts.FIX_RANGE
          | some fact => ok fact) = ok learned at transfer
        rw [bind_eq_ok] at transfer
        obtain ⟨minimum, minRead, transfer⟩ := transfer
        have minValue := (WP.spec_ok minimum).mp (minRead ▸ FactsProofs.fix_min_spec)
        rw [bind_eq_ok] at transfer
        obtain ⟨floor, floorRead, transfer⟩ := transfer
        rw [bind_eq_ok] at transfer
        obtain ⟨maximum, maxRead, transfer⟩ := transfer
        have maxValue := (WP.spec_ok maximum).mp (maxRead ▸ FactsProofs.fix_max_spec)
        rw [bind_eq_ok] at transfer
        obtain ⟨ceil, ceilRead, transfer⟩ := transfer
        rw [bind_eq_ok] at transfer
        obtain ⟨clipped, small, transfer⟩ := transfer
        cases clipped with
        | none => exact fix_range_valid transfer known
        | some fact =>
          have check := FactsProofs.small_spec floor ceil
          rw [small, WP.spec_ok] at check
          obtain ⟨rfl, _, _, _⟩ := check fact rfl
          cases Result.ok_injective transfer
          change floor.val ≤ opInt op left right ∧ opInt op left right ≤ ceil.val
          constructor
          · split at floorRead
            · cases Result.ok_injective floorRead
              rw [minValue]
              exact known.1
            · cases Result.ok_injective floorRead
              exact contained.1
          · split at ceilRead
            · cases Result.ok_injective ceilRead
              rw [maxValue]
              exact known.2
            · cases Result.ok_injective ceilRead
              exact contained.2

end BeamcProofs.Opt.FullPassSound.Fold
