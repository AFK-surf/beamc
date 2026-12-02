import BeamcProofs.Opt.FullPassSound.Fold.FactUpdates
import BeamcProofs.Opt.Extracted.CoreToFullSsa

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec
open Extracted.CoreToFullSsa
open FactsProofs (gamma)

/-- The three concrete representations that can be emitted by the actual
constant materializer. A raw comparison bit does not realize the boxed
atom representation at a materialized comparison. -/
def MaterializationRep (f : ssa.SsaFunction) (dst : ssa.ValId) : FullVal → Prop
  | .int _ | .atom _ => f.val_types.val[dst.val]? = some .Term
  | .i64 _ => f.val_types.val[dst.val]? = some .I64
  | _ => False

theorem singleton_from_fact {f : ssa.SsaFunction} {dst : ssa.ValId}
    {fact : witness.ValFact} {expected actual : FullVal}
    (singleton : singletonValue f dst fact = some expected)
    (representation : MaterializationRep f dst actual)
    (realized : gamma fact (factValue actual)) :
    actual = expected := by
  cases fact <;> try (cases singleton)
  case SmallInt low high =>
    by_cases equal : low = high
    swap
    · simp [singletonValue, equal] at singleton
    subst high
    cases actual <;> try (cases representation)
    case int value =>
      have known : low.val ≤ value ∧ value ≤ low.val := realized
      have same : value = low.val := Int.le_antisymm known.2 known.1
      subst value
      change f.val_types.val[dst.val]? = some .Term at representation
      have read : singletonValue f dst (.SmallInt low low) = some (.int low.val) := by
        simp only [singletonValue, ite_true]
        change (match f.val_types.val[dst.val]? with
          | some .Term => some (FullVal.int low.val)
          | some .I64 => some (FullVal.i64 (Int64.ofInt low.val))
          | some .Bool => if low.val = 0 then some (FullVal.bool false)
            else if low.val = 1 then some (FullVal.bool true) else none
          | _ => none) = _
        rw [representation]
      exact Option.some.inj (read.symm.trans singleton)
    case i64 value =>
      have known : low.val ≤ value.toInt ∧ value.toInt ≤ low.val := realized
      have same : value = Int64.ofInt low.val := by
        rw [← Int.le_antisymm known.2 known.1, Int64.ofInt_toInt]
      subst value
      change f.val_types.val[dst.val]? = some .I64 at representation
      have read : singletonValue f dst (.SmallInt low low) = some (.i64 (Int64.ofInt low.val)) := by
        simp only [singletonValue, ite_true]
        change (match f.val_types.val[dst.val]? with
          | some .Term => some (FullVal.int low.val)
          | some .I64 => some (FullVal.i64 (Int64.ofInt low.val))
          | some .Bool => if low.val = 0 then some (FullVal.bool false)
            else if low.val = 1 then some (FullVal.bool true) else none
          | _ => none) = _
        rw [representation]
      exact Option.some.inj (read.symm.trans singleton)
    case atom => cases realized
  case Atom id =>
    cases actual <;> try (cases representation)
    case int => cases realized
    case i64 => cases realized
    case atom atom =>
      have e : atom = id.val := realized
      rw [e]

end BeamcProofs.Opt.FullPassSound.Fold
