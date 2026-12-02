import BeamcProofs.Opt.FullPassSound.Fold.DivisionFacts
import BeamcProofs.Opt.FullPassSound.Fold.RemainderFacts

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec
open FactsProofs (gamma)

private def divisionOperation (rem raw : Bool) : Prim :=
  if rem then .intRem raw else .intDiv raw

private def divisionResult (rem : Bool) (lhs rhs : Int) : Int :=
  if rem then lhs.tmod rhs else lhs.tdiv rhs

private def divisionFact (rem : Bool) (lhs rhs : witness.ValFact) : Result witness.ValFact :=
  if rem then opt.facts.rem_fact lhs rhs else opt.facts.div_fact lhs rhs

private theorem div_rem_fact {rem : Bool} {left right learned : witness.ValFact} {x y : Int}
    (lhs : gamma left (.int x)) (rhs : gamma right (.int y))
    (transfer : divisionFact rem left right = ok learned) :
    gamma learned (.int (divisionResult rem x y)) ∧ FactWellFormed learned := by
  cases rem
  · exact reference_division_fact lhs rhs transfer
  · exact reference_remainder_fact lhs rhs transfer

private theorem raw_div_rem_fact {fact : witness.ValFact} {quotient : Int}
    (valid : gamma fact (.int quotient)) (wellFormed : FactWellFormed fact) :
    gamma fact (factValue (.i64 (Int64.ofInt quotient))) := by
  cases fact <;> try first | exact trivial | exact False.elim valid
  case SmallInt lo hi =>
    change lo.val ≤ quotient ∧ quotient ≤ hi.val at valid
    change fixMin ≤ lo.val ∧ lo.val ≤ hi.val ∧ hi.val ≤ fixMax at wellFormed
    have lower : -(2 ^ 63 : Int) ≤ quotient := by unfold fixMin at wellFormed; omega
    have upper : quotient < (2 ^ 63 : Int) := by unfold fixMax at wellFormed; omega
    change gamma (.SmallInt lo hi) (.int (Int64.ofInt quotient).toInt)
    rwa [Int64.toInt_ofInt_of_le lower upper]

local elab "referencePrim%" helper:ident : term => do
  let moduleName := `BeamcProofs.Spec.FullPrim
  let namespaceName := `BeamcProofs.Spec
  Lean.mkConstWithLevelParams
    (Lean.mkPrivateNameCore moduleName (namespaceName.append helper.getId))

/-- A successful reference evaluation of the actual boxed or raw division
primitive realizes the fact inferred by the corresponding production rule. -/
theorem reference_div_rem_execution {rem raw : Bool}
    {runtime : Runtime World} {caller : Nat} {process after : Process World} {trace : Trace}
    {left right learned : witness.ValFact} {a b output : FullVal}
    (lhs : gamma left (factValue a)) (rhs : gamma right (factValue b))
    (transfer : divisionFact rem left right = ok learned)
    (actual : Prim.eval runtime caller process (divisionOperation rem raw) [a, b] =
      .values [output] after trace) :
    gamma learned (factValue output) ∧ FactWellFormed learned := by
  have ran : (referencePrim% divRem) rem raw process [a, b] = .values [output] after trace := by
    cases rem <;> exact actual
  clear actual
  cases raw <;> cases a <;> cases b <;> try solve | cases ran
  case false.int.int x y =>
    change (if y = 0 then .failed ⟨.error, .atom atomBadarith, .nil⟩ process []
      else PrimOutcome.values [.int (divisionResult rem x y)] process []) = _ at ran
    split at ran
    · cases ran
    · cases ran
      exact div_rem_fact lhs rhs transfer
  case true.i64.i64 x y =>
    change (if y.toInt = 0 ∨ (rem = false ∧ x.toInt = Int64.minValue.toInt ∧ y.toInt = -1)
      then .failed ⟨.error, .atom atomBadarith, .nil⟩ process []
      else PrimOutcome.values [.i64 (Int64.ofInt (divisionResult rem x.toInt y.toInt))] process []) =
      _ at ran
    split at ran
    · cases ran
    · cases ran
      obtain ⟨result, formed⟩ := div_rem_fact (x := x.toInt) (y := y.toInt) lhs rhs transfer
      exact ⟨raw_div_rem_fact result formed, formed⟩

end BeamcProofs.Opt.FullPassSound.Fold
