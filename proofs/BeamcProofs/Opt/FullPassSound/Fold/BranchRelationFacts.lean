import BeamcProofs.Opt.FullPassSound.Fold.BranchRefinement
import BeamcProofs.Opt.FullPassSound.Fold.EdgeUse

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa Extracted
open Extracted.CoreToFullSsa (operand)
open FactsProofs (gamma)

/-- The production relation for an actual reference branch is witnessed by
the two current raw integer operands when it records a comparison. -/
def BranchRelationHolds (entry : List ssa.ValId) (regs : RegFile) : opt.facts.Rel → Prop
  | .None => True
  | .Eq lhs rhs => ∃ x y : Int64,
      (operand entry lhs).read regs = some (.i64 x) ∧
      (operand entry rhs).read regs = some (.i64 y) ∧ x.toInt = y.toInt
  | .Ne lhs rhs => ∃ x y : Int64,
      (operand entry lhs).read regs = some (.i64 x) ∧
      (operand entry rhs).read regs = some (.i64 y) ∧ x.toInt ≠ y.toInt
  | .Lt lhs rhs strict => ∃ x y : Int64,
      (operand entry lhs).read regs = some (.i64 x) ∧
      (operand entry rhs).read regs = some (.i64 y) ∧
      (if strict then x.toInt < y.toInt else y.toInt ≤ x.toInt)

def branchRelationOperands : opt.facts.Rel → List ssa.ValId
  | .None => []
  | .Eq lhs rhs | .Ne lhs rhs | .Lt lhs rhs _ => [lhs, rhs]

/-- The exact refinement used by the production pruner and predecessor join
preserves feasibility and the argument facts on this concrete branch. -/
theorem actual_taken_edge {f : ssa.SsaFunction} {defs : Slice opt.cfg.DefSite}
    {facts : Slice witness.ValFact} {entry : List ssa.ValId} {regs : RegFile}
    {condition : ssa.ValId} {taken : Bool} {relation : opt.facts.Rel} {updated : opt.facts.EdgeRefine}
    (branch : (operand entry condition).read regs = some (.bool taken))
    (compared : opt.facts.cond_relation f defs condition taken = ok relation)
    (holds : BranchRelationHolds entry regs relation)
    (known : ∀ {id fact value}, id = condition ∨ id ∈ branchRelationOperands relation →
      (operand entry id).read regs = some value →
      opt.facts.get facts id = ok fact → gamma fact (factValue value))
    (computed : opt.facts.refine_edge f defs facts condition taken = ok updated) :
    updated.feasible = true ∧ ValidEdgeFacts (fun id value => (operand entry id).read regs = some value) updated := by
  let reads (id : ssa.ValId) (value : FullVal) : Prop := (operand entry id).read regs = some value
  have conditionRead : BranchReads reads condition taken := fun _ read =>
    Option.some.inj (read.symm.trans branch)
  have conditionFact (fact : witness.ValFact) (selected : opt.facts.get facts condition = ok fact) :=
    known (.inl rfl) branch selected
  have readValue {id : ssa.ValId} {x : Int64}
      (given : reads id (.i64 x)) {value : FullVal} (atSlot : reads id value) :
      factValue value = .int x.toInt := by
    rw [Option.some.inj (atSlot.symm.trans given)]
    rfl
  cases relation with
  | None => exact taken_edge_without_relation conditionRead conditionFact compared computed
  | Eq lhs rhs =>
    obtain ⟨x, y, left, right, equal⟩ := holds
    exact taken_equality_edge conditionRead conditionFact compared ⟨_, _, left, right⟩
      (fun h j => (readValue left h).trans ((congrArg FactsProofs.V.int equal).trans
        (readValue right j).symm)) (known (.inr List.mem_cons_self))
      (known (.inr (List.mem_cons_of_mem _ List.mem_cons_self))) computed
  | Ne lhs rhs =>
    obtain ⟨x, y, left, right, different⟩ := holds
    exact taken_unequal_edge conditionRead conditionFact compared ⟨_, _, left, right⟩
      (readValue left) (readValue right) different (known (.inr List.mem_cons_self))
      (known (.inr (List.mem_cons_of_mem _ List.mem_cons_self))) computed
  | Lt lhs rhs strict =>
    obtain ⟨x, y, left, right, order⟩ := holds
    exact taken_ordered_edge conditionRead conditionFact compared ⟨_, _, left, right⟩
      (readValue left) (readValue right) order (known (.inr List.mem_cons_self))
      (known (.inr (List.mem_cons_of_mem _ List.mem_cons_self))) computed

end BeamcProofs.Opt.FullPassSound.Fold
