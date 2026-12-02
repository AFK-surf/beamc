import BeamcProofs.Opt.FullPassSound.Fold.EdgeFacts

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok)
open Spec (FullVal)
open FactsProofs (gamma)

/-- Values read at one specific branch, with the Boolean operand fixed
by the reference execution. -/
def BranchReads (reads : ssa.ValId → FullVal → Prop) (cond : ssa.ValId) (taken : Bool) : Prop :=
  ∀ value, reads cond value → value = .bool taken

private theorem branch_true_atom (id : U32) (satisfies : gamma (.Atom id) (factValue (.bool true))) :
    id = abi.ATOM_TRUE := by
  apply UScalar.eq_of_val_eq
  rw [FactsProofs.atom_true_val]
  exact satisfies.symm

private theorem branch_false_atom (id : U32) (satisfies : gamma (.Atom id) (factValue (.bool false))) :
    id ≠ abi.ATOM_TRUE := by
  intro equal
  subst id
  have bad : 0 = (abi.ATOM_TRUE : U32).val := satisfies
  rw [FactsProofs.atom_true_val] at bad
  cases bad

private theorem edge_record_true {reads : ssa.ValId → FullVal → Prop} {cond : ssa.ValId}
    {edge updated : opt.facts.EdgeRefine} (ready : edge.feasible = true)
    (valid : ValidEdgeFacts reads edge) (actual : BranchReads reads cond true)
    (run : opt.facts.EdgeRefine.add edge cond (.Atom abi.ATOM_TRUE) = ok updated) :
    updated.feasible = true ∧ ValidEdgeFacts reads updated := by
  have correct (value : FullVal) (present : reads cond value) :
      gamma (.Atom abi.ATOM_TRUE) (factValue value) := by
    rw [actual value present]
    simp [factValue, gamma, FactsProofs.atom_true_val]
  obtain ⟨same, sound⟩ := edge_add_valid valid correct run
  exact ⟨same.trans ready, sound⟩

private theorem edge_record_false {reads : ssa.ValId → FullVal → Prop} {cond : ssa.ValId}
    {edge updated : opt.facts.EdgeRefine} (ready : edge.feasible = true)
    (valid : ValidEdgeFacts reads edge) (actual : BranchReads reads cond false)
    (run : opt.facts.EdgeRefine.add edge cond (.Atom abi.ATOM_FALSE) = ok updated) :
    updated.feasible = true ∧ ValidEdgeFacts reads updated := by
  have correct (value : FullVal) (present : reads cond value) :
      gamma (.Atom abi.ATOM_FALSE) (factValue value) := by
    rw [actual value present]
    simp [factValue, gamma, FactsProofs.atom_false_val]
  obtain ⟨same, sound⟩ := edge_add_valid valid correct run
  exact ⟨same.trans ready, sound⟩

/-- Real taken arms with no comparison relation keep a feasible, valid
production edge fact table. This covers Boolean parameters and type tests. -/
theorem taken_edge_without_relation {reads : ssa.ValId → FullVal → Prop}
    {f : ssa.SsaFunction} {defs : Slice opt.cfg.DefSite} {values : Slice witness.ValFact}
    {cond : ssa.ValId} {taken : Bool} {result : opt.facts.EdgeRefine}
    (read : BranchReads reads cond taken)
    (valid : ∀ fact, opt.facts.get values cond = ok fact → gamma fact (factValue (.bool taken)))
    (relation : opt.facts.cond_relation f defs cond taken = ok .None)
    (run : opt.facts.refine_edge f defs values cond taken = ok result) :
    result.feasible = true ∧ ValidEdgeFacts reads result := by
  unfold opt.facts.refine_edge at run
  rw [bind_eq_ok] at run
  obtain ⟨fact, factAt, run⟩ := run
  have gammaCond := valid fact factAt
  rw [bind_eq_ok] at run
  obtain ⟨empty, built, run⟩ := run
  obtain ⟨enabled, emptyFacts⟩ := edge_initial (reads := reads) built
  rw [bind_eq_ok] at run
  obtain ⟨tested, checked, run⟩ := run
  have prior : tested.feasible = true ∧ ValidEdgeFacts reads tested := by
    cases taken
    · simp only [Bool.false_eq_true, ↓reduceIte] at checked
      cases fact <;> first
        | exact False.elim gammaCond
        | exact edge_record_false enabled emptyFacts read checked
        | rename_i id
          change (if id = abi.ATOM_TRUE then ok { empty with feasible := false } else ok empty) = ok tested at checked
          rw [ite_eq_right (branch_false_atom id gammaCond)] at checked
          cases Result.ok_injective checked
          exact ⟨enabled, emptyFacts⟩
        | cases Result.ok_injective checked
          exact ⟨enabled, emptyFacts⟩
    · simp only [ite_true] at checked
      cases fact <;> first
        | exact False.elim gammaCond
        | exact edge_record_true enabled emptyFacts read checked
        | have same := branch_true_atom _ gammaCond
          simp [same] at checked
          subst tested
          exact ⟨enabled, emptyFacts⟩
  rw [ite_eq_left prior.1, relation, bind_ok] at run
  cases Result.ok_injective run
  exact prior

end BeamcProofs.Opt.FullPassSound.Fold
