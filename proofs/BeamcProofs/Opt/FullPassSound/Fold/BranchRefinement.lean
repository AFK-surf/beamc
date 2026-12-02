import BeamcProofs.Opt.FullPassSound.Fold.OrderedInterval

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


/-- Both values on a taken equality edge satisfy the intersection of
their incoming integer facts. -/
theorem taken_equality_edge {reads : ssa.ValId → FullVal → Prop}
    {f : ssa.SsaFunction} {defs : Slice opt.cfg.DefSite} {values : Slice witness.ValFact}
    {cond x y : ssa.ValId} {taken : Bool} {result : opt.facts.EdgeRefine}
    (read : BranchReads reads cond taken)
    (valid : ∀ fact, opt.facts.get values cond = ok fact → gamma fact (factValue (.bool taken)))
    (relation : opt.facts.cond_relation f defs cond taken = ok (.Eq x y))
    (hasValues : ∃ left right, reads x left ∧ reads y right)
    (sameValues : ∀ {left right}, reads x left → reads y right → factValue left = factValue right)
    (known : ∀ {id fact value}, reads id value → opt.facts.get values id = ok fact →
      gamma fact (factValue value))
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
  rw [bind_eq_ok] at run
  obtain ⟨left, readLeft, run⟩ := run
  simp only [FactsProofs.int_range_eq, bind_ok] at run
  rw [bind_eq_ok] at run
  obtain ⟨right, readRight, run⟩ := run
  cases left <;> cases right <;> try (cases Result.ok_injective run; exact prior)
  case SmallInt.SmallInt a b c d =>
    change Std.bind (if a > c then ok a else ok c)
      (fun lo => Std.bind (if b < d then ok b else ok d) (fun hi =>
        if lo > hi then ok { tested with feasible := false }
        else do
          let distinct ← core.cmp.PartialEq.ne.trait_default ssa.ValId.Insts.CoreCmpPartialEqValId x y
          if distinct then do
            let first ← opt.facts.EdgeRefine.add tested x (.SmallInt lo hi)
            opt.facts.EdgeRefine.add first y (.SmallInt lo hi)
          else ok tested)) = _ at run
    rw [bind_eq_ok] at run
    obtain ⟨lo, lower, run⟩ := run
    rw [bind_eq_ok] at run
    obtain ⟨hi, upper, run⟩ := run
    have onEdge (loValue hiValue : FullVal) (leftAt : reads x loValue) (rightAt : reads y hiValue) :
        gamma (.SmallInt lo hi) (factValue loValue) := by
      have leftSound := known leftAt readLeft
      have rightSound := known rightAt readRight
      rw [← sameValues leftAt rightAt] at rightSound
      generalize eq : factValue loValue = visible at leftSound rightSound ⊢
      cases visible <;> try exact False.elim leftSound
      case int z =>
        change a.val ≤ z ∧ z ≤ b.val at leftSound
        change c.val ≤ z ∧ z ≤ d.val at rightSound
        change lo.val ≤ z ∧ z ≤ hi.val
        constructor
        · split at lower
          · cases Result.ok_injective lower
            exact leftSound.1
          · cases Result.ok_injective lower
            exact rightSound.1
        · split at upper
          · cases Result.ok_injective upper
            exact leftSound.2
          · cases Result.ok_injective upper
            exact rightSound.2
    obtain ⟨leftValue, rightValue, leftAt, rightAt⟩ := hasValues
    have validBounds : ¬ hi < lo := by
      intro empty
      change hi.val < lo.val at empty
      have appears := onEdge leftValue rightValue leftAt rightAt
      cases resolution : factValue leftValue <;> rw [resolution] at appears
      all_goals try contradiction
      rename_i z
      change lo.val ≤ z ∧ z ≤ hi.val at appears
      omega
    rw [ite_eq_right validBounds, bind_eq_ok] at run
    obtain ⟨distinct, _, run⟩ := run
    cases distinct
    · cases Result.ok_injective run
      exact prior
    · simp only [ite_true, bind_eq_ok] at run
      obtain ⟨first, updateLeft, updateRight⟩ := run
      have validLeft := edge_add_valid prior.2
        (fun value actual => onEdge value rightValue actual rightAt) updateLeft
      have validRight := edge_add_valid validLeft.2 (fun value actual => by
        rw [← sameValues leftAt actual]
        exact onEdge leftValue value leftAt actual) updateRight
      exact ⟨validRight.1.trans (validLeft.1.trans prior.1), validRight.2⟩


/-- A taken ordered-comparison edge keeps both operands inside the actual
tightened intervals, and cannot be marked infeasible. -/
theorem taken_ordered_edge {reads : ssa.ValId → FullVal → Prop}
    {f : ssa.SsaFunction} {defs : Slice opt.cfg.DefSite} {values : Slice witness.ValFact}
    {cond x y : ssa.ValId} {taken strict : Bool} {result : opt.facts.EdgeRefine} {a b : Int}
    (read : BranchReads reads cond taken)
    (valid : ∀ fact, opt.facts.get values cond = ok fact → gamma fact (factValue (.bool taken)))
    (relation : opt.facts.cond_relation f defs cond taken = ok (.Lt x y strict))
    (hasValues : ∃ left right, reads x left ∧ reads y right)
    (leftValue : ∀ {value}, reads x value → factValue value = .int a)
    (rightValue : ∀ {value}, reads y value → factValue value = .int b)
    (order : if strict then a < b else b ≤ a)
    (known : ∀ {id fact value}, reads id value → opt.facts.get values id = ok fact →
      gamma fact (factValue value))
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
  obtain ⟨leftOperand, rightOperand, lhs, rhs⟩ := hasValues
  have allowed : ¬ (x = y ∧ strict = true) := by
    rintro ⟨rfl, rfl⟩
    have agree := FactsProofs.V.int.inj ((leftValue lhs).symm.trans (rightValue lhs))
    simp [agree] at order
  simp only [ssa.ValId.Insts.CoreCmpPartialEqValId.eq, bind_ok, decide_eq_true_eq] at run
  by_cases id : x = y <;> first
    | rw [ite_eq_left id, ite_eq_right (fun h => allowed ⟨id, h⟩)] at run
    | rw [ite_eq_right id] at run
  all_goals
    rw [bind_eq_ok] at run
    obtain ⟨left, readLeft, run⟩ := run
    simp only [FactsProofs.int_range_eq, bind_ok] at run
    rw [bind_eq_ok] at run
    obtain ⟨right, readRight, run⟩ := run
    cases left <;> cases right <;> try (cases Result.ok_injective run; exact prior)
  all_goals
    rename_i lowLeft highLeft lowRight highRight
    have leftBounds := known lhs readLeft
    have rightBounds := known rhs readRight
    rw [leftValue lhs] at leftBounds
    rw [rightValue rhs] at rightBounds
    change Std.bind (orderedEdgeInterval strict lowLeft highLeft lowRight highRight)
      (fun (l, h, l', h') =>
        if l > h then ok { tested with feasible := false }
        else if l' > h' then ok { tested with feasible := false }
        else do
          let different ← core.cmp.PartialEq.ne.trait_default ssa.ValId.Insts.CoreCmpPartialEqValId x y
          if different then do
            let first ← opt.facts.EdgeRefine.add tested x (.SmallInt l h)
            opt.facts.EdgeRefine.add first y (.SmallInt l' h')
          else ok tested) = _ at run
    rw [bind_eq_ok] at run
    obtain ⟨⟨lo, hi, lo', hi'⟩, intervals, run⟩ := run
    have bounds := orderedEdgeInterval_sound leftBounds rightBounds order intervals
    have nonempty : ¬ hi < lo := by change ¬ hi.val < lo.val; omega
    have nonempty' : ¬ hi' < lo' := by change ¬ hi'.val < lo'.val; omega
    dsimp only at run
    rw [ite_eq_right nonempty, ite_eq_right nonempty', bind_eq_ok] at run
    obtain ⟨different, _, run⟩ := run
    cases different
    · cases Result.ok_injective run
      exact prior
    · simp only [ite_true, bind_eq_ok] at run
      obtain ⟨first, updatedLeft, updatedRight⟩ := run
      have validLeft := edge_add_valid prior.2 (fun _ read => (leftValue read).symm ▸ bounds.1) updatedLeft
      have validRight := edge_add_valid validLeft.2 (fun _ read => (rightValue read).symm ▸ bounds.2) updatedRight
      exact ⟨validRight.1.trans (validLeft.1.trans prior.1), validRight.2⟩

end BeamcProofs.Opt.FullPassSound.Fold
