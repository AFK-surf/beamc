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

private theorem check_taken_boolean {reads : ssa.ValId → FullVal → Prop}
    {cond : ssa.ValId} {taken : Bool} {fact : witness.ValFact} {empty tested : opt.facts.EdgeRefine}
    (read : BranchReads reads cond taken) (gammaCond : gamma fact (factValue (.bool taken)))
    (enabled : empty.feasible = true) (emptyFacts : ValidEdgeFacts reads empty)
    (checked : (if taken then
      match fact with
      | .Any | .Boolean => empty.add cond (.Atom abi.ATOM_TRUE)
      | .Atom id => if id != abi.ATOM_TRUE then ok { empty with feasible := false } else ok empty
      | _ => ok { empty with feasible := false }
    else
      match fact with
      | .Boolean => empty.add cond (.Atom abi.ATOM_FALSE)
      | .Atom id => if id = abi.ATOM_TRUE then ok { empty with feasible := false } else ok empty
      | _ => ok empty) = ok tested) :
    tested.feasible = true ∧ ValidEdgeFacts reads tested := by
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

/-- A refinement that receives the actual Boolean's fact reaches the
production comparison lookup for the taken edge. -/
theorem refine_edge_reads_relation {reads : ssa.ValId → FullVal → Prop}
    {f : ssa.SsaFunction} {defs : Slice opt.cfg.DefSite} {values : Slice witness.ValFact}
    {cond : ssa.ValId} {taken : Bool} {result : opt.facts.EdgeRefine}
    (read : BranchReads reads cond taken)
    (valid : ∀ fact, opt.facts.get values cond = ok fact → gamma fact (factValue (.bool taken)))
    (run : opt.facts.refine_edge f defs values cond taken = ok result) :
    ∃ relation, opt.facts.cond_relation f defs cond taken = ok relation := by
  unfold opt.facts.refine_edge at run
  rw [bind_eq_ok] at run
  obtain ⟨fact, factAt, run⟩ := run
  rw [bind_eq_ok] at run
  obtain ⟨empty, built, run⟩ := run
  obtain ⟨enabled, emptyFacts⟩ := edge_initial (reads := reads) built
  rw [bind_eq_ok] at run
  obtain ⟨tested, checked, run⟩ := run
  have prior := check_taken_boolean read (valid fact factAt) enabled emptyFacts
    (tested := tested) (by cases fact <;> exact checked)
  rw [ite_eq_left prior.1, bind_eq_ok] at run
  obtain ⟨relation, compares, _⟩ := run
  exact ⟨relation, compares⟩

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
  have prior := check_taken_boolean read gammaCond enabled emptyFacts
    (tested := tested) (by cases fact <;> exact checked)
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
    (knownLeft : ∀ {fact value}, reads x value → opt.facts.get values x = ok fact →
      gamma fact (factValue value))
    (knownRight : ∀ {fact value}, reads y value → opt.facts.get values y = ok fact →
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
  have prior := check_taken_boolean read gammaCond enabled emptyFacts
    (tested := tested) (by cases fact <;> exact checked)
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
      have leftSound := knownLeft leftAt readLeft
      have rightSound := knownRight rightAt readRight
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
    (knownLeft : ∀ {fact value}, reads x value → opt.facts.get values x = ok fact →
      gamma fact (factValue value))
    (knownRight : ∀ {fact value}, reads y value → opt.facts.get values y = ok fact →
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
  have prior := check_taken_boolean read gammaCond enabled emptyFacts
    (tested := tested) (by cases fact <;> exact checked)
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
    have leftBounds := knownLeft lhs readLeft
    have rightBounds := knownRight rhs readRight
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


private def excludeEndpoint (edge : opt.facts.EdgeRefine) (id : ssa.ValId) (lo hi excluded : I64) :
    Result opt.facts.EdgeRefine :=
  if excluded = lo then
    if lo < hi then
      Std.bind (lo + 1#i64) (fun next => edge.add id (.SmallInt next hi))
    else ok { edge with feasible := false }
  else if excluded = hi ∧ lo < hi then
    Std.bind (hi - 1#i64) (fun previous => edge.add id (.SmallInt lo previous))
  else ok edge

private theorem exclude_endpoint_sound {reads : ssa.ValId → FullVal → Prop}
    {edge updated : opt.facts.EdgeRefine} {id : ssa.ValId} {lo hi excluded : I64} {z : Int}
    (enabled : edge.feasible = true) (current : ValidEdgeFacts reads edge)
    (bounds : lo.val ≤ z ∧ z ≤ hi.val) (different : z ≠ excluded.val)
    (values : ∀ {value}, reads id value → factValue value = .int z)
    (run : excludeEndpoint edge id lo hi excluded = ok updated) :
    updated.feasible = true ∧ ValidEdgeFacts reads updated := by
  unfold excludeEndpoint at run
  split at run
  · rename_i atLow
    have strict : lo < hi := by
      change lo.val < hi.val
      rw [atLow] at different
      omega
    rw [ite_eq_left strict, bind_eq_ok] at run
    obtain ⟨next, incremented, run⟩ := run
    have result := IScalar.add_equiv lo 1#i64
    rw [incremented] at result
    simp only [Result.match.ok] at result
    have step : next.val = lo.val + 1 := by scalar_tac
    have valid (value : FullVal) (seen : reads id value) :
        gamma (.SmallInt next hi) (factValue value) := by
      rw [values seen]
      change next.val ≤ z ∧ z ≤ hi.val
      rw [atLow] at different
      omega
    obtain ⟨same, sound⟩ := edge_add_valid current valid run
    exact ⟨same.trans enabled, sound⟩
  · split at run
    · rename_i atHigh
      rw [bind_eq_ok] at run
      obtain ⟨previous, decremented, run⟩ := run
      have result := IScalar.sub_equiv hi 1#i64
      rw [decremented] at result
      simp only [Result.match.ok] at result
      have step : previous.val = hi.val - 1 := by scalar_tac
      have valid (value : FullVal) (seen : reads id value) :
          gamma (.SmallInt lo previous) (factValue value) := by
        rw [values seen]
        change lo.val ≤ z ∧ z ≤ previous.val
        rw [atHigh.1] at different
        omega
      obtain ⟨same, sound⟩ := edge_add_valid current valid run
      exact ⟨same.trans enabled, sound⟩
    · cases Result.ok_injective run
      exact ⟨enabled, current⟩

/-- The actual unequal-comparison refinement can trim only a singleton's
matching endpoint. At the taken branch the two concrete integers differ. -/
theorem taken_unequal_edge {reads : ssa.ValId → FullVal → Prop}
    {f : ssa.SsaFunction} {defs : Slice opt.cfg.DefSite} {values : Slice witness.ValFact}
    {cond x y : ssa.ValId} {taken : Bool} {result : opt.facts.EdgeRefine} {a b : Int}
    (read : BranchReads reads cond taken)
    (valid : ∀ fact, opt.facts.get values cond = ok fact → gamma fact (factValue (.bool taken)))
    (relation : opt.facts.cond_relation f defs cond taken = ok (.Ne x y))
    (hasValues : ∃ left right, reads x left ∧ reads y right)
    (leftValue : ∀ {value}, reads x value → factValue value = .int a)
    (rightValue : ∀ {value}, reads y value → factValue value = .int b)
    (different : a ≠ b)
    (knownLeft : ∀ {fact value}, reads x value → opt.facts.get values x = ok fact →
      gamma fact (factValue value))
    (knownRight : ∀ {fact value}, reads y value → opt.facts.get values y = ok fact →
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
  have prior := check_taken_boolean read gammaCond enabled emptyFacts
    (tested := tested) (by cases fact <;> exact checked)
  rw [ite_eq_left prior.1, relation, bind_ok] at run
  obtain ⟨lval, rval, lhs, rhs⟩ := hasValues
  have distinct : x ≠ y := by
    rintro rfl
    exact different (FactsProofs.V.int.inj ((leftValue lhs).symm.trans (rightValue lhs)))
  simp only [ssa.ValId.Insts.CoreCmpPartialEqValId.eq, bind_ok, decide_eq_true_eq,
    ite_eq_right distinct] at run
  rw [bind_eq_ok] at run
  obtain ⟨left, readLeft, run⟩ := run
  simp only [FactsProofs.int_range_eq, bind_ok] at run
  rw [bind_eq_ok] at run
  obtain ⟨right, readRight, run⟩ := run
  cases left <;> cases right <;> try (cases Result.ok_injective run; exact prior)
  case SmallInt.SmallInt ll lh rl rh =>
    have leftBounds := knownLeft lhs readLeft
    have rightBounds := knownRight rhs readRight
    rw [leftValue lhs] at leftBounds
    rw [rightValue rhs] at rightBounds
    change ll.val ≤ a ∧ a ≤ lh.val at leftBounds
    change rl.val ≤ b ∧ b ≤ rh.val at rightBounds
    have orderedLeft : ¬ lh < ll := by change ¬ lh.val < ll.val; omega
    have orderedRight : ¬ rh < rl := by change ¬ rh.val < rl.val; omega
    change Std.bind (_ : Result opt.facts.EdgeRefine) _ = _ at run
    rw [bind_eq_ok] at run
    obtain ⟨first, lowered, finished⟩ := run
    have firstRule : (if rl = rh then excludeEndpoint tested x ll lh rl else ok tested) = ok first := by
      by_cases singleton : rl = rh
      · rw [ite_eq_left singleton, ite_eq_right orderedLeft] at lowered
        rw [ite_eq_left singleton]
        unfold excludeEndpoint
        have fixed : b = rl.val := by rw [← singleton] at rightBounds; omega
        by_cases atLower : rl = ll
        · have wide : ll < lh := by
            change ll.val < lh.val
            rw [atLower] at fixed
            omega
          simpa only [ite_eq_left atLower, ite_eq_left wide] using lowered
        · by_cases atUpper : rl = lh
          · have wide : ll < lh := by
              change ll.val < lh.val
              rw [atUpper] at fixed
              omega
            have trim : rl = lh ∧ ll < lh := ⟨atUpper, wide⟩
            simpa only [ite_eq_right atLower, ite_eq_left atUpper,
              ite_eq_left wide, ite_eq_left trim] using lowered
          · have trim : ¬ (rl = lh ∧ ll < lh) := fun h => atUpper h.1
            rw [ite_eq_right atLower, ite_eq_right trim]
            simp only [ite_eq_right atLower, ite_eq_right atUpper, bind_ok] at lowered
            cases tested
            exact lowered
      · rw [ite_eq_right singleton] at lowered ⊢
        exact lowered
    have leftSound : first.feasible = true ∧ ValidEdgeFacts reads first := by
      by_cases singleton : rl = rh
      · rw [ite_eq_left singleton] at firstRule
        have fixed : b = rl.val := by rw [← singleton] at rightBounds; omega
        exact exclude_endpoint_sound prior.1 prior.2 leftBounds (fixed ▸ different) leftValue firstRule
      · rw [ite_eq_right singleton] at firstRule
        cases Result.ok_injective firstRule
        exact prior
    have finalRule : (if ll = lh then excludeEndpoint first y rl rh ll else ok first) = ok result := by
      by_cases singleton : ll = lh
      · rw [ite_eq_left singleton, ite_eq_right orderedRight] at finished
        rw [ite_eq_left singleton]
        unfold excludeEndpoint
        have fixed : a = ll.val := by rw [← singleton] at leftBounds; omega
        by_cases atLower : ll = rl
        · have wide : rl < rh := by
            change rl.val < rh.val
            rw [atLower] at fixed
            omega
          simpa only [ite_eq_left atLower, ite_eq_left wide] using finished
        · by_cases atUpper : ll = rh
          · have wide : rl < rh := by
              change rl.val < rh.val
              rw [atUpper] at fixed
              omega
            have trim : ll = rh ∧ rl < rh := ⟨atUpper, wide⟩
            simpa only [ite_eq_right atLower, ite_eq_left atUpper,
              ite_eq_left wide, ite_eq_left trim] using finished
          · have trim : ¬ (ll = rh ∧ rl < rh) := fun h => atUpper h.1
            simpa only [ite_eq_right atLower, ite_eq_right atUpper, ite_eq_right trim] using finished
      · rw [ite_eq_right singleton] at finished ⊢
        exact finished
    by_cases singleton : ll = lh
    · rw [ite_eq_left singleton] at finalRule
      have fixed : a = ll.val := by rw [← singleton] at leftBounds; omega
      exact exclude_endpoint_sound leftSound.1 leftSound.2 rightBounds
        (fixed ▸ Ne.symm different) rightValue finalRule
    · rw [ite_eq_right singleton] at finalRule
      cases Result.ok_injective finalRule
      exact leftSound

end BeamcProofs.Opt.FullPassSound.Fold
