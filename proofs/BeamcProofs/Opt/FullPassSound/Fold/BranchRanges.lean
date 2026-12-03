import BeamcProofs.Opt.FullPassSound.Fold.EdgeRanges
import BeamcProofs.Opt.FullPassSound.Fold.OrderedInterval

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok)
open Spec (fixMin fixMax)

private theorem ordered_ranges {strict : Bool} {a b c d lo hi nextLo nextHi : I64}
    (left : FactWellFormed (.SmallInt a b)) (right : FactWellFormed (.SmallInt c d))
    (calculated : orderedEdgeInterval strict a b c d = ok (lo, hi, nextLo, nextHi))
    (nonempty : ¬ hi < lo) (nextNonempty : ¬ nextHi < nextLo) :
    FactWellFormed (.SmallInt lo hi) ∧ FactWellFormed (.SmallInt nextLo nextHi) := by
  unfold orderedEdgeInterval at calculated
  cases strict
  · simp only [Bool.false_eq_true, ↓reduceIte, bind_eq_ok] at calculated
    obtain ⟨lower, atLower, upper, atUpper, same⟩ := calculated
    cases Result.ok_injective same
    refine ⟨⟨?_, le_of_not_gt nonempty, left.2.2⟩, ⟨right.1, le_of_not_gt nextNonempty, ?_⟩⟩
    · split at atLower
      · cases Result.ok_injective atLower; exact left.1
      · cases Result.ok_injective atLower; exact right.1
    · split at atUpper
      · cases Result.ok_injective atUpper; exact right.2.2
      · cases Result.ok_injective atUpper; exact left.2.2
  · simp only [ite_true, bind_eq_ok] at calculated
    obtain ⟨previous, pred, upper, atUpper, next, succ, lower, atLower, same⟩ := calculated
    have previousValue : previous.val = d.val - 1 := by
      have proof := IScalar.sub_equiv d 1#i64
      rw [pred] at proof
      simp only [Result.match.ok] at proof
      scalar_tac
    have nextValue : next.val = a.val + 1 := by
      have proof := IScalar.add_equiv a 1#i64
      rw [succ] at proof
      simp only [Result.match.ok] at proof
      scalar_tac
    cases Result.ok_injective same
    refine ⟨⟨left.1, le_of_not_gt nonempty, ?_⟩, ⟨?_, le_of_not_gt nextNonempty, right.2.2⟩⟩
    · split at atUpper
      · cases Result.ok_injective atUpper; exact left.2.2
      · cases Result.ok_injective atUpper
        have bound := right.2.2
        rw [previousValue]
        omega
    · split at atLower
      · cases Result.ok_injective atLower; exact right.1
      · cases Result.ok_injective atLower
        have bound := left.1
        rw [nextValue]
        omega

private theorem trim_lower_range {lo hi adjusted : I64}
    (prior : FactWellFormed (.SmallInt lo hi)) (wide : lo < hi)
    (moved : lo + 1#i64 = ok adjusted) : FactWellFormed (.SmallInt adjusted hi) := by
  have equivalent := IScalar.add_equiv lo 1#i64
  rw [moved] at equivalent
  simp only [Result.match.ok] at equivalent
  have value : adjusted.val = lo.val + 1 := by scalar_tac
  change lo.val < hi.val at wide
  change fixMin ≤ adjusted.val ∧ adjusted.val ≤ hi.val ∧ hi.val ≤ fixMax
  rw [value]
  exact ⟨by have bound := prior.1; omega, by omega, prior.2.2⟩

private theorem trim_upper_range {lo hi adjusted : I64}
    (prior : FactWellFormed (.SmallInt lo hi)) (wide : lo < hi)
    (moved : hi - 1#i64 = ok adjusted) : FactWellFormed (.SmallInt lo adjusted) := by
  have equivalent := IScalar.sub_equiv hi 1#i64
  rw [moved] at equivalent
  simp only [Result.match.ok] at equivalent
  have value : adjusted.val = hi.val - 1 := by scalar_tac
  change lo.val < hi.val at wide
  change fixMin ≤ lo.val ∧ lo.val ≤ adjusted.val ∧ adjusted.val ≤ fixMax
  rw [value]
  exact ⟨prior.1, by omega, by have bound := prior.2.2; omega⟩

private theorem refined_condition_ranges {prior tested : opt.facts.EdgeRefine} {cond : ssa.ValId}
    {fact : witness.ValFact} {taken : Bool}
    (safe : EdgeFactRanges prior)
    (checked : (if taken then
      match fact with
      | .Any | .Boolean => prior.add cond (.Atom abi.ATOM_TRUE)
      | .Atom id => if id != abi.ATOM_TRUE then ok { prior with feasible := false } else ok prior
      | _ => ok { prior with feasible := false }
    else
      match fact with
      | .Boolean => prior.add cond (.Atom abi.ATOM_FALSE)
      | .Atom id => if id = abi.ATOM_TRUE then ok { prior with feasible := false } else ok prior
      | _ => ok prior) = ok tested) :
    EdgeFactRanges tested := by
  cases taken <;> cases fact <;>
    simp only [Bool.false_eq_true, ↓reduceIte] at checked
  all_goals first
    | exact add_edge_fact_ranges safe (by trivial) checked
    | (cases Result.ok_injective checked; exact ⟨safe.slots⟩)
    | (split at checked <;> cases Result.ok_injective checked <;> exact ⟨safe.slots⟩)


private def singletonFeasibility (viaBind : Bool) (edge : opt.facts.EdgeRefine) (a b c : I64) :
    Result opt.facts.EdgeRefine :=
  if viaBind then do
    let feasible ← if c = a then if a = b then ok false else ok edge.feasible else ok edge.feasible
    ok { edge with feasible }
  else
    if c = a then if a = b then ok { edge with feasible := false } else ok edge else ok edge

private theorem singleton_feasibility_ranges {viaBind : Bool} {edge updated : opt.facts.EdgeRefine}
    {a b c : I64} (safe : EdgeFactRanges edge)
    (ran : singletonFeasibility viaBind edge a b c = ok updated) : EdgeFactRanges updated := by
  cases viaBind
  · simp only [singletonFeasibility, Bool.false_eq_true, ↓reduceIte] at ran
    split at ran
    · split at ran <;> cases Result.ok_injective ran <;> exact ⟨safe.slots⟩
    · cases Result.ok_injective ran
      exact safe
  · simp only [singletonFeasibility, ite_true] at ran
    rw [bind_eq_ok] at ran
    obtain ⟨_, _, ran⟩ := ran
    cases Result.ok_injective ran
    exact ⟨safe.slots⟩

private def changeSingletonEdge (viaBind : Bool) (edge : opt.facts.EdgeRefine) (id : ssa.ValId) (a b c d : I64) :
    Result opt.facts.EdgeRefine :=
  if c = d then
    if a > b then ok edge else
      if c = a then
        if a < b then do
          let next ← a + 1#i64
          edge.add id (.SmallInt next b)
        else
          if c = b then
            if a < b then do
              let previous ← b - 1#i64
              edge.add id (.SmallInt a previous)
            else singletonFeasibility viaBind edge a b c
          else singletonFeasibility viaBind edge a b c
      else
        if c = b then
          if a < b then do
            let previous ← b - 1#i64
            edge.add id (.SmallInt a previous)
          else singletonFeasibility viaBind edge a b c
        else singletonFeasibility viaBind edge a b c
  else ok edge


private theorem change_singleton_edge_range {viaBind : Bool} {edge updated : opt.facts.EdgeRefine}
    {id : ssa.ValId} {a b c d : I64}
    (safe : EdgeFactRanges edge) (prior : FactWellFormed (.SmallInt a b))
    (ran : changeSingletonEdge viaBind edge id a b c d = ok updated) : EdgeFactRanges updated := by
  unfold changeSingletonEdge at ran
  have ordered : ¬ a > b := not_lt_of_ge (show a ≤ b from prior.2.1)
  by_cases singleton : c = d
  swap
  · rw [ite_eq_right singleton] at ran
    cases Result.ok_injective ran
    exact ⟨safe.slots⟩
  rw [ite_eq_left singleton, ite_eq_right ordered] at ran
  by_cases lower : c = a
  · rw [ite_eq_left lower] at ran
    by_cases wide : a < b
    · rw [ite_eq_left wide, bind_eq_ok] at ran
      obtain ⟨next, moved, ran⟩ := ran
      exact add_edge_fact_ranges safe (trim_lower_range prior wide moved) ran
    · simp only [ite_eq_right wide, ite_self] at ran
      exact singleton_feasibility_ranges safe ran
  · rw [ite_eq_right lower] at ran
    by_cases upper : c = b
    · rw [ite_eq_left upper] at ran
      by_cases wide : a < b
      · rw [ite_eq_left wide, bind_eq_ok] at ran
        obtain ⟨previous, moved, ran⟩ := ran
        exact add_edge_fact_ranges safe (trim_upper_range prior wide moved) ran
      · rw [ite_eq_right wide] at ran
        exact singleton_feasibility_ranges safe ran
    · rw [ite_eq_right upper] at ran
      exact singleton_feasibility_ranges safe ran

/-- Rechecking a branch can only keep the old bounds or narrow them.
The two extracted checked endpoint calculations stay inside fixnum. -/
theorem branch_refinement_ranges {f : ssa.SsaFunction} {defs : Slice opt.cfg.DefSite}
    {vals : Slice witness.ValFact} {cond : ssa.ValId} {taken : Bool} {result : opt.facts.EdgeRefine}
    (known : ∀ fact ∈ vals.val, FactWellFormed fact)
    (run : opt.facts.refine_edge f defs vals cond taken = ok result) : EdgeFactRanges result := by
  unfold opt.facts.refine_edge at run
  simp only [bind_eq_ok] at run
  obtain ⟨condition, _, initial, built, tested, initialCheck, run⟩ := run
  have safe : EdgeFactRanges tested := refined_condition_ranges (empty_edge_fact_ranges built)
    (taken := taken) (fact := condition) (by cases condition <;> exact initialCheck)
  split at run
  swap
  · cases Result.ok_injective run
    exact ⟨safe.slots⟩
  rename_i enabled
  simp only [bind_eq_ok] at run
  obtain ⟨relation, _, run⟩ := run
  cases relation with
  | None => cases Result.ok_injective run; exact ⟨safe.slots⟩
  | Lt x y strict =>
    rw [bind_eq_ok] at run
    obtain ⟨same, _, run⟩ := run
    cases same
    case' false => simp only [Bool.false_eq_true, ↓reduceIte] at run
    case' true =>
      simp only [ite_true] at run
      cases strict
      case' false => simp only [Bool.false_eq_true, ↓reduceIte] at run
      case' true =>
        cases Result.ok_injective run
        exact ⟨safe.slots⟩
    all_goals
      rw [bind_eq_ok] at run
      obtain ⟨left, leftRead, run⟩ := run
      simp only [FactsProofs.int_range_eq, bind_ok] at run
      rw [bind_eq_ok] at run
      obtain ⟨right, rightRead, run⟩ := run
      have leftFits := get_fact_range known leftRead
      have rightFits := get_fact_range known rightRead
      cases left <;> cases right <;> try (cases Result.ok_injective run; exact ⟨safe.slots⟩)
      rename_i a b c d
      let finish : I64 × I64 × I64 × I64 → Result opt.facts.EdgeRefine :=
        fun (lo, hi, nextLo, nextHi) =>
          if lo > hi then ok { tested with feasible := false }
          else if nextLo > nextHi then ok { tested with feasible := false }
          else do
            let distinct ← core.cmp.PartialEq.ne.trait_default ssa.ValId.Insts.CoreCmpPartialEqValId x y
            if distinct then do
              let narrowed ← opt.facts.EdgeRefine.add tested x (.SmallInt lo hi)
              opt.facts.EdgeRefine.add narrowed y (.SmallInt nextLo nextHi)
            else ok tested
      first
      | change Std.bind (orderedEdgeInterval strict a b c d) finish = _ at run
      | change Std.bind (orderedEdgeInterval false a b c d) finish = _ at run
      rw [bind_eq_ok] at run
      obtain ⟨⟨lo, hi, nextLo, nextHi⟩, calculate, run⟩ := run
      dsimp only [finish] at run
      split at run
      · cases Result.ok_injective run; exact ⟨safe.slots⟩
      rename_i orderLeft
      split at run
      · cases Result.ok_injective run; exact ⟨safe.slots⟩
      rename_i orderRight
      rw [bind_eq_ok] at run
      obtain ⟨distinct, _, run⟩ := run
      cases distinct
      · cases Result.ok_injective run; exact ⟨safe.slots⟩
      · simp only [ite_true, bind_eq_ok] at run
        obtain ⟨narrowed, updateLeft, updateRight⟩ := run
        obtain ⟨leftRange, rightRange⟩ := ordered_ranges leftFits rightFits calculate orderLeft orderRight
        exact add_edge_fact_ranges (add_edge_fact_ranges safe leftRange updateLeft) rightRange updateRight
  | Eq x y =>
    rw [bind_eq_ok] at run
    obtain ⟨left, leftRead, run⟩ := run
    simp only [FactsProofs.int_range_eq, bind_ok] at run
    rw [bind_eq_ok] at run
    obtain ⟨right, rightRead, run⟩ := run
    have leftFits := get_fact_range known leftRead
    have rightFits := get_fact_range known rightRead
    cases left <;> cases right <;> try (cases Result.ok_injective run; exact ⟨safe.slots⟩)
    rename_i a b c d
    change Std.bind (if a > c then ok a else ok c)
      (fun lo => Std.bind (if b < d then ok b else ok d) (fun hi =>
        if lo > hi then ok { tested with feasible := false }
        else do
          let distinct ← core.cmp.PartialEq.ne.trait_default ssa.ValId.Insts.CoreCmpPartialEqValId x y
          if distinct then do
            let first ← opt.facts.EdgeRefine.add tested x (.SmallInt lo hi)
            opt.facts.EdgeRefine.add first y (.SmallInt lo hi)
          else ok tested)) = _ at run
    simp only [bind_eq_ok] at run
    obtain ⟨lo, selectedLo, hi, selectedHi, run⟩ := run
    split at run
    · cases Result.ok_injective run; exact ⟨safe.slots⟩
    rename_i ordered
    rw [bind_eq_ok] at run
    obtain ⟨distinct, _, run⟩ := run
    cases distinct
    · cases Result.ok_injective run; exact ⟨safe.slots⟩
    · simp only [ite_true, bind_eq_ok] at run
      obtain ⟨first, updateLeft, updateRight⟩ := run
      have range : FactWellFormed (.SmallInt lo hi) := by
        refine ⟨?_, le_of_not_gt ordered, ?_⟩
        · split at selectedLo
          · cases Result.ok_injective selectedLo; exact leftFits.1
          · cases Result.ok_injective selectedLo; exact rightFits.1
        · split at selectedHi
          · cases Result.ok_injective selectedHi; exact leftFits.2.2
          · cases Result.ok_injective selectedHi; exact rightFits.2.2
      exact add_edge_fact_ranges (add_edge_fact_ranges safe range updateLeft) range updateRight
  | Ne x y =>
    rw [bind_eq_ok] at run
    obtain ⟨same, _, run⟩ := run
    cases same
    swap
    · cases Result.ok_injective run; exact ⟨safe.slots⟩
    simp only [Bool.false_eq_true, ↓reduceIte] at run
    rw [bind_eq_ok] at run
    obtain ⟨left, leftRead, run⟩ := run
    simp only [FactsProofs.int_range_eq, bind_ok] at run
    rw [bind_eq_ok] at run
    obtain ⟨right, rightRead, run⟩ := run
    have leftFits := get_fact_range known leftRead
    have rightFits := get_fact_range known rightRead
    cases left <;> cases right <;> try (cases Result.ok_injective run; exact ⟨safe.slots⟩)
    rename_i a b c d
    change Std.bind (changeSingletonEdge true tested x a b c d)
      (fun first => changeSingletonEdge false first y c d a b) = _ at run
    rw [bind_eq_ok] at run
    obtain ⟨first, narrowed, finish⟩ := run
    exact change_singleton_edge_range
      (change_singleton_edge_range safe leftFits narrowed) rightFits finish

end BeamcProofs.Opt.FullPassSound.Fold
