import BeamcProofs.Opt.FullPassSound.Fold.FactUpdates

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec
open FactsProofs (gamma)

private def TestFact (truth : Prop) (code : U8) : Prop :=
  (code = 1#u8 → truth) ∧ (code = 0#u8 → ¬ truth)

private theorem unknown_test {truth : Prop} : TestFact truth 2#u8 :=
  ⟨fun eq => False.elim ((by decide : (2#u8 : U8) ≠ 1#u8) eq),
    fun eq => False.elim ((by decide : (2#u8 : U8) ≠ 0#u8) eq)⟩

private theorem lt_fact {l r : witness.ValFact} {x y : Int} {test : U8}
    (left : gamma l (.int x)) (right : gamma r (.int y))
    (run : opt.facts.decide_lt l r = ok test) : TestFact (x < y) test := by
  simp only [opt.facts.decide_lt, FactsProofs.int_range_eq, bind_ok] at run
  cases l <;> cases r
  all_goals try solve | exact False.elim left | exact False.elim right
  all_goals try solve | cases Result.ok_injective run; exact unknown_test
  rename_i lower upper low high
  change (if upper < low then ok 1#u8 else if high ≤ lower then ok 0#u8 else ok 2#u8) = ok test at run
  change lower.val ≤ x ∧ x ≤ upper.val at left
  change low.val ≤ y ∧ y ≤ high.val at right
  split at run
  · rename_i separated
    change upper.val < low.val at separated
    cases Result.ok_injective run
    exact ⟨fun _ => by omega, fun eq => False.elim ((by decide : (1#u8 : U8) ≠ 0#u8) eq)⟩
  · split at run
    · rename_i separated
      change high.val ≤ lower.val at separated
      cases Result.ok_injective run
      exact ⟨fun eq => False.elim ((by decide : (0#u8 : U8) ≠ 1#u8) eq), fun _ => by omega⟩
    · cases Result.ok_injective run
      exact unknown_test

private theorem eq_fact {l r : witness.ValFact} {x y : Int} {test : U8}
    (left : gamma l (.int x)) (right : gamma r (.int y))
    (run : opt.facts.decide_eq l r = ok test) : TestFact (x = y) test := by
  cases l <;> cases r
  all_goals try solve | exact False.elim left | exact False.elim right
  all_goals try solve | cases Result.ok_injective run; exact unknown_test
  rename_i lower upper low high
  simp only [opt.facts.decide_eq] at run
  change lower.val ≤ x ∧ x ≤ upper.val at left
  change low.val ≤ y ∧ y ≤ high.val at right
  by_cases singleton : lower = upper ∧ low = high ∧ lower = low
  · obtain ⟨sameLeft, sameRight, together⟩ := singleton
    subst upper
    subst high
    subst low
    simp only [ite_true] at run
    cases Result.ok_injective run
    exact ⟨fun _ => by omega, fun eq => False.elim ((by decide : (1#u8 : U8) ≠ 0#u8) eq)⟩
  · have interval (lowerDisjoint : upper < low ∨ high < lower) : x ≠ y := by
      rcases lowerDisjoint with earlier | later
      · change upper.val < low.val at earlier
        omega
      · change high.val < lower.val at later
        omega
    split at run <;> split at run
    all_goals try (split at run)
    all_goals try (split at run)
    all_goals try (split at run)
    all_goals cases Result.ok_injective run
    all_goals
      first
      | exact unknown_test
      | exact ⟨fun eq => False.elim ((by decide : (0#u8 : U8) ≠ 1#u8) eq),
          fun _ => interval (by first | exact .inl ‹_› | exact .inr ‹_›)⟩
      | exact False.elim (singleton ⟨‹_›, ‹_›, ‹_›⟩)

private theorem bool_fact_valid {truth : Prop} [Decidable truth] {test : U8}
    {fact : witness.ValFact} (correct : TestFact truth test)
    (run : opt.facts.bool_fact test = ok fact) :
    gamma fact (factValue (.bool (decide truth))) := by
  unfold opt.facts.bool_fact at run
  split at run
  · rename_i always
    have holds := correct.1 always
    cases Result.ok_injective run
    simp [holds, factValue, gamma, FactsProofs.atom_true_val]
  · split at run
    · rename_i never
      have fails := correct.2 never
      cases Result.ok_injective run
      simp [fails, factValue, gamma, FactsProofs.atom_false_val]
    · cases Result.ok_injective run
      by_cases holds : truth <;> simp [holds, factValue, gamma]

/-- Integer comparisons derive a valid Boolean fact in the actual
production lattice. The representation of a materialized constant is
checked separately at the instruction rewrite. -/
theorem integer_lt_fact {l r learned : witness.ValFact} {x y : Int} {test : U8}
    (left : gamma l (.int x)) (right : gamma r (.int y))
    (compare : opt.facts.decide_lt l r = ok test)
    (finish : opt.facts.bool_fact test = ok learned) :
    gamma learned (factValue (.bool (decide (x < y)))) :=
  bool_fact_valid (lt_fact left right compare) finish

theorem integer_eq_fact {l r learned : witness.ValFact} {x y : Int} {test : U8}
    (left : gamma l (.int x)) (right : gamma r (.int y))
    (compare : opt.facts.decide_eq l r = ok test)
    (finish : opt.facts.bool_fact test = ok learned) :
    gamma learned (factValue (.bool (decide (x = y)))) :=
  bool_fact_valid (eq_fact left right compare) finish

/-- The fact lattice deliberately shares Float between boxed and raw
values. When the production Float test uses that fact to prove true,
the reference operand must be boxed. The generic Prim check in
opt/wf.rs does not enforce this production frontend invariant. -/
theorem float_type_test_fact {input output : FullVal} {claim learned : witness.ValFact}
    {test : U8} {runtime : Runtime World} {caller : Nat}
    {process after : Process World} {trace : Trace}
    (known : gamma claim (factValue input))
    (boxed : claim = .Float → ∃ bits, input = .floatBits bits)
    (transfer : opt.facts.type_test_fact .Float claim = ok test)
    (inferred : opt.facts.bool_fact test = ok learned)
    {rep : Bool}
    (actual : Prim.eval runtime caller process (.isFloat rep) [input] = .values [output] after trace) :
    gamma learned (factValue output) := by
  classical
  let isBoxed (v : FullVal) : Prop := ∃ bits, v = .floatBits bits
  have result : output = FullVal.ofBool rep (decide (isBoxed input)) := by
    cases input <;> have equal := (List.cons.inj (PrimOutcome.values.inj actual).1).1.symm <;>
      simpa [isBoxed] using equal
  rw [result, factValue_ofBool]
  apply bool_fact_valid (truth := isBoxed input) _ inferred
  cases claim <;> simp only [opt.facts.type_test_fact] at transfer <;>
    cases Result.ok_injective transfer
  · exact unknown_test
  all_goals try
    exact ⟨fun impossible => False.elim ((by decide : (0#u8 : U8) ≠ 1#u8) impossible),
        fun _ floated => by
          obtain ⟨bits, rfl⟩ := floated
          exact known⟩
  exact ⟨fun _ => boxed rfl, fun impossible =>
    False.elim ((by decide : (1#u8 : U8) ≠ 0#u8) impossible)⟩

end BeamcProofs.Opt.FullPassSound.Fold
