import BeamcProofs.Opt.FullPassSound.Fold.PeepholeFresh
import BeamcProofs.Opt.FullPassSound.Fold.ArithmeticTransfer
import BeamcProofs.Opt.FullPassSound.Shared.ArithmeticFacts

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok)
open FactsProofs (leq_eq)
open Spec (fixMin fixMax)

/-- This is the check applied to value and return witnesses by production
facts::well_formed and check_rounds (opt/facts.rs:34–39 and 1405–1425). -/
def FactWellFormed : witness.ValFact → Prop
  | .SmallInt lo hi => fixMin ≤ lo.val ∧ lo.val ≤ hi.val ∧ hi.val ≤ fixMax
  | _ => True

def FactRowsWellFormed (rows : FactRows) : Prop :=
  ∀ {fi id : Nat} {row : alloc.vec.Vec witness.ValFact} {fact : witness.ValFact},
    rows.val[fi]? = some row → row.val[id]? = some fact → FactWellFormed fact

def FactsWellFormed (facts : opt.facts.Facts) : Prop :=
  FactRowsWellFormed facts.vals ∧ FactRowsWellFormed facts.rets

theorem production_fact_well_formed {fact : witness.ValFact}
    (checked : opt.facts.well_formed fact = ok true) : FactWellFormed fact := by
  cases fact <;> try trivial
  case SmallInt lo hi =>
    simp only [opt.facts.well_formed] at checked
    split at checked
    swap
    · cases Result.ok_injective checked
    rename_i ordered
    rw [bind_eq_ok] at checked
    obtain ⟨lower, readLower, checked⟩ := checked
    split at checked
    swap
    · cases Result.ok_injective checked
    rename_i floor
    rw [bind_eq_ok] at checked
    obtain ⟨upper, readUpper, checked⟩ := checked
    have low := (WP.spec_ok lower).mp (readLower ▸ FactsProofs.fix_min_spec)
    have high := (WP.spec_ok upper).mp (readUpper ▸ FactsProofs.fix_max_spec)
    have ceiling := of_decide_eq_true (Result.ok_injective checked)
    change lower.val ≤ lo.val at floor
    change lo.val ≤ hi.val at ordered
    change hi.val ≤ upper.val at ceiling
    rw [low] at floor
    rw [high] at ceiling
    exact ⟨floor, ordered, ceiling⟩

theorem produced_small_well_formed {lo hi : I64} {fact : witness.ValFact}
    (run : opt.facts.small lo hi = ok (some fact)) : FactWellFormed fact := by
  have spec := FactsProofs.small_spec lo hi
  rw [run, WP.spec_ok] at spec
  obtain ⟨rfl, range⟩ := spec fact rfl
  exact range

theorem fix_range_well_formed {fact : witness.ValFact}
    (run : opt.facts.FIX_RANGE = ok fact) : FactWellFormed fact := by
  unfold opt.facts.FIX_RANGE at run
  rw [bind_eq_ok] at run
  obtain ⟨lo, lower, run⟩ := run
  rw [bind_eq_ok] at run
  obtain ⟨hi, upper, run⟩ := run
  have loVal := (WP.spec_ok lo).mp (lower ▸ FactsProofs.fix_min_spec)
  have hiVal := (WP.spec_ok hi).mp (upper ▸ FactsProofs.fix_max_spec)
  cases Result.ok_injective run
  show fixMin ≤ lo.val ∧ lo.val ≤ hi.val ∧ hi.val ≤ fixMax
  rw [loVal, hiVal]
  decide

theorem meet_well_formed {a b c : witness.ValFact} (left : FactWellFormed a)
    (right : FactWellFormed b) (run : opt.fold.meet a b = ok c) :
    FactWellFormed c := by
  change opt.facts.meet a b = _ at run
  unfold opt.facts.meet at run
  simp only [leq_eq, bind_ok] at run
  split at run
  · cases Result.ok_injective run
    exact left
  split at run
  · cases Result.ok_injective run
    exact right
  cases a <;> cases b <;> try (cases Result.ok_injective run; assumption)
  case SmallInt.SmallInt a b c d _ _ =>
    change Std.bind (if a > c then ok a else ok c)
      (fun lo => Std.bind (if b < d then ok b else ok d)
        (fun hi => if lo ≤ hi then ok (witness.ValFact.SmallInt lo hi) else ok (.SmallInt a b))) = _ at run
    rw [bind_eq_ok] at run
    obtain ⟨lo, l, run⟩ := run
    rw [bind_eq_ok] at run
    obtain ⟨hi, h, run⟩ := run
    split at run
    swap
    · cases Result.ok_injective run
      exact left
    rename_i ordered
    cases Result.ok_injective run
    refine ⟨?_, ordered, ?_⟩
    · split at l
      · cases Result.ok_injective l
        exact left.1
      · cases Result.ok_injective l
        exact right.1
    · split at h
      · cases Result.ok_injective h
        exact left.2.2
      · cases Result.ok_injective h
        exact right.2.2

theorem join_well_formed {a b c : witness.ValFact} (left : FactWellFormed a)
    (right : FactWellFormed b) (run : opt.facts.join a b = ok c) :
    FactWellFormed c := by
  rw [FactsProofs.join_eq] at run
  cases Result.ok_injective run
  rcases FactsProofs.joinP_cases a b with ⟨toRight, _⟩ | ⟨toLeft, _⟩ |
    ⟨l1, h1, l2, h2, rfl, rfl, hull⟩ | ⟨_, _, _, _, _, _, _, boolean⟩ | ⟨any, _⟩
  · exact toRight.symm ▸ right
  · exact toLeft.symm ▸ left
  · rw [hull]
    unfold FactsProofs.hull
    change fixMin ≤ l1.val ∧ l1.val ≤ h1.val ∧ h1.val ≤ fixMax at left
    change fixMin ≤ l2.val ∧ l2.val ≤ h2.val ∧ h2.val ≤ fixMax at right
    split <;> split
    all_goals simp only [FactWellFormed]
    all_goals scalar_tac
  · rw [boolean]
    trivial
  · rw [any]
    trivial

theorem proven_small_well_formed {op : U8} {l r learned : witness.ValFact}
    (run : opt.facts.arith_proven_small op l r = ok (some learned)) : FactWellFormed learned := by
  have sound := FactsProofs.arith_proven_small_sound op l r
  rw [run, WP.spec_ok] at sound
  obtain ⟨_, _, rfl, low, ordered, high, _⟩ := sound learned rfl
  exact ⟨low, ordered, high⟩

theorem arithmetic_well_formed {op : U8} {a b learned : witness.ValFact} {checked : Bool}
    (run : opt.facts.arith_fact op a b checked = ok learned) :
    FactWellFormed learned := by
  unfold opt.facts.arith_fact at run
  rw [bind_eq_ok] at run
  obtain ⟨proven, found, run⟩ := run
  cases proven with
  | some fact =>
    cases Result.ok_injective run
    exact proven_small_well_formed found
  | none =>
    cases checked
    · cases Result.ok_injective run
      trivial
    · simp only [ite_true, FactsProofs.int_range_eq, bind_ok] at run
      cases a <;> cases b <;> try exact fix_range_well_formed run
      rw [bind_eq_ok] at run
      obtain ⟨range, _, run⟩ := run
      cases range with
      | none => exact fix_range_well_formed run
      | some pair =>
        obtain ⟨lo, hi⟩ := pair
        change Std.bind opt.facts.FIX_MIN _ = _ at run
        rw [bind_eq_ok] at run
        obtain ⟨lower, _, run⟩ := run
        rw [bind_eq_ok] at run
        obtain ⟨floor, _, run⟩ := run
        rw [bind_eq_ok] at run
        obtain ⟨upper, _, run⟩ := run
        rw [bind_eq_ok] at run
        obtain ⟨ceiling, _, run⟩ := run
        rw [bind_eq_ok] at run
        obtain ⟨clamped, made, run⟩ := run
        cases clamped with
        | none => exact fix_range_well_formed run
        | some fact =>
          cases Result.ok_injective run
          exact produced_small_well_formed made

theorem new_value_preserves_fact_ranges {f updated : ssa.SsaFunction} {facts learned : opt.facts.Facts}
    {fi : Usize} {ty : ssa.ValType} {fact : witness.ValFact} {id : ssa.ValId}
    (run : opt.rewrite.new_val f facts fi ty fact = ok (id, updated, learned))
    (before : FactsWellFormed facts) (inserted : FactWellFormed fact) :
    FactsWellFormed learned := by
  obtain ⟨_, _, _, old, new, read, contents, rfl⟩ := new_value_shape run
  refine ⟨?_, before.2⟩
  intro fn index row value atFn atIndex
  change (facts.vals.set fi new).val[fn]? = some row at atFn
  rw [alloc.vec.Vec.set_val_eq] at atFn
  by_cases same : fn = fi.val
  · subst fn
    rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp read).1] at atFn
    cases Option.some.inj atFn
    rw [contents, List.getElem?_append] at atIndex
    split at atIndex
    · exact before.1 read atIndex
    · cases h : index - old.val.length with
      | zero =>
        rw [h] at atIndex
        cases Option.some.inj atIndex
        exact inserted
      | succ offset => simp [h] at atIndex
  · rw [List.getElem?_set_ne (Ne.symm same)] at atFn
    exact before.1 atFn atIndex

/-- A proven-small arithmetic certificate over well-formed operand facts
keeps both operands and the exact result fixnums: the fast path of checked
`Term` arithmetic is taken. -/
theorem fixnum_of_proven_small {op : Spec.I64Op} {l r learned : witness.ValFact} {a b : Int}
    (certified : opt.facts.arith_proven_small (i64ArithmeticCode op) l r = ok (some learned))
    (formedLeft : FactWellFormed l) (formedRight : FactWellFormed r)
    (leftValue : FactsProofs.gamma l (.int a)) (rightValue : FactsProofs.gamma r (.int b)) :
    fixMin ≤ a ∧ a ≤ fixMax ∧ fixMin ≤ b ∧ b ≤ fixMax ∧
      fixMin ≤ op.eval a b ∧ op.eval a b ≤ fixMax := by
  have operands := FactsProofs.arith_proven_small_operands (i64ArithmeticCode op) l r
  rw [certified, WP.spec_ok] at operands
  obtain ⟨⟨lo₁, hi₁, rfl⟩, ⟨lo₂, hi₂, rfl⟩⟩ := operands learned rfl
  have sound := FactsProofs.arith_proven_small_sound (i64ArithmeticCode op)
    (.SmallInt lo₁ hi₁) (.SmallInt lo₂ hi₂)
  rw [certified, WP.spec_ok] at sound
  obtain ⟨lo, hi, -, low, -, high, bounds⟩ := sound learned rfl
  have result := bounds a b leftValue rightValue
  have select : FactsProofs.opInt (i64ArithmeticCode op) a b = op.eval a b := by cases op <;> rfl
  rw [select] at result
  simp only [FactWellFormed] at formedLeft formedRight
  simp only [FactsProofs.gamma] at leftValue rightValue
  simp only [fixMin, fixMax] at formedLeft formedRight ⊢
  omega

theorem fact_well_formed_of_val {facts : opt.facts.Facts} {fi : Usize} {id : ssa.ValId}
    {fact : witness.ValFact} (formed : FactRowsWellFormed facts.vals)
    (read : opt.facts.Facts.val facts fi id = ok fact) : FactWellFormed fact := by
  unfold opt.facts.Facts.val at read
  rw [BeamcProofs.Ssa.bind_eq_ok] at read
  obtain ⟨row, location, read⟩ := read
  obtain ⟨inside, stored⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ location
  rw [FactsCheckProofs.get_eq, FactsCheckProofs.deref_val] at read
  have exactFact := Result.ok_injective read
  unfold FactsCheckProofs.getP at exactFact
  cases selected : row.val[id.val]? with
  | some entry =>
    simp only [List.getD_eq_getElem?_getD, selected, Option.getD_some] at exactFact
    exact exactFact ▸ formed (List.getElem?_eq_some_iff.mpr ⟨inside, stored.symm⟩) selected
  | none =>
    simp only [List.getD_eq_getElem?_getD, selected, Option.getD_none] at exactFact
    exact exactFact ▸ trivial

end BeamcProofs.Opt.FullPassSound.Fold
