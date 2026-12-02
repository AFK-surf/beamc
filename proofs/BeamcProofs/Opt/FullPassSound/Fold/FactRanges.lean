import BeamcProofs.Opt.FullPassSound.Fold.PeepholeFresh
import BeamcProofs.Opt.FullPassSound.Fold.ArithmeticTransfer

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

end BeamcProofs.Opt.FullPassSound.Fold
