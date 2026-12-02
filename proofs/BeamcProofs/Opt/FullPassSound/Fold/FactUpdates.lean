import BeamcProofs.Opt.FullPassSound.Shared.ArithmeticFacts
import BeamcProofs.Opt.Extracted.Dce
import BeamcProofs.Opt.EscapeCommon

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok vidx_ok cast_usize add1_ok)
open BeamcProofs.Opt.Escape (vidx_mut_ok)
open Spec (FullVal)
open FactsProofs (gamma V)

abbrev FactRows := alloc.vec.Vec (alloc.vec.Vec witness.ValFact)

/-- Forget only the machine representation of values in the production fact lattice. -/
def factValue : FullVal → V
  | .int n => .int n
  | .i64 n => .int n.toInt
  | .atom id => .atom id
  | .bool false => .atom 0
  | .bool true => .atom 1
  | .nil => .nil
  | .tuple values => .tuple values.length
  | .floatBits _ | .f64 _ => .float
  | _ => .other

/-- A fact holds for all values realized in the indicated SSA slot. The
realization relation can include multiple visits and recursive activations. -/
def ValueFacts (realized : Nat → Nat → FullVal → Prop) (rows : FactRows) : Prop :=
  ∀ {function id row fact value}, rows.val[function]? = some row →
    row.val[id]? = some fact → realized function id value → gamma fact (factValue value)

private theorem meet_valid {a b merged : witness.ValFact} {value : V}
    (left : gamma a value) (right : gamma b value)
    (merge : opt.fold.meet a b = ok merged) : gamma merged value := by
  obtain ⟨fact, result, sound⟩ := FactsProofs.meet_sound a b value left right
  change opt.facts.meet a b = ok merged at merge
  rw [result] at merge
  cases Result.ok_injective merge
  exact sound

/-- A single production meet can change only the corresponding value's fact. -/
theorem meet_value_facts {realized : Nat → Nat → FullVal → Prop}
    {rows : FactRows} {fi id : Usize} {row : alloc.vec.Vec witness.ValFact}
    {current learned result : witness.ValFact}
    (sound : ValueFacts realized rows) (rowAt : rows.val[fi.val]? = some row)
    (currentAt : row.val[id.val]? = some current)
    (valid : ∀ value, realized fi.val id.val value → gamma learned (factValue value))
    (merge : opt.fold.meet current learned = ok result) :
    ValueFacts realized (rows.set fi (row.set id result)) := by
  intro function slot entry fact value found has witnessed
  rw [alloc.vec.Vec.set_val_eq] at found
  by_cases selected : function = fi.val
  · subst function
    rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp rowAt).1] at found
    cases Option.some.inj found
    rw [alloc.vec.Vec.set_val_eq] at has
    by_cases same : slot = id.val
    · subst slot
      rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp currentAt).1] at has
      cases Option.some.inj has
      exact meet_valid (sound rowAt currentAt witnessed) (valid value witnessed) merge
    · rw [List.getElem?_set_ne (Ne.symm same)] at has
      exact sound rowAt has witnessed
  · rw [List.getElem?_set_ne (Ne.symm selected)] at found
    exact sound found has witnessed

/-- Facts in the two temporary vectors are aligned with the corresponding
production instruction definitions. -/
def TransferFacts (realized : Nat → Nat → FullVal → Prop) (fi : Usize)
    (destinations : alloc.vec.Vec ssa.ValId) (results : alloc.vec.Vec witness.ValFact) : Prop :=
  ∀ {index : Nat} {dst : ssa.ValId} {fact : witness.ValFact} {value : FullVal}, destinations.val[index]? = some dst →
    results.val[index]? = some fact → realized fi.val dst.val value → gamma fact (factValue value)

private theorem at_of_index {α : Type} {items : alloc.vec.Vec α} {i : Usize} {item : α}
    (read : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) items i = ok item) :
    items.val[i.val]? = some item := by
  obtain ⟨inside, rfl⟩ := vidx_ok _ _ _ read
  exact List.getElem?_eq_some_iff.mpr ⟨inside, rfl⟩

/-- The extracted instruction sweep combines the old table with the transfer
facts for the same SSA destinations. -/
theorem merge_instruction_facts {realized : Nat → Nat → FullVal → Prop}
    {fi k : Usize} {rows updated : FactRows}
    {destinations : alloc.vec.Vec ssa.ValId} {results : alloc.vec.Vec witness.ValFact}
    (sound : ValueFacts realized rows)
    (learned : TransferFacts realized fi destinations results)
    (run : opt.fold.rederive_loop0_loop1_loop0 fi rows results destinations k = ok updated) :
    ValueFacts realized updated := by
  unfold opt.fold.rederive_loop0_loop1_loop0 at run
  refine Extracted.loop_partial _ (fun state => ValueFacts realized state.1)
    (ValueFacts realized) ?_ _ (show ValueFacts realized rows from sound) _ run
  rintro ⟨values, index⟩ current
  constructor
  · intro final done
    change opt.fold.rederive_loop0_loop1_loop0.body fi results destinations values index =
      ok (.done final) at done
    simp only [opt.fold.rederive_loop0_loop1_loop0.body] at done
    split at done
    · split at done
      · simp [lift, bind_eq_ok] at done
      · cases Result.ok_injective done
        exact current
    · cases Result.ok_injective done
      exact current
  · intro next step
    change opt.fold.rederive_loop0_loop1_loop0.body fi results destinations values index =
      ok (.cont next) at step
    simp only [opt.fold.rederive_loop0_loop1_loop0.body] at step
    split at step
    swap
    · cases Result.ok_injective step
    split at step
    swap
    · cases Result.ok_injective step
    simp only [lift, bind_ok] at step
    rw [bind_eq_ok] at step
    obtain ⟨dst, dstRead, step⟩ := step
    rw [bind_eq_ok] at step
    obtain ⟨row, rowRead, step⟩ := step
    rw [bind_eq_ok] at step
    obtain ⟨old, oldRead, step⟩ := step
    rw [bind_eq_ok] at step
    obtain ⟨fact, factRead, step⟩ := step
    rw [bind_eq_ok] at step
    obtain ⟨result, merge, step⟩ := step
    rw [bind_eq_ok] at step
    obtain ⟨⟨row', put⟩, rowMut, step⟩ := step
    change Std.bind (alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice _)
      row' (UScalar.cast .Usize dst)) _ = _ at step
    rw [bind_eq_ok] at step
    obtain ⟨⟨previous, putFact⟩, factMut, step⟩ := step
    change Std.bind (index + 1#usize) _ = _ at step
    rw [bind_eq_ok] at step
    obtain ⟨index', _, step⟩ := step
    obtain ⟨rowInside, rowValue, rfl⟩ := vidx_mut_ok _ _ _ _ rowMut
    obtain ⟨_, _, rfl⟩ := vidx_mut_ok _ _ _ _ factMut
    have rowAt := at_of_index rowRead
    have sameRow : row = row' := Option.some.inj
      (rowAt.symm.trans (List.getElem?_eq_some_iff.mpr ⟨rowInside, rowValue.symm⟩))
    have slotRow : values.val[fi.val] = row := rowValue.symm.trans sameRow.symm
    subst row'
    cases Result.ok_injective step
    change ValueFacts realized (values.set fi (values.val[fi.val].set (UScalar.cast .Usize dst) result))
    rw [slotRow]
    refine meet_value_facts (realized := realized) current rowAt (at_of_index oldRead) ?_ merge
    intro value witnessed
    have id : (UScalar.cast .Usize dst).val = dst.val := cast_usize dst
    exact learned (at_of_index dstRead) (at_of_index factRead) (id ▸ witnessed)

end BeamcProofs.Opt.FullPassSound.Fold
