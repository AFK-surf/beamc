import BeamcProofs.Opt.FullPassSound.Gvn.Dfs

namespace BeamcProofs.Opt.FullPassSound

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.Opt
open BeamcProofs.Ssa (add1_ok bind_eq_ok)

private theorem swapped_lookup {before after : Slice U32} {left right : Usize}
    (inLeft : left.val < before.val.length) (inRight : right.val < before.val.length)
    (run : core.slice.Slice.swap before left right = ok after) :
    after.val.length = before.val.length ∧ ∀ index < before.val.length,
      after.val[index]? = before.val[if index = left.val then right.val
        else if index = right.val then left.val else index]? := by
  have spec := core.slice.Slice.swap_spec before left right inLeft inRight
  rw [run] at spec
  obtain ⟨length, atLeft, atRight, others⟩ := (WP.spec_ok after).mp spec
  change after.val.length = before.val.length at length
  refine ⟨length, fun index inside => ?_⟩
  have still : index < after.val.length := by rwa [length]
  by_cases first : index = left.val
  · subst index
    rw [ite_eq_left rfl, List.getElem?_eq_getElem still, List.getElem?_eq_getElem inRight]
    congr 1
    simpa only [getElem!_pos after.val left.val still, getElem!_pos before.val right.val inRight] using atLeft
  · rw [ite_eq_right first]
    by_cases second : index = right.val
    · subst index
      rw [ite_eq_left rfl, List.getElem?_eq_getElem still, List.getElem?_eq_getElem inLeft]
      congr 1
      simpa only [getElem!_pos after.val right.val still, getElem!_pos before.val left.val inLeft] using atRight
    · rw [ite_eq_right second, List.getElem?_eq_getElem still, List.getElem?_eq_getElem inside]
      congr 1
      simpa only [getElem!_pos after.val index still, getElem!_pos before.val index inside] using
        others index first second

/-- The actual RPO reversal preserves the exact traversal order. -/
theorem production_reverse_order {before after : Slice U32}
    (run : opt.cfg.reverse_in_place before = ok after) : after.val = before.val.reverse := by
  let size := before.val.length
  let reflected := fun index : Nat => size - 1 - index
  let expected := fun cursor index : Nat =>
    if index < cursor ∨ reflected index < cursor then reflected index else index
  let partialOrder (values : Slice U32) (cursor : Nat) : Prop :=
    values.val.length = size ∧ ∀ index < size,
      values.val[index]? = before.val[expected cursor index]?
  have half_value (half : Usize) (computed : before.len / 2#usize = ok half) :
      half.val = size / 2 := by
    have arithmetic := Usize.div_spec before.len (y := 2#usize) (by simp)
    rw [computed] at arithmetic
    simpa only [size, Slice.len_val, UScalar.ofNatCore_val_eq] using (WP.spec_ok half).mp arithmetic
  unfold opt.cfg.reverse_in_place opt.cfg.reverse_in_place_loop at run
  refine Extracted.loop_partial _ (fun (row, cursor) => partialOrder row cursor.val)
    (fun row => row.val = before.val.reverse) ?_ _
    ⟨rfl, fun _ _ => by simp [expected]⟩ _ run
  rintro ⟨values, cursor⟩ ⟨length, agrees⟩
  constructor
  · intro result done
    simp only [opt.cfg.reverse_in_place_loop.body, bind_eq_ok] at done
    obtain ⟨half, divided, done⟩ := done
    split at done
    · simp [bind_eq_ok] at done
    · rename_i noMore
      cases ControlFlow.done.inj (Result.ok_injective done)
      have lower : size / 2 ≤ cursor.val := by
        rw [← half_value half divided]
        exact Nat.le_of_not_gt noMore
      apply List.ext_getElem?
      intro index
      by_cases inside : index < size
      · rw [agrees index inside, List.getElem?_reverse inside]
        have correct : expected cursor.val index = reflected index := by
          unfold expected
          split
          · rfl
          · rename_i untouched
            dsimp [reflected] at untouched ⊢
            omega
        rw [correct]
      · rw [List.getElem?_eq_none (by rw [length]; omega),
          List.getElem?_eq_none (by rw [List.length_reverse]; exact Nat.le_of_not_gt inside)]
  · rintro ⟨next, advanced⟩ step
    simp only [opt.cfg.reverse_in_place_loop.body, bind_eq_ok] at step
    obtain ⟨half, divided, step⟩ := step
    split at step
    · rename_i more
      simp only [bind_eq_ok] at step
      obtain ⟨last, lastChecked, other, otherChecked, swapped, swappedBy, later, advance, step⟩ := step
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective step))
      have beforeHalf : cursor.val < size / 2 := by
        rw [← half_value half divided]
        exact more
      have lastValue : last.val = size - 1 := by
        have arithmetic := UScalar.sub_equiv before.len 1#usize
        rw [lastChecked] at arithmetic
        simp at arithmetic
        dsimp [size]
        omega
      have reflectedValue : other.val = reflected cursor.val := by
        have arithmetic := UScalar.sub_equiv last cursor
        rw [otherChecked] at arithmetic
        simp at arithmetic
        dsimp [reflected]
        omega
      have firstIn : cursor.val < size := by omega
      have otherIn : other.val < size := by
        dsimp [reflected] at reflectedValue
        omega
      obtain ⟨same, slots⟩ := swapped_lookup (length.symm ▸ firstIn) (length.symm ▸ otherIn) swappedBy
      refine ⟨same.trans length, ?_⟩
      intro index inside
      have agreeSlot := slots index (by rwa [length])
      have eitherIn : (if index = cursor.val then other.val else
          if index = other.val then cursor.val else index) < size := by
        split
        · exact otherIn
        · split
          · exact firstIn
          · exact inside
      rw [agreeSlot, agrees _ eitherIn, add1_ok _ _ advance]
      congr 1
      by_cases first : index = cursor.val
      · subst index
        rw [ite_eq_left rfl]
        have right : expected cursor.val other.val = other.val := by
          unfold expected
          rw [ite_eq_right]
          dsimp [reflected] at reflectedValue ⊢
          omega
        rw [right, reflectedValue]
        unfold expected
        rw [ite_eq_left (.inl (Nat.lt_succ_self _))]
      · rw [ite_eq_right first]
        by_cases second : index = other.val
        · subst index
          rw [ite_eq_left rfl]
          have left : expected cursor.val cursor.val = cursor.val := by
            unfold expected
            rw [ite_eq_right]
            dsimp [reflected]
            omega
          have right : expected (cursor.val + 1) other.val = cursor.val := by
            unfold expected
            have reflectedBack : reflected other.val = cursor.val := by
              dsimp [reflected] at reflectedValue ⊢
              omega
            rw [reflectedBack, ite_eq_left (.inr (by omega))]
          rw [left, right]
        · rw [ite_eq_right second]
          have same : (index < cursor.val ∨ reflected index < cursor.val) ↔
              (index < cursor.val + 1 ∨ reflected index < cursor.val + 1) := by
            dsimp [reflected] at reflectedValue ⊢
            omega
          simp only [expected, same]
    · simp at step

end BeamcProofs.Opt.FullPassSound
