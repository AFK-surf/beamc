import BeamcProofs.Opt.FullPassSound.Licm.RankLoops
import BeamcProofs.Opt.FullPassSound.Gvn.Children

namespace BeamcProofs.Opt.FullPassSound.Licm

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.Opt
open BeamcProofs.Ssa (add1_ok bind_eq_ok cast_usize vidx_ok)
open BeamcProofs.Opt.Escape (vidx_mut_ok)
open Gvn (ProductionChildRows RowOrder RowWidth rowOrder_of_widths)

private abbrev Words := alloc.vec.Vec U32

private theorem read_word {words : Words} {i : Usize} {value : U32}
    (read : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _) words i = ok value) :
    words.val[i.val]? = some value := by
  obtain ⟨inside, atI⟩ := vidx_ok _ _ _ read
  rw [List.getElem?_eq_getElem inside, ← atI]

private theorem add_word {x y sum : U32} (added : x + y = ok sum) :
    sum.val = x.val + y.val := by
  have spec := UScalar.add_equiv x y
  rw [added] at spec
  simpa using spec.2.1

private def rpoChildAt (rpo parents : Words) (rank : Nat) : Option (U32 × U32) := do
  let node ← rpo.val[rank]?
  let parent ← parents.val[node.val]?
  if parent = opt.cfg.NONE then none else some (parent, node)

private def countRpoChildren (rpo parents : Words) (target : U32) (cursor : Nat) : Nat → Nat
  | 0 => 0
  | rest + 1 =>
    (if ((rpoChildAt rpo parents cursor).map Prod.fst) = some target then 1 else 0) +
      countRpoChildren rpo parents target (cursor + 1) rest

private theorem count_block_children {rpo parents initial output : Words} {begin : Usize}
    (run : opt.cfg.build_graph_loop5 rpo begin parents initial = ok output) :
    output.val.length = initial.val.length ∧ output.val[0]? = initial.val[0]? ∧
    ∀ target original : U32, initial.val[target.val + 1]? = some original →
      (output.val[target.val + 1]?).map UScalar.val =
        some (original.val + countRpoChildren rpo parents target begin.val (rpo.val.length - begin.val)) := by
  let rest (target : U32) (cursor : Nat) :=
    countRpoChildren rpo parents target cursor (rpo.val.length - cursor)
  let good (counts : Words) (cursor : Nat) :=
    counts.val.length = initial.val.length ∧ counts.val[0]? = initial.val[0]? ∧
    ∀ target original : U32, initial.val[target.val + 1]? = some original →
      ∃ current : U32, counts.val[target.val + 1]? = some current ∧
        current.val + rest target cursor = original.val + rest target begin.val
  unfold opt.cfg.build_graph_loop5 at run
  refine Extracted.loop_partial _
    (fun (cursor, counts) => good counts cursor.val)
    (fun counts => counts.val.length = initial.val.length ∧ counts.val[0]? = initial.val[0]? ∧
      ∀ target original : U32, initial.val[target.val + 1]? = some original →
        (counts.val[target.val + 1]?).map UScalar.val = some (original.val + rest target begin.val))
    ?_ _ ⟨rfl, rfl, fun _ original atOriginal => ⟨original, atOriginal, rfl⟩⟩ _ run
  rintro ⟨cursor, counts⟩ ⟨countLength, zero, counted⟩
  constructor
  · intro answer done
    simp only [opt.cfg.build_graph_loop5.body] at done
    split at done
    · simp [bind_eq_ok, lift, bind_ok] at done
    · rename_i exhausted
      cases ControlFlow.done.inj (Result.ok_injective done)
      have closed : rpo.val.length ≤ cursor.val := by
        simpa only [alloc.vec.Vec.len_val] using Nat.le_of_not_gt exhausted
      refine ⟨countLength, zero, fun target original found => ?_⟩
      obtain ⟨current, lookup, numeric⟩ := counted target original found
      rw [lookup, Option.map_some]
      congr 1
      simpa [rest, countRpoChildren, Nat.sub_eq_zero_of_le closed] using numeric
  · rintro ⟨later, next⟩ step
    simp only [opt.cfg.build_graph_loop5.body] at step
    split at step
    · rename_i inRpo
      simp only [bind_eq_ok, lift, bind_ok] at step
      obtain ⟨node, nodeRead, parent, parentRead, updated, updatedBy, _, advanced, step⟩ := step
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective step))
      have inside : cursor.val < rpo.val.length := by simpa using inRpo
      have nodeAt : rpo.val[cursor.val]? = some node := read_word nodeRead
      have parentAt : parents.val[node.val]? = some parent := by
        simpa only [cast_usize] using read_word parentRead
      have found : rpoChildAt rpo parents cursor.val =
          if parent = opt.cfg.NONE then none else some (parent, node) := by
        simp [rpoChildAt, nodeAt, parentAt]
      have advanceCount : rpo.val.length - cursor.val =
          (rpo.val.length - (cursor.val + 1)) + 1 := by omega
      have restAt (target : U32) :
          rest target cursor.val =
            (if ((rpoChildAt rpo parents cursor.val).map Prod.fst) = some target then 1 else 0) +
              rest target (cursor.val + 1) := by
        simp only [rest]
        conv_lhs => rw [advanceCount, countRpoChildren]
      have laterAt := add1_ok _ _ advanced
      by_cases ignored : parent = opt.cfg.NONE
      · simp only [ignored, bne_self_eq_false, Bool.false_eq_true, ite_false] at updatedBy
        cases Result.ok_injective updatedBy
        refine ⟨countLength, zero, fun target original lookup => ?_⟩
        obtain ⟨current, currentAt, numeric⟩ := counted target original lookup
        refine ⟨current, currentAt, ?_⟩
        rw [restAt, found] at numeric
        simpa [ignored, laterAt] using numeric
      · have live : (parent != opt.cfg.NONE) = true := by
          simpa using (fun eq => ignored (UScalar.eq_of_val_eq eq) : parent.val ≠ opt.cfg.NONE.val)
        simp only [live, ite_true, bind_eq_ok] at updatedBy
        obtain ⟨slot, slotAdded, ⟨old, put⟩, oldRead, tail⟩ := updatedBy
        obtain ⟨slotValid, recorded, rfl⟩ := vidx_mut_ok _ _ _ _ oldRead
        obtain ⟨new, added, updatedBy⟩ := (bind_eq_ok _ _ _).mp tail
        cases Result.ok_injective updatedBy
        have slotAt : slot.val = parent.val + 1 := by rw [add1_ok _ _ slotAdded, cast_usize]
        have stored : counts.val[slot.val]? = some old := by
          rw [List.getElem?_eq_getElem slotValid, ← recorded]
        have increment : new.val = old.val + 1 := by simpa using add_word added
        refine ⟨by simpa only [alloc.vec.Vec.set_val_eq, List.length_set] using countLength, ?_, ?_⟩
        · rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_ne (by omega : slot.val ≠ 0)]
          exact zero
        · intro target original lookup
          obtain ⟨current, currentAt, numeric⟩ := counted target original lookup
          simp only [restAt, found, ite_eq_right ignored, Option.map_some, Option.some.injEq] at numeric
          by_cases same : target = parent
          · subst target
            have currentIs := Option.some.inj (stored.symm.trans (slotAt.symm ▸ currentAt))
            rw [← currentIs] at numeric
            refine ⟨new, ?_, ?_⟩
            · rw [alloc.vec.Vec.set_val_eq, ← slotAt, List.getElem?_set_self slotValid]
            · simp only [ite_true] at numeric
              simp only [laterAt, increment]
              omega
          · have elsewhere : slot.val ≠ target.val + 1 := by
              intro eq; exact same (UScalar.eq_of_val_eq (by omega))
            refine ⟨current, ?_, ?_⟩
            · rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_ne elsewhere]
              exact currentAt
            · simpa [Ne.symm same, laterAt] using numeric
    · simp at step

private def RpoChildRowState (rpo parents offsets fill children : Words)
    (begin cursor : Nat) (target : U32) : Prop :=
  ∃ first stop next : U32,
    offsets.val[target.val]? = some first ∧ offsets.val[target.val + 1]? = some stop ∧
    fill.val[target.val]? = some next ∧ first.val ≤ next.val ∧
    next.val + countRpoChildren rpo parents target cursor (rpo.val.length - cursor) = stop.val ∧
    (∀ slot, first.val ≤ slot → slot < next.val → ∀ child : U32,
      children.val[slot]? = some child →
      ∃ rank, begin ≤ rank ∧ rank < cursor ∧ rank < rpo.val.length ∧
        rpoChildAt rpo parents rank = some (target, child)) ∧
    ∀ rank, begin ≤ rank → rank < cursor → ∀ child,
      rpoChildAt rpo parents rank = some (target, child) →
      ∃ slot, first.val ≤ slot ∧ slot < next.val ∧ children.val[slot]? = some child

private theorem fill_block_children
    {rpo parents offsets initialFill initial output : Words} {begin : Usize}
    {total : Nat} (ordered : RowOrder offsets)
    (validParent : ∀ {node parent : U32}, parents.val[node.val]? = some parent →
      parent ≠ opt.cfg.NONE → parent.val < total)
    (initialRows : ∀ parent : U32, parent.val < total →
      RpoChildRowState rpo parents offsets initialFill initial begin.val begin.val parent)
    (run : opt.cfg.build_graph_loop8 initialFill rpo begin parents initial = ok output) :
    (∀ parent : U32, parent.val < total →
      ∀ first stop : U32, offsets.val[parent.val]? = some first →
        offsets.val[parent.val + 1]? = some stop →
        ∀ slot, first.val ≤ slot → slot < stop.val → ∀ child : U32,
          output.val[slot]? = some child →
          ∃ rank, begin.val ≤ rank ∧ rank < rpo.val.length ∧
            rpoChildAt rpo parents rank = some (parent, child)) ∧
    (∀ rank, begin.val ≤ rank → rank < rpo.val.length → ∀ parent child : U32,
      parent.val < total → rpoChildAt rpo parents rank = some (parent, child) →
      ∃ first stop : U32, offsets.val[parent.val]? = some first ∧
        offsets.val[parent.val + 1]? = some stop ∧
        ∃ slot, first.val ≤ slot ∧ slot < stop.val ∧ output.val[slot]? = some child) := by
  let good (cursor : Nat) (fill children : Words) :=
    begin.val ≤ cursor ∧ ∀ parent : U32, parent.val < total →
      RpoChildRowState rpo parents offsets fill children begin.val cursor parent
  let proved (children : Words) :=
    (∀ parent : U32, parent.val < total →
      ∀ first stop : U32, offsets.val[parent.val]? = some first →
        offsets.val[parent.val + 1]? = some stop →
        ∀ slot, first.val ≤ slot → slot < stop.val → ∀ child : U32,
          children.val[slot]? = some child →
          ∃ rank, begin.val ≤ rank ∧ rank < rpo.val.length ∧
            rpoChildAt rpo parents rank = some (parent, child)) ∧
    (∀ rank, begin.val ≤ rank → rank < rpo.val.length → ∀ parent child : U32,
      parent.val < total → rpoChildAt rpo parents rank = some (parent, child) →
      ∃ first stop : U32, offsets.val[parent.val]? = some first ∧
        offsets.val[parent.val + 1]? = some stop ∧
        ∃ slot, first.val ≤ slot ∧ slot < stop.val ∧ children.val[slot]? = some child)
  unfold opt.cfg.build_graph_loop8 at run
  refine Extracted.loop_partial _
    (fun (fill, cursor, children) => good cursor.val fill children) proved
    ?_ _ ⟨Nat.le_refl _, initialRows⟩ _ run
  rintro ⟨fill, cursor, children⟩ ⟨cursorFrom, rows⟩
  constructor
  · intro answer done
    simp only [opt.cfg.build_graph_loop8.body] at done
    split at done
    · simp [bind_eq_ok, lift, bind_ok] at done
    · rename_i exhausted
      cases ControlFlow.done.inj (Result.ok_injective done)
      have closed : rpo.val.length ≤ cursor.val := by
        simpa only [alloc.vec.Vec.len_val] using Nat.le_of_not_gt exhausted
      constructor
      · intro parent valid first stop firstAt stopAt slot lower upper child found
        obtain ⟨left, right, next, atLeft, atRight, _, _, accounted, written, _⟩ := rows parent valid
        have sameStart := Option.some.inj (atLeft.symm.trans firstAt)
        have sameStop := Option.some.inj (atRight.symm.trans stopAt)
        rw [sameStart] at written
        rw [sameStop] at accounted
        have fullyWritten : next.val = stop.val := by
          simpa [Nat.sub_eq_zero_of_le closed, countRpoChildren] using accounted
        obtain ⟨rank, lo, _, hi, childRank⟩ := written slot lower (by omega) child found
        exact ⟨rank, lo, hi, childRank⟩
      · intro rank lower upper parent child valid recorded
        obtain ⟨first, stop, next, firstAt, stopAt, _, _, accounted, _, covered⟩ := rows parent valid
        have complete : next.val = stop.val := by
          simpa [Nat.sub_eq_zero_of_le closed, countRpoChildren] using accounted
        obtain ⟨slot, low, high, read⟩ := covered rank lower (upper.trans_le closed) child recorded
        exact ⟨first, stop, firstAt, stopAt, slot, low, by omega, read⟩
  · rintro ⟨nextFill, later, nextChildren⟩ step
    simp only [opt.cfg.build_graph_loop8.body] at step
    split at step
    · rename_i inRpo
      simp only [bind_eq_ok, lift, bind_ok] at step
      obtain ⟨node, nodeRead, parent, parentRead, ⟨updatedFill, updatedChildren⟩, updatedBy, step⟩ := step
      obtain ⟨_, advanced, finalStep⟩ := (bind_eq_ok _ _ _).mp step
      have heq := ControlFlow.cont.inj (Result.ok_injective finalStep)
      simp only [Prod.mk.injEq] at heq
      obtain ⟨h1, h2, h3⟩ := heq
      subst nextFill later nextChildren
      have inside : cursor.val < rpo.val.length := by simpa using inRpo
      have nodeAt : rpo.val[cursor.val]? = some node := read_word nodeRead
      have parentAt : parents.val[node.val]? = some parent := by
        simpa only [cast_usize] using read_word parentRead
      have found : rpoChildAt rpo parents cursor.val =
          if parent = opt.cfg.NONE then none else some (parent, node) := by
        simp [rpoChildAt, nodeAt, parentAt]
      have advanceCount : rpo.val.length - cursor.val =
          (rpo.val.length - (cursor.val + 1)) + 1 := by omega
      have laterAt := add1_ok _ _ advanced
      have restAt (target : U32) :
          countRpoChildren rpo parents target cursor.val (rpo.val.length - cursor.val) =
            (if ((rpoChildAt rpo parents cursor.val).map Prod.fst) = some target then 1 else 0) +
              countRpoChildren rpo parents target (cursor.val + 1) (rpo.val.length - (cursor.val + 1)) := by
        conv_lhs => rw [advanceCount, countRpoChildren]
      by_cases ignored : parent = opt.cfg.NONE
      · simp only [ignored, bne_self_eq_false, Bool.false_eq_true, ite_false] at updatedBy
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective updatedBy)
        refine ⟨by omega, fun target valid => ?_⟩
        obtain ⟨first, stop, next, firstAt, stopAt, fillAt, lower, accounted, written, covered⟩ := rows target valid
        refine ⟨first, stop, next, firstAt, stopAt, fillAt, lower, ?_, ?_, ?_⟩
        · rw [restAt, found] at accounted
          simpa [ignored, laterAt] using accounted
        · intro slot lo hi child read
          obtain ⟨rank, left, right, good, stored⟩ := written slot lo hi child read
          exact ⟨rank, left, by omega, good, stored⟩
        · intro rank began before child recorded
          by_cases prior : rank < cursor.val
          · exact covered rank began prior child recorded
          · have atCursor : rank = cursor.val := by omega
            subst rank
            simp [found, ignored] at recorded
      · have live : (parent != opt.cfg.NONE) = true := by
          simpa using (fun eq => ignored (UScalar.eq_of_val_eq eq) : parent.val ≠ opt.cfg.NONE.val)
        simp only [live, ite_true, bind_eq_ok] at updatedBy
        obtain ⟨position, positionRead, ⟨_, putChild⟩, childSlot, updatedBy⟩ := updatedBy
        obtain ⟨inChildren, _, rfl⟩ := vidx_mut_ok _ _ _ _ childSlot
        obtain ⟨⟨old, putFill⟩, fillSlot, updatedBy⟩ := (bind_eq_ok _ _ _).mp updatedBy
        obtain ⟨inFill, atOld, rfl⟩ := vidx_mut_ok _ _ _ _ fillSlot
        obtain ⟨increased, increment, updatedBy⟩ := (bind_eq_ok _ _ _).mp updatedBy
        obtain ⟨h1, h2⟩ := Prod.mk.inj (Result.ok_injective updatedBy)
        subst h1 h2
        have positionAt : fill.val[(UScalar.cast .Usize parent).val]? = some position :=
          read_word positionRead
        have oldAt : fill.val[(UScalar.cast .Usize parent).val]? = some old := by
          rw [List.getElem?_eq_getElem inFill, ← atOld]
        have oldIsPosition := Option.some.inj (oldAt.symm.trans positionAt)
        have increase : increased.val = position.val + 1 := by
          rw [← oldIsPosition]
          simpa using add_word increment
        have filledBy : children.val.length > position.val := by simpa only [cast_usize] using inChildren
        have childContents :
            (children.set (UScalar.cast .Usize position) node).val =
              children.val.set position.val node := by rw [alloc.vec.Vec.set_val_eq, cast_usize]
        have fillContents :
            (fill.set (UScalar.cast .Usize parent) increased).val = fill.val.set parent.val increased := by
          rw [alloc.vec.Vec.set_val_eq, cast_usize]
        have current : rpoChildAt rpo parents cursor.val = some (parent, node) := by
          rw [found, ite_eq_right ignored]
        obtain ⟨parentFirst, parentStop, _, atParentFirst, atParentStop, parentPosition, parentLower,
          parentBudget, _, _⟩ := rows parent (validParent parentAt ignored)
        have atPosition : fill.val[parent.val]? = some position := by
          simpa only [cast_usize] using positionAt
        have nextEqual := Option.some.inj (parentPosition.symm.trans atPosition)
        rw [nextEqual] at parentLower
        simp only [nextEqual, restAt, current, Option.map_some, ite_true] at parentBudget
        refine ⟨by omega, fun target valid => ?_⟩
        obtain ⟨first, stop, next, firstAt, stopAt, fillAt, lower, counted, written, covered⟩ := rows target valid
        simp only [restAt, current, Option.map_some, Option.some.injEq] at counted
        by_cases same : parent = target
        · subst target
          have currentPosition := Option.some.inj (fillAt.symm.trans atPosition)
          rw [currentPosition] at lower written counted covered
          refine ⟨first, stop, increased, firstAt, stopAt, ?_, by omega, ?_, ?_, ?_⟩
          · rw [fillContents, List.getElem?_set_self (by simpa only [cast_usize] using inFill)]
          · simp only [ite_true] at counted
            simp only [increase, laterAt]
            omega
          · intro slot lo hi child read
            by_cases newEntry : slot = position.val
            · subst slot
              rw [childContents, List.getElem?_set_self filledBy] at read
              obtain rfl := Option.some.inj read
              exact ⟨cursor.val, cursorFrom, by omega, inside, current⟩
            · rw [childContents, List.getElem?_set_ne (Ne.symm newEntry)] at read
              obtain ⟨rank, began, prior, valid, sourced⟩ := written slot lo (by omega) child read
              exact ⟨rank, began, by omega, valid, sourced⟩
          · intro rank began before child recorded
            by_cases prior : rank < cursor.val
            · obtain ⟨slot, lo, hi, read⟩ := covered rank began prior child recorded
              exact ⟨slot, lo, by omega, by rwa [childContents, List.getElem?_set_ne
                (by omega : position.val ≠ slot)]⟩
            · have atCursor : rank = cursor.val := by omega
              subst rank
              have equal : node = child := by simpa only [current, Option.some.injEq, Prod.mk.injEq,
                true_and] using recorded
              refine ⟨position.val, lower, by omega, ?_⟩
              rw [childContents, List.getElem?_set_self filledBy, equal]
        · have disjoint : parent.val ≠ target.val := fun eq => same (UScalar.eq_of_val_eq eq)
          have untouched : position.val < first.val ∨ next.val ≤ position.val := by
            by_cases inEarlier : parent.val < target.val
            · have beforeRow := ordered (by omega) atParentStop firstAt
              exact Or.inl (by omega)
            · have afterRow := ordered (by omega) stopAt atParentFirst
              simp only [ite_eq_right same, Nat.zero_add] at counted
              exact Or.inr (by omega)
          refine ⟨first, stop, next, firstAt, stopAt, ?_, lower, ?_, ?_, ?_⟩
          · rwa [fillContents, List.getElem?_set_ne disjoint]
          · simpa [same, laterAt] using counted
          · intro slot lo hi child read
            rw [childContents, List.getElem?_set_ne (by omega : position.val ≠ slot)] at read
            obtain ⟨rank, began, prior, valid, sourced⟩ := written slot lo hi child read
            exact ⟨rank, began, by omega, valid, sourced⟩
          · intro rank began before child recorded
            by_cases prior : rank < cursor.val
            · obtain ⟨slot, lo, hi, read⟩ := covered rank began prior child recorded
              exact ⟨slot, lo, hi, by rwa [childContents, List.getElem?_set_ne
                (by omega : position.val ≠ slot)]⟩
            · have atCursor : rank = cursor.val := by omega
              subst rank
              exact (same ((Prod.mk.inj (Option.some.inj (current.symm.trans recorded))).1)).elim
    · simp at step

private theorem rpo_child_at_sound {rpo parents : Words} {rank : Nat} {parent child : U32}
    (recorded : rpoChildAt rpo parents rank = some (parent, child)) :
    rpo.val[rank]? = some child ∧
      parents.val[child.val]? = some parent ∧ parent ≠ opt.cfg.NONE := by
  cases atNode : rpo.val[rank]? with
  | none => simp [rpoChildAt, atNode] at recorded
  | some node =>
    cases atParent : parents.val[node.val]? with
    | none => simp [rpoChildAt, atNode, atParent] at recorded
    | some oldParent =>
      by_cases ignored : oldParent = opt.cfg.NONE
      · simp [rpoChildAt, atNode, atParent, ignored] at recorded
      · simp [rpoChildAt, atNode, atParent, ignored] at recorded
        obtain ⟨rfl, rfl⟩ := recorded
        exact ⟨rfl, atParent, ignored⟩

theorem production_block_child_rows
    {rpo post parents initialStarts counts offsets initialFill initial children : Words}
    {count : Nat}
    (reversed : rpo.val = post.val.reverse)
    (contents : initialStarts.val = List.replicate (count + 1) 0#u32)
    (counted : opt.cfg.build_graph_loop5 rpo 1#usize parents initialStarts = ok counts)
    (offsetsLength : offsets.val.length = counts.val.length)
    (preparedAt : ∀ row, row < count →
      RowWidth counts offsets row ∧ initialFill.val[row]? = offsets.val[row]?)
    (filled : opt.cfg.build_graph_loop8 initialFill rpo 1#usize parents initial = ok children)
    (validParent : ∀ {node parent : U32}, parents.val[node.val]? = some parent →
      parent ≠ opt.cfg.NONE → parent.val < count) :
    ProductionChildRows post parents offsets children count := by
  have sameLen : rpo.val.length = post.val.length := by rw [reversed, List.length_reverse]
  obtain ⟨countsLength, _, countsAt⟩ := count_block_children counted
  rw [contents, List.length_replicate] at countsLength
  have ordered : RowOrder offsets := rowOrder_of_widths countsLength offsetsLength
    (fun row inRange => (preparedAt row inRange).1)
  have initialRows (target : U32) (valid : target.val < count) :
      RpoChildRowState rpo parents offsets initialFill initial 1 1 target := by
    have zeroAt : initialStarts.val[target.val + 1]? = some (0#u32) := by
      rw [contents, List.getElem?_replicate, ite_eq_left (by omega)]
    have found := countsAt target 0#u32 zeroAt
    have occupied : target.val + 1 < counts.val.length := by omega
    let width := counts.val[target.val + 1]
    have widthAt : counts.val[target.val + 1]? = some width := List.getElem?_eq_getElem occupied
    rw [widthAt, Option.map_some] at found
    have widthVal : width.val = countRpoChildren rpo parents target 1 (rpo.val.length - 1) := by
      simpa using Option.some.inj found
    obtain ⟨rowWidth, fillAt⟩ := preparedAt target.val valid
    obtain ⟨left, right, atLeft, atRight, length⟩ := rowWidth width widthAt
    refine ⟨left, right, left, atLeft, atRight, fillAt.trans atLeft, le_rfl, ?_, ?_, ?_⟩
    · exact widthVal ▸ length.symm
    · intro _ lower upper; exact (Nat.not_lt_of_ge lower upper).elim
    · intro _ lower upper; exact (Nat.not_lt_of_ge lower upper).elim
  obtain ⟨sound, complete⟩ := fill_block_children ordered validParent (by simpa using initialRows) filled
  constructor
  · intro parent child first stop slot inGraph firstAt stopAt lower upper atChild
    obtain ⟨rank, began, within, stored⟩ :=
      sound parent inGraph first stop firstAt stopAt slot lower upper child atChild
    obtain ⟨position, parentAt, live⟩ := rpo_child_at_sound stored
    have inPost : rank < post.val.length := by omega
    rw [reversed, List.getElem?_reverse inPost] at position
    exact ⟨rank, by simpa using began, inPost, position, by simpa [Gvn.ParentEdge] using parentAt, live⟩
  · intro parent child rank positive within position linked live inGraph
    have atParent : parents.val[child.val]? = some parent := by simpa [Gvn.ParentEdge] using linked
    have inRpo : rank < rpo.val.length := by omega
    have atRpo : rpo.val[rank]? = some child := by
      rw [reversed, List.getElem?_reverse within]; exact position
    have stored : rpoChildAt rpo parents rank = some (parent, child) := by
      simp [rpoChildAt, atRpo, atParent, live]
    exact complete rank (by simpa using positive) inRpo parent child inGraph stored

theorem block_child_starts {total start : Usize} {counts starts : Words}
    (run : opt.cfg.build_graph_loop6 total start counts = ok starts) :
    starts.val.length = counts.val.length ∧
    ∀ row, start.val ≤ row → row < total.val → RowWidth counts starts row := by
  let good (cursor : Nat) (offsets : Words) :=
    start.val ≤ cursor ∧ offsets.val.length = counts.val.length ∧
    (∀ index, cursor < index → offsets.val[index]? = counts.val[index]?) ∧
    ∀ row, start.val ≤ row → row < cursor → RowWidth counts offsets row
  unfold opt.cfg.build_graph_loop6 at run
  refine Extracted.loop_partial _ (fun (i, offsets) => good i.val offsets)
    (fun out => out.val.length = counts.val.length ∧
      ∀ row, start.val ≤ row → row < total.val → RowWidth counts out row) ?_
    _ ⟨Nat.le_refl _, rfl, by simp, fun _ low high => (Nat.not_lt_of_ge low high).elim⟩ _ run
  rintro ⟨cursor, offsets⟩ ⟨beginAt, sized, untouched, complete⟩
  constructor
  · intro output done
    simp only [opt.cfg.build_graph_loop6.body] at done
    split at done
    · simp [bind_eq_ok] at done
    · rename_i outside
      cases ControlFlow.done.inj (Result.ok_injective done)
      have finished : total.val ≤ cursor.val := Nat.le_of_not_gt outside
      exact ⟨sized, fun row low high => complete row low (high.trans_le finished)⟩
  · rintro ⟨later, output⟩ more
    simp only [opt.cfg.build_graph_loop6.body] at more
    split at more
    · simp only [bind_eq_ok] at more
      obtain ⟨first, firstRead, next, advanced, ⟨width, put⟩, widthRead, more⟩ := more
      change Std.bind (width + first) _ = _ at more
      rw [bind_eq_ok] at more
      obtain ⟨stop, added, more⟩ := more
      obtain ⟨slotValid, widthAt, rfl⟩ := vidx_mut_ok _ _ _ _ widthRead
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective more))
      have nextAt := add1_ok _ _ advanced
      have offsetBefore := read_word firstRead
      have countAt : counts.val[next.val]? = some width := by
        rw [← untouched next.val (by omega), List.getElem?_eq_getElem slotValid, ← widthAt]
      have startUnchanged : (offsets.set next stop).val[cursor.val]? = some first := by
        rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_ne (by omega : next.val ≠ cursor.val)]
        exact offsetBefore
      refine ⟨by omega, by simpa only [alloc.vec.Vec.set_val_eq, List.length_set] using sized, ?_, ?_⟩
      · intro index future
        rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_ne (by omega : next.val ≠ index)]
        exact untouched index (by omega)
      · intro row lower upper count read
        by_cases current : row = cursor.val
        · subst row
          rw [← nextAt, countAt] at read
          obtain rfl := Option.some.inj read
          refine ⟨first, stop, startUnchanged, ?_, ?_⟩
          · rw [alloc.vec.Vec.set_val_eq, ← nextAt, List.getElem?_set_self slotValid]
          · simpa only [Nat.add_comm] using add_word added
        · obtain ⟨lo, hi, loAt, hiAt, correct⟩ := complete row lower (by omega) count read
          refine ⟨lo, hi, ?_, ?_, correct⟩
          · rwa [alloc.vec.Vec.set_val_eq, List.getElem?_set_ne (by omega : next.val ≠ row)]
          · rwa [alloc.vec.Vec.set_val_eq, List.getElem?_set_ne (by omega : next.val ≠ row + 1)]
    · simp at more

theorem block_child_cursors {total start : Usize} {starts initial output : Words}
    (run : opt.cfg.build_graph_loop7 total initial start starts = ok output) :
    ∀ row, start.val ≤ row → row < total.val → output.val[row]? = starts.val[row]? := by
  let good (cursor : Nat) (fill : Words) :=
    start.val ≤ cursor ∧ ∀ row, start.val ≤ row → row < cursor → fill.val[row]? = starts.val[row]?
  unfold opt.cfg.build_graph_loop7 at run
  refine Extracted.loop_partial _ (fun (fill, i) => good i.val fill)
    (fun out => ∀ row, start.val ≤ row → row < total.val → out.val[row]? = starts.val[row]?)
    ?_ _ ⟨Nat.le_refl _, fun _ low high => (Nat.not_lt_of_ge low high).elim⟩ _ run
  rintro ⟨fill, cursor⟩ ⟨began, known⟩
  constructor
  · intro out done
    simp only [opt.cfg.build_graph_loop7.body] at done
    split at done
    · simp [bind_eq_ok] at done
    · rename_i outside
      cases ControlFlow.done.inj (Result.ok_injective done)
      have finished : total.val ≤ cursor.val := Nat.le_of_not_gt outside
      exact fun row low high => known row low (high.trans_le finished)
  · rintro ⟨out, next⟩ more
    simp only [opt.cfg.build_graph_loop7.body] at more
    split at more
    · rw [bind_eq_ok] at more
      obtain ⟨label, read, more⟩ := more
      rw [bind_eq_ok] at more
      obtain ⟨⟨_, put⟩, slot, more⟩ := more
      change Std.bind (cursor + 1#usize) _ = _ at more
      rw [bind_eq_ok] at more
      obtain ⟨later, advanced, more⟩ := more
      obtain ⟨inside, _, rfl⟩ := vidx_mut_ok _ _ _ _ slot
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective more))
      have atNext := add1_ok _ _ advanced
      refine ⟨by omega, ?_⟩
      intro row lower upper
      rw [alloc.vec.Vec.set_val_eq]
      by_cases current : row = cursor.val
      · subst row
        rw [List.getElem?_set_self inside, read_word read]
      · rw [List.getElem?_set_ne (Ne.symm current)]
        exact known row lower (by omega)
    · simp at more

end BeamcProofs.Opt.FullPassSound.Licm
