import BeamcProofs.Opt.FullPassSound.Gvn.Parents

namespace BeamcProofs.Opt.FullPassSound.Gvn

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.Opt
open BeamcProofs.Ssa (add1_ok bind_eq_ok cast_usize vidx_ok)
open BeamcProofs.Opt.Escape (vidx_mut_ok)

private abbrev U32Vec := alloc.vec.Vec Std.U32

private theorem child_vec_read {table : U32Vec} {index : Std.Usize} {value : Std.U32}
    (read : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) table index = ok value) :
    table.val[index.val]? = some value := by
  obtain ⟨inside, found⟩ := vidx_ok _ _ _ read
  rw [List.getElem?_eq_getElem inside, ← found]

private theorem child_sub {a b result : Std.Usize} (run : a - b = ok result) :
    result.val = a.val - b.val := by
  have fact := UScalar.sub_equiv a b
  rw [run] at fact
  simp at fact
  omega

private theorem child_add {left right total : Std.U32} (run : left + right = ok total) :
    total.val = left.val + right.val := by
  have fact := UScalar.add_equiv left right
  rw [run] at fact
  simp at fact
  exact fact.2.1

private def childAt (post parents : U32Vec) (rank : Nat) : Option (Std.U32 × Std.U32) := do
  let node ← post.val[post.val.length - 1 - rank]?
  let parent ← parents.val[node.val]?
  if parent = opt.cfg.NONE then none else some (parent, node)

private def countChildren (post parents : U32Vec) (target : Std.U32) (cursor : Nat) : Nat → Nat
  | 0 => 0
  | rest + 1 =>
    (if ((childAt post parents cursor).map Prod.fst) = some target then 1 else 0) +
      countChildren post parents target (cursor + 1) rest

private theorem childRead {post parents : U32Vec} {rank : Nat} {node parent : Std.U32}
    (nodeAt : post.val[post.val.length - 1 - rank]? = some node)
    (parentAt : parents.val[node.val]? = some parent) :
    childAt post parents rank = if parent = opt.cfg.NONE then none else some (parent, node) := by
  simp [childAt, nodeAt, parentAt]

/-- Count the children from the actual production postorder, excluding the entry. -/
private theorem production_count_children
    {post parents initial output : U32Vec} {begin : Std.Usize}
    (run : opt.cfg.dom_intervals_loop6 post post.len begin parents initial = ok output) :
    output.val.length = initial.val.length ∧ output.val[0]? = initial.val[0]? ∧
    ∀ target original : Std.U32, initial.val[target.val + 1]? = some original →
      (output.val[target.val + 1]?).map UScalar.val =
        some (original.val + countChildren post parents target begin.val (post.val.length - begin.val)) := by
  let rest (target : Std.U32) (cursor : Nat) :=
    countChildren post parents target cursor (post.val.length - cursor)
  let good (counts : U32Vec) (cursor : Nat) :=
    counts.val.length = initial.val.length ∧ counts.val[0]? = initial.val[0]? ∧
    ∀ target original : Std.U32, initial.val[target.val + 1]? = some original →
      ∃ current : Std.U32, counts.val[target.val + 1]? = some current ∧
        current.val + rest target cursor = original.val + rest target begin.val
  unfold opt.cfg.dom_intervals_loop6 at run
  refine Extracted.loop_partial _
    (fun (cursor, counts) => good counts cursor.val)
    (fun counts => counts.val.length = initial.val.length ∧ counts.val[0]? = initial.val[0]? ∧
      ∀ target original : Std.U32, initial.val[target.val + 1]? = some original →
        (counts.val[target.val + 1]?).map UScalar.val = some (original.val + rest target begin.val))
    ?_ _ ⟨rfl, rfl, fun _ original atOriginal => ⟨original, atOriginal, rfl⟩⟩ _ run
  rintro ⟨cursor, counts⟩ ⟨countLength, zero, counted⟩
  constructor
  · intro answer done
    simp only [opt.cfg.dom_intervals_loop6.body] at done
    split at done
    · simp [bind_eq_ok, lift, bind_ok] at done
    · rename_i exhausted
      cases ControlFlow.done.inj (Result.ok_injective done)
      have closed : post.val.length ≤ cursor.val := by
        have outside : ¬cursor.val < post.len.val := exhausted
        simpa only [alloc.vec.Vec.len_val] using Nat.le_of_not_gt outside
      refine ⟨countLength, zero, ?_⟩
      intro target original found
      obtain ⟨current, lookup, numeric⟩ := counted target original found
      rw [lookup, Option.map_some]
      congr 1
      simpa [rest, countChildren, Nat.sub_eq_zero_of_le closed] using numeric
  · rintro ⟨later, next⟩ step
    simp only [opt.cfg.dom_intervals_loop6.body] at step
    split at step
    · rename_i inPost
      simp only [bind_eq_ok, lift, bind_ok] at step
      obtain ⟨last, lastChecked, reverse, reversed, node, nodeRead, parent, parentRead,
        updated, updatedBy, _, advanced, step⟩ := step
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective step))
      have inside : cursor.val < post.val.length := by simpa using inPost
      have nodeAt : post.val[post.val.length - 1 - cursor.val]? = some node := by
        simpa only [child_sub lastChecked, child_sub reversed, alloc.vec.Vec.len_val,
          UScalar.ofNatCore_val_eq] using child_vec_read nodeRead
      have parentAt : parents.val[node.val]? = some parent := by
        simpa only [cast_usize] using child_vec_read parentRead
      have found := childRead nodeAt parentAt
      have advanceCount : post.val.length - cursor.val =
          (post.val.length - (cursor.val + 1)) + 1 := by omega
      have restAt (target : Std.U32) :
          rest target cursor.val =
            (if ((childAt post parents cursor.val).map Prod.fst) = some target then 1 else 0) +
              rest target (cursor.val + 1) := by
        simp only [rest]
        conv_lhs => rw [advanceCount, countChildren]
      have laterAt := add1_ok _ _ advanced
      by_cases ignored : parent = opt.cfg.NONE
      · simp only [ignored, bne_self_eq_false, Bool.false_eq_true, ite_false] at updatedBy
        cases Result.ok_injective updatedBy
        refine ⟨countLength, zero, ?_⟩
        intro target original lookup
        obtain ⟨current, currentAt, numeric⟩ := counted target original lookup
        refine ⟨current, currentAt, ?_⟩
        rw [restAt, found] at numeric
        simpa [ignored, laterAt] using numeric
      · have live : (parent != opt.cfg.NONE) = true := by
          simpa using (fun eq => ignored (UScalar.eq_of_val_eq eq) : parent.val ≠ opt.cfg.NONE.val)
        simp only [live, ite_true, bind_eq_ok] at updatedBy
        obtain ⟨slot, slotAdded, ⟨old, put⟩, oldRead, updatedBy⟩ := updatedBy
        change Std.bind (old + 1#u32) _ = _ at updatedBy
        rw [bind_eq_ok] at updatedBy
        obtain ⟨new, added, updatedBy⟩ := updatedBy
        obtain ⟨slotValid, recorded, rfl⟩ := vidx_mut_ok _ _ _ _ oldRead
        cases Result.ok_injective updatedBy
        have slotAt : slot.val = parent.val + 1 := by rw [add1_ok _ _ slotAdded, cast_usize]
        have stored : counts.val[slot.val]? = some old := by
          rw [List.getElem?_eq_getElem slotValid, ← recorded]
        have increment : new.val = old.val + 1 := by simpa using child_add added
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
              intro eq
              apply same
              apply UScalar.eq_of_val_eq
              omega
            refine ⟨current, ?_, ?_⟩
            · rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_ne elsewhere]
              exact currentAt
            · simpa [Ne.symm same, laterAt] using numeric
    · simp at step

/-- The child prefix sum reserves the counted row widths and places each
write cursor at that row's start. -/
private theorem production_child_offsets {total begin : Std.Usize}
    {counts initialFill outputFill outputStarts : U32Vec}
    (run : opt.cfg.dom_intervals_loop7 total begin initialFill counts = ok (outputFill, outputStarts)) :
    outputStarts.val.length = counts.val.length ∧
    ∀ row, begin.val ≤ row → row < total.val →
      RowWidth counts outputStarts row ∧ outputFill.val[row]? = outputStarts.val[row]? := by
  let good (cursor : Nat) (fill offsets : U32Vec) :=
    begin.val ≤ cursor ∧ offsets.val.length = counts.val.length ∧
    (∀ index, cursor < index → offsets.val[index]? = counts.val[index]?) ∧
    ∀ row, begin.val ≤ row → row < cursor →
      RowWidth counts offsets row ∧ fill.val[row]? = offsets.val[row]?
  unfold opt.cfg.dom_intervals_loop7 at run
  refine Extracted.loop_partial _
    (fun (cursor, fill, offsets) => good cursor.val fill offsets)
    (fun (fill, offsets) => offsets.val.length = counts.val.length ∧
      ∀ row, begin.val ≤ row → row < total.val →
        RowWidth counts offsets row ∧ fill.val[row]? = offsets.val[row]?)
    ?_ _ ⟨Nat.le_refl _, rfl, by simp, fun _ low high => (Nat.not_lt_of_ge low high).elim⟩ _ run
  rintro ⟨cursor, fill, offsets⟩ ⟨beginAt, sized, untouched, complete⟩
  constructor
  · rintro ⟨answerFill, answerStarts⟩ done
    simp only [opt.cfg.dom_intervals_loop7.body] at done
    split at done
    · simp [bind_eq_ok] at done
    · rename_i outside
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ControlFlow.done.inj (Result.ok_injective done))
      have finished : total.val ≤ cursor.val := Nat.le_of_not_gt outside
      exact ⟨sized, fun row low high => complete row low (high.trans_le finished)⟩
  · rintro ⟨later, outputFill, outputStarts⟩ more
    simp only [opt.cfg.dom_intervals_loop7.body] at more
    split at more
    · simp only [bind_eq_ok] at more
      obtain ⟨first, firstRead, next, advanced, ⟨width, put⟩, widthRead, more⟩ := more
      change Std.bind (width + first) _ = _ at more
      rw [bind_eq_ok] at more
      obtain ⟨stop, added, more⟩ := more
      rw [bind_eq_ok] at more
      obtain ⟨stored, storedRead, more⟩ := more
      change Std.bind (alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        fill cursor) _ = _ at more
      rw [bind_eq_ok] at more
      obtain ⟨⟨_, putFill⟩, fillRead, more⟩ := more
      obtain ⟨slotValid, widthAt, rfl⟩ := vidx_mut_ok _ _ _ _ widthRead
      obtain ⟨rowValid, _, rfl⟩ := vidx_mut_ok _ _ _ _ fillRead
      obtain ⟨rfl, tail⟩ := Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective more))
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj tail
      have nextAt := add1_ok _ _ advanced
      have offsetBefore := child_vec_read firstRead
      have offsetAfter := child_vec_read storedRead
      have countAt : counts.val[next.val]? = some width := by
        rw [← untouched next.val (by omega), List.getElem?_eq_getElem slotValid, ← widthAt]
      have startUnchanged : (offsets.set next stop).val[cursor.val]? = some first := by
        rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_ne (by omega : next.val ≠ cursor.val)]
        exact offsetBefore
      have storedEqual := Option.some.inj (offsetAfter.symm.trans startUnchanged)
      refine ⟨by omega, by simpa only [alloc.vec.Vec.set_val_eq, List.length_set] using sized, ?_, ?_⟩
      · intro index future
        rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_ne (by omega : next.val ≠ index)]
        exact untouched index (by omega)
      · intro row lower upper
        by_cases current : row = cursor.val
        · subst row
          constructor
          · intro count read
            rw [← nextAt, countAt] at read
            obtain rfl := Option.some.inj read
            refine ⟨first, stop, startUnchanged, ?_, ?_⟩
            · rw [alloc.vec.Vec.set_val_eq, ← nextAt, List.getElem?_set_self slotValid]
            · simpa only [Nat.add_comm] using child_add added
          · rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_self rowValid, startUnchanged, storedEqual]
        · obtain ⟨prior, cursorMatch⟩ := complete row lower (by omega)
          constructor
          · intro count read
            obtain ⟨lo, hi, loAt, hiAt, correct⟩ := prior count read
            refine ⟨lo, hi, ?_, ?_, correct⟩
            · rwa [alloc.vec.Vec.set_val_eq, List.getElem?_set_ne (by omega : next.val ≠ row)]
            · rwa [alloc.vec.Vec.set_val_eq, List.getElem?_set_ne (by omega : next.val ≠ row + 1)]
          · rw [alloc.vec.Vec.set_val_eq, alloc.vec.Vec.set_val_eq,
              List.getElem?_set_ne (by omega : cursor.val ≠ row),
              List.getElem?_set_ne (by omega : next.val ≠ row)]
            exact cursorMatch
    · simp at more

private def ChildRowState (post parents offsets fill children : U32Vec)
    (begin cursor : Nat) (target : Std.U32) : Prop :=
  ∃ first stop next : Std.U32,
    offsets.val[target.val]? = some first ∧ offsets.val[target.val + 1]? = some stop ∧
    fill.val[target.val]? = some next ∧ first.val ≤ next.val ∧
    next.val + countChildren post parents target cursor (post.val.length - cursor) = stop.val ∧
    (∀ slot, first.val ≤ slot → slot < next.val → ∀ child : Std.U32,
      children.val[slot]? = some child →
      ∃ rank, begin ≤ rank ∧ rank < cursor ∧ rank < post.val.length ∧
        childAt post parents rank = some (target, child)) ∧
    ∀ rank, begin ≤ rank → rank < cursor → ∀ child,
      childAt post parents rank = some (target, child) →
      ∃ slot, first.val ≤ slot ∧ slot < next.val ∧ children.val[slot]? = some child

/-- Every occupied slot of a production child row was written for a matching
non-entry node in the production parent table. -/
private theorem production_fill_children
    {post parents offsets initialFill initial output : U32Vec} {begin : Std.Usize}
    {total : Nat} (ordered : RowOrder offsets)
    (validParent : ∀ {node parent : Std.U32}, parents.val[node.val]? = some parent →
      parent ≠ opt.cfg.NONE → parent.val < total)
    (initialRows : ∀ parent : Std.U32, parent.val < total →
      ChildRowState post parents offsets initialFill initial begin.val begin.val parent)
    (run : opt.cfg.dom_intervals_loop8 post post.len begin initialFill parents initial = ok output) :
    (∀ parent : Std.U32, parent.val < total →
      ∀ first stop : Std.U32, offsets.val[parent.val]? = some first →
        offsets.val[parent.val + 1]? = some stop →
        ∀ slot, first.val ≤ slot → slot < stop.val → ∀ child : Std.U32,
          output.val[slot]? = some child →
          ∃ rank, begin.val ≤ rank ∧ rank < post.val.length ∧
            childAt post parents rank = some (parent, child)) ∧
    (∀ rank, begin.val ≤ rank → rank < post.val.length → ∀ parent child : Std.U32,
      parent.val < total → childAt post parents rank = some (parent, child) →
      ∃ first stop : Std.U32, offsets.val[parent.val]? = some first ∧
        offsets.val[parent.val + 1]? = some stop ∧
        ∃ slot, first.val ≤ slot ∧ slot < stop.val ∧ output.val[slot]? = some child) := by
  let good (cursor : Nat) (fill children : U32Vec) :=
    begin.val ≤ cursor ∧ ∀ parent : Std.U32, parent.val < total →
      ChildRowState post parents offsets fill children begin.val cursor parent
  let proved (children : U32Vec) := (∀ parent : Std.U32, parent.val < total →
    ∀ first stop : Std.U32, offsets.val[parent.val]? = some first →
      offsets.val[parent.val + 1]? = some stop →
      ∀ slot, first.val ≤ slot → slot < stop.val → ∀ child : Std.U32,
        children.val[slot]? = some child →
        ∃ rank, begin.val ≤ rank ∧ rank < post.val.length ∧ childAt post parents rank = some (parent, child)) ∧
    (∀ rank, begin.val ≤ rank → rank < post.val.length → ∀ parent child : Std.U32,
      parent.val < total → childAt post parents rank = some (parent, child) →
      ∃ first stop : Std.U32, offsets.val[parent.val]? = some first ∧
        offsets.val[parent.val + 1]? = some stop ∧
        ∃ slot, first.val ≤ slot ∧ slot < stop.val ∧ children.val[slot]? = some child)
  unfold opt.cfg.dom_intervals_loop8 at run
  refine Extracted.loop_partial _
    (fun (cursor, fill, children) => good cursor.val fill children) proved
    ?_ _ ⟨Nat.le_refl _, initialRows⟩ _ run
  rintro ⟨cursor, fill, children⟩ ⟨cursorFrom, rows⟩
  constructor
  · intro answer done
    simp only [opt.cfg.dom_intervals_loop8.body] at done
    split at done
    · simp [bind_eq_ok, lift, bind_ok] at done
    · rename_i exhausted
      cases ControlFlow.done.inj (Result.ok_injective done)
      have closed : post.val.length ≤ cursor.val := by
        have outside : ¬cursor.val < post.len.val := exhausted
        simpa only [alloc.vec.Vec.len_val] using Nat.le_of_not_gt outside
      constructor
      · intro parent valid first stop firstAt stopAt slot lower upper child found
        obtain ⟨left, right, next, atLeft, atRight, _, _, accounted, written, _⟩ := rows parent valid
        have sameStart := Option.some.inj (atLeft.symm.trans firstAt)
        have sameStop := Option.some.inj (atRight.symm.trans stopAt)
        rw [sameStart] at written
        rw [sameStop] at accounted
        have fullyWritten : next.val = stop.val := by
          simpa [Nat.sub_eq_zero_of_le closed, countChildren] using accounted
        obtain ⟨rank, lo, _, hi, childRank⟩ := written slot lower (by omega) child found
        exact ⟨rank, lo, hi, childRank⟩
      · intro rank lower upper parent child valid recorded
        obtain ⟨first, stop, next, firstAt, stopAt, _, _, accounted, _, covered⟩ := rows parent valid
        have complete : next.val = stop.val := by
          simpa [Nat.sub_eq_zero_of_le closed, countChildren] using accounted
        obtain ⟨slot, low, high, read⟩ := covered rank lower (upper.trans_le closed) child recorded
        exact ⟨first, stop, firstAt, stopAt, slot, low, by omega, read⟩
  · rintro ⟨later, nextFill, nextChildren⟩ step
    simp only [opt.cfg.dom_intervals_loop8.body] at step
    split at step
    · rename_i inPost
      simp only [bind_eq_ok, lift, bind_ok] at step
      obtain ⟨last, lastChecked, reverse, reversed, node, nodeRead, parent, parentRead,
        ⟨updatedFill, updatedChildren⟩, updatedBy, step⟩ := step
      change Std.bind (cursor + 1#usize) _ = _ at step
      rw [bind_eq_ok] at step
      obtain ⟨_, advanced, step⟩ := step
      obtain ⟨rfl, suffix⟩ := Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective step))
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj suffix
      have inside : cursor.val < post.val.length := by simpa using inPost
      have nodeAt : post.val[post.val.length - 1 - cursor.val]? = some node := by
        simpa only [child_sub lastChecked, child_sub reversed, alloc.vec.Vec.len_val,
          UScalar.ofNatCore_val_eq] using child_vec_read nodeRead
      have parentAt : parents.val[node.val]? = some parent := by
        simpa only [cast_usize] using child_vec_read parentRead
      have found := childRead nodeAt parentAt
      have advanceCount : post.val.length - cursor.val =
          (post.val.length - (cursor.val + 1)) + 1 := by omega
      have laterAt := add1_ok _ _ advanced
      have restAt (target : Std.U32) :
          countChildren post parents target cursor.val (post.val.length - cursor.val) =
            (if ((childAt post parents cursor.val).map Prod.fst) = some target then 1 else 0) +
              countChildren post parents target (cursor.val + 1) (post.val.length - (cursor.val + 1)) := by
        conv_lhs => rw [advanceCount, countChildren]
      by_cases ignored : parent = opt.cfg.NONE
      · simp only [ignored, bne_self_eq_false, Bool.false_eq_true, ite_false] at updatedBy
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective updatedBy)
        refine ⟨by omega, ?_⟩
        intro target valid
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
        change Std.bind (alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
          fill (UScalar.cast .Usize parent)) _ = _ at updatedBy
        rw [bind_eq_ok] at updatedBy
        obtain ⟨⟨old, putFill⟩, fillSlot, updatedBy⟩ := updatedBy
        change Std.bind (old + 1#u32) _ = _ at updatedBy
        rw [bind_eq_ok] at updatedBy
        obtain ⟨increased, increment, updatedBy⟩ := updatedBy
        obtain ⟨inChildren, _, rfl⟩ := vidx_mut_ok _ _ _ _ childSlot
        obtain ⟨inFill, atOld, rfl⟩ := vidx_mut_ok _ _ _ _ fillSlot
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective updatedBy)
        have positionAt : fill.val[(UScalar.cast .Usize parent).val]? = some position :=
          child_vec_read positionRead
        have oldAt : fill.val[(UScalar.cast .Usize parent).val]? = some old := by
          rw [List.getElem?_eq_getElem inFill, ← atOld]
        have oldIsPosition := Option.some.inj (oldAt.symm.trans positionAt)
        have increase : increased.val = position.val + 1 := by
          rw [← oldIsPosition]
          simpa using child_add increment
        have filledBy : children.val.length > position.val := by simpa only [cast_usize] using inChildren
        have childContents :
            (children.set (UScalar.cast .Usize position) node).val =
              children.val.set position.val node := by rw [alloc.vec.Vec.set_val_eq, cast_usize]
        have fillContents :
            (fill.set (UScalar.cast .Usize parent) increased).val = fill.val.set parent.val increased := by
          rw [alloc.vec.Vec.set_val_eq, cast_usize]
        have current : childAt post parents cursor.val = some (parent, node) := by
          rw [found, ite_eq_right ignored]
        obtain ⟨parentFirst, parentStop, _, atParentFirst, atParentStop, parentPosition, parentLower,
          parentBudget, _, _⟩ := rows parent (validParent parentAt ignored)
        have atPosition : fill.val[parent.val]? = some position := by
          simpa only [cast_usize] using positionAt
        have nextEqual := Option.some.inj (parentPosition.symm.trans atPosition)
        rw [nextEqual] at parentLower
        simp only [nextEqual, restAt, current, Option.map_some, ite_true] at parentBudget
        refine ⟨by omega, ?_⟩
        intro target valid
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

private theorem child_at_sound {post parents : U32Vec} {rank : Nat} {parent child : Std.U32}
    (recorded : childAt post parents rank = some (parent, child)) :
    post.val[post.val.length - 1 - rank]? = some child ∧
      parents.val[child.val]? = some parent ∧ parent ≠ opt.cfg.NONE := by
  cases atNode : post.val[post.val.length - 1 - rank]? with
  | none => simp [childAt, atNode] at recorded
  | some node =>
    cases atParent : parents.val[node.val]? with
    | none => simp [childAt, atNode, atParent] at recorded
    | some oldParent =>
      by_cases ignored : oldParent = opt.cfg.NONE
      · simp [childAt, atNode, atParent, ignored] at recorded
      · simp [childAt, atNode, atParent, ignored] at recorded
        obtain ⟨rfl, rfl⟩ := recorded
        exact ⟨rfl, atParent, ignored⟩

/-- Production child rows record every assigned non-entry rank and every
stored child has a corresponding rank. -/
structure ProductionChildRows (post parents offsets children : U32Vec) (count : Nat) : Prop where
  sound : ∀ {parent child first stop : Std.U32} {slot : Nat}, parent.val < count →
    offsets.val[parent.val]? = some first → offsets.val[parent.val + 1]? = some stop →
    first.val ≤ slot → slot < stop.val → children.val[slot]? = some child →
    ∃ rank, 1 ≤ rank ∧ rank < post.val.length ∧
      post.val[post.val.length - 1 - rank]? = some child ∧
      ParentEdge parents.deref parent child ∧ parent ≠ opt.cfg.NONE
  complete : ∀ {parent child : Std.U32} {rank : Nat}, 1 ≤ rank → rank < post.val.length →
    post.val[post.val.length - 1 - rank]? = some child →
    ParentEdge parents.deref parent child → parent ≠ opt.cfg.NONE → parent.val < count →
    ∃ first stop : Std.U32, offsets.val[parent.val]? = some first ∧
      offsets.val[parent.val + 1]? = some stop ∧
      ∃ slot, first.val ≤ slot ∧ slot < stop.val ∧ children.val[slot]? = some child

/-- Read a child written by the shared production fill loop, given the
row widths and initial cursors supplied by either CFG builder. -/
theorem production_child_rows
    {post parents initialStarts counts offsets initialFill initial children : U32Vec}
    {count : Nat}
    (contents : initialStarts.val = List.replicate (count + 1) 0#u32)
    (counted : opt.cfg.dom_intervals_loop6 post post.len 1#usize parents initialStarts = ok counts)
    (offsetsLength : offsets.val.length = counts.val.length)
    (preparedAt : ∀ row, row < count →
      RowWidth counts offsets row ∧ initialFill.val[row]? = offsets.val[row]?)
    (filled : opt.cfg.dom_intervals_loop8 post post.len 1#usize initialFill parents initial = ok children)
    (validParent : ∀ {node parent : Std.U32}, parents.val[node.val]? = some parent →
      parent ≠ opt.cfg.NONE → parent.val < count)
    : ProductionChildRows post parents offsets children count := by
  obtain ⟨countsLength, _, countsAt⟩ := production_count_children counted
  rw [contents, List.length_replicate] at countsLength
  have ordered : RowOrder offsets := rowOrder_of_widths countsLength offsetsLength
    (fun row inRange => (preparedAt row inRange).1)
  have initialRows (target : Std.U32) (valid : target.val < count) :
      ChildRowState post parents offsets initialFill initial 1 1 target := by
    have zeroAt : initialStarts.val[target.val + 1]? = some (0#u32) := by
      rw [contents, List.getElem?_replicate, ite_eq_left (by omega)]
    have found := countsAt target 0#u32 zeroAt
    have occupied : target.val + 1 < counts.val.length := by omega
    let width := counts.val[target.val + 1]
    have widthAt : counts.val[target.val + 1]? = some width := List.getElem?_eq_getElem occupied
    rw [widthAt, Option.map_some] at found
    have widthVal : width.val = countChildren post parents target 1
        (post.val.length - 1) := by simpa using Option.some.inj found
    obtain ⟨rowWidth, fillAt⟩ := preparedAt target.val valid
    obtain ⟨left, right, atLeft, atRight, length⟩ := rowWidth width widthAt
    refine ⟨left, right, left, atLeft, atRight, fillAt.trans atLeft, le_rfl, ?_, ?_, ?_⟩
    · exact widthVal ▸ length.symm
    · intro _ lower upper
      exact (Nat.not_lt_of_ge lower upper).elim
    · intro _ lower upper
      exact (Nat.not_lt_of_ge lower upper).elim
  obtain ⟨sound, complete⟩ := production_fill_children ordered validParent (by simpa using initialRows) filled
  constructor
  · intro parent child first stop slot inGraph firstAt stopAt lower upper atChild
    obtain ⟨rank, began, within, stored⟩ :=
      sound parent inGraph first stop firstAt stopAt slot lower upper child atChild
    obtain ⟨position, parentAt, live⟩ := child_at_sound stored
    exact ⟨rank, by simpa using began, within, position, by simpa [ParentEdge] using parentAt, live⟩
  · intro parent child rank positive within position linked live inGraph
    have atParent : parents.val[child.val]? = some parent := by simpa [ParentEdge] using linked
    have stored := childRead position atParent
    rw [ite_eq_right live] at stored
    exact complete rank (by simpa using positive) within parent child inGraph stored

/-- Each occupied slot of the actual child table stores a non-entry child
of that row's parent in the solved dominator tree. -/
theorem DominatorComputation.child_row {count starts edges pre last}
    (run : DominatorComputation count starts edges pre last)
    (completeStarts : count.val < starts.val.length) (fits : count.val ≤ opt.cfg.NONE.val)
    {parent : Std.U32} (inGraph : parent.val < count.val)
    {first stop : Std.U32} (firstAt : run.childStarts.val[parent.val]? = some first)
    (stopAt : run.childStarts.val[parent.val + 1]? = some stop)
    {slot : Nat} (lower : first.val ≤ slot) (upper : slot < stop.val)
    {child : Std.U32} (atChild : run.children.val[slot]? = some child) :
    ParentEdge run.parents.deref parent child ∧ parent ≠ opt.cfg.NONE ∧
      child ≠ 0#u32 ∧ child.val < count.val := by
  obtain ⟨startsLength, initialStarts, counts, _, initialFill, initialChildren, startsLengthRun, allocated,
    counted, offsets, filled⟩ := run.indexed
  have resized := alloc.vec.Vec.resize_spec core.clone.CloneU32 (alloc.vec.Vec.new Std.U32)
    startsLength 0#u32 rfl
  rw [allocated] at resized
  have contents : initialStarts.val = List.replicate (count.val + 1) 0#u32 := by
    simpa [alloc.vec.Vec.new, alloc.vec.Vec.val, alloc.vec.Vec.from, Slice.from_val, List.resize,
      add1_ok _ _ startsLengthRun] using (WP.spec_ok initialStarts).mp resized
  obtain ⟨offsetsLength, prepared⟩ := production_child_offsets offsets
  have preparedAt (row : Nat) (inRange : row < count.val) :
      RowWidth counts run.childStarts row ∧ initialFill.val[row]? = run.childStarts.val[row]? :=
    prepared row (by simp) inRange
  have validParent {node old : Std.U32} (read : run.parents.val[node.val]? = some old)
      (live : old ≠ opt.cfg.NONE) : old.val < count.val :=
    run.parent_in_graph completeStarts fits (by simpa [ParentEdge] using read) live
  obtain ⟨rank, entryExcluded, within, position, parentAt, live⟩ :=
    (production_child_rows contents counted offsetsLength preparedAt filled validParent).sound
      inGraph firstAt stopAt lower upper atChild
  have notRoot := run.nonentry_at_rpo completeStarts fits (by omega) within position
  have childIn : child.val < count.val := by
    obtain ⟨initialOrder, allocatedOrder, numbered⟩ := run.ranked
    have orderResize := alloc.vec.Vec.resize_spec core.clone.CloneU32 (alloc.vec.Vec.new Std.U32)
      count opt.cfg.NONE rfl
    rw [allocatedOrder] at orderResize
    have tableLength : run.reverseIndices.val.length = count.val := by
      rw [(production_reverse_indices run.postorder_nodup numbered).1,
        (WP.spec_ok initialOrder).mp orderResize, List.resize_length]
    have found := run.production_rpo_rank rank within child position
    cases lookup : run.reverseIndices.val[child.val]? with
    | none => simp [lookup] at found
    | some code =>
      simpa only [tableLength] using (List.getElem?_eq_some_iff.mp lookup).1
  exact ⟨parentAt, live, notRoot, childIn⟩

end BeamcProofs.Opt.FullPassSound.Gvn
