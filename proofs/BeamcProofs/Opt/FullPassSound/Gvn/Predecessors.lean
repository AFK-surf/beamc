import BeamcProofs.Opt.FullPassSound.Gvn.Dfs

namespace BeamcProofs.Opt.FullPassSound.Gvn

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.Opt
open BeamcProofs.Ssa (add1_ok bind_eq_ok cast_usize sidx_ok vidx_ok)
open BeamcProofs.Opt.Escape (vidx_mut_ok)

private def edgeRange (edges : Slice Std.U32) (first endOffset : Nat) : List Std.U32 :=
  (edges.val.drop first).take (endOffset - first)

private def targetCount (target : Std.U32) (targets : List Std.U32) : Nat :=
  targets.countP (fun node => decide (node = target))

private theorem scalar_lookup {table : Slice Std.U32} {index : Std.Usize} {value : Std.U32}
    (read : Slice.index_usize table index = ok value) :
    table.val[index.val]? = some value := by
  obtain ⟨inside, found⟩ := sidx_ok _ _ _ read
  rw [List.getElem?_eq_getElem inside, ← found]

private theorem increment_counter {before after : Std.U32} (run : before + 1#u32 = ok after) :
    after.val = before.val + 1 := by
  have spec := UScalar.add_equiv before (1#u32)
  rw [run] at spec
  simp at spec
  simpa using spec.2.1

private theorem range_head {edges : Slice Std.U32} {first stop : Nat} {head : Std.U32}
    (inside : first < stop) (atFirst : edges.val[first]? = some head) :
    edgeRange edges first stop = head :: edgeRange edges (first + 1) stop := by
  obtain ⟨beforeEnd, read⟩ := List.getElem?_eq_some_iff.mp atFirst
  have length : stop - first = (stop - (first + 1)) + 1 := by omega
  unfold edgeRange
  rw [List.drop_eq_getElem_cons beforeEnd, read, length, List.take_succ_cons]

/-- The actual predecessor counting scan increments the slot for each
target in a source segment's CSR range. -/
theorem production_count_source_predecessors {starts edges : Slice Std.U32}
    {source begin : Std.Usize} {stop : Std.U32}
    {initial output : alloc.vec.Vec Std.U32}
    (endAt : starts.val[source.val + 1]? = some stop)
    (run : opt.cfg.dom_intervals_loop2_loop0 starts edges initial source begin = ok output) :
    output.val.length = initial.val.length ∧ output.val[0]? = initial.val[0]? ∧
    ∀ target initialCount : Std.U32, initial.val[target.val + 1]? = some initialCount →
      (output.val[target.val + 1]?).map UScalar.val =
        some (initialCount.val + targetCount target (edgeRange edges begin.val stop.val)) := by
  let correct (counts : alloc.vec.Vec Std.U32) (cursor : Nat) :=
    counts.val.length = initial.val.length ∧ counts.val[0]? = initial.val[0]? ∧
    ∀ target initialCount : Std.U32, initial.val[target.val + 1]? = some initialCount →
      ∃ currentCount : Std.U32, counts.val[target.val + 1]? = some currentCount ∧
        currentCount.val + targetCount target (edgeRange edges cursor stop.val) =
          initialCount.val + targetCount target (edgeRange edges begin.val stop.val)
  unfold opt.cfg.dom_intervals_loop2_loop0 at run
  refine Extracted.loop_partial _
    (fun (counts, cursor) => correct counts cursor.val)
    (fun counts => counts.val.length = initial.val.length ∧ counts.val[0]? = initial.val[0]? ∧
      ∀ target initialCount : Std.U32, initial.val[target.val + 1]? = some initialCount →
        (counts.val[target.val + 1]?).map UScalar.val =
          some (initialCount.val + targetCount target (edgeRange edges begin.val stop.val)))
    ?_ _ ⟨rfl, rfl, fun _ initialCount found => ⟨initialCount, found, rfl⟩⟩ _ run
  rintro ⟨counts, cursor⟩ ⟨size, zero, accounted⟩
  constructor
  · intro result done
    simp only [opt.cfg.dom_intervals_loop2_loop0.body, lift, bind_ok, bind_eq_ok] at done
    obtain ⟨endIndex, advancedSource, stored, endRead, done⟩ := done
    have actualEnd := scalar_lookup endRead
    rw [add1_ok _ _ advancedSource, endAt] at actualEnd
    cases Option.some.inj actualEnd
    split at done
    · simp [bind_eq_ok] at done
    · rename_i exhausted
      cases ControlFlow.done.inj (Result.ok_injective done)
      have finished : stop.val ≤ cursor.val := by
        apply Nat.le_of_not_gt
        change ¬ cursor.val < (UScalar.cast .Usize stop).val at exhausted
        simpa only [cast_usize] using exhausted
      refine ⟨size, zero, ?_⟩
      intro target initialCount first
      obtain ⟨lastCount, lastAt, total⟩ := accounted target initialCount first
      rw [lastAt, Option.map_some]
      congr 1
      simpa [targetCount, edgeRange, Nat.sub_eq_zero_of_le finished] using total
  · rintro ⟨nextCounts, nextIndex⟩ more
    simp only [opt.cfg.dom_intervals_loop2_loop0.body, lift, bind_ok, bind_eq_ok] at more
    obtain ⟨endIndex, advancedSource, stored, endRead, more⟩ := more
    have actualEnd := scalar_lookup endRead
    rw [add1_ok _ _ advancedSource, endAt] at actualEnd
    cases Option.some.inj actualEnd
    split at more
    · rename_i beforeEnd
      have continuing : cursor.val < stop.val := by
        change cursor.val < (UScalar.cast .Usize stop).val at beforeEnd
        simpa only [cast_usize] using beforeEnd
      simp only [bind_eq_ok] at more
      obtain ⟨destination, edgeRead, slot, nextSlot, ⟨oldCount, put⟩, readCount, more⟩ := more
      change Std.bind (oldCount + 1#u32) _ = _ at more
      rw [bind_eq_ok] at more
      obtain ⟨updated, incremented, more⟩ := more
      rw [bind_eq_ok] at more
      obtain ⟨_, moved, more⟩ := more
      obtain ⟨inside, readOld, rfl⟩ := vidx_mut_ok _ _ _ _ readCount
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective more))
      have slotAt : slot.val = destination.val + 1 := by
        rw [add1_ok _ _ nextSlot, cast_usize]
      have countAt : counts.val[slot.val]? = some oldCount := by
        rw [List.getElem?_eq_getElem inside, ← readOld]
      have nextAt := add1_ok _ _ moved
      have range := range_head continuing (scalar_lookup edgeRead)
      have increased := increment_counter incremented
      refine ⟨by simpa only [alloc.vec.Vec.set_val_eq, List.length_set] using size, ?_, ?_⟩
      · rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_ne (by omega : slot.val ≠ 0)]
        exact zero
      · intro target initialCount first
        obtain ⟨prior, atPrior, account⟩ := accounted target initialCount first
        rw [range] at account
        by_cases same : destination = target
        · subst target
          have eq := Option.some.inj (countAt.symm.trans (slotAt.symm ▸ atPrior))
          subst prior
          refine ⟨updated, ?_, ?_⟩
          · rw [alloc.vec.Vec.set_val_eq, ← slotAt, List.getElem?_set_self inside]
          · simpa [targetCount, List.countP_cons, nextAt, increased,
              Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using account
        · have elsewhere : slot.val ≠ target.val + 1 := by
            intro equal
            apply same
            apply UScalar.eq_of_val_eq
            omega
          refine ⟨prior, ?_, ?_⟩
          · rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_ne elsewhere]
            exact atPrior
          · simpa [nextAt, targetCount, same] using account
    · simp at more

private def sourceContribution (starts edges : Slice Std.U32) (order : alloc.vec.Vec Std.U32)
    (target : Std.U32) (source : Nat) : Nat :=
  match order.val[source]? with
  | none => 0
  | some rank =>
    if rank = opt.cfg.NONE then 0
    else match starts.val[source]?, starts.val[source + 1]? with
      | some first, some stop => targetCount target (edgeRange edges first.val stop.val)
      | _, _ => 0

private def incomingCount (starts edges : Slice Std.U32) (order : alloc.vec.Vec Std.U32)
    (target : Std.U32) (source : Nat) : Nat → Nat
  | 0 => 0
  | remaining + 1 => sourceContribution starts edges order target source +
      incomingCount starts edges order target (source + 1) remaining

private theorem vector_lookup {table : alloc.vec.Vec Std.U32} {index : Std.Usize}
    {value : Std.U32}
    (read : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
      table index = ok value) : table.val[index.val]? = some value := by
  obtain ⟨inside, atIndex⟩ := vidx_ok _ _ _ read
  rw [List.getElem?_eq_getElem inside, ← atIndex]

/-- First pass of the production transpose counts the incoming edges from
every numbered source, preserving the start slot and the counter length. -/
theorem production_count_predecessors {starts edges : Slice Std.U32}
    {total begin : Std.Usize} {order initial output : alloc.vec.Vec Std.U32}
    (completeStarts : total.val < starts.val.length)
    (run : opt.cfg.dom_intervals_loop2 total starts edges order initial begin = ok output) :
    output.val.length = initial.val.length ∧ output.val[0]? = initial.val[0]? ∧
    ∀ target initialCount : Std.U32, initial.val[target.val + 1]? = some initialCount →
      (output.val[target.val + 1]?).map UScalar.val =
        some (initialCount.val + incomingCount starts edges order target begin.val (total.val - begin.val)) := by
  let rest (target : Std.U32) (cursor : Nat) :=
    incomingCount starts edges order target cursor (total.val - cursor)
  let counted (counts : alloc.vec.Vec Std.U32) (cursor : Nat) :=
    counts.val.length = initial.val.length ∧ counts.val[0]? = initial.val[0]? ∧
    ∀ target initialCount : Std.U32, initial.val[target.val + 1]? = some initialCount →
      ∃ currentCount : Std.U32, counts.val[target.val + 1]? = some currentCount ∧
        currentCount.val + rest target cursor = initialCount.val + rest target begin.val
  unfold opt.cfg.dom_intervals_loop2 at run
  refine Extracted.loop_partial _
    (fun (counts, cursor) => counted counts cursor.val)
    (fun counts => counts.val.length = initial.val.length ∧ counts.val[0]? = initial.val[0]? ∧
      ∀ target initialCount : Std.U32, initial.val[target.val + 1]? = some initialCount →
        (counts.val[target.val + 1]?).map UScalar.val = some (initialCount.val + rest target begin.val))
    ?_ _ ⟨rfl, rfl, fun _ count atCount => ⟨count, atCount, rfl⟩⟩ _ run
  rintro ⟨counts, cursor⟩ ⟨size, zero, accounted⟩
  constructor
  · intro result done
    simp only [opt.cfg.dom_intervals_loop2.body] at done
    split at done
    · rw [bind_eq_ok] at done
      obtain ⟨_, _, done⟩ := done
      split at done <;> simp [bind_eq_ok, lift, bind_ok] at done
    · rename_i exhausted
      cases ControlFlow.done.inj (Result.ok_injective done)
      have finished : total.val ≤ cursor.val := Nat.le_of_not_gt exhausted
      refine ⟨size, zero, ?_⟩
      intro target count atCount
      obtain ⟨current, lookup, correct⟩ := accounted target count atCount
      rw [lookup, Option.map_some]
      congr 1
      simpa [rest, incomingCount, Nat.sub_eq_zero_of_le finished] using correct
  · rintro ⟨nextCounts, nextIndex⟩ more
    simp only [opt.cfg.dom_intervals_loop2.body] at more
    split at more
    · rename_i inside
      rw [bind_eq_ok] at more
      obtain ⟨rank, read, more⟩ := more
      have rankAt := vector_lookup read
      have advanceCount : total.val - cursor.val = (total.val - (cursor.val + 1)) + 1 := by
        change cursor.val < total.val at inside
        omega
      have unroll (target : Std.U32) : rest target cursor.val =
          sourceContribution starts edges order target cursor.val + rest target (cursor.val + 1) := by
        simp only [rest]
        conv_lhs => rw [advanceCount, incomingCount]
      by_cases reachable : rank = opt.cfg.NONE
      · simp only [reachable, bne_self_eq_false, Bool.false_eq_true, ite_false] at more
        rw [bind_eq_ok] at more
        obtain ⟨_, moved, more⟩ := more
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective more))
        have movedAt := add1_ok _ _ moved
        refine ⟨size, zero, ?_⟩
        intro target count atCount
        obtain ⟨current, lookup, correct⟩ := accounted target count atCount
        refine ⟨current, lookup, ?_⟩
        rw [unroll] at correct
        simpa [movedAt, sourceContribution, rankAt, reachable] using correct
      · have numbered : (rank != opt.cfg.NONE) = true := by
          simpa using (fun eq => reachable (UScalar.eq_of_val_eq eq) : rank.val ≠ opt.cfg.NONE.val)
        simp only [numbered, ite_true, bind_eq_ok, lift, bind_ok] at more
        obtain ⟨first, firstRead, filled, countedRow, _, moved, more⟩ := more
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective more))
        have firstAt := scalar_lookup firstRead
        have sourceInside : cursor.val < total.val := inside
        have lastInside : cursor.val + 1 < starts.val.length := by omega
        let stop := starts.val[cursor.val + 1]
        have stopAt : starts.val[cursor.val + 1]? = some stop :=
          List.getElem?_eq_getElem lastInside
        obtain ⟨sized, zeroed, added⟩ := production_count_source_predecessors stopAt countedRow
        refine ⟨sized.trans size, zeroed.trans zero, ?_⟩
        intro target count atCount
        obtain ⟨current, lookup, correct⟩ := accounted target count atCount
        have mapped := added target current lookup
        cases updatedAt : filled.val[target.val + 1]? with
        | none => simp [updatedAt] at mapped
        | some updated =>
          refine ⟨updated, rfl, ?_⟩
          rw [updatedAt, Option.map_some] at mapped
          have newCount := Option.some.inj mapped
          have movedAt := add1_ok _ _ moved
          rw [unroll] at correct
          simp only [sourceContribution, rankAt, firstAt, stopAt, reachable, ite_false] at correct
          simp only [movedAt, newCount, cast_usize, Nat.add_assoc]
          simpa only [Nat.add_assoc] using correct
    · simp at more

private theorem sum_u32 {left right total : Std.U32} (run : left + right = ok total) :
    total.val = left.val + right.val := by
  have fact := UScalar.add_equiv left right
  rw [run] at fact
  simp at fact
  exact fact.2.1

/-- Adjacent offsets reserve the counted number of entries for this CSR row. -/
def RowWidth (counts offsets : alloc.vec.Vec Std.U32) (row : Nat) : Prop :=
  ∀ count, counts.val[row + 1]? = some count →
    ∃ first stop : Std.U32,
      offsets.val[row]? = some first ∧ offsets.val[row + 1]? = some stop ∧
      stop.val = first.val + count.val

/-- The production prefix sum reserves exactly the counted width of every row. -/
theorem production_predecessor_offsets {total begin : Std.Usize}
    {counts output : alloc.vec.Vec Std.U32}
    (run : opt.cfg.dom_intervals_loop3 total counts begin = ok output) :
    output.val.length = counts.val.length ∧
    (∀ index ≤ begin.val, output.val[index]? = counts.val[index]?) ∧
    ∀ row, begin.val ≤ row → row < total.val → RowWidth counts output row := by
  let prefixed (offsets : alloc.vec.Vec Std.U32) (cursor : Nat) :=
    begin.val ≤ cursor ∧ offsets.val.length = counts.val.length ∧
    (∀ index ≤ begin.val, offsets.val[index]? = counts.val[index]?) ∧
    (∀ slot, cursor < slot → offsets.val[slot]? = counts.val[slot]?) ∧
    ∀ row, begin.val ≤ row → row < cursor → RowWidth counts offsets row
  unfold opt.cfg.dom_intervals_loop3 at run
  refine Extracted.loop_partial _
    (fun (offsets, cursor) => prefixed offsets cursor.val)
    (fun offsets => offsets.val.length = counts.val.length ∧
      (∀ index ≤ begin.val, offsets.val[index]? = counts.val[index]?) ∧
      ∀ row, begin.val ≤ row → row < total.val → RowWidth counts offsets row)
    ?_ _ ⟨Nat.le_refl _, rfl, by simp, by simp,
      fun _ lower upper => (Nat.not_lt_of_ge lower upper).elim⟩ _ run
  rintro ⟨offsets, cursor⟩ ⟨lower, size, initial, pending, checked⟩
  constructor
  · intro answer done
    simp only [opt.cfg.dom_intervals_loop3.body] at done
    split at done
    · simp [bind_eq_ok] at done
    · rename_i exhausted
      cases ControlFlow.done.inj (Result.ok_injective done)
      have finished : total.val ≤ cursor.val := Nat.le_of_not_gt exhausted
      exact ⟨size, initial, fun row lower upper => checked row lower (by omega)⟩
  · rintro ⟨nextOffsets, later⟩ more
    simp only [opt.cfg.dom_intervals_loop3.body] at more
    split at more
    · simp only [bind_eq_ok] at more
      obtain ⟨first, firstRead, next, advanced, ⟨rowSize, put⟩, nextRead, more⟩ := more
      change Std.bind (rowSize + first) _ = _ at more
      rw [bind_eq_ok] at more
      obtain ⟨stop, summed, more⟩ := more
      obtain ⟨inside, atSlot, rfl⟩ := vidx_mut_ok _ _ _ _ nextRead
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective more))
      have nextAt := add1_ok _ _ advanced
      have oldCount : counts.val[next.val]? = some rowSize := by
        rw [← pending next.val (by omega), List.getElem?_eq_getElem inside, ← atSlot]
      refine ⟨by omega,
        by simpa only [alloc.vec.Vec.set_val_eq, List.length_set] using size, ?_, ?_, ?_⟩
      · intro index beforeStart
        rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_ne (by omega : next.val ≠ index)]
        exact initial index beforeStart
      · intro index beyond
        rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_ne (by omega : next.val ≠ index)]
        exact pending index (by omega)
      · intro row low high count lookup
        by_cases current : row = cursor.val
        · subst row
          have same := Option.some.inj (oldCount.symm.trans (nextAt.symm ▸ lookup))
          subst count
          refine ⟨first, stop, ?_, ?_, ?_⟩
          · rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_ne (by omega : next.val ≠ cursor.val)]
            exact vector_lookup firstRead
          · rw [alloc.vec.Vec.set_val_eq, ← nextAt, List.getElem?_set_self inside]
          · simpa only [Nat.add_comm] using sum_u32 summed
        · obtain ⟨first, stop, atFirst, atStop, width⟩ := checked row low (by omega) count lookup
          refine ⟨first, stop, ?_, ?_, width⟩
          · rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_ne (by omega : next.val ≠ row)]
            exact atFirst
          · rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_ne (by omega : next.val ≠ row + 1)]
            exact atStop
    · simp at more

private theorem predecessor_write
    {starts edges : Slice Std.U32} {offsets fill preds nextFill nextPreds : alloc.vec.Vec Std.U32}
    {source cursor later : Std.Usize} {stop : Std.U32}
    (endAt : starts.val[source.val + 1]? = some stop)
    (run : opt.cfg.dom_intervals_loop4_loop0.body starts edges offsets source fill preds cursor =
      ok (cont (nextFill, nextPreds, later))) :
    cursor.val < stop.val ∧ later.val = cursor.val + 1 ∧
    ∃ target first used updated : Std.U32,
      edges.val[cursor.val]? = some target ∧ offsets.val[target.val]? = some first ∧
      fill.val[target.val]? = some used ∧ updated.val = used.val + 1 ∧
      first.val + used.val < preds.val.length ∧
      nextFill.val = fill.val.set target.val updated ∧
      nextPreds.val = preds.val.set (first.val + used.val) (UScalar.cast .U32 source) := by
  simp only [opt.cfg.dom_intervals_loop4_loop0.body, lift, bind_ok, bind_eq_ok] at run
  obtain ⟨endIndex, advancedSource, stored, endRead, run⟩ := run
  have actualEnd := scalar_lookup endRead
  rw [add1_ok _ _ advancedSource, endAt] at actualEnd
  cases Option.some.inj actualEnd
  split at run
  · rename_i beforeEnd
    change cursor.val < (UScalar.cast .Usize stop).val at beforeEnd
    rw [cast_usize] at beforeEnd
    simp only [bind_eq_ok] at run
    obtain ⟨target, edgeRead, first, firstRead, used, usedRead, slot, slotAdded,
      ⟨oldPred, putPred⟩, predRead, run⟩ := run
    change Std.bind (alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
      fill (UScalar.cast .Usize target)) _ = _ at run
    rw [bind_eq_ok] at run
    obtain ⟨⟨oldCount, putCount⟩, countRead, run⟩ := run
    change Std.bind (oldCount + 1#u32) _ = _ at run
    rw [bind_eq_ok] at run
    obtain ⟨updated, incremented, run⟩ := run
    rw [bind_eq_ok] at run
    obtain ⟨next, moved, run⟩ := run
    obtain ⟨slotInside, _, rfl⟩ := vidx_mut_ok _ _ _ _ predRead
    obtain ⟨targetInside, atTarget, rfl⟩ := vidx_mut_ok _ _ _ _ countRead
    obtain ⟨rfl, pair⟩ := Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective run))
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj pair
    have targetAt := vector_lookup usedRead
    have oldAt : fill.val[(UScalar.cast .Usize target).val]? = some oldCount := by
      rw [List.getElem?_eq_getElem targetInside, ← atTarget]
    have same := Option.some.inj (oldAt.symm.trans targetAt)
    rw [same] at incremented
    have slotAt : (UScalar.cast .Usize slot).val = first.val + used.val := by
      rw [cast_usize, sum_u32 slotAdded]
    refine ⟨beforeEnd, add1_ok _ _ moved, target, first, used, updated,
      scalar_lookup edgeRead, ?_, ?_, increment_counter incremented, slotAt ▸ slotInside, ?_, ?_⟩
    · simpa only [cast_usize] using vector_lookup firstRead
    · simpa only [cast_usize] using targetAt
    · rw [alloc.vec.Vec.set_val_eq, cast_usize]
    · rw [alloc.vec.Vec.set_val_eq, slotAt]
  · simp at run

private def filledContains (preds : alloc.vec.Vec Std.U32)
    (first used : Nat) (source : Std.U32) : Prop :=
  ∃ relative < used, preds.val[first + relative]? = some source

private def RowProgress (offsets fill preds : alloc.vec.Vec Std.U32) (target : Std.U32)
    (remaining : Nat) (seen : Std.U32 → Prop) : Prop :=
  ∃ first stop used : Std.U32,
    offsets.val[target.val]? = some first ∧ offsets.val[target.val + 1]? = some stop ∧
    fill.val[target.val]? = some used ∧ first.val + used.val + remaining = stop.val ∧
    ∀ source, filledContains preds first.val used.val source ↔ seen source

/-- CSR offsets are nondecreasing wherever they are defined. -/
def RowOrder (offsets : alloc.vec.Vec Std.U32) : Prop :=
  ∀ {i j : Nat} {left right : Std.U32}, i ≤ j →
    offsets.val[i]? = some left → offsets.val[j]? = some right →
    left.val ≤ right.val

theorem rowOrder_of_widths {counts offsets : alloc.vec.Vec Std.U32} {total : Nat}
    (countLength : counts.val.length = total + 1)
    (offsetLength : offsets.val.length = counts.val.length)
    (widths : ∀ row < total, RowWidth counts offsets row) : RowOrder offsets := by
  intro i j left right apart atLeft atRight
  induction j generalizing right with
  | zero =>
    have same : i = 0 := by omega
    subst i
    rw [Option.some.inj (atLeft.symm.trans atRight)]
  | succ j ih =>
    by_cases same : i = j + 1
    · subst i
      rw [Option.some.inj (atLeft.symm.trans atRight)]
    · have completed := (List.getElem?_eq_some_iff.mp atRight).1
      have rowIn : j < total := by omega
      have countIn : j + 1 < counts.val.length := by omega
      let count := counts.val[j + 1]
      have counted : counts.val[j + 1]? = some count := List.getElem?_eq_getElem countIn
      obtain ⟨first, stop, firstAt, stopAt, width⟩ := widths j rowIn count counted
      have earlier := ih (by omega) firstAt
      have equal := Option.some.inj (stopAt.symm.trans atRight)
      rw [← equal]
      omega

private theorem filledContains_extend {preds next : alloc.vec.Vec Std.U32}
    {first used : Nat} {new source : Std.U32}
    (inBounds : first + used < preds.val.length)
    (write : next.val = preds.val.set (first + used) new) :
    filledContains next first (used + 1) source ↔
      filledContains preds first used source ∨ source = new := by
  constructor
  · rintro ⟨relative, less, atRelative⟩
    by_cases last : relative = used
    · subst relative
      rw [write, List.getElem?_set_self inBounds] at atRelative
      exact Or.inr (Option.some.inj atRelative).symm
    · rw [write, List.getElem?_set_ne (by omega : first + used ≠ first + relative)] at atRelative
      exact Or.inl ⟨relative, by omega, atRelative⟩
  · rintro (⟨relative, less, atRelative⟩ | rfl)
    · refine ⟨relative, by omega, ?_⟩
      rw [write, List.getElem?_set_ne (by omega : first + used ≠ first + relative)]
      exact atRelative
    · exact ⟨used, by omega, by rw [write, List.getElem?_set_self inBounds]⟩

private theorem filledContains_unchanged {preds next : alloc.vec.Vec Std.U32}
    {first used slot : Nat} {new source : Std.U32}
    (outside : slot < first ∨ first + used ≤ slot)
    (write : next.val = preds.val.set slot new) :
    filledContains next first used source ↔ filledContains preds first used source := by
  unfold filledContains
  apply exists_congr
  intro relative
  constructor <;> rintro ⟨less, atRelative⟩ <;> refine ⟨less, ?_⟩
  · rw [write, List.getElem?_set_ne (by omega : slot ≠ first + relative)] at atRelative
    exact atRelative
  · rw [write, List.getElem?_set_ne (by omega : slot ≠ first + relative)]
    exact atRelative

private theorem predecessor_row_step
    {offsets fill preds nextFill nextPreds : alloc.vec.Vec Std.U32}
    {target written first used updated source : Std.U32} {remaining spare : Nat}
    {seen : Std.U32 → Prop}
    (ordered : RowOrder offsets)
    (writtenStart : offsets.val[written.val]? = some first)
    (writtenRoom : ∃ stop : Std.U32, offsets.val[written.val + 1]? = some stop ∧
      first.val + used.val + (spare + 1) = stop.val)
    (usedAt : fill.val[written.val]? = some used)
    (updatedValue : updated.val = used.val + 1)
    (inBounds : first.val + used.val < preds.val.length)
    (fillWrite : nextFill.val = fill.val.set written.val updated)
    (predWrite : nextPreds.val = preds.val.set (first.val + used.val) source)
    (progress : RowProgress offsets fill preds target (remaining + (if written = target then 1 else 0)) seen) :
    RowProgress offsets nextFill nextPreds target remaining
      (fun node => seen node ∨ written = target ∧ node = source) := by
  obtain ⟨begin, stop, previous, beginAt, stopAt, previousAt, budget, covered⟩ := progress
  by_cases same : written = target
  · subst target
    obtain rfl := Option.some.inj (writtenStart.symm.trans beginAt)
    obtain rfl := Option.some.inj (usedAt.symm.trans previousAt)
    have inFill := (List.getElem?_eq_some_iff.mp usedAt).1
    refine ⟨first, stop, updated, writtenStart, stopAt, ?_, ?_, ?_⟩
    · rw [fillWrite, List.getElem?_set_self inFill]
    · simp at budget
      omega
    · intro node
      rw [updatedValue, filledContains_extend inBounds predWrite, covered]
      simp
  · obtain ⟨nextStop, nextStopAt, leftRoom⟩ := writtenRoom
    have different : written.val ≠ target.val := fun equal => same (UScalar.eq_of_val_eq equal)
    have outside : first.val + used.val < begin.val ∨ begin.val + previous.val ≤ first.val + used.val := by
      by_cases left : written.val < target.val
      · exact Or.inl (lt_of_lt_of_le (by omega) (ordered (by omega) nextStopAt beginAt))
      · exact Or.inr (by
          have separated := ordered (by omega) stopAt writtenStart
          omega)
    refine ⟨begin, stop, previous, beginAt, stopAt, ?_, ?_, ?_⟩
    · rw [fillWrite, List.getElem?_set_ne different]
      exact previousAt
    · simpa [same] using budget
    · intro node
      rw [filledContains_unchanged outside predWrite, covered]
      simp [same]

private theorem rowProgress_congr {offsets fill preds : alloc.vec.Vec Std.U32}
    {target : Std.U32} {remaining : Nat} {seen other : Std.U32 → Prop}
    (equiv : ∀ source, seen source ↔ other source)
    (row : RowProgress offsets fill preds target remaining seen) :
    RowProgress offsets fill preds target remaining other := by
  obtain ⟨first, stop, used, firstAt, stopAt, usedAt, budget, represented⟩ := row
  exact ⟨first, stop, used, firstAt, stopAt, usedAt, budget,
    fun source => (represented source).trans (equiv source)⟩

private theorem count_new_head (target first : Std.U32) (rest : List Std.U32) :
    targetCount target (first :: rest) = targetCount target rest + (if first = target then 1 else 0) := by
  by_cases same : first = target <;> simp [targetCount, same]

/-- The real row-fill loop adds all edges from one source, consuming exactly
the corresponding reserved slots while preserving previously stored predecessors. -/
private theorem production_fill_source
    {starts edges : Slice Std.U32}
    {offsets initialFill initialPreds outputFill outputPreds : alloc.vec.Vec Std.U32}
    {source begin : Std.Usize} {stop : Std.U32} {total : Nat}
    {remaining : Std.U32 → Nat} {seen : Std.U32 → Std.U32 → Prop}
    (ordered : RowOrder offsets) (endAt : starts.val[source.val + 1]? = some stop)
    (fillLength : initialFill.val.length = total)
    (ready : ∀ target : Std.U32, target.val < total →
      RowProgress offsets initialFill initialPreds target
        (remaining target + targetCount target (edgeRange edges begin.val stop.val)) (seen target))
    (run : opt.cfg.dom_intervals_loop4_loop0 starts edges offsets source initialFill initialPreds begin =
      ok (outputFill, outputPreds)) :
    outputFill.val.length = total ∧ ∀ target : Std.U32, target.val < total →
      RowProgress offsets outputFill outputPreds target (remaining target)
        (fun node => seen target node ∨ node = UScalar.cast .U32 source ∧
          target ∈ edgeRange edges begin.val stop.val) := by
  let pending (cursor : Nat) := edgeRange edges cursor stop.val
  let inputSeen (target node : Std.U32) :=
    seen target node ∨ node = UScalar.cast .U32 source ∧ target ∈ pending begin.val
  let good (fill preds : alloc.vec.Vec Std.U32) (cursor : Nat) :=
    fill.val.length = total ∧ ∃ observed : Std.U32 → Std.U32 → Prop,
      (∀ target : Std.U32, target.val < total → RowProgress offsets fill preds target
        (remaining target + targetCount target (pending cursor)) (observed target)) ∧
      ∀ target node, observed target node ∨ node = UScalar.cast .U32 source ∧
        target ∈ pending cursor ↔ inputSeen target node
  unfold opt.cfg.dom_intervals_loop4_loop0 at run
  refine Extracted.loop_partial _
    (fun (fill, preds, cursor) => good fill preds cursor.val)
    (fun (fill, preds) => fill.val.length = total ∧ ∀ target : Std.U32, target.val < total →
      RowProgress offsets fill preds target (remaining target) (inputSeen target))
    ?_ _ ⟨fillLength, seen, ready, fun _ _ => Iff.rfl⟩ _ run
  rintro ⟨fill, preds, cursor⟩ ⟨sized, observed, rows, accepted⟩
  constructor
  · rintro ⟨answerFill, answerPreds⟩ done
    simp only [opt.cfg.dom_intervals_loop4_loop0.body, lift, bind_ok, bind_eq_ok] at done
    obtain ⟨endIndex, advancedSource, stored, endRead, done⟩ := done
    have actualEnd := scalar_lookup endRead
    rw [add1_ok _ _ advancedSource, endAt] at actualEnd
    cases Option.some.inj actualEnd
    split at done
    · simp [bind_eq_ok] at done
    · rename_i exhausted
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ControlFlow.done.inj (Result.ok_injective done))
      change ¬ cursor.val < (UScalar.cast .Usize stop).val at exhausted
      rw [cast_usize] at exhausted
      have empty : pending cursor.val = [] := by
        simp [pending, edgeRange, Nat.sub_eq_zero_of_le (Nat.le_of_not_gt exhausted)]
      refine ⟨sized, ?_⟩
      intro target inside
      apply rowProgress_congr
      · intro node
        simpa [empty] using accepted target node
      · simpa [empty, targetCount] using rows target inside
  · rintro ⟨nextFill, nextPreds, later⟩ step
    obtain ⟨beforeStop, nextAt, written, first, used, updated, edgeAt, writtenStart,
      usedAt, advanced, roomInBuffer, fillWrite, predWrite⟩ := predecessor_write endAt step
    have range : pending cursor.val = written :: pending later.val := by
      exact nextAt.symm ▸ range_head beforeStop edgeAt
    have remainingAt (target : Std.U32) :
        remaining target + targetCount target (pending cursor.val) =
          remaining target + targetCount target (pending later.val) +
            (if written = target then 1 else 0) := by
      rw [range, count_new_head, Nat.add_assoc]
    have writtenIn : written.val < total := by
      rw [← sized]
      exact (List.getElem?_eq_some_iff.mp usedAt).1
    have writtenRow := rows written writtenIn
    rw [remainingAt written, ite_eq_left rfl] at writtenRow
    obtain ⟨actualFirst, stopAtWritten, actualUsed, actualFirstAt, actualStopAt, actualUsedAt,
      budget, _⟩ := writtenRow
    have eqFirst := Option.some.inj (actualFirstAt.symm.trans writtenStart)
    have eqUsed := Option.some.inj (actualUsedAt.symm.trans usedAt)
    rw [eqFirst, eqUsed] at budget
    refine ⟨by simpa only [fillWrite, List.length_set] using sized,
      fun target node => observed target node ∨
      written = target ∧ node = UScalar.cast .U32 source, ?_, ?_⟩
    · intro target inside
      apply predecessor_row_step ordered writtenStart ⟨stopAtWritten, actualStopAt, budget⟩
        usedAt advanced roomInBuffer fillWrite predWrite
      rw [← remainingAt target]
      exact rows target inside
    · intro target node
      rw [← accepted target node, range, List.mem_cons]
      constructor <;> intro h <;> tauto

private def sourceEdge (starts edges : Slice Std.U32) (order : alloc.vec.Vec Std.U32)
    (target : Std.U32) (source : Nat) : Prop :=
  ∃ rank first stop : Std.U32, order.val[source]? = some rank ∧ rank ≠ opt.cfg.NONE ∧
    starts.val[source]? = some first ∧ starts.val[source + 1]? = some stop ∧
    target ∈ edgeRange edges first.val stop.val

private theorem unchecked_source_edge {starts edges : Slice Std.U32} {order : alloc.vec.Vec Std.U32}
    {source : Nat} {target : Std.U32} (atRank : order.val[source]? = some opt.cfg.NONE) :
    ¬sourceEdge starts edges order target source := by
  rintro ⟨rank, _, _, found, numbered, _, _, _⟩
  exact numbered (Option.some.inj (found.symm.trans atRank))

private theorem source_edge_iff {starts edges : Slice Std.U32} {order : alloc.vec.Vec Std.U32}
    {source : Nat} {target rank first stop : Std.U32}
    (atRank : order.val[source]? = some rank) (numbered : rank ≠ opt.cfg.NONE)
    (firstAt : starts.val[source]? = some first) (stopAt : starts.val[source + 1]? = some stop) :
    sourceEdge starts edges order target source ↔ target ∈ edgeRange edges first.val stop.val := by
  constructor
  · rintro ⟨_, earlier, later, _, _, atEarlier, atLater, member⟩
    cases Option.some.inj (atEarlier.symm.trans firstAt)
    cases Option.some.inj (atLater.symm.trans stopAt)
    exact member
  · exact fun member => ⟨rank, first, stop, atRank, numbered, firstAt, stopAt, member⟩

/-- The complete fill scan stores exactly the numbered incoming sources in
each predecessor row. -/
private theorem production_fill_predecessors {starts edges : Slice Std.U32}
    {total begin : Std.Usize}
    {order offsets initialFill initialPreds outputFill outputPreds : alloc.vec.Vec Std.U32}
    {seen : Std.U32 → Std.U32 → Prop}
    (completeStarts : total.val < starts.val.length) (bounded : total.val ≤ 2 ^ 32)
    (ordered : RowOrder offsets) (fillLength : initialFill.val.length = total.val)
    (ready : ∀ target : Std.U32, target.val < total.val →
      RowProgress offsets initialFill initialPreds target
        (incomingCount starts edges order target begin.val (total.val - begin.val)) (seen target))
    (run : opt.cfg.dom_intervals_loop4 total starts edges order offsets begin initialFill initialPreds =
      ok (outputFill, outputPreds)) :
    ∀ target : Std.U32, target.val < total.val →
      RowProgress offsets outputFill outputPreds target 0 (fun node => seen target node ∨
        begin.val ≤ node.val ∧ node.val < total.val ∧ sourceEdge starts edges order target node.val) := by
  let rest (target : Std.U32) (cursor : Nat) :=
    incomingCount starts edges order target cursor (total.val - cursor)
  let pending (target node : Std.U32) (cursor : Nat) :=
    cursor ≤ node.val ∧ node.val < total.val ∧ sourceEdge starts edges order target node.val
  let original (target node : Std.U32) := seen target node ∨ pending target node begin.val
  let good (cursor : Nat) (fill preds : alloc.vec.Vec Std.U32) :=
    fill.val.length = total.val ∧ ∃ observed : Std.U32 → Std.U32 → Prop,
      (∀ target : Std.U32, target.val < total.val → RowProgress offsets fill preds target
        (rest target cursor) (observed target)) ∧
      ∀ target node, observed target node ∨ pending target node cursor ↔ original target node
  unfold opt.cfg.dom_intervals_loop4 at run
  refine Extracted.loop_partial _
    (fun (cursor, fill, preds) => good cursor.val fill preds)
    (fun (fill, preds) => ∀ target : Std.U32, target.val < total.val →
      RowProgress offsets fill preds target 0 (original target))
    ?_ _ ⟨fillLength, seen, ready, fun _ _ => Iff.rfl⟩ _ run
  rintro ⟨cursor, fill, preds⟩ ⟨sized, observed, rows, accepted⟩
  constructor
  · rintro ⟨answerFill, answerPreds⟩ done
    simp only [opt.cfg.dom_intervals_loop4.body] at done
    split at done
    · rw [bind_eq_ok] at done
      obtain ⟨_, _, done⟩ := done
      split at done <;> simp [bind_eq_ok, lift, bind_ok] at done
    · rename_i exhausted
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ControlFlow.done.inj (Result.ok_injective done))
      have finished : total.val ≤ cursor.val := Nat.le_of_not_gt exhausted
      intro target inside
      apply rowProgress_congr
      · intro node
        have empty : ¬pending target node cursor.val := by
          unfold pending
          omega
        simpa [empty] using accepted target node
      · simpa [rest, incomingCount, Nat.sub_eq_zero_of_le finished] using rows target inside
  · rintro ⟨later, nextFill, nextPreds⟩ more
    simp only [opt.cfg.dom_intervals_loop4.body] at more
    split at more
    · rename_i inside
      rw [bind_eq_ok] at more
      obtain ⟨rank, read, more⟩ := more
      have rankAt := vector_lookup read
      have sourceInside : cursor.val < total.val := inside
      have advanceCount : total.val - cursor.val = (total.val - (cursor.val + 1)) + 1 := by omega
      have restAt (target : Std.U32) : rest target cursor.val =
          sourceContribution starts edges order target cursor.val + rest target (cursor.val + 1) := by
        simp only [rest]
        conv_lhs => rw [advanceCount, incomingCount]
      have pendingAt (target node : Std.U32) :
          pending target node cursor.val ↔
            (node.val = cursor.val ∧ sourceEdge starts edges order target cursor.val) ∨
              pending target node (cursor.val + 1) := by
        unfold pending
        by_cases same : node.val = cursor.val
        · simp [same, sourceInside]
        · simp only [same, false_and, false_or]
          exact and_congr_left (fun _ => by omega)
      by_cases unreachable : rank = opt.cfg.NONE
      · simp only [unreachable, bne_self_eq_false, Bool.false_eq_true, ite_false] at more
        rw [bind_eq_ok] at more
        obtain ⟨_, moved, more⟩ := more
        obtain ⟨rfl, pair⟩ := Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective more))
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj pair
        have movedAt := add1_ok _ _ moved
        refine ⟨sized, observed, ?_, ?_⟩
        · intro target inRange
          have before := rows target inRange
          rw [restAt] at before
          simpa [movedAt, sourceContribution, rankAt, unreachable] using before
        · intro target node
          have none := unchecked_source_edge (starts := starts) (edges := edges)
            (target := target) (unreachable ▸ rankAt)
          have unchanged : pending target node cursor.val ↔ pending target node (cursor.val + 1) := by
            simpa [none] using pendingAt target node
          simpa only [movedAt, unchanged] using accepted target node
      · have numbered : (rank != opt.cfg.NONE) = true := by
          simpa using (fun eq => unreachable (UScalar.eq_of_val_eq eq) : rank.val ≠ opt.cfg.NONE.val)
        simp only [numbered, ite_true, bind_eq_ok, lift, bind_ok] at more
        obtain ⟨first, firstRead, ⟨filled, transposed⟩, fillRow, more⟩ := more
        change Std.bind (cursor + 1#usize) _ = _ at more
        rw [bind_eq_ok] at more
        obtain ⟨_, moved, more⟩ := more
        obtain ⟨rfl, pair⟩ := Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective more))
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj pair
        have firstAt := scalar_lookup firstRead
        have lastInside : cursor.val + 1 < starts.val.length := by omega
        let stop := starts.val[cursor.val + 1]
        have stopAt : starts.val[cursor.val + 1]? = some stop :=
          List.getElem?_eq_getElem lastInside
        have movedAt := add1_ok _ _ moved
        let source := UScalar.cast .U32 cursor
        have sourceAt : source.val = cursor.val := by
          change (UScalar.cast .U32 cursor).val = cursor.val
          rw [UScalar.cast_val_eq]
          change cursor.val % 2 ^ 32 = cursor.val
          exact Nat.mod_eq_of_lt (by omega)
        have fillReady (target : Std.U32) (inRange : target.val < total.val) :
            RowProgress offsets fill preds target
              (rest target (cursor.val + 1) + targetCount target
                (edgeRange edges (UScalar.cast .Usize first).val stop.val)) (observed target) := by
          have before := rows target inRange
          rw [restAt] at before
          have contribution : sourceContribution starts edges order target cursor.val =
              targetCount target (edgeRange edges first.val stop.val) := by
            simp [sourceContribution, firstAt, stopAt, rankAt, unreachable]
          rw [contribution] at before
          rw [cast_usize, Nat.add_comm]
          exact before
        obtain ⟨fillSized, filledRows⟩ :=
          production_fill_source ordered stopAt sized fillReady fillRow
        refine ⟨fillSized, fun target node => observed target node ∨ node = source ∧
          target ∈ edgeRange edges first.val stop.val, ?_, ?_⟩
        · intro target inRange
          simpa only [movedAt, cast_usize] using filledRows target inRange
        · intro target node
          have identifies : node.val = cursor.val ↔ node = source := by
            rw [← sourceAt]
            exact ⟨UScalar.eq_of_val_eq, congrArg UScalar.val⟩
          have nextPending := pendingAt target node
          rw [identifies, source_edge_iff rankAt unreachable firstAt stopAt] at nextPending
          rw [← accepted target node, nextPending, movedAt]
          tauto
    · simp at more

private theorem edgeRange_member {edges : Slice Std.U32} {first stop : Nat} {target : Std.U32} :
    target ∈ edgeRange edges first stop ↔
      ∃ index, first ≤ index ∧ index < stop ∧ edges.val[index]? = some target := by
  rw [List.mem_iff_getElem?]
  constructor
  · rintro ⟨relative, found⟩
    rw [edgeRange, List.getElem?_take] at found
    split at found
    · rename_i before
      rw [List.getElem?_drop] at found
      refine ⟨first + relative, by omega, by omega, ?_⟩
      simpa [Nat.add_comm] using found
    · simp at found
  · rintro ⟨index, lower, upper, found⟩
    refine ⟨index - first, ?_⟩
    rw [edgeRange, List.getElem?_take, ite_eq_left (by omega), List.getElem?_drop]
    have computed : index - first + first = index := by omega
    simpa only [computed, Nat.add_comm first (index - first)] using found

private theorem sourceEdge_csr {starts edges : Slice Std.U32} {order : alloc.vec.Vec Std.U32}
    {source target rank : Std.U32} (atRank : order.val[source.val]? = some rank) :
    sourceEdge starts edges order target source.val ↔
      rank ≠ opt.cfg.NONE ∧ CsrSuccessor starts edges source target := by
  constructor
  · rintro ⟨stored, first, stop, found, numbered, firstAt, stopAt, member⟩
    cases Option.some.inj (found.symm.trans atRank)
    obtain ⟨index, lo, hi, edgeAt⟩ := edgeRange_member.mp member
    exact ⟨numbered, first, stop, index, firstAt, stopAt, lo, hi, edgeAt⟩
  · rintro ⟨numbered, first, stop, index, firstAt, stopAt, lo, hi, edgeAt⟩
    exact ⟨rank, first, stop, atRank, numbered, firstAt, stopAt,
      edgeRange_member.mpr ⟨index, lo, hi, edgeAt⟩⟩

private theorem resized_zeros {size : Std.Usize} {output : alloc.vec.Vec Std.U32}
    (run : alloc.vec.Vec.resize core.clone.CloneU32 (alloc.vec.Vec.new Std.U32) size 0#u32 = ok output) :
    output.val = List.replicate size.val 0#u32 := by
  have spec := alloc.vec.Vec.resize_spec core.clone.CloneU32 (alloc.vec.Vec.new Std.U32) size 0#u32 rfl
  rw [run] at spec
  simpa [alloc.vec.Vec.new, alloc.vec.Vec.val, alloc.vec.Vec.from, Slice.from_val, List.resize]
    using (WP.spec_ok output).mp spec

private theorem production_transpose_rows
    {starts edges : Slice Std.U32} {total startsLength : Std.Usize}
    {order initialStarts counts offsets initialFill initialPreds outputFill outputPreds : alloc.vec.Vec Std.U32}
    (completeStarts : total.val < starts.val.length) (bounded : total.val ≤ 2 ^ 32)
    (lengthChecked : total + 1#usize = ok startsLength)
    (startsAllocated : alloc.vec.Vec.resize core.clone.CloneU32
      (alloc.vec.Vec.new Std.U32) startsLength 0#u32 = ok initialStarts)
    (counted : opt.cfg.dom_intervals_loop2 total starts edges order initialStarts 0#usize = ok counts)
    (prefixed : opt.cfg.dom_intervals_loop3 total counts 0#usize = ok offsets)
    (fillAllocated : alloc.vec.Vec.resize core.clone.CloneU32
      (alloc.vec.Vec.new Std.U32) total 0#u32 = ok initialFill)
    (filled : opt.cfg.dom_intervals_loop4 total starts edges order offsets 0#usize initialFill initialPreds =
      ok (outputFill, outputPreds)) :
    ∀ target : Std.U32, target.val < total.val →
      ∃ first stop : Std.U32,
        offsets.val[target.val]? = some first ∧ offsets.val[target.val + 1]? = some stop ∧
        ∀ node : Std.U32,
          (∃ index, first.val ≤ index ∧ index < stop.val ∧ outputPreds.val[index]? = some node) ↔
            node.val < total.val ∧ sourceEdge starts edges order target node.val := by
  have startsContents := resized_zeros startsAllocated
  have fillContents := resized_zeros fillAllocated
  obtain ⟨countLength, _, countAt⟩ := production_count_predecessors completeStarts counted
  rw [startsContents, List.length_replicate, add1_ok _ _ lengthChecked] at countLength
  obtain ⟨offsetLength, _, widths⟩ := production_predecessor_offsets prefixed
  have ordered : RowOrder offsets := rowOrder_of_widths countLength offsetLength (fun row upper =>
    widths row (by simp) upper)
  have ready (target : Std.U32) (inside : target.val < total.val) :
      RowProgress offsets initialFill initialPreds target
        (incomingCount starts edges order target 0 (total.val - 0)) (fun _ => False) := by
    have wasZero : initialStarts.val[target.val + 1]? = some (0#u32) := by
      rw [startsContents, List.getElem?_replicate, add1_ok _ _ lengthChecked, ite_eq_left (by omega)]
    have initialAt := countAt target 0#u32 wasZero
    have countIn : target.val + 1 < counts.val.length := by omega
    let count := counts.val[target.val + 1]
    have countRead : counts.val[target.val + 1]? = some count := List.getElem?_eq_getElem countIn
    rw [countRead, Option.map_some] at initialAt
    have countValue : count.val = incomingCount starts edges order target 0 (total.val - 0) := by
      simpa using Option.some.inj initialAt
    obtain ⟨first, stop, firstAt, stopAt, width⟩ :=
      widths target.val (by simp) inside count countRead
    refine ⟨first, stop, 0#u32, firstAt, stopAt, ?_, ?_, ?_⟩
    · rw [fillContents, List.getElem?_replicate, ite_eq_left inside]
    · simpa [countValue] using width.symm
    · intro node
      simp [filledContains]
  have size : initialFill.val.length = total.val := by rw [fillContents, List.length_replicate]
  have allRows := production_fill_predecessors completeStarts bounded ordered size
    (seen := fun _ _ => False) (by simpa using ready) filled
  intro target inside
  obtain ⟨first, stop, used, firstAt, stopAt, _, countAt, covered⟩ := allRows target inside
  refine ⟨first, stop, firstAt, stopAt, ?_⟩
  intro node
  have eq : (∃ index, first.val ≤ index ∧ index < stop.val ∧ outputPreds.val[index]? = some node) ↔
      filledContains outputPreds first.val used.val node := by
    constructor
    · rintro ⟨index, lower, upper, found⟩
      refine ⟨index - first.val, by omega, ?_⟩
      have computed : first.val + (index - first.val) = index := by omega
      rwa [computed]
    · rintro ⟨relative, upper, found⟩
      exact ⟨first.val + relative, by omega, by omega, found⟩
  rw [eq, covered]
  simp

/-- Each predecessor row used by the production dominator solver contains
exactly the incoming CSR edges from nodes reachable from the entry. -/
theorem DominatorComputation.predecessor_row
    {count starts edges pre last} (run : DominatorComputation count starts edges pre last)
    (completeStarts : count.val < starts.val.length) (fits : count.val ≤ opt.cfg.NONE.val)
    (target : Std.U32) (inside : target.val < count.val) :
    ∃ first stop : Std.U32,
      run.predecessorStarts.val[target.val]? = some first ∧
      run.predecessorStarts.val[target.val + 1]? = some stop ∧
      ∀ source : Std.U32,
        (∃ index, first.val ≤ index ∧ index < stop.val ∧ run.predecessors.val[index]? = some source) ↔
          Relation.ReflTransGen (CsrSuccessor starts edges) 0#u32 source ∧
            CsrSuccessor starts edges source target := by
  obtain ⟨_, _, _, _, _, _, _, lengthChecked, startsAllocated, counted, prefixed,
    fillAllocated, _, _, filled⟩ := run.transposed
  have bounded : count.val ≤ 2 ^ 32 := by
    have sentinelValue : opt.cfg.NONE.val = 2 ^ 32 - 1 := by
      unfold opt.cfg.NONE core.num.U32.MAX
      rfl
    omega
  obtain ⟨first, stop, firstAt, stopAt, recorded⟩ :=
    production_transpose_rows completeStarts bounded lengthChecked startsAllocated counted prefixed
      fillAllocated filled target inside
  refine ⟨first, stop, firstAt, stopAt, ?_⟩
  intro source
  rw [recorded]
  obtain ⟨initial, allocated, ranked⟩ := run.ranked
  have tableLength := (production_reverse_indices run.postorder_nodup ranked).1
  have spec := alloc.vec.Vec.resize_spec core.clone.CloneU32 (alloc.vec.Vec.new Std.U32)
    count opt.cfg.NONE rfl
  rw [allocated] at spec
  have reverseLength : run.reverseIndices.val.length = count.val := by
    rw [tableLength, (WP.spec_ok initial).mp spec, List.resize_length]
  have reachableBound (reachable : Relation.ReflTransGen (CsrSuccessor starts edges) 0#u32 source) :
      source.val < count.val := by
    have member := (run.postorder_reachability.2.2 source).mpr reachable
    obtain ⟨index, found⟩ := List.mem_iff_getElem?.mp member
    have indexBound := (List.getElem?_eq_some_iff.mp found).1
    let rank := run.postorder.val.length - 1 - index
    have reverse : run.postorder.val.length - 1 - rank = index := by
      dsimp [rank]
      omega
    have rankIn : rank < run.postorder.val.length := by dsimp [rank]; omega
    have mapped := run.production_rpo_rank rank rankIn source (reverse.symm ▸ found)
    cases rankAt : run.reverseIndices.val[source.val]? with
    | none => simp [rankAt] at mapped
    | some rank =>
      have stored := (List.getElem?_eq_some_iff.mp rankAt).1
      simpa only [reverseLength] using stored
  constructor
  · rintro ⟨_, _, firstOfSource, stopOfSource, rankAt, numbered, startAt, endAt, member⟩
    obtain ⟨index, lo, hi, edgeAt⟩ := edgeRange_member.mp member
    exact ⟨(run.numbered_iff_reachable fits rankAt).mp numbered,
      firstOfSource, stopOfSource, index, startAt, endAt, lo, hi, edgeAt⟩
  · rintro ⟨reachable, edge⟩
    have sourceIn := reachableBound reachable
    have rankIn : source.val < run.reverseIndices.val.length := by
      simpa only [reverseLength] using sourceIn
    let rank := run.reverseIndices.val[source.val]
    have rankAt : run.reverseIndices.val[source.val]? = some rank :=
      List.getElem?_eq_getElem rankIn
    exact ⟨sourceIn, (sourceEdge_csr rankAt).mpr
      ⟨(run.numbered_iff_reachable fits rankAt).mpr reachable, edge⟩⟩

end BeamcProofs.Opt.FullPassSound.Gvn
