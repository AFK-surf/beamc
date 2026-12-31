import BeamcProofs.Opt.FullPassSound.Gvn.Dfs

namespace BeamcProofs.Opt.FullPassSound.Gvn

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.Opt
open BeamcProofs.Ssa (add1_ok bind_eq_ok cast_usize push_ok vidx_ok)
open BeamcProofs.Opt.Escape (vidx_mut_ok)

/-- Adjacent offsets reserve the counted number of entries for this CSR row. -/
def RowWidth (counts offsets : alloc.vec.Vec Std.U32) (row : Nat) : Prop :=
  ∀ count, counts.val[row + 1]? = some count →
    ∃ first stop : Std.U32,
      offsets.val[row]? = some first ∧ offsets.val[row + 1]? = some stop ∧
      stop.val = first.val + count.val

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

private def edgeRange (edges : alloc.vec.Vec Std.U32) (first stop : Nat) : List Std.U32 :=
  (edges.val.drop first).take (stop - first)

private def targetCount (target : Std.U32) (targets : List Std.U32) : Nat :=
  targets.countP (fun node => decide (node = target))

private theorem vec_read {table : alloc.vec.Vec Std.U32} {index : Std.Usize} {value : Std.U32}
    (read : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) table index = ok value) :
    table.val[index.val]? = some value := by
  obtain ⟨inside, found⟩ := vidx_ok _ _ _ read
  rw [List.getElem?_eq_getElem inside, ← found]

private theorem add_u32_val {a b c : Std.U32} (run : a + b = ok c) : c.val = a.val + b.val := by
  have fact := UScalar.add_equiv a b
  rw [run] at fact
  simp at fact
  exact fact.2.1

private theorem range_head {edges : alloc.vec.Vec Std.U32} {first stop : Nat} {head : Std.U32}
    (inside : first < stop) (atFirst : edges.val[first]? = some head) :
    edgeRange edges first stop = head :: edgeRange edges (first + 1) stop := by
  obtain ⟨beforeEnd, read⟩ := List.getElem?_eq_some_iff.mp atFirst
  have length : stop - first = (stop - (first + 1)) + 1 := by omega
  unfold edgeRange
  rw [List.drop_eq_getElem_cons beforeEnd, read, length, List.take_succ_cons]

private theorem range_split {edges : alloc.vec.Vec Std.U32} {a b c : Nat}
    (hab : a ≤ b) (hbc : b ≤ c) :
    edgeRange edges a c = edgeRange edges a b ++ edgeRange edges b c := by
  unfold edgeRange
  have h1 : c - a = (b - a) + (c - b) := by omega
  rw [h1, List.take_add, List.drop_drop]
  have h2 : a + (b - a) = b := by omega
  rw [h2]

private theorem count_range_append {edges : alloc.vec.Vec Std.U32} {target : Std.U32} {a b c : Nat}
    (hab : a ≤ b) (hbc : b ≤ c) :
    targetCount target (edgeRange edges a c) =
      targetCount target (edgeRange edges a b) + targetCount target (edgeRange edges b c) := by
  rw [range_split hab hbc, targetCount, List.countP_append]
  rfl

private theorem build_segments_loop3_spec {slist initial output : alloc.vec.Vec Std.U32}
    {begin : Std.Usize}
    (run : ssa.verify.build_segments_loop3 slist initial begin = ok output) :
    output.val.length = initial.val.length ∧ output.val[0]? = initial.val[0]? ∧
    ∀ target initCount : Std.U32, initial.val[target.val + 1]? = some initCount →
      (output.val[target.val + 1]?).map UScalar.val =
        some (initCount.val + targetCount target (edgeRange slist begin.val slist.val.length)) := by
  let good (counts : alloc.vec.Vec Std.U32) (cursor : Nat) :=
    counts.val.length = initial.val.length ∧ counts.val[0]? = initial.val[0]? ∧
    ∀ target initCount : Std.U32, initial.val[target.val + 1]? = some initCount →
      ∃ cur : Std.U32, counts.val[target.val + 1]? = some cur ∧
        cur.val + targetCount target (edgeRange slist cursor slist.val.length) =
          initCount.val + targetCount target (edgeRange slist begin.val slist.val.length)
  unfold ssa.verify.build_segments_loop3 at run
  refine Extracted.loop_partial _
    (fun (counts, k) => good counts k.val)
    (fun out => out.val.length = initial.val.length ∧ out.val[0]? = initial.val[0]? ∧
      ∀ target initCount : Std.U32, initial.val[target.val + 1]? = some initCount →
        (out.val[target.val + 1]?).map UScalar.val =
          some (initCount.val + targetCount target (edgeRange slist begin.val slist.val.length)))
    ?_ _ ⟨rfl, rfl, fun _ c hc => ⟨c, hc, rfl⟩⟩ _ run
  rintro ⟨counts, k⟩ ⟨sized, zero, accounted⟩
  constructor
  · intro out done
    simp only [ssa.verify.build_segments_loop3.body] at done
    split at done
    · simp [bind_eq_ok, lift, bind_ok] at done
    · rename_i outside
      cases ControlFlow.done.inj (Result.ok_injective done)
      have closed : slist.val.length ≤ k.val := by
        simpa only [alloc.vec.Vec.len_val] using Nat.le_of_not_gt outside
      refine ⟨sized, zero, fun target c hc => ?_⟩
      obtain ⟨cur, curAt, total⟩ := accounted target c hc
      rw [curAt, Option.map_some]
      congr 1
      simpa [edgeRange, targetCount, Nat.sub_eq_zero_of_le closed] using total
  · rintro ⟨nextCounts, nextK⟩ step
    simp only [ssa.verify.build_segments_loop3.body] at step
    split at step
    · rename_i inside
      simp only [bind_eq_ok, lift, bind_ok] at step
      obtain ⟨dst, dstRead, slot, slotOk, ⟨old, put⟩, mutRead, step⟩ := step
      obtain ⟨slotIn, oldAt, rfl⟩ := vidx_mut_ok _ _ _ _ mutRead
      obtain ⟨updated, incOk, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨later, advOk, finalStep⟩ := (bind_eq_ok _ _ _).mp step
      have heq := ControlFlow.cont.inj (Result.ok_injective finalStep)
      simp only [Prod.mk.injEq] at heq
      obtain ⟨hnc, hnk⟩ := heq
      subst nextCounts nextK
      have slotVal : slot.val = dst.val + 1 := by rw [add1_ok _ _ slotOk, cast_usize]
      have oldEq : counts.val[slot.val]? = some old := by
        rw [List.getElem?_eq_getElem slotIn, ← oldAt]
      have nextVal := add1_ok _ _ advOk
      have incVal := add_u32_val incOk
      have head := range_head (stop := slist.val.length) (show k.val < slist.val.length from inside) (vec_read dstRead)
      refine ⟨by simpa only [alloc.vec.Vec.set_val_eq, List.length_set] using sized, ?_, ?_⟩
      · rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_ne (by omega : slot.val ≠ 0)]
        exact zero
      · intro target c hc
        obtain ⟨cur, curAt, total⟩ := accounted target c hc
        rw [head] at total
        by_cases same : dst = target
        · subst target
          have curIs := Option.some.inj (oldEq.symm.trans (slotVal.symm ▸ curAt))
          subst cur
          refine ⟨updated, ?_, ?_⟩
          · rw [alloc.vec.Vec.set_val_eq, ← slotVal, List.getElem?_set_self slotIn]
          · simpa [targetCount, List.countP_cons, nextVal, incVal,
              Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using total
        · have ne : slot.val ≠ target.val + 1 := by
            intro eq; exact same (UScalar.eq_of_val_eq (by omega))
          refine ⟨cur, ?_, ?_⟩
          · rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_ne ne]; exact curAt
          · simpa [nextVal, targetCount, same] using total
    · simp at step

private theorem build_segments_loop4_spec {n begin : Std.Usize}
    {counts output : alloc.vec.Vec Std.U32}
    (run : ssa.verify.build_segments_loop4 n counts begin = ok output) :
    output.val.length = counts.val.length ∧
    (∀ index ≤ begin.val, output.val[index]? = counts.val[index]?) ∧
    ∀ row, begin.val ≤ row → row < n.val → RowWidth counts output row := by
  let good (offsets : alloc.vec.Vec Std.U32) (v : Nat) :=
    begin.val ≤ v ∧ offsets.val.length = counts.val.length ∧
    (∀ index ≤ begin.val, offsets.val[index]? = counts.val[index]?) ∧
    (∀ slot, v < slot → offsets.val[slot]? = counts.val[slot]?) ∧
    ∀ row, begin.val ≤ row → row < v → RowWidth counts offsets row
  unfold ssa.verify.build_segments_loop4 at run
  refine Extracted.loop_partial _
    (fun (offsets, v) => good offsets v.val)
    (fun out => out.val.length = counts.val.length ∧
      (∀ index ≤ begin.val, out.val[index]? = counts.val[index]?) ∧
      ∀ row, begin.val ≤ row → row < n.val → RowWidth counts out row)
    ?_ _ ⟨le_rfl, rfl, by simp, by simp, fun _ lo hi => (Nat.not_lt_of_ge lo hi).elim⟩ _ run
  rintro ⟨offsets, v⟩ ⟨began, sized, initial, pending, checked⟩
  constructor
  · intro out done
    simp only [ssa.verify.build_segments_loop4.body] at done
    split at done
    · simp [bind_eq_ok] at done
    · rename_i outside
      cases ControlFlow.done.inj (Result.ok_injective done)
      have closed : n.val ≤ v.val := Nat.le_of_not_gt outside
      exact ⟨sized, initial, fun row lo hi => checked row lo (hi.trans_le closed)⟩
  · rintro ⟨nextOffsets, nextV⟩ step
    simp only [ssa.verify.build_segments_loop4.body] at step
    split at step
    · simp only [bind_eq_ok] at step
      obtain ⟨first, firstRead, v1, v1Ok, ⟨width, put⟩, mutRead, step⟩ := step
      obtain ⟨slotIn, widthAt, rfl⟩ := vidx_mut_ok _ _ _ _ mutRead
      obtain ⟨stop, addOk, finalStep⟩ := (bind_eq_ok _ _ _).mp step
      have heq := ControlFlow.cont.inj (Result.ok_injective finalStep)
      simp only [Prod.mk.injEq] at heq
      obtain ⟨hno, hnv⟩ := heq
      subst nextOffsets nextV
      have v1Val := add1_ok _ _ v1Ok
      have oldCount : counts.val[v1.val]? = some width := by
        rw [← pending v1.val (by omega), List.getElem?_eq_getElem slotIn, ← widthAt]
      refine ⟨by omega, by simpa only [alloc.vec.Vec.set_val_eq, List.length_set] using sized,
        ?_, ?_, ?_⟩
      · intro idx hi
        rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_ne (by omega : v1.val ≠ idx)]
        exact initial idx hi
      · intro idx hi
        rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_ne (by omega : v1.val ≠ idx)]
        exact pending idx (by omega)
      · intro row lo hi c hc
        by_cases same : row = v.val
        · subst row
          obtain rfl := Option.some.inj (oldCount.symm.trans (v1Val.symm ▸ hc))
          refine ⟨first, stop, ?_, ?_, ?_⟩
          · rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_ne (by omega : v1.val ≠ v.val)]
            exact vec_read firstRead
          · rw [alloc.vec.Vec.set_val_eq, ← v1Val, List.getElem?_set_self slotIn]
          · simpa only [Nat.add_comm] using add_u32_val addOk
        · obtain ⟨lo', hi', loAt, hiAt, w⟩ := checked row lo (by omega) c hc
          refine ⟨lo', hi', ?_, ?_, w⟩
          · rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_ne (by omega : v1.val ≠ row)]; exact loAt
          · rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_ne (by omega : v1.val ≠ row + 1)]; exact hiAt
    · simp at step

private def filledContains (preds : alloc.vec.Vec Std.U32)
    (first used : Nat) (source : Std.U32) : Prop :=
  ∃ relative < used, preds.val[first + relative]? = some source

private def RowProgress (offsets fill preds : alloc.vec.Vec Std.U32) (target : Std.U32)
    (remaining : Nat) (seen : Std.U32 → Prop) : Prop :=
  ∃ first stop used : Std.U32,
    offsets.val[target.val]? = some first ∧ offsets.val[target.val + 1]? = some stop ∧
    fill.val[target.val]? = some used ∧ first.val + used.val + remaining = stop.val ∧
    ∀ source, filledContains preds first.val used.val source ↔ seen source

private theorem rowProgress_congr {offsets fill preds : alloc.vec.Vec Std.U32}
    {target : Std.U32} {remaining : Nat} {seen other : Std.U32 → Prop}
    (equiv : ∀ source, seen source ↔ other source)
    (row : RowProgress offsets fill preds target remaining seen) :
    RowProgress offsets fill preds target remaining other := by
  obtain ⟨first, stop, used, firstAt, stopAt, usedAt, budget, rep⟩ := row
  exact ⟨first, stop, used, firstAt, stopAt, usedAt, budget, fun s => (rep s).trans (equiv s)⟩

private theorem filledContains_extend {preds next : alloc.vec.Vec Std.U32}
    {first used : Nat} {new source : Std.U32}
    (inBounds : first + used < preds.val.length)
    (write : next.val = preds.val.set (first + used) new) :
    filledContains next first (used + 1) source ↔
      filledContains preds first used source ∨ source = new := by
  constructor
  · rintro ⟨rel, less, atRel⟩
    by_cases last : rel = used
    · subst rel
      rw [write, List.getElem?_set_self inBounds] at atRel
      exact Or.inr (Option.some.inj atRel).symm
    · rw [write, List.getElem?_set_ne (by omega : first + used ≠ first + rel)] at atRel
      exact Or.inl ⟨rel, by omega, atRel⟩
  · rintro (⟨rel, less, atRel⟩ | rfl)
    · refine ⟨rel, by omega, ?_⟩
      rw [write, List.getElem?_set_ne (by omega : first + used ≠ first + rel)]
      exact atRel
    · exact ⟨used, by omega, by rw [write, List.getElem?_set_self inBounds]⟩

private theorem filledContains_unchanged {preds next : alloc.vec.Vec Std.U32}
    {first used slot : Nat} {new source : Std.U32}
    (outside : slot < first ∨ first + used ≤ slot)
    (write : next.val = preds.val.set slot new) :
    filledContains next first used source ↔ filledContains preds first used source := by
  unfold filledContains
  apply exists_congr
  intro rel
  constructor <;> rintro ⟨less, atRel⟩ <;> refine ⟨less, ?_⟩
  · rw [write, List.getElem?_set_ne (by omega : slot ≠ first + rel)] at atRel; exact atRel
  · rw [write, List.getElem?_set_ne (by omega : slot ≠ first + rel)]; exact atRel

private theorem count_new_head (target first : Std.U32) (rest : List Std.U32) :
    targetCount target (first :: rest) = targetCount target rest + (if first = target then 1 else 0) := by
  by_cases same : first = target <;> simp [targetCount, same]

private theorem fill_source_row
    {sstart slist pstart initFill initPlist outFill outPlist : alloc.vec.Vec Std.U32}
    {v begin : Std.Usize} {stop : Std.U32} {total : Nat}
    {remaining : Std.U32 → Nat} {seen : Std.U32 → Std.U32 → Prop}
    (ordered : RowOrder pstart) (endAt : sstart.val[v.val + 1]? = some stop)
    (fillLen : initFill.val.length = total)
    (ready : ∀ target : Std.U32, target.val < total →
      RowProgress pstart initFill initPlist target
        (remaining target + targetCount target (edgeRange slist begin.val stop.val)) (seen target))
    (run : ssa.verify.build_segments_loop5_loop0 sstart slist pstart v initFill initPlist begin =
      ok (outFill, outPlist)) :
    outFill.val.length = total ∧ ∀ target : Std.U32, target.val < total →
      RowProgress pstart outFill outPlist target (remaining target)
        (fun node => seen target node ∨ node = UScalar.cast .U32 v ∧
          target ∈ edgeRange slist begin.val stop.val) := by
  let pending (e : Nat) := edgeRange slist e stop.val
  let inputSeen (target node : Std.U32) :=
    seen target node ∨ node = UScalar.cast .U32 v ∧ target ∈ pending begin.val
  let good (fill plist : alloc.vec.Vec Std.U32) (e : Nat) :=
    fill.val.length = total ∧ ∃ obs : Std.U32 → Std.U32 → Prop,
      (∀ target : Std.U32, target.val < total → RowProgress pstart fill plist target
        (remaining target + targetCount target (pending e)) (obs target)) ∧
      ∀ target node, obs target node ∨ node = UScalar.cast .U32 v ∧
        target ∈ pending e ↔ inputSeen target node
  unfold ssa.verify.build_segments_loop5_loop0 at run
  refine Extracted.loop_partial _
    (fun (fill, plist, e) => good fill plist e.val)
    (fun (fill, plist) => fill.val.length = total ∧ ∀ target : Std.U32, target.val < total →
      RowProgress pstart fill plist target (remaining target) (inputSeen target))
    ?_ _ ⟨fillLen, seen, ready, fun _ _ => Iff.rfl⟩ _ run
  rintro ⟨fill, plist, e⟩ ⟨sized, obs, rows, accepted⟩
  constructor
  · rintro ⟨aF, aP⟩ done
    simp only [ssa.verify.build_segments_loop5_loop0.body, bind_eq_ok, lift, bind_ok] at done
    obtain ⟨endIdx, endIdxOk, endVal, endRead, done⟩ := done
    have endEq := vec_read endRead
    rw [add1_ok _ _ endIdxOk, endAt] at endEq
    cases Option.some.inj endEq
    split at done
    · simp [bind_eq_ok] at done
    · rename_i exhausted
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ControlFlow.done.inj (Result.ok_injective done))
      have closed : stop.val ≤ e.val := by
        simpa only [cast_usize] using Nat.le_of_not_gt exhausted
      have empty : pending e.val = [] := by
        simp [pending, edgeRange, Nat.sub_eq_zero_of_le closed]
      refine ⟨sized, fun target inside => ?_⟩
      apply rowProgress_congr (fun node => by simpa [empty] using accepted target node)
      simpa [empty, targetCount] using rows target inside
  · rintro ⟨nextFill, nextPlist, nextE⟩ step
    simp only [ssa.verify.build_segments_loop5_loop0.body, bind_eq_ok, lift, bind_ok] at step
    obtain ⟨endIdx, endIdxOk, endVal, endRead, step⟩ := step
    have endEq := vec_read endRead
    rw [add1_ok _ _ endIdxOk, endAt] at endEq
    cases Option.some.inj endEq
    split at step
    · rename_i beforeEnd
      have cont : e.val < stop.val := by
        change e.val < (UScalar.cast .Usize stop).val at beforeEnd
        rwa [cast_usize] at beforeEnd
      simp only [bind_eq_ok] at step
      obtain ⟨written, edgeRead, first, firstRead, used, usedRead, slot, slotOk, ⟨_, putP⟩, mutP, step⟩ := step
      obtain ⟨slotIn, _, rfl⟩ := vidx_mut_ok _ _ _ _ mutP
      obtain ⟨⟨oldU, putF⟩, mutF, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨tIn, oldAt, rfl⟩ := vidx_mut_ok _ _ _ _ mutF
      obtain ⟨updated, incOk, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨later, advOk, finalStep⟩ := (bind_eq_ok _ _ _).mp step
      have heq := ControlFlow.cont.inj (Result.ok_injective finalStep)
      simp only [Prod.mk.injEq] at heq
      obtain ⟨hnf, hnp, hne⟩ := heq
      subst nextFill nextPlist nextE
      have usedAt : fill.val[written.val]? = some used := by simpa only [cast_usize] using vec_read usedRead
      have oldEq : fill.val[written.val]? = some oldU := by
        rw [← cast_usize written, List.getElem?_eq_getElem tIn, ← oldAt]
      have holdEq : oldU = used := Option.some.inj (oldEq.symm.trans usedAt)
      have firstAt : pstart.val[written.val]? = some first := by simpa only [cast_usize] using vec_read firstRead
      have slotVal : (UScalar.cast .Usize slot).val = first.val + used.val := by
        rw [cast_usize, add_u32_val slotOk]
      have nextVal := add1_ok _ _ advOk
      have incVal : updated.val = used.val + 1 := by
        rw [add_u32_val incOk, holdEq]
        rfl
      have range : pending e.val = written :: pending later.val := by
        exact nextVal.symm ▸ range_head cont (vec_read edgeRead)
      have remAt (target : Std.U32) :
          remaining target + targetCount target (pending e.val) =
            remaining target + targetCount target (pending later.val) +
              (if written = target then 1 else 0) := by
        rw [range, count_new_head, Nat.add_assoc]
      have writtenIn : written.val < total := by
        rw [← sized]; exact (List.getElem?_eq_some_iff.mp usedAt).1
      have wRow := rows written writtenIn
      rw [remAt written, ite_eq_left rfl] at wRow
      obtain ⟨wf, ws, wu, wfAt, wsAt, wuAt, budget, _⟩ := wRow
      have eqF := Option.some.inj (wfAt.symm.trans firstAt)
      have eqU := Option.some.inj (wuAt.symm.trans usedAt)
      rw [eqF, eqU] at budget
      have fillWrite : (fill.set (UScalar.cast .Usize written) updated).val =
          fill.val.set written.val updated := by rw [alloc.vec.Vec.set_val_eq, cast_usize]
      have pWrite : (plist.set (UScalar.cast .Usize slot) (UScalar.cast .U32 v)).val =
          plist.val.set (first.val + used.val) (UScalar.cast .U32 v) := by
        rw [alloc.vec.Vec.set_val_eq, slotVal]
      have pIn : first.val + used.val < plist.val.length := slotVal ▸ slotIn
      refine ⟨by simpa only [fillWrite, List.length_set] using sized,
        fun target node => obs target node ∨ written = target ∧ node = UScalar.cast .U32 v, ?_, ?_⟩
      · intro target inside
        have prev := rows target inside
        rw [remAt target] at prev
        obtain ⟨bf, bs, bu, bfAt, bsAt, buAt, bBudget, bCov⟩ := prev
        by_cases same : written = target
        · subst target
          have hbfEq : bf = first := Option.some.inj (bfAt.symm.trans firstAt)
          have hbuEq : bu = used := Option.some.inj (buAt.symm.trans usedAt)
          subst bf bu
          refine ⟨first, ws, updated, firstAt, wsAt, ?_, ?_, ?_⟩
          · rw [fillWrite, List.getElem?_set_self (by simpa [cast_usize] using tIn)]
          · simp only [incVal]; simp only [if_pos rfl] at bBudget; omega
          · intro node
            rw [incVal, filledContains_extend pIn pWrite, bCov]; simp
        · have ne : written.val ≠ target.val := fun eq => same (UScalar.eq_of_val_eq eq)
          have outside : first.val + used.val < bf.val ∨ bf.val + bu.val ≤ first.val + used.val := by
            by_cases lt : written.val < target.val
            · exact Or.inl (lt_of_lt_of_le (by omega) (ordered (by omega) wsAt bfAt))
            · exact Or.inr (by have sep := ordered (by omega) bsAt firstAt; omega)
          refine ⟨bf, bs, bu, bfAt, bsAt, ?_, ?_, ?_⟩
          · rw [fillWrite, List.getElem?_set_ne ne]; exact buAt
          · simpa [same] using bBudget
          · intro node
            rw [filledContains_unchanged outside pWrite, bCov]; simp [same]
      · intro target node
        rw [← accepted target node, range, List.mem_cons]
        constructor <;> intro h <;> tauto
    · simp at step

private def sliceEdgeCount (sstart slist : alloc.vec.Vec Std.U32)
    (target : Std.U32) (v : Nat) : Nat → Nat
  | 0 => 0
  | rem + 1 =>
    (match sstart.val[v]?, sstart.val[v + 1]? with
     | some a, some b => targetCount target (edgeRange slist a.val b.val)
     | _, _ => 0) + sliceEdgeCount sstart slist target (v + 1) rem

private theorem sliceEdgeCount_eq_range {sstart slist : alloc.vec.Vec Std.U32}
    {target : Std.U32} {v rem : Nat}
    (hmono : ∀ u, v ≤ u → u < v + rem → ∀ a b : Std.U32,
      sstart.val[u]? = some a → sstart.val[u + 1]? = some b → a.val ≤ b.val)
    {startVal endVal : Std.U32}
    (hstart : sstart.val[v]? = some startVal)
    (hend : sstart.val[v + rem]? = some endVal)
    (hlen : v + rem < sstart.val.length) :
    sliceEdgeCount sstart slist target v rem =
      targetCount target (edgeRange slist startVal.val endVal.val) := by
  induction rem generalizing v startVal with
  | zero =>
    obtain rfl := Option.some.inj (hstart.symm.trans hend)
    simp [sliceEdgeCount, edgeRange, targetCount]
  | succ k ih =>
    have hmidIn : v + 1 < sstart.val.length := by omega
    let mid := sstart.val[v + 1]
    have hmid : sstart.val[v + 1]? = some mid := List.getElem?_eq_getElem hmidIn
    have hle1 : startVal.val ≤ mid.val := hmono v (le_refl _) (by omega) startVal mid hstart hmid
    have hle2 : mid.val ≤ endVal.val := by
      clear ih hstart hle1
      induction k generalizing v mid with
      | zero => exact (Option.some.inj (hmid.symm.trans hend)).le
      | succ j ih2 =>
        have hn : v + 2 < sstart.val.length := by omega
        let m2 := sstart.val[v + 2]
        have hm2 : sstart.val[v + 2]? = some m2 := List.getElem?_eq_getElem hn
        exact (hmono (v + 1) (by omega) (by omega) mid m2 hmid hm2).trans
          (ih2 (v := v + 1) (fun u hu1 hu2 => hmono u (by omega) (by omega))
            (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hend)
            (by omega) (by omega) hm2)
    rw [sliceEdgeCount, hstart, hmid]
    have hrec := ih (v := v + 1) (startVal := mid)
      (fun u hu1 hu2 => hmono u (by omega) (by omega))
      hmid (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hend) (by omega)
    rw [hrec, ← count_range_append hle1 hle2]

/-- Every edge in `(g.pstart, g.plist)` matches `(g.sstart, g.slist)` exactly. -/
def PredecessorsTranspose (g : ssa.verify.SegGraph) (count : Nat) : Prop :=
  ∀ target : Std.U32, target.val < count →
    ∃ first stop : Std.U32,
      g.pstart.val[target.val]? = some first ∧
      g.pstart.val[target.val + 1]? = some stop ∧
      ∀ source : Std.U32,
        (∃ index, first.val ≤ index ∧ index < stop.val ∧ g.plist.val[index]? = some source) ↔
          CsrSuccessor g.sstart.deref g.slist.deref source target

private theorem edgeRange_member {edges : alloc.vec.Vec Std.U32} {first stop : Nat} {target : Std.U32} :
    target ∈ edgeRange edges first stop ↔
      ∃ index, first ≤ index ∧ index < stop ∧ edges.val[index]? = some target := by
  rw [List.mem_iff_getElem?]
  constructor
  · rintro ⟨rel, found⟩
    rw [edgeRange, List.getElem?_take] at found
    split at found
    · rename_i before
      rw [List.getElem?_drop] at found
      refine ⟨first + rel, by omega, by omega, ?_⟩
      simpa [Nat.add_comm] using found
    · simp at found
  · rintro ⟨idx, lo, hi, found⟩
    refine ⟨idx - first, ?_⟩
    rw [edgeRange, List.getElem?_take, ite_eq_left (by omega), List.getElem?_drop]
    have comp : idx - first + first = idx := by omega
    simpa only [comp, Nat.add_comm first (idx - first)] using found

theorem production_predecessors_transpose {g : ssa.verify.SegGraph} {n : Std.Usize}
    {pstart0 pstart1 fill0 plist0 : alloc.vec.Vec Std.U32}
    (hsize : n.val < 2 ^ 32)
    (hsstartLen : g.sstart.val.length = n.val + 1)
    (hsstart0 : g.sstart.val[0]? = some 0#u32)
    (hsstartEnd : g.sstart.val[n.val]? = some (UScalar.cast .U32 g.slist.len))
    (hslistLt : g.slist.val.length < 2 ^ 32)
    (hsstartMono : ∀ v < n.val, ∀ a b : Std.U32,
      g.sstart.val[v]? = some a → g.sstart.val[v + 1]? = some b → a.val ≤ b.val)
    (hp0 : pstart0.val = List.replicate (n.val + 1) 0#u32)
    (hfill0 : fill0.val = List.replicate n.val 0#u32)
    (hloop3 : ssa.verify.build_segments_loop3 g.slist pstart0 0#usize = ok pstart1)
    (hloop4 : ssa.verify.build_segments_loop4 n pstart1 0#usize = ok g.pstart)
    (hloop5 : ssa.verify.build_segments_loop5 n g.sstart g.slist g.pstart 0#usize fill0 plist0 =
      ok g.plist) :
    PredecessorsTranspose g n.val := by
  obtain ⟨cLen, _, cAt⟩ := build_segments_loop3_spec hloop3
  rw [hp0, List.length_replicate] at cLen
  obtain ⟨oLen, _, widths⟩ := build_segments_loop4_spec hloop4
  have ordered : RowOrder g.pstart := rowOrder_of_widths cLen oLen (fun r hr => widths r (by simp) hr)
  have hcastSlist : (UScalar.cast .U32 g.slist.len : Std.U32).val = g.slist.val.length := by
    simp [UScalar.cast_val_eq]
    exact hslistLt
  have initReady (target : Std.U32) (ht : target.val < n.val) :
      RowProgress g.pstart fill0 plist0 target
        (sliceEdgeCount g.sstart g.slist target 0 (n.val - 0)) (fun _ => False) := by
    have zAt : pstart0.val[target.val + 1]? = some 0#u32 := by
      rw [hp0, List.getElem?_replicate, ite_eq_left (by omega)]
    have mapped := cAt target 0#u32 zAt
    have wIn : target.val + 1 < pstart1.val.length := by omega
    let width := pstart1.val[target.val + 1]
    have wAt : pstart1.val[target.val + 1]? = some width := List.getElem?_eq_getElem wIn
    rw [wAt, Option.map_some] at mapped
    have wVal : width.val = targetCount target (edgeRange g.slist 0 g.slist.val.length) := by
      simpa using Option.some.inj mapped
    obtain ⟨first, stop, fAt, sAt, wEq⟩ := widths target.val (by simp) ht width wAt
    have fillAt : fill0.val[target.val]? = some 0#u32 := by
      rw [hfill0, List.getElem?_replicate, ite_eq_left ht]
    have cntEq := sliceEdgeCount_eq_range (sstart := g.sstart) (slist := g.slist) (target := target)
      (v := 0) (rem := n.val) (fun u _ hu => hsstartMono u (by omega))
      (endVal := UScalar.cast .U32 g.slist.len)
      hsstart0 (by simpa only [Nat.zero_add] using hsstartEnd) (by omega)
    rw [hcastSlist] at cntEq
    refine ⟨first, stop, 0#u32, fAt, sAt, fillAt, ?_, ?_⟩
    · simp only [Nat.sub_zero, cntEq, UScalar.ofNatCore_val_eq, Nat.add_zero]
      omega
    · intro _; simp [filledContains]
  have hfinal : ∀ target : Std.U32, target.val < n.val →
      ∃ first stop used : Std.U32,
        g.pstart.val[target.val]? = some first ∧ g.pstart.val[target.val + 1]? = some stop ∧
        first.val + used.val = stop.val ∧
        ∀ source, filledContains g.plist first.val used.val source ↔
          source.val < n.val ∧ CsrSuccessor g.sstart.deref g.slist.deref source target := by
    let inv (v : Nat) (fill plist : alloc.vec.Vec Std.U32) :=
      fill.val.length = n.val ∧ ∃ obs : Std.U32 → Std.U32 → Prop,
        (∀ target : Std.U32, target.val < n.val →
          RowProgress g.pstart fill plist target (sliceEdgeCount g.sstart g.slist target v (n.val - v)) (obs target)) ∧
        ∀ target source,
          obs target source ∨ (v ≤ source.val ∧ source.val < n.val ∧
            CsrSuccessor g.sstart.deref g.slist.deref source target) ↔
          (source.val < n.val ∧ CsrSuccessor g.sstart.deref g.slist.deref source target)
    have hinv : inv 0 fill0 plist0 :=
      ⟨by rw [hfill0, List.length_replicate], fun _ _ => False, initReady, fun _ _ => by simp⟩
    unfold ssa.verify.build_segments_loop5 at hloop5
    refine Extracted.loop_partial _
      (fun (v, fill, plist) => inv v.val fill plist)
      (fun plist => ∀ target : Std.U32, target.val < n.val →
        ∃ first stop used : Std.U32,
          g.pstart.val[target.val]? = some first ∧ g.pstart.val[target.val + 1]? = some stop ∧
          first.val + used.val = stop.val ∧
          ∀ source, filledContains plist first.val used.val source ↔
            source.val < n.val ∧ CsrSuccessor g.sstart.deref g.slist.deref source target)
      ?_ _ hinv _ hloop5
    rintro ⟨v, fill, plist⟩ ⟨sized, obs, rows, accepted⟩
    constructor
    · intro out done
      simp only [ssa.verify.build_segments_loop5.body] at done
      split at done
      · simp [bind_eq_ok, lift, bind_ok] at done
      · rename_i exhausted
        cases ControlFlow.done.inj (Result.ok_injective done)
        have closed : n.val ≤ v.val := Nat.le_of_not_gt exhausted
        intro target ht
        obtain ⟨first, stop, used, fAt, sAt, _, budget, rep⟩ := rows target ht
        refine ⟨first, stop, used, fAt, sAt, ?_, fun source => ?_⟩
        · simpa [sliceEdgeCount, Nat.sub_eq_zero_of_le closed] using budget
        · rw [rep]
          have empty : ¬(v.val ≤ source.val ∧ source.val < n.val ∧
              CsrSuccessor g.sstart.deref g.slist.deref source target) := by omega
          simpa [empty] using accepted target source
    · rintro ⟨nextV, nextFill, nextPlist⟩ step
      simp only [ssa.verify.build_segments_loop5.body] at step
      split at step
      · rename_i inside
        simp only [bind_eq_ok, lift, bind_ok] at step
        obtain ⟨first, firstRead, ⟨f1, p1⟩, fillRun, step⟩ := step
        obtain ⟨later, advOk, finalStep⟩ := (bind_eq_ok _ _ _).mp step
        have heq := ControlFlow.cont.inj (Result.ok_injective finalStep)
        simp only [Prod.mk.injEq] at heq
        obtain ⟨hnv, hnf, hnp⟩ := heq
        subst nextV nextFill nextPlist
        have firstAt := vec_read firstRead
        have stopIn : v.val + 1 < g.sstart.val.length := by
          change v.val < n.val at inside; omega
        let stop := g.sstart.val[v.val + 1]
        have stopAt : g.sstart.val[v.val + 1]? = some stop := List.getElem?_eq_getElem stopIn
        have vNext := add1_ok _ _ advOk
        have advCnt : n.val - v.val = (n.val - (v.val + 1)) + 1 := by omega
        let srcU32 := UScalar.cast .U32 v
        have srcVal : srcU32.val = v.val := by
          dsimp only [srcU32]
          simp only [UScalar.cast_val_eq, UScalarTy.U32_numBits_eq]
          exact Nat.mod_eq_of_lt (by omega)
        have fillReady (target : Std.U32) (ht : target.val < n.val) :
            RowProgress g.pstart fill plist target
              (sliceEdgeCount g.sstart g.slist target (v.val + 1) (n.val - (v.val + 1)) +
                targetCount target (edgeRange g.slist (UScalar.cast .Usize first).val stop.val))
              (obs target) := by
          have prev := rows target ht
          rw [advCnt, sliceEdgeCount, firstAt, stopAt] at prev
          simpa only [cast_usize, Nat.add_comm] using prev
        obtain ⟨fSized, filledRows⟩ := fill_source_row ordered stopAt sized fillReady fillRun
        refine ⟨fSized, fun target source => obs target source ∨
          source = srcU32 ∧ target ∈ edgeRange g.slist first.val stop.val, ?_, ?_⟩
        · intro target ht
          simpa only [vNext, cast_usize] using filledRows target ht
        · intro target source
          have idSrc : source = srcU32 ↔ source.val = v.val :=
            ⟨fun h => h ▸ srcVal, fun h => UScalar.eq_of_val_eq (h.trans srcVal.symm)⟩
          have edgeIff : target ∈ edgeRange g.slist first.val stop.val ↔
              CsrSuccessor g.sstart.deref g.slist.deref srcU32 target := by
            rw [edgeRange_member]
            constructor
            · rintro ⟨idx, lo, hi, atIdx⟩
              exact ⟨first, stop, idx, by simpa [BeamcProofs.Ssa.deref_val, srcVal] using firstAt,
                by simpa [BeamcProofs.Ssa.deref_val, srcVal] using stopAt, lo, hi,
                by simpa [BeamcProofs.Ssa.deref_val] using atIdx⟩
            · rintro ⟨f', s', idx, hf', hs', lo, hi, atIdx⟩
              rw [BeamcProofs.Ssa.deref_val, srcVal, firstAt] at hf'
              rw [BeamcProofs.Ssa.deref_val, srcVal, stopAt] at hs'
              cases Option.some.inj hf'; cases Option.some.inj hs'
              exact ⟨idx, lo, hi, by simpa [BeamcProofs.Ssa.deref_val] using atIdx⟩
          rw [vNext]
          refine Iff.trans ?_ (accepted target source)
          constructor
          · rintro ((ho | ⟨hs, ht⟩) | ⟨hlo, hhi, hc⟩)
            · exact Or.inl ho
            · rw [idSrc] at hs
              have hsrc : source = srcU32 := idSrc.mpr hs
              exact Or.inr ⟨by omega, by omega, hsrc ▸ edgeIff.mp ht⟩
            · exact Or.inr ⟨by omega, hhi, hc⟩
          · rintro (ho | ⟨hlo, hhi, hc⟩)
            · exact Or.inl (Or.inl ho)
            · by_cases eq : source.val = v.val
              · have hsrc : source = srcU32 := idSrc.mpr eq
                exact Or.inl (Or.inr ⟨hsrc, edgeIff.mpr (hsrc ▸ hc)⟩)
              · exact Or.inr ⟨by omega, hhi, hc⟩
      · simp at step
  intro target ht
  obtain ⟨first, stop, used, fAt, sAt, budget, rep⟩ := hfinal target ht
  refine ⟨first, stop, fAt, sAt, fun source => ?_⟩
  have heq : (∃ index, first.val ≤ index ∧ index < stop.val ∧ g.plist.val[index]? = some source) ↔
      filledContains g.plist first.val used.val source := by
    constructor
    · rintro ⟨idx, lo, hi, atIdx⟩
      refine ⟨idx - first.val, by omega, ?_⟩
      have : first.val + (idx - first.val) = idx := by omega
      rwa [this]
    · rintro ⟨rel, hrel, atRel⟩
      exact ⟨first.val + rel, by omega, by omega, atRel⟩
  rw [heq, rep]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  obtain ⟨_, _, _, _, hstop, _, _, _⟩ := h
  have := (List.getElem?_eq_some_iff.mp hstop).1
  rw [BeamcProofs.Ssa.deref_val, hsstartLen] at this
  exact by omega

end BeamcProofs.Opt.FullPassSound.Gvn
