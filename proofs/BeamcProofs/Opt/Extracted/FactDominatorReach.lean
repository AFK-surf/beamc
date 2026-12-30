import BeamcProofs.Opt.FullPassSound.Gvn.Intervals

namespace BeamcProofs.Opt.Extracted.FactDominatorReach

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Ssa (add1_ok bind_eq_ok vidx_ok)
open BeamcProofs.Opt.Escape (vidx_mut_ok)
open BeamcProofs.Opt.FullPassSound.Gvn

private abbrev U32Vec := alloc.vec.Vec Std.U32

private theorem child_vec_read {table : U32Vec} {index : Std.Usize} {value : Std.U32}
    (read : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) table index = ok value) :
    table.val[index.val]? = some value := by
  obtain ⟨inside, found⟩ := vidx_ok _ _ _ read
  rw [List.getElem?_eq_getElem inside, ← found]

private theorem child_add {left right total : Std.U32} (run : left + right = ok total) :
    total.val = left.val + right.val := by
  have fact := UScalar.add_equiv left right
  rw [run] at fact
  simp at fact
  exact fact.2.1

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


private theorem computed_children {count starts edges pre last}
    (run : DominatorComputation count starts edges pre last)
    (complete : count.val < starts.val.length) (fits : count.val ≤ opt.cfg.NONE.val) :
    ProductionChildRows run.postorder run.parents run.childStarts run.children count.val := by
  obtain ⟨startsLength, initialStarts, counts, _, initialFill, initialChildren, startsLengthRun, allocated,
    counted, offsets, filled⟩ := run.indexed
  have resized := alloc.vec.Vec.resize_spec core.clone.CloneU32 (alloc.vec.Vec.new Std.U32)
    startsLength 0#u32 rfl
  rw [allocated] at resized
  have contents : initialStarts.val = List.replicate (count.val + 1) 0#u32 := by
    simpa [alloc.vec.Vec.new, alloc.vec.Vec.val, alloc.vec.Vec.from, Slice.from_val, List.resize,
      add1_ok _ _ startsLengthRun] using (WP.spec_ok initialStarts).mp resized
  obtain ⟨offsetsLength, prepared⟩ := production_child_offsets offsets
  exact production_child_rows contents counted offsetsLength (fun row => prepared row (by simp)) filled
    (fun lookup valid => run.parent_in_graph complete fits (by simpa [ParentEdge] using lookup) valid)

private theorem computed_numbering {count starts edges pre last}
    (run : DominatorComputation count starts edges pre last)
    (complete : count.val < starts.val.length) (fits : count.val ≤ opt.cfg.NONE.val) :
    NumberingResult run.parents.deref run.childStarts run.children pre last := by
  obtain ⟨initial, _, putRoot, emptyStack, counter, stack, allocated, rootSlot, made,
    advanced, entered, numbered⟩ := run.numbered
  refine production_intervals_from_root (order := run.reverseIndices.deref)
    allocated rootSlot made advanced entered numbered ?_
  intro parent child first stop index inside atFirst atStop low high childRead
  obtain ⟨edge, parentKnown, notRoot, childIn⟩ :=
    run.child_row complete fits inside atFirst atStop low high childRead
  have ranked := (run.assigned_parents complete fits).2.2.2 edge parentKnown
  exact ⟨childIn, Relation.ReflTransGen.tail .refl edge, ranked.1 notRoot⟩

private theorem path_visits {starts edges : Slice U32} {parent node : U32}
    (path : Relation.ReflTransGen (CsrSuccessor starts edges) 0#u32 node)
    (dominates : CsrDominates starts edges parent node) :
    Relation.ReflTransGen (CsrSuccessor starts edges) 0#u32 parent := by
  classical
  rcases dominates with rfl | unavoidable
  · exact .refl
  · have visitedOrAvoided : ∀ {node},
        Relation.ReflTransGen (CsrSuccessor starts edges) 0#u32 node →
          Relation.ReflTransGen (CsrSuccessor starts edges) 0#u32 parent ∨
          Relation.ReflTransGen (fun source next => CsrSuccessor starts edges source next ∧ next ≠ parent) 0#u32 node := by
      intro current path
      induction path with
      | refl => exact .inr .refl
      | @tail source target previous edge prior =>
        rcases prior with visited | avoided
        · exact .inl visited
        · by_cases same : target = parent
          · exact .inl (same ▸ previous.tail edge)
          · exact .inr (avoided.tail ⟨edge, same⟩)
    exact (visitedOrAvoided path).resolve_right unavoidable

private theorem rank_at {count starts edges pre last}
    (run : DominatorComputation count starts edges pre last) (fits : count.val ≤ opt.cfg.NONE.val)
    {rank : Nat} {node : U32} (inside : rank < run.postorder.val.length)
    (read : run.postorder.val[run.postorder.val.length - 1 - rank]? = some node) :
    rpoRank run.reverseIndices.deref node = rank := by
  have theoremAt := run.production_rpo_rank rank inside node read
  have bound := run.postorder_size run.postorder_nodup
  have countFit : count.val < 2 ^ 32 := by
    have maxFits : opt.cfg.NONE.val < 2 ^ 32 := by simp [opt.cfg.NONE, U32.rMax]
    omega
  rw [Nat.mod_eq_of_lt (show rank < 2 ^ 32 by omega)] at theoremAt
  unfold rpoRank
  rw [BeamcProofs.Ssa.deref_val]
  cases actual : run.reverseIndices.val[node.val]? with
  | none => simp [actual] at theoremAt
  | some code => simpa [actual] using theoremAt

/-- Every reachable segment receives a non-sentinel dominance preorder
in the actual solver result. -/
theorem reachable_numbered {count : Usize} {starts edges : Slice U32} {pre last : U32Vec}
    (ran : opt.cfg.dom_intervals count starts edges = ok (pre, last))
    (complete : count.val < starts.val.length) (fits : count.val ≤ opt.cfg.NONE.val)
    (nonempty : 0 < count.val) {node : U32}
    (path : Relation.ReflTransGen (CsrSuccessor starts edges) 0#u32 node) :
    ∃ label, NumberedAt pre node label := by
  have nonzero : count ≠ 0#usize := fun same => by simp [same] at nonempty
  obtain ⟨computed⟩ := production_dominator_computation nonzero ran
  let reachable (n : U32) := Relation.ReflTransGen (CsrSuccessor starts edges) 0#u32 n
  have ranked (n : U32) (reached : reachable n) :
      ∃ rank, rank < computed.postorder.val.length ∧
        computed.postorder.val[computed.postorder.val.length - 1 - rank]? = some n := by
    have member := (computed.postorder_reachability.2.2 n).mpr reached
    obtain ⟨index, found⟩ := List.mem_iff_getElem?.mp member
    have inside := (List.getElem?_eq_some_iff.mp found).1
    refine ⟨computed.postorder.val.length - 1 - index, by omega, ?_⟩
    have rank : computed.postorder.val.length - 1 - (computed.postorder.val.length - 1 - index) = index := by omega
    rwa [rank]
  have numbering := computed_numbering computed complete fits
  have childRows := computed_children computed complete fits
  have every (rank : Nat) : ∀ n, reachable n → rank < computed.postorder.val.length →
      computed.postorder.val[computed.postorder.val.length - 1 - rank]? = some n →
      ∃ label, NumberedAt pre n label := by
    induction rank using Nat.strong_induction_on with
    | ind rank ih =>
      intro n reached inside read
      by_cases root : n = 0#u32
      · subst n
        exact ⟨0#u32, numbering.rootZero, by simp [opt.cfg.NONE, U32.rMax]⟩
      · have called : n ∈ computed.postorder.val := List.mem_of_getElem? read
        obtain ⟨parent, link, valid⟩ := (computed.assigned_parents complete fits).2.1 n called
        have present := path_visits reached (computed.parent_dominates complete fits (Relation.ReflTransGen.tail .refl link))
        obtain ⟨earlier, early, atParent⟩ := ranked parent present
        have ordered := ((computed.assigned_parents complete fits).2.2.2 link valid).1 root
        rw [rank_at computed fits inside read, rank_at computed fits early atParent] at ordered
        obtain ⟨label, parentNumbered⟩ := ih earlier ordered parent present early atParent
        have positive : 1 ≤ rank := by omega
        obtain ⟨first, stop, startAt, stopAt, visited, lo, hi, stored⟩ :=
          childRows.complete positive inside read link valid (computed.parent_in_graph complete fits link valid)
        exact numbering.childNumbered parentNumbered ⟨stop, startAt, stopAt, lo, hi, stored⟩
  obtain ⟨rank, inside, read⟩ := ranked node path
  exact every rank node path inside read

end BeamcProofs.Opt.Extracted.FactDominatorReach
