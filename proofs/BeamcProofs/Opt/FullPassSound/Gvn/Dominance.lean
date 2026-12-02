import BeamcProofs.Opt.Extracted.Dce

namespace BeamcProofs.Opt.FullPassSound.Gvn

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.Opt
open BeamcProofs.Ssa (add1_ok bind_eq_ok cast_usize sidx_ok vidx_ok)
open BeamcProofs.Opt.Escape (vidx_mut_ok)

/-- A parent edge in the partially constructed dominator tree. -/
def ParentEdge (parents : Slice Std.U32) (parent child : Std.U32) : Prop :=
  parents.val[child.val]? = some parent

/-- Ancestor membership in the current parent relation. -/
abbrev ParentAncestor (parents : Slice Std.U32) (ancestor node : Std.U32) : Prop :=
  Relation.ReflTransGen (ParentEdge parents) ancestor node

/-- Reverse postorder index read by the extracted intersection algorithm. -/
def rpoRank (order : Slice Std.U32) (node : Std.U32) : Nat :=
  ((order.val[node.val]?).getD 0#u32).val

private theorem lookup_u32 {table : Slice Std.U32} {index value : Std.U32}
    (read : Slice.index_usize table (UScalar.cast .Usize index) = ok value) :
    table.val[index.val]? = some value := by
  obtain ⟨inside, found⟩ := sidx_ok _ _ _ read
  rw [← cast_usize index, List.getElem?_eq_getElem inside, ← found]

private theorem ancestor_rank_le {parents order : Slice Std.U32}
    (ranked : ∀ {parent child}, ParentEdge parents parent child →
      rpoRank order parent ≤ rpoRank order child)
    {ancestor node : Std.U32} (path : ParentAncestor parents ancestor node) :
    rpoRank order ancestor ≤ rpoRank order node := by
  induction path with
  | refl => exact Nat.le_refl _
  | tail _ edge previous => exact previous.trans (ranked edge)

private theorem common_parent_step {parents order : Slice Std.U32}
    (ranked : ∀ {parent child}, ParentEdge parents parent child →
      rpoRank order parent ≤ rpoRank order child)
    {left right parent ancestor : Std.U32}
    (up : ParentEdge parents parent left) (larger : rpoRank order right < rpoRank order left) :
    (ParentAncestor parents ancestor parent ∧ ParentAncestor parents ancestor right) ↔
      (ParentAncestor parents ancestor left ∧ ParentAncestor parents ancestor right) := by
  constructor
  · rintro ⟨first, second⟩
    exact ⟨first.tail up, second⟩
  · rintro ⟨first, second⟩
    have before := (ancestor_rank_le ranked second).trans_lt larger
    cases first with
    | refl => exact (Nat.lt_irrefl _ before).elim
    | tail first last =>
      have same := Option.some.inj (last.symm.trans up)
      exact ⟨same ▸ first, second⟩

private theorem intersect_ascend {parents order : Slice Std.U32} {start fixed output : Std.U32}
    (ranked : ∀ {parent child}, ParentEdge parents parent child →
      rpoRank order parent ≤ rpoRank order child)
    (run : opt.cfg.intersect_loop0_loop0 parents order start fixed = ok output) :
    ∀ ancestor, (ParentAncestor parents ancestor output ∧ ParentAncestor parents ancestor fixed) ↔
      (ParentAncestor parents ancestor start ∧ ParentAncestor parents ancestor fixed) := by
  let common (node : Std.U32) := ∀ ancestor,
    (ParentAncestor parents ancestor node ∧ ParentAncestor parents ancestor fixed) ↔
      (ParentAncestor parents ancestor start ∧ ParentAncestor parents ancestor fixed)
  unfold opt.cfg.intersect_loop0_loop0 at run
  refine Extracted.loop_partial _ common common ?_ _ (fun _ => Iff.rfl) _ run
  intro node previous
  constructor
  · intro final done
    simp only [opt.cfg.intersect_loop0_loop0.body, lift, bind_ok, bind_eq_ok] at done
    obtain ⟨_, _, _, _, done⟩ := done
    split at done
    · simp [bind_eq_ok] at done
    · cases ControlFlow.done.inj (Result.ok_injective done)
      exact previous
  · intro parent step
    simp only [opt.cfg.intersect_loop0_loop0.body, lift, bind_ok, bind_eq_ok] at step
    obtain ⟨nodeRank, nodeRead, fixedRank, fixedRead, step⟩ := step
    split at step
    · rename_i higher
      rw [bind_eq_ok] at step
      obtain ⟨actualParent, parentRead, step⟩ := step
      cases ControlFlow.cont.inj (Result.ok_injective step)
      have leftAt := lookup_u32 nodeRead
      have rightAt := lookup_u32 fixedRead
      have strict : fixedRank.val < nodeRank.val := higher
      have larger : rpoRank order fixed < rpoRank order node := by
        simpa only [rpoRank, leftAt, rightAt, Option.getD_some] using strict
      exact fun ancestor => (common_parent_step ranked (lookup_u32 parentRead) larger).trans (previous ancestor)
    · simp at step

/-- The real Cooper-Harvey-Kennedy intersection leaves exactly the same
common ancestors when each parent step stays earlier in reverse postorder. -/
theorem production_intersect_common_ancestors {parents order : Slice Std.U32}
    {left right output : Std.U32}
    (ranked : ∀ {parent child}, ParentEdge parents parent child →
      rpoRank order parent ≤ rpoRank order child)
    (run : opt.cfg.intersect parents order left right = ok output) :
    ∀ ancestor, ParentAncestor parents ancestor output ↔
      ParentAncestor parents ancestor left ∧ ParentAncestor parents ancestor right := by
  let original (ancestor : Std.U32) :=
    ParentAncestor parents ancestor left ∧ ParentAncestor parents ancestor right
  unfold opt.cfg.intersect opt.cfg.intersect_loop0 at run
  refine Extracted.loop_partial _
    (fun (x, y) => ∀ ancestor,
      (ParentAncestor parents ancestor x ∧ ParentAncestor parents ancestor y) ↔ original ancestor)
    (fun z => ∀ ancestor, ParentAncestor parents ancestor z ↔ original ancestor)
    ?_ _ (fun _ => Iff.rfl) _ run
  rintro ⟨x, y⟩ known
  constructor
  · intro final done
    simp only [opt.cfg.intersect_loop0.body] at done
    by_cases same : x = y
    · simp [same] at done
      subst y
      subst final
      intro ancestor
      simpa only [and_self] using known ancestor
    · have different : (x != y) = true := by
        simpa using (fun equal => same (UScalar.eq_of_val_eq equal) : x.val ≠ y.val)
      simp [different, bind_eq_ok] at done
  · rintro ⟨newX, newY⟩ step
    simp only [opt.cfg.intersect_loop0.body] at step
    split at step
    · rw [bind_eq_ok] at step
      obtain ⟨x', movedX, step⟩ := step
      rw [bind_eq_ok] at step
      obtain ⟨y', movedY, step⟩ := step
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective step))
      change opt.cfg.intersect_loop0_loop0 parents order y _ = ok _ at movedY
      intro ancestor
      have shiftedLeft := intersect_ascend ranked movedX ancestor
      have shiftedRight := intersect_ascend ranked movedY ancestor
      exact (and_comm.trans (shiftedRight.trans and_comm)).trans (shiftedLeft.trans (known ancestor))
    · simp at step

private def ancestorCandidate (parents : Slice Std.U32) (candidate ancestor : Std.U32) : Prop :=
  candidate = opt.cfg.NONE ∨ ParentAncestor parents ancestor candidate

private theorem pred_update_ancestors
    {parents order : Slice Std.U32} {candidate pred next : Std.U32}
    (ranked : ∀ {parent child}, ParentEdge parents parent child →
      rpoRank order parent ≤ rpoRank order child)
    (usable : ¬ ParentAncestor parents opt.cfg.NONE pred)
    (run : (if candidate = opt.cfg.NONE then ok pred
      else opt.cfg.intersect parents order pred candidate) = ok next) :
    ∀ ancestor, ancestorCandidate parents next ancestor ↔
      ancestorCandidate parents candidate ancestor ∧ ParentAncestor parents ancestor pred := by
  by_cases first : candidate = opt.cfg.NONE
  · rw [ite_eq_left first] at run
    cases Result.ok_injective run
    have real : pred ≠ opt.cfg.NONE := by
      intro same
      subst pred
      exact usable .refl
    intro ancestor
    simp [ancestorCandidate, first, real]
  · rw [ite_eq_right first] at run
    have real : next ≠ opt.cfg.NONE := by
      intro same
      subst next
      exact usable ((production_intersect_common_ancestors ranked run _).mp .refl).1
    intro ancestor
    simpa [ancestorCandidate, real, first, and_comm] using
      production_intersect_common_ancestors ranked run ancestor

private def remainingAncestors (parents : Slice Std.U32) (preds : alloc.vec.Vec Std.U32)
    (start stop : Nat) (ancestor : Std.U32) : Prop :=
  ∀ (index : Nat), start ≤ index → index < stop →
    ∀ pred, preds.val[index]? = some pred →
    ∀ parent, ParentEdge parents parent pred → parent ≠ opt.cfg.NONE →
    ParentAncestor parents ancestor pred

private theorem vec_lookup_u32 {table : alloc.vec.Vec Std.U32} {index : Std.Usize} {value : Std.U32}
    (read : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
      table index = ok value) : table.val[index.val]? = some value := by
  obtain ⟨inside, found⟩ := vidx_ok _ _ _ read
  rw [List.getElem?_eq_getElem inside, ← found]

/-- The real predecessor sweep intersects the parent chains of all
predecessors whose current dominators have been assigned. -/
theorem production_predecessor_intersection
    {order starts preds parents : alloc.vec.Vec Std.U32} {block first : Std.Usize}
    {stop start output : Std.U32}
    (endAt : starts.val[block.val + 1]? = some stop)
    (ranked : ∀ {parent child}, ParentEdge parents.deref parent child →
      rpoRank order.deref parent ≤ rpoRank order.deref child)
    (usable : ∀ {pred parent}, ParentEdge parents.deref parent pred →
      parent ≠ opt.cfg.NONE → ¬ ParentAncestor parents.deref opt.cfg.NONE pred)
    (run : opt.cfg.dom_intervals_loop5_loop0_loop0 order starts preds parents block start first = ok output) :
    ∀ ancestor, ancestorCandidate parents.deref output ancestor ↔
      ancestorCandidate parents.deref start ancestor ∧
        remainingAncestors parents.deref preds first.val stop.val ancestor := by
  let original (ancestor : Std.U32) := ancestorCandidate parents.deref start ancestor ∧
    remainingAncestors parents.deref preds first.val stop.val ancestor
  unfold opt.cfg.dom_intervals_loop5_loop0_loop0 at run
  refine Extracted.loop_partial _
    (fun (candidate, cursor) => ∀ ancestor,
      (ancestorCandidate parents.deref candidate ancestor ∧
        remainingAncestors parents.deref preds cursor.val stop.val ancestor) ↔ original ancestor)
    (fun answer => ∀ ancestor, ancestorCandidate parents.deref answer ancestor ↔ original ancestor)
    ?_ _ (fun _ => Iff.rfl) _ run
  rintro ⟨current, cursor⟩ known
  constructor
  · intro result done
    simp only [opt.cfg.dom_intervals_loop5_loop0_loop0.body, lift, bind_ok, bind_eq_ok] at done
    obtain ⟨index, advanced, actualStop, endRead, done⟩ := done
    have actualEnd := vec_lookup_u32 endRead
    rw [add1_ok _ _ advanced, endAt] at actualEnd
    cases Option.some.inj actualEnd
    split at done
    · simp [bind_eq_ok] at done
    · rename_i outside
      cases ControlFlow.done.inj (Result.ok_injective done)
      have finished : stop.val ≤ cursor.val := by
        apply Nat.le_of_not_gt
        change ¬ cursor.val < (UScalar.cast .Usize stop).val at outside
        simpa only [cast_usize] using outside
      intro ancestor
      have vacuous : remainingAncestors parents.deref preds cursor.val stop.val ancestor := by
        intro index lower upper
        omega
      simpa only [vacuous, and_true] using known ancestor
  · rintro ⟨next, later⟩ step
    simp only [opt.cfg.dom_intervals_loop5_loop0_loop0.body, lift, bind_ok, bind_eq_ok] at step
    obtain ⟨index, advanced, actualStop, endRead, step⟩ := step
    have actualEnd := vec_lookup_u32 endRead
    rw [add1_ok _ _ advanced, endAt] at actualEnd
    cases Option.some.inj actualEnd
    split at step
    · rename_i before
      have inRange : cursor.val < stop.val := by
        change cursor.val < (UScalar.cast .Usize stop).val at before
        simpa only [cast_usize] using before
      rw [bind_eq_ok] at step
      obtain ⟨pred, predRead, step⟩ := step
      rw [bind_eq_ok] at step
      obtain ⟨parent, parentRead, step⟩ := step
      rw [bind_eq_ok] at step
      obtain ⟨chosen, chosenBy, step⟩ := step
      rw [bind_eq_ok] at step
      obtain ⟨_, continued, step⟩ := step
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective step))
      have predAt := vec_lookup_u32 predRead
      have parentAt : ParentEdge parents.deref parent pred := by
        have read := vec_lookup_u32 parentRead
        simpa [ParentEdge, cast_usize] using read
      have nextAt := add1_ok _ _ continued
      intro ancestor
      have unroll : remainingAncestors parents.deref preds cursor.val stop.val ancestor ↔
        (parent ≠ opt.cfg.NONE → ParentAncestor parents.deref ancestor pred) ∧
          remainingAncestors parents.deref preds (cursor.val + 1) stop.val ancestor := by
        constructor
        · intro all
          exact ⟨all _ (by omega) inRange pred predAt parent parentAt,
            fun index after => all index (by omega)⟩
        · rintro ⟨present, rest⟩ index lower upper p atPred d atParent assigned
          by_cases atHead : index = cursor.val
          · subst index
            obtain rfl := Option.some.inj (predAt.symm.trans atPred)
            obtain rfl := Option.some.inj (parentAt.symm.trans atParent)
            exact present assigned
          · exact rest index (by omega) upper p atPred d atParent assigned
      have update : ancestorCandidate parents.deref chosen ancestor ↔
        ancestorCandidate parents.deref current ancestor ∧
          (parent ≠ opt.cfg.NONE → ParentAncestor parents.deref ancestor pred) := by
        by_cases assigned : parent = opt.cfg.NONE
        · simp only [assigned, bne_self_eq_false, Bool.false_eq_true, ite_false] at chosenBy
          rw [← Result.ok_injective chosenBy]
          simp [assigned]
        · have present : (parent != opt.cfg.NONE) = true := by
            simpa using
              (fun eq => assigned (UScalar.eq_of_val_eq eq) : parent.val ≠ opt.cfg.NONE.val)
          simp only [present, ite_true] at chosenBy
          have guard : (parent ≠ opt.cfg.NONE → ParentAncestor parents.deref ancestor pred) ↔
              ParentAncestor parents.deref ancestor pred :=
            ⟨fun holds => holds assigned, fun holds _ => holds⟩
          rw [guard]
          exact pred_update_ancestors ranked (usable parentAt assigned) chosenBy ancestor
      change (ancestorCandidate parents.deref _ ancestor ∧
        remainingAncestors parents.deref preds _ stop.val ancestor) ↔ original ancestor
      rw [update, nextAt, and_assoc, ← unroll]
      exact known ancestor
    · simp at step

private theorem block_predecessor_intersection
    {order row parents : alloc.vec.Vec Std.U32}
    {preds : alloc.vec.Vec (alloc.vec.Vec Std.U32)} {block first : Std.Usize}
    {start output : Std.U32}
    (atRow : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec Std.U32))
      preds block = ok row)
    (ranked : ∀ {parent child}, ParentEdge parents.deref parent child →
      rpoRank order.deref parent ≤ rpoRank order.deref child)
    (usable : ∀ {pred parent}, ParentEdge parents.deref parent pred →
      parent ≠ opt.cfg.NONE → ¬ ParentAncestor parents.deref opt.cfg.NONE pred)
    (run : opt.cfg.build_graph_loop4_loop0_loop0 preds order parents block start first = ok output) :
    ∀ ancestor, ancestorCandidate parents.deref output ancestor ↔
      ancestorCandidate parents.deref start ancestor ∧
        remainingAncestors parents.deref row first.val row.val.length ancestor := by
  let original (ancestor : Std.U32) := ancestorCandidate parents.deref start ancestor ∧
    remainingAncestors parents.deref row first.val row.val.length ancestor
  unfold opt.cfg.build_graph_loop4_loop0_loop0 at run
  refine Extracted.loop_partial _
    (fun (candidate, cursor) => ∀ ancestor,
      (ancestorCandidate parents.deref candidate ancestor ∧
        remainingAncestors parents.deref row cursor.val row.val.length ancestor) ↔ original ancestor)
    (fun answer => ∀ ancestor, ancestorCandidate parents.deref answer ancestor ↔ original ancestor)
    ?_ _ (fun _ => Iff.rfl) _ run
  rintro ⟨current, cursor⟩ known
  constructor
  · intro result done
    simp only [opt.cfg.build_graph_loop4_loop0_loop0.body, atRow, lift, bind_ok] at done
    split at done
    · simp [bind_eq_ok] at done
    · rename_i outside
      cases ControlFlow.done.inj (Result.ok_injective done)
      have finished : row.val.length ≤ cursor.val := by
        exact Nat.le_of_not_gt outside
      intro ancestor
      have vacuous : remainingAncestors parents.deref row cursor.val row.val.length ancestor := by
        intro index lower upper
        omega
      simpa only [vacuous, and_true] using known ancestor
  · rintro ⟨next, later⟩ step
    simp only [opt.cfg.build_graph_loop4_loop0_loop0.body, atRow, lift, bind_ok] at step
    split at step
    · rename_i before
      have inRange : cursor.val < row.val.length := before
      rw [bind_eq_ok] at step
      obtain ⟨pred, predRead, step⟩ := step
      rw [bind_eq_ok] at step
      obtain ⟨parent, parentRead, step⟩ := step
      rw [bind_eq_ok] at step
      obtain ⟨chosen, chosenBy, step⟩ := step
      rw [bind_eq_ok] at step
      obtain ⟨_, continued, step⟩ := step
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective step))
      have predAt := vec_lookup_u32 predRead
      have parentAt : ParentEdge parents.deref parent pred := by
        have read := vec_lookup_u32 parentRead
        simpa [ParentEdge, cast_usize] using read
      have nextAt := add1_ok _ _ continued
      intro ancestor
      have unroll : remainingAncestors parents.deref row cursor.val row.val.length ancestor ↔
        (parent ≠ opt.cfg.NONE → ParentAncestor parents.deref ancestor pred) ∧
          remainingAncestors parents.deref row (cursor.val + 1) row.val.length ancestor := by
        constructor
        · intro all
          exact ⟨all _ (by omega) inRange pred predAt parent parentAt,
            fun index after => all index (by omega)⟩
        · rintro ⟨present, rest⟩ index lower upper p atPred d atParent assigned
          by_cases atHead : index = cursor.val
          · subst index
            obtain rfl := Option.some.inj (predAt.symm.trans atPred)
            obtain rfl := Option.some.inj (parentAt.symm.trans atParent)
            exact present assigned
          · exact rest index (by omega) upper p atPred d atParent assigned
      have update : ancestorCandidate parents.deref chosen ancestor ↔
        ancestorCandidate parents.deref current ancestor ∧
          (parent ≠ opt.cfg.NONE → ParentAncestor parents.deref ancestor pred) := by
        by_cases assigned : parent = opt.cfg.NONE
        · simp only [assigned, bne_self_eq_false, Bool.false_eq_true, ite_false] at chosenBy
          rw [← Result.ok_injective chosenBy]
          simp [assigned]
        · have present : (parent != opt.cfg.NONE) = true := by
            simpa using
              (fun eq => assigned (UScalar.eq_of_val_eq eq) : parent.val ≠ opt.cfg.NONE.val)
          simp only [present, ite_true] at chosenBy
          have guard : (parent ≠ opt.cfg.NONE → ParentAncestor parents.deref ancestor pred) ↔
              ParentAncestor parents.deref ancestor pred :=
            ⟨fun holds => holds assigned, fun holds _ => holds⟩
          rw [guard]
          exact pred_update_ancestors ranked (usable parentAt assigned) chosenBy ancestor
      change (ancestorCandidate parents.deref _ ancestor ∧
        remainingAncestors parents.deref row _ row.val.length ancestor) ↔ original ancestor
      rw [update, nextAt, and_assoc, ← unroll]
      exact known ancestor
    · simp at step

/-- At an unchanged RPO rank, rerunning the actual predecessor intersection
with the final table returns the recorded parent. -/
def StableDominatorRank (post : alloc.vec.Vec Std.U32) (lastRank : Nat)
    (order starts preds parents : alloc.vec.Vec Std.U32) (rank : Nat) : Prop :=
  ∃ node first parent : Std.U32,
    post.val[lastRank - rank]? = some node ∧
    starts.val[node.val]? = some first ∧ parents.val[node.val]? = some parent ∧
    opt.cfg.dom_intervals_loop5_loop0_loop0 order starts preds parents
      (UScalar.cast .Usize node) opt.cfg.NONE (UScalar.cast .Usize first) = ok parent

private theorem sub_usize_value {a b result : Std.Usize} (run : a - b = ok result) :
    result.val = a.val - b.val := by
  have arithmetic := UScalar.sub_equiv a b
  rw [run] at arithmetic
  simp at arithmetic
  omega

/-- If a production traversal finishes with the change flag clear, it used
one and the same table and checked every visited RPO rank against it. -/
theorem production_unchanged_sweep
    {post order starts preds initial output : alloc.vec.Vec Std.U32}
    {count start : Std.Usize} {changed : Bool}
    (run : opt.cfg.dom_intervals_loop5_loop0 post count order starts preds initial changed start =
      ok (output, false)) :
    changed = false ∧ output = initial ∧ ∀ rank,
      start.val ≤ rank → rank < count.val →
      StableDominatorRank post (count.val - 1) order starts preds output rank := by
  let stable (parents : alloc.vec.Vec Std.U32) (cursor : Nat) :=
    changed = false ∧ parents = initial ∧ ∀ rank,
      start.val ≤ rank → rank < cursor →
      StableDominatorRank post (count.val - 1) order starts preds parents rank
  unfold opt.cfg.dom_intervals_loop5_loop0 at run
  have finish := Extracted.loop_partial _
    (fun (parents, dirty, cursor) => dirty = false → stable parents cursor.val)
    (fun (parents, dirty) => dirty = false → stable parents count.val)
    (by
      rintro ⟨parents, dirty, cursor⟩ previous
      constructor
      · intro answer done
        simp only [opt.cfg.dom_intervals_loop5_loop0.body] at done
        split at done
        · simp [bind_eq_ok, lift, bind_ok] at done
        · rename_i outside
          cases Result.ok_injective done
          intro unchanged
          have ⟨original, same, justified⟩ := previous unchanged
          have finished : count.val ≤ cursor.val := Nat.le_of_not_gt (by exact outside)
          exact ⟨original, same, fun rank lower upper => justified rank lower (by omega)⟩
      · rintro ⟨nextParents, nextDirty, nextIndex⟩ more
        simp only [opt.cfg.dom_intervals_loop5_loop0.body] at more
        split at more
        · simp only [bind_eq_ok, lift, bind_ok] at more
          obtain ⟨last, belowCount, postIndex, reversed, node, nodeRead,
            first, firstRead, candidate, candidateBy, recorded, recordedBy,
            ⟨updated, dirty'⟩, update, more⟩ := more
          change Std.bind (cursor + 1#usize) _ = _ at more
          rw [bind_eq_ok] at more
          obtain ⟨later, advanced, more⟩ := more
          obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective more))
          intro unchanged
          split at update
          · rw [bind_eq_ok] at update
            obtain ⟨⟨_, _⟩, _, update⟩ := update
            have contradiction := (Prod.mk.inj (Result.ok_injective update)).2.trans unchanged
            cases contradiction
          · rename_i noNew
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective update)
            have sameCandidate : candidate = recorded := by
              apply UScalar.eq_of_val_eq
              simpa using noNew
            have ⟨original, same, justified⟩ := previous unchanged
            have advancedTo := add1_ok _ _ advanced
            refine ⟨original, same, ?_⟩
            intro rank lower upper
            by_cases past : rank < cursor.val
            · exact justified rank lower past
            · have exactRank : rank = cursor.val := by omega
              subst rank
              refine ⟨node, first, recorded, ?_, ?_, ?_, sameCandidate ▸ candidateBy⟩
              · simpa only [sub_usize_value reversed, sub_usize_value belowCount,
                  UScalar.ofNatCore_val_eq] using vec_lookup_u32 nodeRead
              · simpa only [cast_usize] using vec_lookup_u32 firstRead
              · simpa only [cast_usize] using vec_lookup_u32 recordedBy
        · simp at more)
    _ (fun clean => ⟨clean, rfl, fun _ lower upper => (Nat.not_lt_of_ge lower upper).elim⟩)
    _ run
  exact finish rfl

/-- The extracted dominator loop exits only after an unchanged sweep. Its
final table is a fixed point of the real predecessor intersection at each
visited non-entry rank. -/
theorem production_dominator_fixed_point
    {post order starts preds initial output : alloc.vec.Vec Std.U32} {count : Std.Usize}
    (run : opt.cfg.dom_intervals_loop5 post count order starts preds initial true = ok output) :
    ∀ rank, 1 ≤ rank → rank < count.val →
      StableDominatorRank post (count.val - 1) order starts preds output rank := by
  let fixed (parents : alloc.vec.Vec Std.U32) := ∀ rank, 1 ≤ rank → rank < count.val →
    StableDominatorRank post (count.val - 1) order starts preds parents rank
  unfold opt.cfg.dom_intervals_loop5 at run
  refine Extracted.loop_partial _
    (fun (parents, dirty) => dirty = false → fixed parents) fixed ?_
    _ (fun impossible => Bool.noConfusion impossible) _ run
  rintro ⟨parents, dirty⟩ previous
  constructor
  · intro result done
    simp only [opt.cfg.dom_intervals_loop5.body] at done
    cases dirty
    · simp only [Bool.false_eq_true, ite_false] at done
      cases ControlFlow.done.inj (Result.ok_injective done)
      exact previous rfl
    · simp only [ite_true, bind_eq_ok] at done
      obtain ⟨⟨_, _⟩, _, impossible⟩ := done
      simp at impossible
  · rintro ⟨next, dirty'⟩ more
    simp only [opt.cfg.dom_intervals_loop5.body] at more
    cases dirty
    · simp at more
    · simp only [ite_true, bind_eq_ok] at more
      obtain ⟨⟨_, _⟩, swept, more⟩ := more
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective more))
      intro clear
      cases clear
      obtain ⟨_, _, stable⟩ := production_unchanged_sweep swept
      exact stable

/-- If a row has an assigned predecessor, the production sweep chooses
a real ancestor of that predecessor. -/
theorem production_predecessor_selects_ancestor
    {order starts preds parents : alloc.vec.Vec Std.U32} {block first : Std.Usize}
    {stop candidate source sourceParent : Std.U32} {index : Nat}
    (endAt : starts.val[block.val + 1]? = some stop)
    (ranked : ∀ {parent child}, ParentEdge parents.deref parent child →
      rpoRank order.deref parent ≤ rpoRank order.deref child)
    (usable : ∀ {pred parent}, ParentEdge parents.deref parent pred →
      parent ≠ opt.cfg.NONE → ¬ParentAncestor parents.deref opt.cfg.NONE pred)
    (inRow : first.val ≤ index) (inside : index < stop.val)
    (recorded : preds.val[index]? = some source)
    (assigned : ParentEdge parents.deref sourceParent source)
    (parentKnown : sourceParent ≠ opt.cfg.NONE)
    (run : opt.cfg.dom_intervals_loop5_loop0_loop0 order starts preds parents block opt.cfg.NONE first =
      ok candidate) :
    candidate ≠ opt.cfg.NONE ∧ ParentAncestor parents.deref candidate source := by
  have sweep := production_predecessor_intersection endAt ranked usable run
  have nonempty : candidate ≠ opt.cfg.NONE := by
    intro unassigned
    have impossible := ((sweep opt.cfg.NONE).mp (Or.inl unassigned)).2 index
      inRow inside source recorded sourceParent assigned parentKnown
    exact usable assigned parentKnown impossible
  exact ⟨nonempty, ((sweep candidate).mp (Or.inr .refl)).2 index
    inRow inside source recorded sourceParent assigned parentKnown⟩

/-- At a fixed point, a proper ancestor of a visited segment is also an
ancestor of every assigned predecessor recorded in that segment's CSR range. -/
theorem stable_dominator_covers_predecessor
    {post order starts preds parents : alloc.vec.Vec Std.U32} {lastRank rank index : Nat}
    {source destination ancestor sourceParent endOffset : Std.U32}
    (stable : StableDominatorRank post lastRank order starts preds parents rank)
    (atRank : post.val[lastRank - rank]? = some destination)
    (atEnd : starts.val[destination.val + 1]? = some endOffset)
    (inRow : ∀ first, starts.val[destination.val]? = some first → first.val ≤ index)
    (inBounds : index < endOffset.val)
    (atPredecessor : preds.val[index]? = some source)
    (sourceAssigned : ParentEdge parents.deref sourceParent source)
    (sourceKnown : sourceParent ≠ opt.cfg.NONE)
    (ranked : ∀ {parent child}, ParentEdge parents.deref parent child →
      rpoRank order.deref parent ≤ rpoRank order.deref child)
    (usable : ∀ {pred parent}, ParentEdge parents.deref parent pred →
      parent ≠ opt.cfg.NONE → ¬ ParentAncestor parents.deref opt.cfg.NONE pred)
    (proper : ancestor ≠ destination)
    (dominates : ParentAncestor parents.deref ancestor destination) :
    ParentAncestor parents.deref ancestor source := by
  obtain ⟨node, first, parent, found, startAt, recorded, recomputed⟩ := stable
  obtain rfl := Option.some.inj (atRank.symm.trans found)
  have endAt : starts.val[(UScalar.cast .Usize destination).val + 1]? = some endOffset := by
    simpa only [cast_usize] using atEnd
  have parentAncestor : ParentAncestor parents.deref ancestor parent := by
    cases dominates with
    | refl => exact (proper rfl).elim
    | tail previous edge =>
      unfold ParentEdge at edge
      simp only [BeamcProofs.Ssa.deref_val] at edge
      have same := Option.some.inj (edge.symm.trans recorded)
      exact same ▸ previous
  have every := production_predecessor_intersection endAt ranked usable recomputed ancestor
  have remaining := (every.mp (.inr parentAncestor)).2
  exact remaining index (by simpa only [cast_usize] using inRow first startAt) inBounds
    source atPredecessor sourceParent sourceAssigned sourceKnown

/-- The postorder, predecessor table, parent table and traversal used by
one successful production dominator computation. -/
structure DominatorComputation (count : Std.Usize) (starts edges : Slice Std.U32)
    (pre last : alloc.vec.Vec Std.U32) where
  postorder : alloc.vec.Vec Std.U32
  reverseIndices : alloc.vec.Vec Std.U32
  predecessorStarts : alloc.vec.Vec Std.U32
  predecessors : alloc.vec.Vec Std.U32
  parents : alloc.vec.Vec Std.U32
  childStarts : alloc.vec.Vec Std.U32
  children : alloc.vec.Vec Std.U32
  traversed : ∃ empty visited inserted emptyStack entryStart stack,
    opt.util.BitSet.new count = ok empty ∧
    opt.util.Stack.new (BuiltinCopy (Std.U32 × Std.U32)) = ok emptyStack ∧
    opt.util.BitSet.insert empty 0#usize = ok (inserted, visited) ∧
    Slice.index_usize starts 0#usize = ok entryStart ∧
    opt.util.Stack.push (BuiltinCopy (Std.U32 × Std.U32)) emptyStack (0#u32, entryStart) = ok stack ∧
    opt.cfg.dom_intervals_loop0 starts edges (alloc.vec.Vec.with_capacity Std.U32 count)
      visited stack = ok postorder
  ranked : ∃ initialOrder,
    alloc.vec.Vec.resize core.clone.CloneU32 (alloc.vec.Vec.new Std.U32) count opt.cfg.NONE =
      ok initialOrder ∧
    opt.cfg.dom_intervals_loop1 postorder postorder.len initialOrder 0#usize = ok reverseIndices
  transposed : ∃ startsLength initialStarts counts initialFill predecessorCount initialPreds finalFill,
    count + 1#usize = ok startsLength ∧
    alloc.vec.Vec.resize core.clone.CloneU32 (alloc.vec.Vec.new Std.U32) startsLength 0#u32 =
      ok initialStarts ∧
    opt.cfg.dom_intervals_loop2 count starts edges reverseIndices initialStarts 0#usize = ok counts ∧
    opt.cfg.dom_intervals_loop3 count counts 0#usize = ok predecessorStarts ∧
    alloc.vec.Vec.resize core.clone.CloneU32 (alloc.vec.Vec.new Std.U32) count 0#u32 = ok initialFill ∧
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) predecessorStarts count =
      ok predecessorCount ∧
    alloc.vec.Vec.resize core.clone.CloneU32 (alloc.vec.Vec.new Std.U32)
      (UScalar.cast .Usize predecessorCount) 0#u32 = ok initialPreds ∧
    opt.cfg.dom_intervals_loop4 count starts edges reverseIndices predecessorStarts 0#usize
      initialFill initialPreds = ok (finalFill, predecessors)
  solved : ∃ initialParents previous setRoot,
    alloc.vec.Vec.resize core.clone.CloneU32 (alloc.vec.Vec.new Std.U32) count opt.cfg.NONE =
      ok initialParents ∧
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
      initialParents 0#usize = ok (previous, setRoot) ∧
    opt.cfg.dom_intervals_loop5 postorder postorder.len reverseIndices predecessorStarts
      predecessors (setRoot 0#u32) true = ok parents
  indexed : ∃ childStartsLength initialChildStarts counts initialFill childFill initialChildren,
    count + 1#usize = ok childStartsLength ∧
    alloc.vec.Vec.resize core.clone.CloneU32 (alloc.vec.Vec.new Std.U32) childStartsLength 0#u32 =
      ok initialChildStarts ∧
    opt.cfg.dom_intervals_loop6 postorder postorder.len 1#usize parents initialChildStarts = ok counts ∧
    opt.cfg.dom_intervals_loop7 count 0#usize initialFill counts = ok (childFill, childStarts) ∧
    opt.cfg.dom_intervals_loop8 postorder postorder.len 1#usize childFill parents initialChildren = ok children
  numbered : ∃ initial before setEntry emptyStack counter stack,
    alloc.vec.Vec.resize core.clone.CloneU32 (alloc.vec.Vec.new Std.U32) count opt.cfg.NONE =
      ok initial ∧
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
      initial 0#usize = ok (before, setEntry) ∧
    opt.util.Stack.new (BuiltinCopy (Std.U32 × Std.U32)) = ok emptyStack ∧
    0#u32 + 1#u32 = ok counter ∧
    opt.util.Stack.push (BuiltinCopy (Std.U32 × Std.U32)) emptyStack (0#u32, 0#u32) = ok stack ∧
    opt.cfg.dom_intervals_loop9 (setEntry 0#u32) initial childStarts children counter stack = ok (pre, last)

theorem production_dominator_computation
    {count : Std.Usize} {starts edges : Slice Std.U32} {pre last : alloc.vec.Vec Std.U32}
    (nonempty : count ≠ 0#usize)
    (run : opt.cfg.dom_intervals count starts edges = ok (pre, last)) :
    Nonempty (DominatorComputation count starts edges pre last) := by
  rw [opt.cfg.dom_intervals, bind_eq_ok] at run
  obtain ⟨initialPre, preAllocated, run⟩ := run
  rw [ite_eq_right nonempty] at run
  simp only [bind_eq_ok, lift, bind_ok] at run
  obtain ⟨emptyVisited, visitedMade, stack, stackMade, ⟨inserted, visited⟩, marked, run⟩ := run
  change Std.bind (Slice.index_usize starts 0#usize) _ = _ at run
  simp only [bind_eq_ok] at run
  obtain ⟨entryStart, startRead, startStack, entered, postorder, traversed, initialOrder, orderAllocated,
    order, ranked, startsLength, startsLengthChecked,
    initialStarts, startsAllocated, counts, counted, predecessorStarts, prefixed, fill, fillAllocated,
    predecessorCount, predecessorCountRead, initialPreds, predecessorsAllocated,
    ⟨filled, predecessors⟩, transposed, run⟩ := run
  change Std.bind (alloc.vec.Vec.resize core.clone.CloneU32 (alloc.vec.Vec.new Std.U32)
    count opt.cfg.NONE) _ = _ at run
  simp only [bind_eq_ok] at run
  obtain ⟨idom, parentsAllocated, ⟨oldRoot, setRoot⟩, rootRead, run⟩ := run
  change Std.bind (opt.cfg.dom_intervals_loop5 postorder postorder.len order predecessorStarts
    predecessors (setRoot 0#u32) true) _ = _ at run
  simp only [bind_eq_ok] at run
  obtain ⟨parents, solved, childStartsLength, childStartsLengthChecked,
    initialChildStarts, childStartsAllocated, childCounts, childrenCounted,
    ⟨childFill, childStarts⟩, childrenPrefixed, run⟩ := run
  change Std.bind (alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
    childStarts count) _ = _ at run
  simp only [bind_eq_ok] at run
  obtain ⟨_, _, initialChildren, _, children, childrenFilled, ⟨before, setEntry⟩, entryRead, run⟩ := run
  change Std.bind (0#u32 + 1#u32) _ = _ at run
  simp only [bind_eq_ok] at run
  obtain ⟨counter, started, numberingStack, numberingStarted, numbered⟩ := run
  exact ⟨⟨postorder, order, predecessorStarts, predecessors, parents, childStarts, children,
    ⟨emptyVisited, visited, inserted, stack, entryStart, startStack,
      visitedMade, stackMade, marked, startRead, entered, traversed⟩,
    ⟨initialOrder, orderAllocated, ranked⟩,
    ⟨startsLength, initialStarts, counts, fill, predecessorCount, initialPreds, filled,
      startsLengthChecked, startsAllocated, counted, prefixed, fillAllocated, predecessorCountRead,
      predecessorsAllocated, transposed⟩,
    ⟨idom, oldRoot, setRoot, parentsAllocated, rootRead, solved⟩,
    ⟨childStartsLength, initialChildStarts, childCounts, filled, childFill, initialChildren,
      childStartsLengthChecked, childStartsAllocated, childrenCounted, childrenPrefixed, childrenFilled⟩,
    ⟨initialPre, before, setEntry, stack, counter, numberingStack,
      preAllocated, entryRead, stackMade, started, numberingStarted, numbered⟩⟩⟩

theorem DominatorComputation.fixed_point
    {count starts edges pre last} (run : DominatorComputation count starts edges pre last) :
    ∀ rank, 1 ≤ rank → rank < run.postorder.val.length →
      StableDominatorRank run.postorder (run.postorder.val.length - 1) run.reverseIndices
        run.predecessorStarts run.predecessors run.parents rank := by
  obtain ⟨_, _, _, _, _, solved⟩ := run.solved
  exact production_dominator_fixed_point solved

private theorem getElem?_unique_of_nodup {values : List Std.U32} (unique : values.Nodup)
    {first second : Nat} {value : Std.U32}
    (left : values[first]? = some value) (right : values[second]? = some value) :
    first = second := by
  induction values generalizing first second with
  | nil => simp at left
  | cons head tail ih =>
    obtain ⟨fresh, tailUnique⟩ := List.nodup_cons.mp unique
    cases first <;> cases second
    · rfl
    · simp only [List.getElem?_cons_zero, Option.some.injEq] at left
      subst value
      exact (fresh (List.mem_of_getElem? right)).elim
    · simp only [List.getElem?_cons_zero, Option.some.injEq] at right
      subst value
      exact (fresh (List.mem_of_getElem? left)).elim
    · exact congrArg Nat.succ (ih tailUnique left right)

/-- For a postorder without duplicate nodes, the production rank table
retains the reverse position of every node it visits. -/
theorem production_reverse_indices {post initial reverse : alloc.vec.Vec Std.U32}
    {start : Std.Usize} (distinct : post.val.Nodup)
    (run : opt.cfg.dom_intervals_loop1 post post.len initial start = ok reverse) :
    reverse.val.length = initial.val.length ∧
    (∀ node : Std.U32, node ∉ post.val → reverse.val[node.val]? = initial.val[node.val]?) ∧
    ∀ rank, start.val ≤ rank → rank < post.val.length →
      ∀ node, post.val[post.val.length - 1 - rank]? = some node →
      (reverse.val[node.val]?).map UScalar.val = some (rank % 2 ^ 32) := by
  let assigned (table : alloc.vec.Vec Std.U32) (cursor : Nat) :=
    table.val.length = initial.val.length ∧
    (∀ node : Std.U32, node ∉ post.val → table.val[node.val]? = initial.val[node.val]?) ∧
    ∀ rank, start.val ≤ rank → rank < cursor →
      ∀ node, post.val[post.val.length - 1 - rank]? = some node →
      (table.val[node.val]?).map UScalar.val = some (rank % 2 ^ 32)
  unfold opt.cfg.dom_intervals_loop1 at run
  refine Extracted.loop_partial _
    (fun (table, cursor) => assigned table cursor.val)
    (fun table => assigned table post.val.length) ?_
    _ ⟨rfl, by simp, fun _ lower upper => (Nat.not_lt_of_ge lower upper).elim⟩ _ run
  rintro ⟨table, cursor⟩ ⟨sized, unwritten, previous⟩
  constructor
  · intro result done
    simp only [opt.cfg.dom_intervals_loop1.body] at done
    split at done
    · simp [bind_eq_ok, lift, bind_ok] at done
    · rename_i outside
      cases Result.ok_injective done
      have finished : post.val.length ≤ cursor.val := Nat.le_of_not_gt (by simpa using outside)
      exact ⟨sized, unwritten, fun rank lower upper => previous rank lower (by omega)⟩
  · rintro ⟨next, later⟩ step
    by_cases inside : cursor < post.len
    · simp only [opt.cfg.dom_intervals_loop1.body, inside, ite_true, bind_eq_ok, lift, bind_ok] at step
      obtain ⟨beforeEnd, lessOne, reversed, backwards, node, read, ⟨_, put⟩, write, step⟩ := step
      change Std.bind (cursor + 1#usize) _ = _ at step
      rw [bind_eq_ok] at step
      obtain ⟨_, advanced, step⟩ := step
      obtain ⟨inTable, _, rfl⟩ := vidx_mut_ok _ _ _ _ write
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective step))
      have cursorIn : cursor.val < post.val.length := by simpa using inside
      have nextAt := add1_ok _ _ advanced
      have recorded : post.val[post.val.length - 1 - cursor.val]? = some node := by
        simpa only [sub_usize_value backwards, sub_usize_value lessOne, UScalar.ofNatCore_val_eq,
          alloc.vec.Vec.len_val] using vec_lookup_u32 read
      refine ⟨by simpa only [alloc.vec.Vec.set_val_eq, List.length_set] using sized, ?_, ?_⟩
      · intro member outside
        have elsewhere : node.val ≠ member.val := by
          intro equality
          obtain rfl := UScalar.eq_of_val_eq equality
          exact outside (List.mem_of_getElem? recorded)
        rw [alloc.vec.Vec.set_val_eq, cast_usize, List.getElem?_set_ne elsewhere]
        exact unwritten member outside
      · intro rank lower upper member atRank
        rw [alloc.vec.Vec.set_val_eq, cast_usize]
        by_cases isCurrent : rank = cursor.val
        · subst rank
          obtain rfl := Option.some.inj (recorded.symm.trans atRank)
          rw [List.getElem?_set_self (by simpa only [cast_usize] using inTable)]
          simp [UScalar.cast_val_eq]
        · have notCurrent : node.val ≠ member.val := by
            intro equality
            obtain rfl := UScalar.eq_of_val_eq equality
            have positions := getElem?_unique_of_nodup distinct recorded atRank
            change rank < _ at upper
            omega
          rw [List.getElem?_set_ne notCurrent]
          exact previous rank lower (by change rank < _ at upper; omega) member atRank
    · simp [opt.cfg.dom_intervals_loop1.body, inside] at step

theorem DominatorComputation.reverse_index
    {count starts edges pre last} (run : DominatorComputation count starts edges pre last)
    (unique : run.postorder.val.Nodup) :
    ∀ rank, rank < run.postorder.val.length →
      ∀ node, run.postorder.val[run.postorder.val.length - 1 - rank]? = some node →
      (run.reverseIndices.val[node.val]?).map UScalar.val = some (rank % 2 ^ 32) := by
  obtain ⟨_, _, ranked⟩ := run.ranked
  intro rank inside
  exact (production_reverse_indices unique ranked).2.2 rank (by simp) inside

private theorem postorder_position {post : alloc.vec.Vec Std.U32} {node : Std.U32}
    (member : node ∈ post.val) :
    ∃ reverse, reverse < post.val.length ∧
      post.val[post.val.length - 1 - reverse]? = some node := by
  obtain ⟨index, atIndex⟩ := List.mem_iff_getElem?.mp member
  have inBounds := (List.getElem?_eq_some_iff.mp atIndex).1
  refine ⟨post.val.length - 1 - index, by omega, ?_⟩
  have inverse : post.val.length - 1 - (post.val.length - 1 - index) = index := by omega
  rwa [inverse]

/-- Successful indexing bounds the number of distinct visited nodes by
the size of the graph's rank table. -/
theorem DominatorComputation.postorder_size
    {count starts edges pre last} (run : DominatorComputation count starts edges pre last)
    (unique : run.postorder.val.Nodup) : run.postorder.val.length ≤ count.val := by
  obtain ⟨initial, allocated, ranked⟩ := run.ranked
  have spec := alloc.vec.Vec.resize_spec core.clone.CloneU32 (alloc.vec.Vec.new Std.U32)
    count opt.cfg.NONE rfl
  rw [allocated] at spec
  have initialContents := (WP.spec_ok initial).mp spec
  obtain ⟨size, _, indexed⟩ := production_reverse_indices unique ranked
  have tableSize : run.reverseIndices.val.length = count.val := by
    rw [size, initialContents, List.resize_length]
  have nodesBelow : (run.postorder.val.map UScalar.val) ⊆ List.range count.val := by
    intro node member
    obtain ⟨id, atPost, rfl⟩ := List.mem_map.mp member
    obtain ⟨rank, inRank, found⟩ := postorder_position atPost
    have stored := indexed rank (by simp) inRank id found
    cases lookup : run.reverseIndices.val[id.val]? with
    | none => simp [lookup] at stored
    | some result =>
      have inside := (List.getElem?_eq_some_iff.mp lookup).1
      simpa [List.mem_range, tableSize] using inside
  have uniqueValues : (run.postorder.val.map UScalar.val).Nodup :=
    unique.map (fun _ _ => UScalar.eq_of_val_eq)
  simpa using uniqueValues.length_le_of_subset nodesBelow

/-- Only the nodes in the successful DFS receive a non-sentinel rank. -/
theorem DominatorComputation.numbered_iff_postorder
    {count starts edges pre last} (run : DominatorComputation count starts edges pre last)
    (unique : run.postorder.val.Nodup) (fits : count.val ≤ opt.cfg.NONE.val)
    {node code : Std.U32} (atNode : run.reverseIndices.val[node.val]? = some code) :
    code ≠ opt.cfg.NONE ↔ node ∈ run.postorder.val := by
  obtain ⟨initial, allocated, ranked⟩ := run.ranked
  obtain ⟨_, unchanged, indexed⟩ := production_reverse_indices unique ranked
  constructor
  · intro assigned
    by_contra absent
    have first := (unchanged node absent).symm.trans atNode
    have spec := alloc.vec.Vec.resize_spec core.clone.CloneU32 (alloc.vec.Vec.new Std.U32)
      count opt.cfg.NONE rfl
    rw [allocated] at spec
    have contents := (WP.spec_ok initial).mp spec
    have present := List.mem_of_getElem? first
    rw [contents] at present
    have wrong : code = opt.cfg.NONE := by
      simp [alloc.vec.Vec.new, alloc.vec.Vec.val, alloc.vec.Vec.from, Slice.from_val, List.resize] at present
      exact present.2
    exact assigned wrong
  · intro present
    obtain ⟨rank, inside, atRank⟩ := postorder_position present
    have codeIsRank := indexed rank (by simp) inside node atRank
    rw [atNode, Option.map_some] at codeIsRank
    have below : rank < opt.cfg.NONE.val := inside.trans_le ((run.postorder_size unique).trans fits)
    have maxValue : opt.cfg.NONE.val = 2 ^ 32 - 1 := by
      unfold opt.cfg.NONE core.num.U32.MAX
      rfl
    have small : rank < 2 ^ 32 := by omega
    have value := Option.some.inj codeIsRank
    rw [Nat.mod_eq_of_lt small] at value
    intro wrong
    rw [wrong] at value
    omega

/-- The block CFG solver's actual predecessor scan picks an ancestor
of every assigned predecessor in the original row. -/
theorem production_block_predecessor_ancestor
    {order row parents : alloc.vec.Vec Std.U32}
    {preds : alloc.vec.Vec (alloc.vec.Vec Std.U32)} {block : Std.Usize}
    {candidate source sourceParent : Std.U32} {position : Nat}
    (atRow : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec Std.U32))
      preds block = ok row)
    (ranked : ∀ {parent child}, ParentEdge parents.deref parent child →
      rpoRank order.deref parent ≤ rpoRank order.deref child)
    (usable : ∀ {pred parent}, ParentEdge parents.deref parent pred →
      parent ≠ opt.cfg.NONE → ¬ ParentAncestor parents.deref opt.cfg.NONE pred)
    (recorded : row.val[position]? = some source)
    (assigned : ParentEdge parents.deref sourceParent source)
    (parentKnown : sourceParent ≠ opt.cfg.NONE)
    (run : opt.cfg.build_graph_loop4_loop0_loop0 preds order parents block opt.cfg.NONE 0#usize =
      ok candidate) :
    candidate ≠ opt.cfg.NONE ∧ ParentAncestor parents.deref candidate source := by
  have sweep := block_predecessor_intersection atRow ranked usable run
  have covers {ancestor : Std.U32} (candidateKnown : ancestorCandidate parents.deref candidate ancestor) :
      ParentAncestor parents.deref ancestor source :=
    ((sweep ancestor).mp candidateKnown).2 position (Nat.zero_le _)
      (List.getElem?_eq_some_iff.mp recorded).1 source recorded sourceParent assigned parentKnown
  exact ⟨fun absent => usable assigned parentKnown (covers (.inl absent)), covers (.inr .refl)⟩

def StableBlockRank (nodes order parents : alloc.vec.Vec Std.U32)
    (preds : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (rank : Nat) : Prop :=
  ∃ node parent : Std.U32, nodes.val[rank]? = some node ∧ parents.val[node.val]? = some parent ∧
    opt.cfg.build_graph_loop4_loop0_loop0 preds order parents
      (UScalar.cast .Usize node) opt.cfg.NONE 0#usize = ok parent

/-- If a production traversal finishes with the change flag clear, it used
one and the same table and checked every visited RPO rank against it. -/
theorem production_unchanged_block_sweep
    {nodes order initial output : alloc.vec.Vec Std.U32}
    {preds : alloc.vec.Vec (alloc.vec.Vec Std.U32)}
    {start : Std.Usize} {changed : Bool}
    (run : opt.cfg.build_graph_loop4_loop0 preds nodes order initial changed start =
      ok (output, false)) :
    changed = false ∧ output = initial ∧ ∀ rank,
      start.val ≤ rank → rank < nodes.val.length →
      StableBlockRank nodes order output preds rank := by
  let stable (parents : alloc.vec.Vec Std.U32) (cursor : Nat) :=
    changed = false ∧ parents = initial ∧ ∀ rank,
      start.val ≤ rank → rank < cursor →
      StableBlockRank nodes order parents preds rank
  unfold opt.cfg.build_graph_loop4_loop0 at run
  have finish := Extracted.loop_partial _
    (fun (parents, dirty, cursor) => dirty = false → stable parents cursor.val)
    (fun (parents, dirty) => dirty = false → stable parents nodes.val.length)
    (by
      rintro ⟨parents, dirty, cursor⟩ previous
      constructor
      · intro answer done
        simp only [opt.cfg.build_graph_loop4_loop0.body] at done
        split at done
        · simp [bind_eq_ok, lift, bind_ok] at done
        · rename_i outside
          cases Result.ok_injective done
          intro unchanged
          have ⟨original, same, justified⟩ := previous unchanged
          have finished : nodes.val.length ≤ cursor.val := Nat.le_of_not_gt (by exact outside)
          exact ⟨original, same, fun rank lower upper => justified rank lower (by omega)⟩
      · rintro ⟨nextParents, nextDirty, nextIndex⟩ more
        simp only [opt.cfg.build_graph_loop4_loop0.body] at more
        split at more
        · simp only [bind_eq_ok, lift, bind_ok] at more
          obtain ⟨node, nodeRead, candidate, candidateBy, recorded, recordedBy,
            ⟨updated, dirty'⟩, update, more⟩ := more
          change Std.bind (cursor + 1#usize) _ = _ at more
          rw [bind_eq_ok] at more
          obtain ⟨later, advanced, more⟩ := more
          obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective more))
          intro unchanged
          split at update
          · rw [bind_eq_ok] at update
            obtain ⟨⟨_, _⟩, _, update⟩ := update
            have contradiction := (Prod.mk.inj (Result.ok_injective update)).2.trans unchanged
            cases contradiction
          · rename_i noNew
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective update)
            have sameCandidate : candidate = recorded := by
              apply UScalar.eq_of_val_eq
              simpa using noNew
            have ⟨original, same, justified⟩ := previous unchanged
            have advancedTo := add1_ok _ _ advanced
            refine ⟨original, same, ?_⟩
            intro rank lower upper
            by_cases past : rank < cursor.val
            · exact justified rank lower past
            · have exactRank : rank = cursor.val := by omega
              subst rank
              exact ⟨node, recorded, vec_lookup_u32 nodeRead,
                by simpa only [cast_usize] using vec_lookup_u32 recordedBy, sameCandidate ▸ candidateBy⟩
        · simp at more)
    _ (fun clean => ⟨clean, rfl, fun _ lower upper => (Nat.not_lt_of_ge lower upper).elim⟩)
    _ run
  exact finish rfl

/-- The extracted dominator loop exits only after an unchanged sweep. Its
final table is a fixed point of the real predecessor intersection at each
visited non-entry rank. -/
theorem production_block_dominator_fixed_point
    {nodes order initial output : alloc.vec.Vec Std.U32}
    {preds : alloc.vec.Vec (alloc.vec.Vec Std.U32)}
    (run : opt.cfg.build_graph_loop4 preds nodes order initial true = ok output) :
    ∀ rank, 1 ≤ rank → rank < nodes.val.length →
      StableBlockRank nodes order output preds rank := by
  let fixed (parents : alloc.vec.Vec Std.U32) := ∀ rank, 1 ≤ rank → rank < nodes.val.length →
    StableBlockRank nodes order parents preds rank
  unfold opt.cfg.build_graph_loop4 at run
  refine Extracted.loop_partial _
    (fun (parents, dirty) => dirty = false → fixed parents) fixed ?_
    _ (fun impossible => Bool.noConfusion impossible) _ run
  rintro ⟨parents, dirty⟩ previous
  constructor
  · intro result done
    simp only [opt.cfg.build_graph_loop4.body] at done
    cases dirty
    · simp only [Bool.false_eq_true, ite_false] at done
      cases ControlFlow.done.inj (Result.ok_injective done)
      exact previous rfl
    · simp only [ite_true, bind_eq_ok] at done
      obtain ⟨⟨_, _⟩, _, impossible⟩ := done
      simp at impossible
  · rintro ⟨next, dirty'⟩ more
    simp only [opt.cfg.build_graph_loop4.body] at more
    cases dirty
    · simp at more
    · simp only [ite_true, bind_eq_ok] at more
      obtain ⟨⟨_, _⟩, swept, more⟩ := more
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective more))
      intro clear
      cases clear
      obtain ⟨_, _, stable⟩ := production_unchanged_block_sweep swept
      exact stable

end BeamcProofs.Opt.FullPassSound.Gvn
