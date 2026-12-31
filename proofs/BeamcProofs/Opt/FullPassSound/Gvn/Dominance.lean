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
    (run : ssa.verify.dominators_loop2_loop0_loop0 starts preds order parents block start first = ok output) :
    ∀ ancestor, ancestorCandidate parents.deref output ancestor ↔
      ancestorCandidate parents.deref start ancestor ∧
        remainingAncestors parents.deref preds first.val stop.val ancestor := by
  let original (ancestor : Std.U32) := ancestorCandidate parents.deref start ancestor ∧
    remainingAncestors parents.deref preds first.val stop.val ancestor
  unfold ssa.verify.dominators_loop2_loop0_loop0 at run
  refine Extracted.loop_partial _
    (fun (candidate, cursor) => ∀ ancestor,
      (ancestorCandidate parents.deref candidate ancestor ∧
        remainingAncestors parents.deref preds cursor.val stop.val ancestor) ↔ original ancestor)
    (fun answer => ∀ ancestor, ancestorCandidate parents.deref answer ancestor ↔ original ancestor)
    ?_ _ (fun _ => Iff.rfl) _ run
  rintro ⟨current, cursor⟩ known
  constructor
  · intro result done
    simp only [ssa.verify.dominators_loop2_loop0_loop0.body, lift, bind_ok, bind_eq_ok] at done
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
    simp only [ssa.verify.dominators_loop2_loop0_loop0.body, lift, bind_ok, bind_eq_ok] at step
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
        have noneEq : ssa.verify.NONE = opt.cfg.NONE := by simp [ssa.verify.NONE, opt.cfg.NONE]
        by_cases assigned : parent = opt.cfg.NONE
        · simp only [noneEq, assigned, bne_self_eq_false, Bool.false_eq_true, ite_false] at chosenBy
          rw [← Result.ok_injective chosenBy]
          simp [assigned]
        · have present : (parent != opt.cfg.NONE) = true := by
            simpa using
              (fun eq => assigned (UScalar.eq_of_val_eq eq) : parent.val ≠ opt.cfg.NONE.val)
          simp only [noneEq, present, ite_true] at chosenBy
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
def StableDominatorRank (rpo : alloc.vec.Vec Std.U32)
    (order starts preds parents : alloc.vec.Vec Std.U32) (rank : Nat) : Prop :=
  ∃ node first parent : Std.U32,
    rpo.val[rank]? = some node ∧
    starts.val[node.val]? = some first ∧ parents.val[node.val]? = some parent ∧
    ssa.verify.dominators_loop2_loop0_loop0 starts preds order parents
      (UScalar.cast .Usize node) ssa.verify.NONE (UScalar.cast .Usize first) = ok parent

private theorem sub_usize_value {a b result : Std.Usize} (run : a - b = ok result) :
    result.val = a.val - b.val := by
  have arithmetic := UScalar.sub_equiv a b
  rw [run] at arithmetic
  simp at arithmetic
  omega

/-- If a production traversal finishes with the change flag clear, it used
one and the same table and checked every visited RPO rank against it. -/
theorem production_unchanged_sweep
    {rpo order starts preds initial output : alloc.vec.Vec Std.U32}
    {start : Std.Usize} {changed : Bool}
    (run : ssa.verify.dominators_loop2_loop0 starts preds order rpo initial changed start =
      ok (output, false)) :
    changed = false ∧ output = initial ∧ ∀ rank,
      start.val ≤ rank → rank < rpo.val.length →
      StableDominatorRank rpo order starts preds output rank := by
  let stable (parents : alloc.vec.Vec Std.U32) (cursor : Nat) :=
    changed = false ∧ parents = initial ∧ ∀ rank,
      start.val ≤ rank → rank < cursor →
      StableDominatorRank rpo order starts preds parents rank
  unfold ssa.verify.dominators_loop2_loop0 at run
  have finish := Extracted.loop_partial _
    (fun (parents, dirty, cursor) => dirty = false → stable parents cursor.val)
    (fun (parents, dirty) => dirty = false → stable parents rpo.val.length)
    (by
      rintro ⟨parents, dirty, cursor⟩ previous
      constructor
      · intro answer done
        simp only [ssa.verify.dominators_loop2_loop0.body] at done
        split at done
        · simp [bind_eq_ok, lift, bind_ok] at done
        · rename_i outside
          cases Result.ok_injective done
          intro unchanged
          have ⟨original, same, justified⟩ := previous unchanged
          have finished : rpo.val.length ≤ cursor.val := Nat.le_of_not_gt (by simpa using outside)
          exact ⟨original, same, fun rank lower upper => justified rank lower (by omega)⟩
      · rintro ⟨nextParents, nextDirty, nextIndex⟩ more
        simp only [ssa.verify.dominators_loop2_loop0.body] at more
        split at more
        · simp only [bind_eq_ok, lift, bind_ok] at more
          obtain ⟨node, nodeRead, first, firstRead, candidate, candidateBy, recorded, recordedBy,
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
              exact ⟨node, first, recorded, vec_lookup_u32 nodeRead,
                by simpa only [cast_usize] using vec_lookup_u32 firstRead,
                by simpa only [cast_usize] using vec_lookup_u32 recordedBy,
                sameCandidate ▸ candidateBy⟩
        · simp at more)
    _ (fun clean => ⟨clean, rfl, fun _ lower upper => (Nat.not_lt_of_ge lower upper).elim⟩)
    _ run
  exact finish rfl

/-- The extracted dominator loop exits only after an unchanged sweep. Its
final table is a fixed point of the real predecessor intersection at each
visited non-entry rank. -/
theorem production_dominator_fixed_point
    {rpo order starts preds initial output : alloc.vec.Vec Std.U32}
    (run : ssa.verify.dominators_loop2 starts preds order rpo initial true = ok output) :
    ∀ rank, 1 ≤ rank → rank < rpo.val.length →
      StableDominatorRank rpo order starts preds output rank := by
  let fixed (parents : alloc.vec.Vec Std.U32) := ∀ rank, 1 ≤ rank → rank < rpo.val.length →
    StableDominatorRank rpo order starts preds parents rank
  unfold ssa.verify.dominators_loop2 at run
  refine Extracted.loop_partial _
    (fun (parents, dirty) => dirty = false → fixed parents) fixed ?_
    _ (fun impossible => Bool.noConfusion impossible) _ run
  rintro ⟨parents, dirty⟩ previous
  constructor
  · intro result done
    simp only [ssa.verify.dominators_loop2.body] at done
    cases dirty
    · simp only [Bool.false_eq_true, ite_false] at done
      cases ControlFlow.done.inj (Result.ok_injective done)
      exact previous rfl
    · simp only [ite_true, bind_eq_ok] at done
      obtain ⟨⟨_, _⟩, _, impossible⟩ := done
      simp at impossible
  · rintro ⟨next, dirty'⟩ more
    simp only [ssa.verify.dominators_loop2.body] at more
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
    (run : ssa.verify.dominators_loop2_loop0_loop0 starts preds order parents block ssa.verify.NONE first =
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
    {rpo order starts preds parents : alloc.vec.Vec Std.U32} {rank index : Nat}
    {source destination ancestor sourceParent endOffset : Std.U32}
    (stable : StableDominatorRank rpo order starts preds parents rank)
    (atRank : rpo.val[rank]? = some destination)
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

/-- The postorder, reverse postorder, rank table, parent table and interval
tables used by one successful `ssa.verify.dominators` + `ssa.verify.dom_intervals` run. -/
structure DominatorComputation (g : ssa.verify.SegGraph) (count : Std.Usize)
    (idom rpoIdx pre last : alloc.vec.Vec Std.U32) where
  postorder : alloc.vec.Vec Std.U32
  rpo : alloc.vec.Vec Std.U32
  firstChild : alloc.vec.Vec Std.U32
  nextSib : alloc.vec.Vec Std.U32
  countPos : 0 < count.val
  traversed : ∃ visited stack entryStart visited1,
    alloc.vec.Vec.resize core.clone.CloneBool (alloc.vec.Vec.new Bool) count false = ok visited ∧
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) g.sstart 0#usize = ok entryStart ∧
    alloc.vec.Vec.push (alloc.vec.Vec.new (Std.U32 × Std.U32)) (0#u32, entryStart) = ok stack ∧
    visited1 = visited.set 0#usize true ∧
    ssa.verify.dominators_loop0 g.sstart g.slist
      (alloc.vec.Vec.with_capacity Std.U32 count) visited1 stack 1#usize = ok postorder
  ranked : ∃ initialOrder,
    alloc.vec.Vec.resize core.clone.CloneU32 (alloc.vec.Vec.new Std.U32) count ssa.verify.NONE =
      ok initialOrder ∧
    ssa.verify.dominators_loop1 initialOrder postorder
      (alloc.vec.Vec.with_capacity Std.U32 postorder.len) postorder.len = ok (rpoIdx, rpo)
  solved : ∃ initialParents previous setRoot,
    alloc.vec.Vec.resize core.clone.CloneU32 (alloc.vec.Vec.new Std.U32) count ssa.verify.NONE =
      ok initialParents ∧
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
      initialParents 0#usize = ok (previous, setRoot) ∧
    ssa.verify.dominators_loop2 g.pstart g.plist rpoIdx rpo (setRoot 0#u32) true = ok idom
  children : ∃ initialChildren,
    alloc.vec.Vec.resize core.clone.CloneU32 (alloc.vec.Vec.new Std.U32) count ssa.verify.NONE =
      ok initialChildren ∧
    ssa.verify.dom_intervals_loop0 idom.deref initialChildren initialChildren count =
      ok (firstChild, nextSib)
  numbered : ∃ initialPre rootChild stack before setEntry clock,
    alloc.vec.Vec.resize core.clone.CloneU32 (alloc.vec.Vec.new Std.U32) count ssa.verify.NONE =
      ok initialPre ∧
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) firstChild 0#usize =
      ok rootChild ∧
    alloc.vec.Vec.push (alloc.vec.Vec.new (Std.U32 × Std.U32)) (0#u32, rootChild) = ok stack ∧
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32) initialPre 0#usize =
      ok (before, setEntry) ∧
    0#u32 + 1#u32 = ok clock ∧
    ssa.verify.dom_intervals_loop1 firstChild nextSib (setEntry 0#u32) initialPre clock stack 1#usize =
      ok (pre, last)

theorem production_dominator_computation
    {g : ssa.verify.SegGraph} {count : Std.Usize}
    {idom rpoIdx pre last : alloc.vec.Vec Std.U32}
    (nodesOk : ssa.verify.SegGraph.nodes g = ok count)
    (domOk : ssa.verify.dominators g = ok (idom, rpoIdx))
    (intOk : ssa.verify.dom_intervals idom.deref = ok (pre, last)) :
    Nonempty (DominatorComputation g count idom rpoIdx pre last) := by
  simp only [ssa.verify.dominators, nodesOk, bind_ok] at domOk
  rw [bind_eq_ok] at domOk; obtain ⟨initialOrder, orderAllocated, domOk⟩ := domOk
  rw [bind_eq_ok] at domOk; obtain ⟨visited, visitedAllocated, domOk⟩ := domOk
  rw [bind_eq_ok] at domOk; obtain ⟨entryStart, startRead, domOk⟩ := domOk
  rw [bind_eq_ok] at domOk; obtain ⟨stack, stackMade, domOk⟩ := domOk
  rw [bind_eq_ok] at domOk; obtain ⟨⟨_, setVis⟩, visRead, domOk⟩ := domOk
  change Std.bind (ssa.verify.dominators_loop0 g.sstart g.slist (alloc.vec.Vec.with_capacity U32 count) (setVis true) stack 1#usize) _ = _ at domOk
  rw [bind_eq_ok] at domOk; obtain ⟨postorder, traversed, domOk⟩ := domOk
  rw [bind_eq_ok] at domOk; obtain ⟨⟨rpoIdx', rpo⟩, ranked, domOk⟩ := domOk
  obtain ⟨initialParents, parentsAllocated, domOk⟩ := (bind_eq_ok _ _ _).mp domOk
  obtain ⟨⟨oldRoot, setRoot⟩, rootRead, domOk⟩ := (bind_eq_ok _ _ _).mp domOk
  obtain ⟨idom', solved, domEq⟩ := (bind_eq_ok _ _ _).mp domOk
  obtain ⟨hIdom, hRpo⟩ := Prod.mk.inj (Result.ok_injective domEq)
  subst idom' rpoIdx'
  obtain ⟨visZeroIn, _, rfl⟩ := vidx_mut_ok _ _ _ _ visRead
  have countPos : 0 < count.val := by
    have hspec := alloc.vec.Vec.resize_spec core.clone.CloneBool (alloc.vec.Vec.new Bool)
      count false rfl
    rw [visitedAllocated] at hspec
    have hlen : visited.val.length = count.val := by
      simpa [alloc.vec.Vec.new, alloc.vec.Vec.val, alloc.vec.Vec.from, Slice.from_val, List.resize]
        using congrArg List.length ((WP.spec_ok visited).mp hspec)
    simpa [hlen] using visZeroIn
  have idomLen : idom.val.length = count.val := by
    have hspec := alloc.vec.Vec.resize_spec core.clone.CloneU32 (alloc.vec.Vec.new Std.U32)
      count ssa.verify.NONE rfl
    rw [parentsAllocated] at hspec
    have := (WP.spec_ok initialParents).mp hspec
    obtain ⟨_, _, rfl⟩ := vidx_mut_ok _ _ _ _ rootRead
    unfold ssa.verify.dominators_loop2 at solved
    have hlen : (initialParents.set 0#usize 0#u32).val.length = count.val := by
      simp [this, List.resize_length]
    exact hlen ▸ (by
      refine Extracted.loop_partial _
        (fun (p, _) => p.val.length = (initialParents.set 0#usize 0#u32).val.length)
        (fun p => p.val.length = (initialParents.set 0#usize 0#u32).val.length) ?_ _ rfl _ solved
      rintro ⟨p, dirty⟩ hp
      constructor
      · intro out done
        simp only [ssa.verify.dominators_loop2.body] at done
        cases dirty
        · cases ControlFlow.done.inj (Result.ok_injective done); exact hp
        · simp only [ite_true, bind_eq_ok] at done; obtain ⟨⟨_, _⟩, _, h⟩ := done; simp at h
      · rintro ⟨p', dirty'⟩ step
        simp only [ssa.verify.dominators_loop2.body] at step
        cases dirty
        · simp at step
        · simp only [ite_true, bind_eq_ok] at step
          obtain ⟨⟨p1, d1⟩, hinner, step⟩ := step
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective step))
          rw [← hp]
          unfold ssa.verify.dominators_loop2_loop0 at hinner
          refine Extracted.loop_partial _
            (fun (q, _, _) => q.val.length = p.val.length)
            (fun (q, _) => q.val.length = p.val.length) ?_ _ rfl _ hinner
          rintro ⟨q, d, r⟩ hq
          constructor
          · intro out done
            simp only [ssa.verify.dominators_loop2_loop0.body] at done
            split at done
            · simp [bind_eq_ok] at done
            · cases ControlFlow.done.inj (Result.ok_injective done); exact hq
          · rintro ⟨q', d', r'⟩ hstep
            simp only [ssa.verify.dominators_loop2_loop0.body] at hstep
            split at hstep
            · simp only [bind_eq_ok, lift, bind_ok] at hstep
              obtain ⟨_, _, _, _, _, _, _, _, ⟨q2, _⟩, hupd, hstep⟩ := hstep
              obtain ⟨_, _, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
              obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective hstep))
              split at hupd
              · rw [bind_eq_ok] at hupd; obtain ⟨⟨_, _⟩, hmut, hupd⟩ := hupd
                obtain ⟨_, _, rfl⟩ := vidx_mut_ok _ _ _ _ hmut
                cases Prod.mk.inj (Result.ok_injective hupd) |>.1
                simpa [alloc.vec.Vec.set_val_eq, List.length_set] using hq
              · cases Prod.mk.inj (Result.ok_injective hupd) |>.1; exact hq
            · simp at hstep)
  have hlenEq : idom.deref.len = count := by
    apply UScalar.eq_of_val_eq
    simpa [BeamcProofs.Ssa.deref_val, idomLen]
  unfold ssa.verify.dom_intervals at intOk
  rw [hlenEq] at intOk
  obtain ⟨initialChildren, childrenAllocated, intOk⟩ := (bind_eq_ok _ _ _).mp intOk
  obtain ⟨⟨firstChild, nextSib⟩, childrenBuilt, intOk⟩ := (bind_eq_ok _ _ _).mp intOk
  obtain ⟨initialPre, preAllocated, intOk⟩ := (bind_eq_ok _ _ _).mp intOk
  obtain ⟨rootChild, rootChildRead, intOk⟩ := (bind_eq_ok _ _ _).mp intOk
  obtain ⟨intStack, intStackMade, intOk⟩ := (bind_eq_ok _ _ _).mp intOk
  obtain ⟨⟨before, setEntry⟩, entryRead, intOk⟩ := (bind_eq_ok _ _ _).mp intOk
  obtain ⟨clock, clockOk, numbered⟩ := (bind_eq_ok _ _ _).mp intOk
  exact ⟨⟨postorder, rpo, firstChild, nextSib, countPos,
    ⟨visited, stack, entryStart, visited.set 0#usize true, visitedAllocated, startRead, stackMade, rfl, traversed⟩,
    ⟨initialOrder, orderAllocated, ranked⟩,
    ⟨initialParents, oldRoot, setRoot, parentsAllocated, rootRead, solved⟩,
    ⟨initialChildren, childrenAllocated, childrenBuilt⟩,
    ⟨initialPre, rootChild, intStack, before, setEntry, clock, preAllocated, rootChildRead,
      intStackMade, entryRead, clockOk, numbered⟩⟩⟩

theorem DominatorComputation.fixed_point
    {g count idom rpoIdx pre last} (run : DominatorComputation g count idom rpoIdx pre last) :
    ∀ rank, 1 ≤ rank → rank < run.rpo.val.length →
      StableDominatorRank run.rpo rpoIdx g.pstart g.plist idom rank := by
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

/-- For a postorder without duplicate nodes, `ssa.verify.dominators_loop1`
builds the reverse postorder `rpo` and its inverse rank table `rpoIdx`. -/
theorem production_reverse_indices {initial post initRpo rpoIdx rpo : alloc.vec.Vec Std.U32}
    {start : Std.Usize} (distinct : post.val.Nodup)
    (run : ssa.verify.dominators_loop1 initial post initRpo start = ok (rpoIdx, rpo)) :
    rpoIdx.val.length = initial.val.length ∧
    rpo.val = initRpo.val ++ (post.val.take start.val).reverse ∧
    (∀ node : Std.U32, node ∉ post.val.take start.val → rpoIdx.val[node.val]? = initial.val[node.val]?) ∧
    ∀ rank, rank < start.val →
      ∀ node, post.val[start.val - 1 - rank]? = some node →
      (rpoIdx.val[node.val]?).map UScalar.val = some ((initRpo.val.length + rank) % 2 ^ 32) := by
  let finalRpo := initRpo.val ++ (post.val.take start.val).reverse
  let assigned (table out : alloc.vec.Vec Std.U32) (cursor : Nat) :=
    cursor ≤ start.val ∧
    table.val.length = initial.val.length ∧
    out.val.length = initRpo.val.length + (start.val - cursor) ∧
    out.val ++ (post.val.take cursor).reverse = finalRpo ∧
    (∀ node : Std.U32, node ∉ post.val.take start.val → table.val[node.val]? = initial.val[node.val]?) ∧
    ∀ rank, rank < start.val - cursor →
      ∀ node, post.val[start.val - 1 - rank]? = some node →
      (table.val[node.val]?).map UScalar.val = some ((initRpo.val.length + rank) % 2 ^ 32)
  unfold ssa.verify.dominators_loop1 at run
  have hdone := Extracted.loop_partial _
    (fun (table, out, cursor) => assigned table out cursor.val)
    (fun (table, out) => assigned table out 0) ?_
    _ ⟨Nat.le_refl _, rfl, by simp, rfl, by simp, fun _ hr => by omega⟩ _ run
  · exact ⟨hdone.2.1, by simpa [finalRpo] using hdone.2.2.2.1, hdone.2.2.2.2.1,
      fun rank hr node hnode => hdone.2.2.2.2.2 rank (by omega) node hnode⟩
  · rintro ⟨table, out, cursor⟩ ⟨hcurLe, sized, houtLen, hrev, unwritten, previous⟩
    constructor
    · rintro ⟨aTable, aOut⟩ done
      simp only [ssa.verify.dominators_loop1.body] at done
      split at done
      · simp [bind_eq_ok, lift, bind_ok] at done
      · rename_i hle
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ControlFlow.done.inj (Result.ok_injective done))
        have hz : cursor.val = 0 := Nat.eq_zero_of_not_pos (by simpa using hle)
        refine ⟨Nat.zero_le _, sized, by simpa [hz] using houtLen, by simpa [hz] using hrev,
          unwritten, fun rank hr node hn => previous rank (by omega) node hn⟩
    · rintro ⟨next, out', later⟩ step
      simp only [ssa.verify.dominators_loop1.body] at step
      split at step
      · rename_i hpos
        have hpositive : 0 < cursor.val := by simpa using hpos
        rw [bind_eq_ok] at step; obtain ⟨cursor', hsub, step⟩ := step
        rw [bind_eq_ok] at step; obtain ⟨node, hnode, step⟩ := step
        simp only [lift, bind_ok] at step
        rw [bind_eq_ok] at step; obtain ⟨⟨_, put⟩, hwrite, step⟩ := step
        change Std.bind (alloc.vec.Vec.push out node) _ = _ at step
        rw [bind_eq_ok] at step; obtain ⟨out1, hpush, hcont⟩ := step
        obtain ⟨hnext, hout', hlat⟩ :
            put (UScalar.cast .U32 out.len) = next ∧ out1 = out' ∧ cursor' = later := by
          simpa only [Prod.mk.injEq] using ControlFlow.cont.inj (Result.ok_injective hcont)
        subst next out' later
        obtain ⟨inTable, _, rfl⟩ := vidx_mut_ok _ _ _ _ hwrite
        have hcur : cursor'.val = cursor.val - 1 := sub_usize_value hsub
        have hnodeAt : post.val[cursor'.val]? = some node := vec_lookup_u32 hnode
        refine ⟨by omega,
          by simpa [alloc.vec.Vec.set_val_eq, List.length_set] using sized,
          by rw [BeamcProofs.Ssa.push_ok _ _ _ hpush, List.length_append, List.length_singleton, houtLen]; omega,
          ?_, ?_, ?_⟩
        · have htake : (post.val.take cursor.val).reverse = node :: (post.val.take cursor'.val).reverse := by
            have hc : cursor.val = cursor'.val + 1 := by omega
            have hlt : cursor'.val < post.val.length := (List.getElem?_eq_some_iff.mp hnodeAt).1
            rw [hc, List.take_succ_eq_append_getElem hlt, List.reverse_append, List.reverse_singleton]
            simp [← (List.getElem?_eq_some_iff.mp hnodeAt).2]
          rw [BeamcProofs.Ssa.push_ok _ _ _ hpush, List.append_assoc, List.singleton_append, ← htake, hrev]
        · intro member outside
          have elsewhere : node.val ≠ member.val := by
            intro eq; obtain rfl := UScalar.eq_of_val_eq eq
            apply outside
            have hlt : cursor'.val < start.val := by omega
            rw [List.mem_iff_getElem?]
            exact ⟨cursor'.val, by rw [List.getElem?_take_of_lt hlt]; exact hnodeAt⟩
          rw [alloc.vec.Vec.set_val_eq, cast_usize, List.getElem?_set_ne elsewhere]
          exact unwritten member outside
        · intro rank hr member atRank
          rw [alloc.vec.Vec.set_val_eq, cast_usize]
          by_cases isCur : rank = start.val - cursor.val
          · subst rank
            have hidx : start.val - 1 - (start.val - cursor.val) = cursor'.val := by omega
            rw [hidx] at atRank
            obtain rfl := Option.some.inj (hnodeAt.symm.trans atRank)
            rw [List.getElem?_set_self (by simpa only [cast_usize] using inTable)]
            simp [UScalar.cast_val_eq, houtLen]
          · have hprevRank : rank < start.val - cursor.val := by omega
            have notCur : node.val ≠ member.val := by
              intro eq; obtain rfl := UScalar.eq_of_val_eq eq
              have := getElem?_unique_of_nodup distinct hnodeAt atRank
              omega
            rw [List.getElem?_set_ne notCur]
            exact previous rank hprevRank member atRank
      · simp at step

theorem DominatorComputation.reverse_index
    {g count idom rpoIdx pre last} (run : DominatorComputation g count idom rpoIdx pre last)
    (unique : run.postorder.val.Nodup) :
    ∀ rank, rank < run.postorder.val.length →
      ∀ node, run.postorder.val[run.postorder.val.length - 1 - rank]? = some node →
      (rpoIdx.val[node.val]?).map UScalar.val = some (rank % 2 ^ 32) := by
  obtain ⟨_, _, ranked⟩ := run.ranked
  intro rank inside node hnode
  have h := (production_reverse_indices unique ranked).2.2.2 rank (by simpa using inside) node (by simpa using hnode)
  simpa [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new, alloc.vec.Vec.val,
    Slice.from_val, alloc.vec.Vec.from] using h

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
    {g count idom rpoIdx pre last} (run : DominatorComputation g count idom rpoIdx pre last)
    (unique : run.postorder.val.Nodup) : run.postorder.val.length ≤ count.val := by
  obtain ⟨initial, allocated, ranked⟩ := run.ranked
  have spec := alloc.vec.Vec.resize_spec core.clone.CloneU32 (alloc.vec.Vec.new Std.U32)
    count ssa.verify.NONE rfl
  rw [allocated] at spec
  have initialContents := (WP.spec_ok initial).mp spec
  obtain ⟨size, _, _, indexed⟩ := production_reverse_indices unique ranked
  have tableSize : rpoIdx.val.length = count.val := by
    rw [size, initialContents, List.resize_length]
  have nodesBelow : (run.postorder.val.map UScalar.val) ⊆ List.range count.val := by
    intro node member
    obtain ⟨id, atPost, rfl⟩ := List.mem_map.mp member
    obtain ⟨rank, inRank, found⟩ := postorder_position atPost
    have stored := indexed rank (by simpa using inRank) id (by simpa using found)
    cases lookup : rpoIdx.val[id.val]? with
    | none => simp [lookup] at stored
    | some result =>
      have inside := (List.getElem?_eq_some_iff.mp lookup).1
      simpa [List.mem_range, tableSize] using inside
  have uniqueValues : (run.postorder.val.map UScalar.val).Nodup :=
    unique.map (fun _ _ => UScalar.eq_of_val_eq)
  simpa using uniqueValues.length_le_of_subset nodesBelow

/-- Only the nodes in the successful DFS receive a non-sentinel rank. -/
theorem DominatorComputation.numbered_iff_postorder
    {g count idom rpoIdx pre last} (run : DominatorComputation g count idom rpoIdx pre last)
    (unique : run.postorder.val.Nodup) (fits : count.val ≤ opt.cfg.NONE.val)
    {node code : Std.U32} (atNode : rpoIdx.val[node.val]? = some code) :
    code ≠ opt.cfg.NONE ↔ node ∈ run.postorder.val := by
  obtain ⟨initial, allocated, ranked⟩ := run.ranked
  obtain ⟨_, _, unchanged, indexed⟩ := production_reverse_indices unique ranked
  constructor
  · intro assigned
    by_contra absent
    have absent' : node ∉ run.postorder.val.take run.postorder.len.val := by simpa using absent
    have first := (unchanged node absent').symm.trans atNode
    have spec := alloc.vec.Vec.resize_spec core.clone.CloneU32 (alloc.vec.Vec.new Std.U32)
      count ssa.verify.NONE rfl
    rw [allocated] at spec
    have contents := (WP.spec_ok initial).mp spec
    have present := List.mem_of_getElem? first
    rw [contents] at present
    have wrong : code = opt.cfg.NONE := by
      simp [alloc.vec.Vec.new, alloc.vec.Vec.val, alloc.vec.Vec.from, Slice.from_val, List.resize] at present
      simpa [ssa.verify.NONE, opt.cfg.NONE] using present.2
    exact assigned wrong
  · intro present
    obtain ⟨rank, inside, atRank⟩ := postorder_position present
    have codeIsRank := indexed rank (by simpa using inside) node (by simpa using atRank)
    rw [atNode, Option.map_some] at codeIsRank
    have below : rank < opt.cfg.NONE.val := inside.trans_le ((run.postorder_size unique).trans fits)
    have maxValue : opt.cfg.NONE.val = 2 ^ 32 - 1 := by
      unfold opt.cfg.NONE core.num.U32.MAX
      rfl
    have small : rank < 2 ^ 32 := by omega
    have value := Option.some.inj codeIsRank
    simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new, alloc.vec.Vec.val,
      Slice.from_val, alloc.vec.Vec.from, Nat.mod_eq_of_lt small] at value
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
