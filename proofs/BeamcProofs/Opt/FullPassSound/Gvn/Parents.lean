import BeamcProofs.Opt.FullPassSound.Gvn.Predecessors

namespace BeamcProofs.Opt.FullPassSound.Gvn

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.Opt
open BeamcProofs.Ssa (add1_ok bind_eq_ok cast_usize vidx_ok)
open BeamcProofs.Opt.Escape (vidx_mut_ok)

private def AssignedParent (parents : alloc.vec.Vec Std.U32) (node : Std.U32) : Prop :=
  ∃ parent, ParentEdge parents.deref parent node ∧ parent ≠ opt.cfg.NONE

/-- Assigned non-entry parents have smaller reverse ranks and are assigned themselves. -/
private structure ParentTable (order parents : alloc.vec.Vec Std.U32) : Prop where
  sized : parents.val.length = order.val.length
  maxSize : order.val.length ≤ opt.cfg.NONE.val
  root : ParentEdge parents.deref 0#u32 0#u32
  earlier : ∀ {node parent : Std.U32}, ParentEdge parents.deref parent node → parent ≠ opt.cfg.NONE →
    rpoRank order.deref parent ≤ rpoRank order.deref node ∧
      (node ≠ 0#u32 → rpoRank order.deref parent < rpoRank order.deref node)
  closed : ∀ {node parent : Std.U32}, ParentEdge parents.deref parent node → parent ≠ opt.cfg.NONE →
    AssignedParent parents parent

private theorem sentinel_not_root : (0#u32 : Std.U32) ≠ opt.cfg.NONE := by
  intro same
  have compared := congrArg UScalar.val same
  have upper : opt.cfg.NONE.val = 2 ^ 32 - 1 := by
    unfold opt.cfg.NONE core.num.U32.MAX
    rfl
  simp only [UScalar.ofNatCore_val_eq, upper] at compared
  omega

private theorem ParentTable.rank_monotone {order parents : alloc.vec.Vec Std.U32}
    (table : ParentTable order parents) {parent child : Std.U32}
    (edge : ParentEdge parents.deref parent child) :
    rpoRank order.deref parent ≤ rpoRank order.deref child := by
  by_cases known : parent ≠ opt.cfg.NONE
  · exact (table.earlier edge known).1
  · obtain rfl := not_not.mp known
    have outside : order.val[opt.cfg.NONE.val]? = none := by
      exact List.getElem?_eq_none table.maxSize
    simp [rpoRank, outside]

private theorem ParentTable.ancestor_assigned {order parents : alloc.vec.Vec Std.U32}
    (table : ParentTable order parents) {ancestor node : Std.U32}
    (path : ParentAncestor parents.deref ancestor node) (assigned : AssignedParent parents node) :
    AssignedParent parents ancestor := by
  induction path with
  | refl => exact assigned
  | tail before edge earlier =>
    obtain ⟨actual, atNode, known⟩ := assigned
    obtain rfl := Option.some.inj (atNode.symm.trans edge)
    exact earlier (table.closed atNode known)

private theorem ParentTable.known_chain {order parents : alloc.vec.Vec Std.U32}
    (table : ParentTable order parents) {pred parent : Std.U32}
    (edge : ParentEdge parents.deref parent pred) (known : parent ≠ opt.cfg.NONE) :
    ¬ParentAncestor parents.deref opt.cfg.NONE pred := by
  intro chain
  obtain ⟨_, stored, _⟩ := table.ancestor_assigned chain ⟨parent, edge, known⟩
  have outside : parents.val[opt.cfg.NONE.val]? = none := by
    exact List.getElem?_eq_none (table.sized.trans_le table.maxSize)
  simp [ParentEdge, outside] at stored

private theorem ParentTable.rank_along {order parents : alloc.vec.Vec Std.U32}
    (table : ParentTable order parents) {ancestor node : Std.U32}
    (path : ParentAncestor parents.deref ancestor node) :
    rpoRank order.deref ancestor ≤ rpoRank order.deref node := by
  induction path with
  | refl => exact Nat.le_refl _
  | tail _ edge prior => exact prior.trans (table.rank_monotone edge)

private theorem ParentTable.set_parent {order parents : alloc.vec.Vec Std.U32}
    (table : ParentTable order parents) {node parent : Std.U32}
    (notRoot : node ≠ 0#u32) (known : parent ≠ opt.cfg.NONE)
    (inside : node.val < parents.val.length)
    (smaller : rpoRank order.deref parent < rpoRank order.deref node)
    (parentAssigned : AssignedParent parents parent) :
    let next := parents.set (UScalar.cast .Usize node) parent
    ParentTable order next ∧ AssignedParent next node ∧
      ∀ child, AssignedParent parents child → AssignedParent next child := by
  let next := parents.set (UScalar.cast .Usize node) parent
  have nextContents : next.val = parents.val.set node.val parent := by
    simp only [next, alloc.vec.Vec.set_val_eq, cast_usize]
  have current : ParentEdge next.deref parent node := by
    simp [ParentEdge, nextContents, List.getElem?_set_self inside]
  have unaffected {child currentParent : Std.U32} (saved : child ≠ node) :
      ParentEdge next.deref currentParent child ↔ ParentEdge parents.deref currentParent child := by
    have distinct : node.val ≠ child.val := fun eq => saved (UScalar.eq_of_val_eq eq.symm)
    simp [ParentEdge, nextContents, List.getElem?_set_ne distinct]
  have retain {child : Std.U32} (assigned : AssignedParent parents child) :
      AssignedParent next child := by
    by_cases same : child = node
    · subst child
      exact ⟨parent, current, known⟩
    · obtain ⟨actual, found, live⟩ := assigned
      exact ⟨actual, (unaffected same).mpr found, live⟩
  refine ⟨⟨by rw [nextContents, List.length_set, table.sized], table.maxSize,
    (unaffected (Ne.symm notRoot)).mpr table.root, ?_, ?_⟩,
    ⟨parent, current, known⟩, fun _ => retain⟩
  · intro child before found live
    by_cases same : child = node
    · subst child
      obtain rfl := Option.some.inj (found.symm.trans current)
      exact ⟨smaller.le, fun _ => smaller⟩
    · exact table.earlier ((unaffected same).mp found) live
  · intro child before found live
    apply retain
    by_cases same : child = node
    · subst child
      obtain rfl := Option.some.inj (found.symm.trans current)
      exact parentAssigned
    · exact table.closed ((unaffected same).mp found) live

private structure SolverRows (post order starts preds : alloc.vec.Vec Std.U32) : Prop where
  rootRank : rpoRank order.deref 0#u32 = 0
  ordered : ∀ rank < post.val.length, ∀ node : Std.U32,
    post.val[post.val.length - 1 - rank]? = some node → rpoRank order.deref node = rank
  ranksIn : ∀ node ∈ post.val, rpoRank order.deref node < post.val.length
  earlierAt : ∀ node ∈ post.val, node ≠ 0#u32 →
    ∃ pred first stop : Std.U32, ∃ index : Nat,
      pred ∈ post.val ∧ rpoRank order.deref pred < rpoRank order.deref node ∧
      starts.val[node.val]? = some first ∧ starts.val[node.val + 1]? = some stop ∧
      first.val ≤ index ∧ index < stop.val ∧ preds.val[index]? = some pred

private theorem lookup_vec_u32 {table : alloc.vec.Vec Std.U32} {index : Std.Usize}
    {value : Std.U32} (read : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
      table index = ok value) : table.val[index.val]? = some value := by
  obtain ⟨inside, atIndex⟩ := vidx_ok _ _ _ read
  rw [List.getElem?_eq_getElem inside, ← atIndex]

private theorem subtract_usize {a b difference : Std.Usize} (run : a - b = ok difference) :
    difference.val = a.val - b.val := by
  have arithmetic := UScalar.sub_equiv a b
  rw [run] at arithmetic
  simp at arithmetic
  omega

/-- Every successful production sweep assigns the whole reachable postorder,
preserving strictly earlier parent links throughout. -/
private theorem production_assign_sweep
    {post order starts preds input output : alloc.vec.Vec Std.U32} {dirty : Bool}
    (inputs : SolverRows post order starts preds) (initial : ParentTable order input)
    (run : opt.cfg.dom_intervals_loop5_loop0 post post.len order starts preds input false 1#usize =
      ok (output, dirty)) :
    ParentTable order output ∧ ∀ node ∈ post.val, AssignedParent output node := by
  let reached (parents : alloc.vec.Vec Std.U32) (cursor : Nat) :=
    ∀ node ∈ post.val, rpoRank order.deref node < cursor → AssignedParent parents node
  let good (parents : alloc.vec.Vec Std.U32) (cursor : Nat) :=
    0 < cursor ∧ ParentTable order parents ∧ reached parents cursor
  have begin : reached input (1#usize : Std.Usize).val := by
    intro node known early
    by_cases entry : node = 0#u32
    · subst node
      exact ⟨0#u32, initial.root, sentinel_not_root⟩
    · obtain ⟨pred, _, _, _, _, smaller, _, _, _, _, _⟩ := inputs.earlierAt node known entry
      change rpoRank order.deref node < 1 at early
      omega
  unfold opt.cfg.dom_intervals_loop5_loop0 at run
  refine Extracted.loop_partial _
    (fun (parents, _, cursor) => good parents cursor.val)
    (fun (parents, _) => ParentTable order parents ∧ ∀ node ∈ post.val, AssignedParent parents node)
    ?_ _ ⟨by decide, initial, begin⟩ _ run
  rintro ⟨parents, changed, cursor⟩ ⟨nonzero, table, known⟩
  constructor
  · rintro ⟨answer, flag⟩ done
    simp only [opt.cfg.dom_intervals_loop5_loop0.body] at done
    split at done
    · simp [bind_eq_ok, lift, bind_ok] at done
    · rename_i outside
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ControlFlow.done.inj (Result.ok_injective done))
      have finished : post.val.length ≤ cursor.val := by
        have notBefore : ¬cursor.val < post.len.val := outside
        simpa only [alloc.vec.Vec.len_val] using Nat.le_of_not_gt notBefore
      exact ⟨table, fun node member => known node member ((inputs.ranksIn node member).trans_le finished)⟩
  · rintro ⟨next, dirtyNext, later⟩ step
    simp only [opt.cfg.dom_intervals_loop5_loop0.body] at step
    split at step
    · rename_i beforeEnd
      simp only [bind_eq_ok, lift, bind_ok] at step
      obtain ⟨lastIndex, lastChecked, postIndex, reversed, node, nodeRead, first, firstRead,
        candidate, candidateBy, previous, previousRead, ⟨updated, dirty'⟩, update, step⟩ := step
      change Std.bind (cursor + 1#usize) _ = _ at step
      rw [bind_eq_ok] at step
      obtain ⟨_, advanced, step⟩ := step
      obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective step))
      have advancedTo := add1_ok _ _ advanced
      have upcoming : cursor.val < post.val.length := by
        have inPost : cursor.val < post.len.val := beforeEnd
        simpa only [alloc.vec.Vec.len_val] using inPost
      have atRank : post.val[post.val.length - 1 - cursor.val]? = some node := by
        simpa only [subtract_usize reversed, subtract_usize lastChecked, alloc.vec.Vec.len_val,
          UScalar.ofNatCore_val_eq] using lookup_vec_u32 nodeRead
      have member := List.mem_of_getElem? atRank
      have nodeRank := inputs.ordered cursor.val upcoming node atRank
      have notRoot : node ≠ 0#u32 := by
        intro entry
        rw [entry, inputs.rootRank] at nodeRank
        omega
      obtain ⟨pred, expectedFirst, stop, index, predMember, smaller, firstAt, stopAt, lower, upper, predAt⟩ :=
        inputs.earlierAt node member notRoot
      have actualFirst : starts.val[node.val]? = some first := by
        simpa only [cast_usize] using lookup_vec_u32 firstRead
      have firstEqual := Option.some.inj (firstAt.symm.trans actualFirst)
      have assigned := known pred predMember (nodeRank ▸ smaller)
      obtain ⟨sourceParent, parentAt, parentKnown⟩ := assigned
      have stopRead : starts.val[(UScalar.cast .Usize node).val + 1]? = some stop := by
        simpa only [cast_usize] using stopAt
      have firstIndex : (UScalar.cast .Usize first).val ≤ index := by
        simpa only [cast_usize, ← firstEqual] using lower
      obtain ⟨candidateKnown, ancestor⟩ := production_predecessor_selects_ancestor
        stopRead table.rank_monotone table.known_chain firstIndex upper predAt parentAt parentKnown candidateBy
      have candidateEarlier := (table.rank_along ancestor).trans_lt smaller
      have candidateAssigned := table.ancestor_assigned ancestor ⟨sourceParent, parentAt, parentKnown⟩
      have frontier {out : alloc.vec.Vec Std.U32}
          (nodeAssigned : AssignedParent out node) (retained : ∀ child, AssignedParent parents child →
            AssignedParent out child) : reached out (cursor.val + 1) := by
        intro child childMember early
        by_cases same : rpoRank order.deref child = cursor.val
        · have nodeAtChildRank : child = node := by
            obtain ⟨childIndex, atChild⟩ := List.mem_iff_getElem?.mp childMember
            have childIn := (List.getElem?_eq_some_iff.mp atChild).1
            let inverse := post.val.length - 1 - childIndex
            have inverseIn : inverse < post.val.length := by
              dsimp [inverse]
              omega
            have reverse : post.val.length - 1 - inverse = childIndex := by
              dsimp [inverse]
              omega
            have childRank := inputs.ordered inverse inverseIn child (reverse.symm ▸ atChild)
            rw [same] at childRank
            have indexEqual : post.val.length - 1 - cursor.val = childIndex := by omega
            have sameSlot : post.val[childIndex]? = some node := by simpa only [indexEqual] using atRank
            exact Option.some.inj (atChild.symm.trans sameSlot)
          simpa only [nodeAtChildRank] using nodeAssigned
        · exact retained child (known child childMember (by omega))
      split at update
      · rw [bind_eq_ok] at update
        obtain ⟨⟨old, put⟩, updateAt, set⟩ := update
        obtain ⟨inside, _, rfl⟩ := vidx_mut_ok _ _ _ _ updateAt
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective set)
        have inParents : node.val < parents.val.length := by
          simpa only [cast_usize] using inside
        obtain ⟨nextTable, nodeAssigned, retained⟩ :=
          table.set_parent notRoot candidateKnown inParents candidateEarlier candidateAssigned
        exact ⟨by omega, nextTable, advancedTo.symm ▸ frontier nodeAssigned retained⟩
      · rename_i unchanged
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective update)
        have same : candidate = previous := by
          apply UScalar.eq_of_val_eq
          simpa using unchanged
        have previousAt : ParentEdge parents.deref previous node := by
          simpa [ParentEdge, cast_usize] using lookup_vec_u32 previousRead
        have nodeAssigned : AssignedParent parents node :=
          ⟨previous, previousAt, same ▸ candidateKnown⟩
        exact ⟨by omega, table, advancedTo.symm ▸ frontier nodeAssigned (fun _ h => h)⟩
    · simp at step

private theorem production_assign_all
    {post order starts preds input output : alloc.vec.Vec Std.U32}
    (inputs : SolverRows post order starts preds) (initial : ParentTable order input)
    (run : opt.cfg.dom_intervals_loop5 post post.len order starts preds input true = ok output) :
    ParentTable order output ∧ ∀ node ∈ post.val, AssignedParent output node := by
  let complete (parents : alloc.vec.Vec Std.U32) := ∀ node ∈ post.val, AssignedParent parents node
  unfold opt.cfg.dom_intervals_loop5 at run
  refine Extracted.loop_partial _
    (fun (parents, dirty) => ParentTable order parents ∧ (dirty = false → complete parents))
    (fun parents => ParentTable order parents ∧ complete parents)
    ?_ _ ⟨initial, fun contradiction => Bool.noConfusion contradiction⟩ _ run
  rintro ⟨parents, dirty⟩ ⟨table, doneWhenClean⟩
  constructor
  · intro answer done
    simp only [opt.cfg.dom_intervals_loop5.body] at done
    cases dirty
    · simp only [Bool.false_eq_true, ite_false] at done
      cases ControlFlow.done.inj (Result.ok_injective done)
      exact ⟨table, doneWhenClean rfl⟩
    · simp only [ite_true, bind_eq_ok] at done
      obtain ⟨⟨_, _⟩, _, impossible⟩ := done
      simp at impossible
  · rintro ⟨next, dirty'⟩ step
    simp only [opt.cfg.dom_intervals_loop5.body] at step
    cases dirty
    · simp at step
    · simp only [ite_true, bind_eq_ok] at step
      obtain ⟨⟨_, _⟩, swept, step⟩ := step
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective step))
      obtain ⟨nextTable, assigned⟩ := production_assign_sweep inputs table swept
      exact ⟨nextTable, fun _ => assigned⟩

private theorem production_parent_initial {count : Std.Usize} {order parents : alloc.vec.Vec Std.U32}
    {previous : Std.U32} {put : Std.U32 → alloc.vec.Vec Std.U32}
    (orderSize : order.val.length = count.val) (fits : count.val ≤ opt.cfg.NONE.val)
    (allocated : alloc.vec.Vec.resize core.clone.CloneU32 (alloc.vec.Vec.new Std.U32)
      count opt.cfg.NONE = ok parents)
    (rootSlot : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
      parents 0#usize = ok (previous, put)) :
    ParentTable order (put 0#u32) := by
  have resized := alloc.vec.Vec.resize_spec core.clone.CloneU32 (alloc.vec.Vec.new Std.U32)
    count opt.cfg.NONE rfl
  rw [allocated] at resized
  have contents : parents.val = List.replicate count.val opt.cfg.NONE := by
    simpa [alloc.vec.Vec.new, alloc.vec.Vec.val, alloc.vec.Vec.from, Slice.from_val, List.resize]
      using (WP.spec_ok parents).mp resized
  obtain ⟨rootIn, _, rfl⟩ := vidx_mut_ok _ _ _ _ rootSlot
  let next := parents.set 0#usize 0#u32
  have root : ParentEdge next.deref 0#u32 0#u32 := by
    simp [ParentEdge, next, alloc.vec.Vec.set_val_eq,
      UScalar.ofNatCore_val_eq, show 0 < parents.val.length from rootIn]
  have onlyRoot {node parent : Std.U32} (edge : ParentEdge next.deref parent node)
      (known : parent ≠ opt.cfg.NONE) : node = 0#u32 ∧ parent = 0#u32 := by
    by_cases entry : node = 0#u32
    · subst node
      exact ⟨rfl, Option.some.inj (edge.symm.trans root)⟩
    · have different : 0 ≠ node.val := by
        intro same
        apply entry
        apply UScalar.eq_of_val_eq
        simpa using same.symm
      have read : (parents.val.set 0 0#u32)[node.val]? = some parent := by
        simpa [ParentEdge, next, alloc.vec.Vec.set_val_eq] using edge
      rw [List.getElem?_set_ne different, contents, List.getElem?_replicate] at read
      split at read
      · exact (known (Option.some.inj read.symm)).elim
      · simp at read
  refine ⟨by simp [alloc.vec.Vec.set_val_eq, contents, orderSize], orderSize ▸ fits, root, ?_, ?_⟩
  · intro node parent edge known
    obtain ⟨rfl, rfl⟩ := onlyRoot edge known
    exact ⟨le_rfl, fun contradiction => (contradiction rfl).elim⟩
  · intro node parent edge known
    obtain ⟨rfl, rfl⟩ := onlyRoot edge known
    exact ⟨0#u32, root, sentinel_not_root⟩

/-- Reverse postorder ranks and an earlier reachable predecessor for each non-entry block. -/
structure BlockSolverRows (nodes order : alloc.vec.Vec Std.U32)
    (preds : alloc.vec.Vec (alloc.vec.Vec Std.U32)) : Prop where
  rootRank : rpoRank order.deref 0#u32 = 0
  ordered : ∀ {rank node}, nodes.val[rank]? = some node → rpoRank order.deref node = rank
  ranksIn : ∀ node ∈ nodes.val, rpoRank order.deref node < nodes.val.length
  earlierAt : ∀ node ∈ nodes.val, node ≠ 0#u32 →
    ∃ pred : Std.U32, ∃ row : alloc.vec.Vec Std.U32, ∃ index : Nat,
      pred ∈ nodes.val ∧ rpoRank order.deref pred < rpoRank order.deref node ∧
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _) preds
        (UScalar.cast .Usize node) = ok row ∧ row.val[index]? = some pred

/-- Every successful production sweep assigns the whole reachable postorder,
preserving strictly earlier parent links throughout. -/
private theorem block_assign_sweep
    {nodes order input output : alloc.vec.Vec Std.U32} {preds : alloc.vec.Vec (alloc.vec.Vec Std.U32)} {dirty : Bool}
    (inputs : BlockSolverRows nodes order preds) (initial : ParentTable order input)
    (run : opt.cfg.build_graph_loop4_loop0 preds nodes order input false 1#usize =
      ok (output, dirty)) :
    ParentTable order output ∧ ∀ node ∈ nodes.val, AssignedParent output node := by
  let reached (parents : alloc.vec.Vec Std.U32) (cursor : Nat) :=
    ∀ node ∈ nodes.val, rpoRank order.deref node < cursor → AssignedParent parents node
  let good (parents : alloc.vec.Vec Std.U32) (cursor : Nat) :=
    0 < cursor ∧ ParentTable order parents ∧ reached parents cursor
  have begin : reached input (1#usize : Std.Usize).val := by
    intro node known early
    by_cases entry : node = 0#u32
    · subst node
      exact ⟨0#u32, initial.root, sentinel_not_root⟩
    · obtain ⟨pred, _, _, _, smaller, _, _⟩ := inputs.earlierAt node known entry
      change rpoRank order.deref node < 1 at early
      omega
  unfold opt.cfg.build_graph_loop4_loop0 at run
  refine Extracted.loop_partial _
    (fun (parents, _, cursor) => good parents cursor.val)
    (fun (parents, _) => ParentTable order parents ∧ ∀ node ∈ nodes.val, AssignedParent parents node)
    ?_ _ ⟨by decide, initial, begin⟩ _ run
  rintro ⟨parents, changed, cursor⟩ ⟨nonzero, table, known⟩
  constructor
  · rintro ⟨answer, flag⟩ done
    simp only [opt.cfg.build_graph_loop4_loop0.body] at done
    split at done
    · simp [bind_eq_ok, lift, bind_ok] at done
    · rename_i outside
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ControlFlow.done.inj (Result.ok_injective done))
      have finished : nodes.val.length ≤ cursor.val := Nat.le_of_not_gt outside
      exact ⟨table, fun node member => known node member ((inputs.ranksIn node member).trans_le finished)⟩
  · rintro ⟨next, dirtyNext, later⟩ step
    simp only [opt.cfg.build_graph_loop4_loop0.body] at step
    split at step
    · simp only [bind_eq_ok, lift, bind_ok] at step
      obtain ⟨node, nodeRead, candidate, candidateBy, previous, previousRead,
        ⟨updated, dirty'⟩, update, step⟩ := step
      change Std.bind (cursor + 1#usize) _ = _ at step
      rw [bind_eq_ok] at step
      obtain ⟨_, advanced, step⟩ := step
      obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective step))
      have advancedTo := add1_ok _ _ advanced
      have atRank := lookup_vec_u32 nodeRead
      have member := List.mem_of_getElem? atRank
      have nodeRank := inputs.ordered atRank
      have notRoot : node ≠ 0#u32 := by
        intro entry
        rw [entry, inputs.rootRank] at nodeRank
        omega
      obtain ⟨pred, row, index, predMember, smaller, rowRead, predAt⟩ :=
        inputs.earlierAt node member notRoot
      obtain ⟨sourceParent, parentAt, parentKnown⟩ := known pred predMember (nodeRank ▸ smaller)
      obtain ⟨candidateKnown, ancestor⟩ := production_block_predecessor_ancestor
        rowRead table.rank_monotone table.known_chain predAt parentAt parentKnown candidateBy
      have candidateEarlier := (table.rank_along ancestor).trans_lt smaller
      have candidateAssigned := table.ancestor_assigned ancestor ⟨sourceParent, parentAt, parentKnown⟩
      have frontier {out : alloc.vec.Vec Std.U32}
          (nodeAssigned : AssignedParent out node) (retained : ∀ child, AssignedParent parents child →
            AssignedParent out child) : reached out (cursor.val + 1) := by
        intro child childMember early
        by_cases same : rpoRank order.deref child = cursor.val
        · have nodeAtChildRank : child = node := by
            obtain ⟨childIndex, atChild⟩ := List.mem_iff_getElem?.mp childMember
            have childRank := inputs.ordered atChild
            rw [same] at childRank
            rw [← childRank] at atChild
            exact Option.some.inj (atChild.symm.trans atRank)
          simpa only [nodeAtChildRank] using nodeAssigned
        · exact retained child (known child childMember (by omega))
      split at update
      · rw [bind_eq_ok] at update
        obtain ⟨⟨old, put⟩, updateAt, set⟩ := update
        obtain ⟨inside, _, rfl⟩ := vidx_mut_ok _ _ _ _ updateAt
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective set)
        have inParents : node.val < parents.val.length := by
          simpa only [cast_usize] using inside
        obtain ⟨nextTable, nodeAssigned, retained⟩ :=
          table.set_parent notRoot candidateKnown inParents candidateEarlier candidateAssigned
        exact ⟨by omega, nextTable, advancedTo.symm ▸ frontier nodeAssigned retained⟩
      · rename_i unchanged
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective update)
        have same : candidate = previous := by
          apply UScalar.eq_of_val_eq
          simpa using unchanged
        have previousAt : ParentEdge parents.deref previous node := by
          simpa [ParentEdge, cast_usize] using lookup_vec_u32 previousRead
        have nodeAssigned : AssignedParent parents node :=
          ⟨previous, previousAt, same ▸ candidateKnown⟩
        exact ⟨by omega, table, advancedTo.symm ▸ frontier nodeAssigned (fun _ h => h)⟩
    · simp at step

private theorem block_assign_all
    {nodes order input output : alloc.vec.Vec Std.U32}
    {preds : alloc.vec.Vec (alloc.vec.Vec Std.U32)}
    (inputs : BlockSolverRows nodes order preds) (initial : ParentTable order input)
    (run : opt.cfg.build_graph_loop4 preds nodes order input true = ok output) :
    ParentTable order output ∧ ∀ node ∈ nodes.val, AssignedParent output node := by
  let complete (parents : alloc.vec.Vec Std.U32) := ∀ node ∈ nodes.val, AssignedParent parents node
  unfold opt.cfg.build_graph_loop4 at run
  refine Extracted.loop_partial _
    (fun (parents, dirty) => ParentTable order parents ∧ (dirty = false → complete parents))
    (fun parents => ParentTable order parents ∧ complete parents)
    ?_ _ ⟨initial, fun contradiction => Bool.noConfusion contradiction⟩ _ run
  rintro ⟨parents, dirty⟩ ⟨table, doneWhenClean⟩
  constructor
  · intro answer done
    simp only [opt.cfg.build_graph_loop4.body] at done
    cases dirty
    · simp only [Bool.false_eq_true, ite_false] at done
      cases ControlFlow.done.inj (Result.ok_injective done)
      exact ⟨table, doneWhenClean rfl⟩
    · simp only [ite_true, bind_eq_ok] at done
      obtain ⟨⟨_, _⟩, _, impossible⟩ := done
      simp at impossible
  · rintro ⟨next, dirty'⟩ step
    simp only [opt.cfg.build_graph_loop4.body] at step
    cases dirty
    · simp at step
    · simp only [ite_true, bind_eq_ok] at step
      obtain ⟨⟨_, _⟩, swept, step⟩ := step
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective step))
      obtain ⟨nextTable, assigned⟩ := block_assign_sweep inputs table swept
      exact ⟨nextTable, fun _ => assigned⟩

/-- Every reachable block has an assigned parent after the production solver finishes. -/
theorem production_block_assigned_parents
    {count : Std.Usize} {nodes order initial output : alloc.vec.Vec Std.U32}
    {preds : alloc.vec.Vec (alloc.vec.Vec Std.U32)} {previous : Std.U32}
    {put : Std.U32 → alloc.vec.Vec Std.U32}
    (inputs : BlockSolverRows nodes order preds)
    (orderSize : order.val.length = count.val) (fits : count.val ≤ opt.cfg.NONE.val)
    (allocated : alloc.vec.Vec.resize core.clone.CloneU32 (alloc.vec.Vec.new Std.U32)
      count opt.cfg.NONE = ok initial)
    (rootSlot : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
      initial 0#usize = ok (previous, put))
    (run : opt.cfg.build_graph_loop4 preds nodes order (put 0#u32) true = ok output) :
    (∀ {parent node}, ParentEdge output.deref parent node → parent ≠ opt.cfg.NONE →
      parent.val < count.val) ∧
    ParentEdge output.deref 0#u32 0#u32 ∧
    (∀ node ∈ nodes.val, ∃ parent, ParentEdge output.deref parent node ∧ parent ≠ opt.cfg.NONE) ∧
    (∀ {parent child}, ParentEdge output.deref parent child →
      rpoRank order.deref parent ≤ rpoRank order.deref child) ∧
    ∀ {parent child}, ParentEdge output.deref parent child → parent ≠ opt.cfg.NONE →
      (child ≠ 0#u32 → rpoRank order.deref parent < rpoRank order.deref child) ∧
      ¬ ParentAncestor output.deref opt.cfg.NONE child := by
  obtain ⟨table, assigned⟩ :=
    block_assign_all inputs (production_parent_initial orderSize fits allocated rootSlot) run
  have parentInside {parent node : Std.U32} (link : ParentEdge output.deref parent node)
      (known : parent ≠ opt.cfg.NONE) : parent.val < count.val := by
    obtain ⟨_, lookup, _⟩ := table.closed link known
    unfold ParentEdge at lookup
    rw [BeamcProofs.Ssa.deref_val] at lookup
    simpa only [table.sized, orderSize] using (List.getElem?_eq_some_iff.mp lookup).1
  exact ⟨parentInside, table.root, assigned, table.rank_monotone,
    fun edge known => ⟨(table.earlier edge known).2, table.known_chain edge known⟩⟩

private theorem reverse_position {post : List Std.U32} {node : Std.U32} (member : node ∈ post) :
    ∃ rank, rank < post.length ∧ post[post.length - 1 - rank]? = some node := by
  obtain ⟨index, lookup⟩ := List.mem_iff_getElem?.mp member
  have valid := (List.getElem?_eq_some_iff.mp lookup).1
  have inverse : post.length - 1 - (post.length - 1 - index) = index := by omega
  exact ⟨post.length - 1 - index, by omega, inverse.symm ▸ lookup⟩

private theorem actual_solver_rows {count starts edges pre last}
    (run : DominatorComputation count starts edges pre last)
    (completeStarts : count.val < starts.val.length) (fits : count.val ≤ opt.cfg.NONE.val) :
    run.reverseIndices.val.length = count.val ∧
      SolverRows run.postorder run.reverseIndices run.predecessorStarts run.predecessors := by
  obtain ⟨initial, allocated, numbered⟩ := run.ranked
  have spec := alloc.vec.Vec.resize_spec core.clone.CloneU32 (alloc.vec.Vec.new Std.U32)
    count opt.cfg.NONE rfl
  rw [allocated] at spec
  have tableLength : run.reverseIndices.val.length = count.val := by
    rw [(production_reverse_indices run.postorder_nodup numbered).1,
      (WP.spec_ok initial).mp spec, List.resize_length]
  have sentinel : opt.cfg.NONE.val = 2 ^ 32 - 1 := by
    unfold opt.cfg.NONE core.num.U32.MAX
    rfl
  have tableRank {rank : Nat} (inside : rank < run.postorder.val.length) {node : Std.U32}
      (recorded : run.postorder.val[run.postorder.val.length - 1 - rank]? = some node) :
      ∃ code : Std.U32, run.reverseIndices.val[node.val]? = some code ∧
        code.val = rank ∧ code ≠ opt.cfg.NONE := by
    have under := inside.trans_le ((run.postorder_size run.postorder_nodup).trans fits)
    have numeric := run.production_rpo_rank rank inside node recorded
    rw [Nat.mod_eq_of_lt (by omega)] at numeric
    cases entry : run.reverseIndices.val[node.val]? with
    | none => simp [entry] at numeric
    | some code =>
      rw [entry, Option.map_some] at numeric
      refine ⟨code, rfl, Option.some.inj numeric, ?_⟩
      intro impossible
      rw [impossible] at numeric
      simp at numeric
      omega
  have exactRank (rank : Nat) (inside : rank < run.postorder.val.length) (node : Std.U32)
      (recorded : run.postorder.val[run.postorder.val.length - 1 - rank]? = some node) :
      rpoRank run.reverseIndices.deref node = rank := by
    obtain ⟨_, codeAt, precise, _⟩ := tableRank inside recorded
    simpa [rpoRank, codeAt] using precise
  have root := run.postorder_reachability.2.1
  have rootPresent := List.mem_of_getLast? root
  have rootRank := exactRank 0 (List.length_pos_of_mem rootPresent) 0#u32
    (by simpa only [Nat.sub_zero, ← List.getLast?_eq_getElem?] using root)
  refine ⟨tableLength, rootRank, exactRank, ?_, ?_⟩
  · intro node member
    obtain ⟨rank, inside, atRank⟩ := reverse_position member
    rwa [exactRank rank inside node atRank]
  · intro node member notRoot
    obtain ⟨rank, inside, atRank⟩ := reverse_position member
    obtain ⟨code, codeAt, codeExact, codeKnown⟩ := tableRank inside atRank
    obtain ⟨pred, earlierCode, edge, atPred, earlier⟩ := run.earlier_predecessor fits codeAt codeKnown notRoot
    have known := (run.numbered_iff_postorder run.postorder_nodup fits atPred).mp (by
      intro same
      rw [same, codeExact] at earlier
      have bound := inside.trans_le ((run.postorder_size run.postorder_nodup).trans fits)
      omega)
    have nodeIn : node.val < count.val := by
      simpa only [tableLength] using (List.getElem?_eq_some_iff.mp codeAt).1
    obtain ⟨first, stop, atFirst, atStop, recorded⟩ := run.predecessor_row completeStarts fits node nodeIn
    have reachable := (run.postorder_reachability.2.2 pred).mp known
    obtain ⟨index, lower, upper, predAt⟩ := (recorded pred).mpr ⟨reachable, edge⟩
    refine ⟨pred, first, stop, index, known, ?_, atFirst, atStop, lower, upper, predAt⟩
    simpa [rpoRank, atPred, codeAt] using earlier

private theorem DominatorComputation.actual_parent_table {count starts edges pre last}
    (run : DominatorComputation count starts edges pre last)
    (completeStarts : count.val < starts.val.length) (fits : count.val ≤ opt.cfg.NONE.val) :
    ParentTable run.reverseIndices run.parents ∧
      ∀ node ∈ run.postorder.val, AssignedParent run.parents node := by
  obtain ⟨orderSize, inputs⟩ := actual_solver_rows run completeStarts fits
  obtain ⟨_, _, _, allocated, rootSlot, solved⟩ := run.solved
  have prepared := production_parent_initial orderSize fits allocated rootSlot
  exact production_assign_all inputs prepared solved

/-- The actual fixed point assigns every node visited by production DFS.
An assigned non-entry parent has smaller RPO rank and itself has a parent. -/
theorem DominatorComputation.assigned_parents {count starts edges pre last}
    (run : DominatorComputation count starts edges pre last)
    (completeStarts : count.val < starts.val.length) (fits : count.val ≤ opt.cfg.NONE.val) :
    ParentEdge run.parents.deref 0#u32 0#u32 ∧
    (∀ node ∈ run.postorder.val, ∃ parent,
      ParentEdge run.parents.deref parent node ∧ parent ≠ opt.cfg.NONE) ∧
    (∀ {parent child}, ParentEdge run.parents.deref parent child →
      rpoRank run.reverseIndices.deref parent ≤ rpoRank run.reverseIndices.deref child) ∧
    ∀ {parent child}, ParentEdge run.parents.deref parent child → parent ≠ opt.cfg.NONE →
      (child ≠ 0#u32 → rpoRank run.reverseIndices.deref parent < rpoRank run.reverseIndices.deref child) ∧
      (¬ParentAncestor run.parents.deref opt.cfg.NONE child) := by
  obtain ⟨final, assigned⟩ := run.actual_parent_table completeStarts fits
  exact ⟨final.root, assigned, final.rank_monotone,
    fun edge known => ⟨(final.earlier edge known).2, final.known_chain edge known⟩⟩

/-- A genuine parent of a segment is itself indexed by the graph. -/
theorem DominatorComputation.parent_in_graph {count starts edges pre last}
    (run : DominatorComputation count starts edges pre last)
    (completeStarts : count.val < starts.val.length) (fits : count.val ≤ opt.cfg.NONE.val)
    {parent child : Std.U32} (link : ParentEdge run.parents.deref parent child)
    (known : parent ≠ opt.cfg.NONE) : parent.val < count.val := by
  have table := (run.actual_parent_table completeStarts fits).1
  obtain ⟨_, parentAt, _⟩ := table.closed link known
  have length := (actual_solver_rows run completeStarts fits).1
  unfold ParentEdge at parentAt
  rw [BeamcProofs.Ssa.deref_val] at parentAt
  simpa only [table.sized, length] using (List.getElem?_eq_some_iff.mp parentAt).1

/-- The entry is at reverse postorder rank zero. -/
theorem DominatorComputation.nonentry_at_rpo {count starts edges pre last}
    (run : DominatorComputation count starts edges pre last)
    (completeStarts : count.val < starts.val.length) (fits : count.val ≤ opt.cfg.NONE.val)
    {rank : Nat} {node : Std.U32} (positive : 0 < rank) (inRange : rank < run.postorder.val.length)
    (recorded : run.postorder.val[run.postorder.val.length - 1 - rank]? = some node) :
    node ≠ 0#u32 := by
  have inputs := (actual_solver_rows run completeStarts fits).2
  have rankAt := inputs.ordered rank inRange node recorded
  intro entry
  rw [entry, inputs.rootRank] at rankAt
  omega

private theorem root_has_only_itself {parents : Slice Std.U32}
    (root : ParentEdge parents 0#u32 0#u32)
    {ancestor node : Std.U32} (path : ParentAncestor parents ancestor node) :
    node = 0#u32 → ancestor = 0#u32 := by
  induction path with
  | refl => exact id
  | tail _ edge prior =>
    intro atRoot
    rw [atRoot] at edge
    exact prior (Option.some.inj (edge.symm.trans root))

private theorem DominatorComputation.ancestor_of_reachable_predecessor {count starts edges pre last}
    (run : DominatorComputation count starts edges pre last)
    (completeStarts : count.val < starts.val.length) (fits : count.val ≤ opt.cfg.NONE.val)
    {source destination ancestor : Std.U32}
    (sourceReachable : Relation.ReflTransGen (CsrSuccessor starts edges) 0#u32 source)
    (incoming : CsrSuccessor starts edges source destination) (proper : ancestor ≠ destination)
    (ancestorPath : ParentAncestor run.parents.deref ancestor destination) :
    ParentAncestor run.parents.deref ancestor source := by
  obtain ⟨root, assigned, ranked, valid⟩ := run.assigned_parents completeStarts fits
  have notRoot : destination ≠ 0#u32 := by
    intro entry
    exact proper ((root_has_only_itself root ancestorPath entry).trans entry.symm)
  have reachable := sourceReachable.tail incoming
  have visited := (run.postorder_reachability.2.2 destination).mpr reachable
  have sourceVisited := (run.postorder_reachability.2.2 source).mpr sourceReachable
  obtain ⟨parent, parentOnSource, parentKnown⟩ := assigned source sourceVisited
  obtain ⟨rank, inPost, atRank⟩ := reverse_position visited
  have positive : 1 ≤ rank := by
    by_contra h
    have zero : rank = 0 := by omega
    rw [zero, Nat.sub_zero, ← List.getLast?_eq_getElem?, run.postorder_reachability.2.1] at atRank
    exact notRoot (Option.some.inj atRank.symm)
  have destinationIn : destination.val < count.val := by
    have mapped := run.production_rpo_rank rank inPost destination atRank
    have size := (actual_solver_rows run completeStarts fits).1
    cases codeAt : run.reverseIndices.val[destination.val]? with
    | none => simp [codeAt] at mapped
    | some code =>
      simpa only [size] using (List.getElem?_eq_some_iff.mp codeAt).1
  obtain ⟨first, stop, atFirst, atStop, row⟩ := run.predecessor_row completeStarts fits destination destinationIn
  obtain ⟨index, lower, upper, atIndex⟩ := (row source).mpr ⟨sourceReachable, incoming⟩
  have begins : ∀ firstOffset, run.predecessorStarts.val[destination.val]? = some firstOffset →
      firstOffset.val ≤ index := by
    intro firstOffset read
    obtain rfl := Option.some.inj (read.symm.trans atFirst)
    exact lower
  exact stable_dominator_covers_predecessor (run.fixed_point rank positive inPost) atRank atStop
    begins upper atIndex parentOnSource parentKnown ranked
    (fun parentKnown live => (valid parentKnown live).2) proper ancestorPath

/-- Every path from the entry to the target visits the dominator. -/
def CsrDominates (starts edges : Slice Std.U32) (dominator target : Std.U32) : Prop :=
  dominator = 0#u32 ∨
    ¬ Relation.ReflTransGen (fun source next => CsrSuccessor starts edges source next ∧ next ≠ dominator)
      0#u32 target

/-- Ancestors in the actual solved parent table dominate all source CSR paths. -/
theorem DominatorComputation.parent_dominates {count starts edges pre last}
    (run : DominatorComputation count starts edges pre last)
    (completeStarts : count.val < starts.val.length) (fits : count.val ≤ opt.cfg.NONE.val)
    {dominator target : Std.U32} (ancestor : ParentAncestor run.parents.deref dominator target) :
    CsrDominates starts edges dominator target := by
  classical
  by_cases entry : dominator = 0#u32
  · exact Or.inl entry
  · refine Or.inr (fun avoids => ?_)
    have root := (run.assigned_parents completeStarts fits).1
    have removed : ∀ {node},
        Relation.ReflTransGen (fun source next => CsrSuccessor starts edges source next ∧ next ≠ dominator)
          0#u32 node →
        Relation.ReflTransGen (CsrSuccessor starts edges) 0#u32 node ∧
          ¬ ParentAncestor run.parents.deref dominator node := by
      intro node path
      induction path with
      | refl =>
        exact ⟨.refl, fun proposed => entry (root_has_only_itself root proposed rfl)⟩
      | tail _ step before =>
        refine ⟨before.1.tail step.1, fun proposed => before.2 ?_⟩
        exact run.ancestor_of_reachable_predecessor completeStarts fits before.1 step.1
          (Ne.symm step.2) proposed
    exact (removed avoids).2 ancestor

end BeamcProofs.Opt.FullPassSound.Gvn
