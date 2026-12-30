import BeamcProofs.Opt.FullPassSound.Licm.BlockParents
import BeamcProofs.Opt.FullPassSound.Licm.ChildLoops
import BeamcProofs.Opt.FullPassSound.Gvn.ReachIndex

namespace BeamcProofs.Opt.FullPassSound.Licm

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open BeamcProofs.Ssa (add1_ok bind_eq_ok cast_usize vidx_ok)
open Gvn

private abbrev Words := alloc.vec.Vec U32

structure BlockIntervals (graph : opt.cfg.Cfg) : Prop where
  ancestry : NumberedAncestor graph.idom.deref graph.dom_pre graph.dom_last
  numbered : ∀ node ∈ graph.rpo.val, ∃ label, NumberedAt graph.dom_pre node label
  rootZero : graph.dom_pre.val[0]? = some 0#u32
  rootCovers : ∀ {node label}, NumberedAt graph.dom_pre node label →
    ∃ finish, NumberedAt graph.dom_last 0#u32 finish ∧ label.val ≤ finish.val

/-- The actual block CFG uses the shared production child walk and yields
sound ancestor intervals. -/
theorem production_block_intervals {f : ssa.SsaFunction} {graph : opt.cfg.Cfg}
    (built : opt.cfg.build f = ok graph) (nonempty : 0 < graph.succs.val.length)
    (fits : graph.succs.val.length ≤ opt.cfg.NONE.val) :
    BlockIntervals graph := by
  obtain ⟨numbering⟩ := production_block_numbering built nonempty
  obtain ⟨size, zero, counts, cursors, _, initialChildren, sizeAt, zeroAt, counted, starts,
    filledCursors, _, _, filled⟩ := numbering.indexed
  obtain ⟨_, _, _, parentAllocated, parentEntry, solved⟩ := numbering.solved
  obtain ⟨orderSize, order, unranked⟩ := block_order_ranked built nonempty fits
  obtain ⟨parentInside, _, assigned, _, parentLinks⟩ :=
    production_block_assigned_parents (count := graph.succs.len) order orderSize fits
      parentAllocated parentEntry solved
  obtain ⟨post, postAt, reversed⟩ := reversed_postorder graph.rpo
  rw [block_child_count_shared reversed] at counted
  have filled := block_child_fill_shared reversed filled
  obtain ⟨length, widths⟩ := block_child_starts starts
  have prepared (row : Nat) (inside : row < graph.succs.val.length) :
      RowWidth counts numbering.childStarts row ∧
        cursors.val[row]? = numbering.childStarts.val[row]? :=
    ⟨widths row (by simp) inside, block_child_cursors filledCursors row (by simp) inside⟩
  have zeroSpec := alloc.vec.Vec.resize_spec core.clone.CloneU32 (alloc.vec.Vec.new U32) size 0#u32 rfl
  rw [zeroAt] at zeroSpec
  have contents : zero.val = List.replicate (graph.succs.len.val + 1) 0#u32 := by
    simpa [alloc.vec.Vec.new, alloc.vec.Vec.val, alloc.vec.Vec.from, Slice.from_val, List.resize,
      add1_ok _ _ sizeAt] using (WP.spec_ok zero).mp zeroSpec
  have validParent {node parent : U32} (lookup : graph.idom.val[node.val]? = some parent)
      (known : parent ≠ opt.cfg.NONE) : parent.val < graph.succs.len.val :=
    parentInside (by simpa only [ParentEdge, BeamcProofs.Ssa.deref_val] using lookup) known
  obtain ⟨initial, _, _, _, _, _, allocated, rootSlot, made, advanced, entered, numbered⟩ :=
    numbering.numbered
  have childRows := production_child_rows contents counted length prepared filled validParent
  have childLink : ∀ {parent child first stop : U32} {slot : Nat}, parent.val < graph.succs.len.val →
      numbering.childStarts.val[parent.val]? = some first →
      numbering.childStarts.val[parent.val + 1]? = some stop →
      first.val ≤ slot → slot < stop.val → numbering.children.val[slot]? = some child →
      child.val < graph.succs.len.val ∧ (ParentAncestor graph.idom.deref parent child ∧
        rpoRank graph.rpo_index.deref parent < rpoRank graph.rpo_index.deref child) := by
    intro parent child first stop slot inGraph atFirst atStop low high stored
    obtain ⟨rank, positive, within, position, linked, known⟩ :=
      childRows.sound
        inGraph atFirst atStop low high stored
    have atRank : graph.rpo.val[rank]? = some child := by
      rw [reversed, List.getElem?_reverse within]
      exact position
    have childRank := order.ordered atRank
    have nonEntry : child ≠ 0#u32 := by
      intro root
      rw [root, order.rootRank] at childRank
      omega
    have childInside : child.val < graph.succs.len.val := by
      unfold rpoRank at childRank
      cases lookup : graph.rpo_index.val[child.val]? with
      | none =>
        rw [BeamcProofs.Ssa.deref_val, lookup, Option.getD_none, UScalar.ofNatCore_val_eq] at childRank
        omega
      | some code =>
        simpa only [orderSize, alloc.vec.Vec.len_val] using (List.getElem?_eq_some_iff.mp lookup).1
    exact ⟨childInside, Relation.ReflTransGen.tail .refl linked, (parentLinks linked known).1 nonEntry⟩
  have traversal := production_intervals_from_root (parents := graph.idom.deref)
    (order := graph.rpo_index.deref) allocated rootSlot made advanced entered numbered childLink
  refine ⟨traversal.ancestry, ?_, traversal.rootZero, traversal.rootCovers⟩
  have postSize : post.val.length = graph.rpo.val.length := by rw [postAt, List.length_reverse]
  have reverseBound := production_block_rpo_length (production_cfg_rpo built) (production_cfg_arrays built).1
  have visit (rank : Nat) : ∀ node ∈ graph.rpo.val, rpoRank graph.rpo_index.deref node = rank →
      ∃ label, NumberedAt graph.dom_pre node label := by
    induction rank using Nat.strongRecOn with
    | ind rank ih =>
      intro node member nodeRank
      by_cases root : node = 0#u32
      · subst node
        have zeroKnown : (0#u32 : U32) ≠ opt.cfg.NONE := by
          intro equal
          have numeric := congrArg UScalar.val equal
          have sentinel : opt.cfg.NONE.val = 2 ^ 32 - 1 := by unfold opt.cfg.NONE core.num.U32.MAX; rfl
          rw [sentinel, UScalar.ofNatCore_val_eq] at numeric
          omega
        exact ⟨0#u32, traversal.rootZero, zeroKnown⟩
      · obtain ⟨parent, linked, known⟩ := assigned node member
        have smaller := (parentLinks linked known).1 root
        have inside := parentInside linked known
        have parentMember : parent ∈ graph.rpo.val := by
          by_contra missing
          have sentinel := unranked parent (by simpa only [alloc.vec.Vec.len_val] using inside) missing
          have bounded := order.ranksIn node member
          omega
        have prior := ih (rpoRank graph.rpo_index.deref parent) (by omega) parent parentMember rfl
        obtain ⟨parentLabel, parentMarked⟩ := prior
        obtain ⟨position, nodeAt⟩ := List.mem_iff_getElem?.mp member
        have positionAt := order.ordered nodeAt
        have positionIsRank : position = rank := positionAt.symm.trans nodeRank
        rw [positionIsRank] at nodeAt
        have within : rank < post.val.length := by rw [postSize]; exact (List.getElem?_eq_some_iff.mp nodeAt).1
        have atPost : post.val[post.val.length - 1 - rank]? = some node := by
          rwa [reversed, List.getElem?_reverse within] at nodeAt
        obtain ⟨first, stop, atFirst, atStop, slot, low, high, recorded⟩ :=
          childRows.complete (by omega) within atPost linked known inside
        exact traversal.childNumbered parentMarked ⟨stop, atFirst, atStop, low, high, recorded⟩
  intro node member
  exact visit _ node member rfl

private theorem read_label {table : alloc.vec.Vec U32} {node : U32} {label : U32}
    (lookup : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _) table
      (UScalar.cast .Usize node) = ok label) :
    table.val[node.val]? = some label := by
  obtain ⟨inside, atSlot⟩ := vidx_ok _ _ _ lookup
  have exactIndex := List.getElem?_eq_some_iff.mpr ⟨inside, atSlot.symm⟩
  simpa only [cast_usize] using exactIndex

private theorem lookup_label {table : alloc.vec.Vec U32} {node : U32} {label : U32}
    (lookup : table.val[node.val]? = some label) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _) table
      (UScalar.cast .Usize node) = ok label := by
  obtain ⟨inside, atLabel⟩ := List.getElem?_eq_some_iff.mp lookup
  rw [alloc.vec.Vec.index_slice_index]
  simp [alloc.vec.Vec.index_usize, inside, atLabel]

private theorem order_fits {f : ssa.SsaFunction} {graph : opt.cfg.Cfg}
    (built : opt.cfg.build f = ok graph) (fits : graph.succs.val.length ≤ opt.cfg.NONE.val) :
    graph.rpo.val.length < 2 ^ 32 := by
  have bound := production_block_rpo_length (production_cfg_rpo built) (production_cfg_arrays built).1
  have sentinel : opt.cfg.NONE.val = 2 ^ 32 - 1 := by unfold opt.cfg.NONE core.num.U32.MAX; rfl
  omega

/-- The production comparison gives path dominance for reachable blocks. -/
theorem production_block_dominates_paths {f : ssa.SsaFunction} {graph : opt.cfg.Cfg}
    (built : opt.cfg.build f = ok graph) (nonempty : 0 < graph.succs.val.length)
    (fits : graph.succs.val.length ≤ opt.cfg.NONE.val)
    {dominator target : U32}
    (tested : opt.cfg.Cfg.dominates graph (UScalar.cast .Usize dominator) (UScalar.cast .Usize target) =
      ok true) : BlockDominates graph dominator target := by
  have intervals := production_block_intervals built nonempty fits
  have order := order_fits built fits
  simp only [opt.cfg.Cfg.dominates, bind_eq_ok] at tested
  obtain ⟨reachableA, reachA, tested⟩ := tested
  cases reachableA
  · simp at tested
  simp only [ite_true, bind_eq_ok] at tested
  obtain ⟨reachableB, reachB, tested⟩ := tested
  cases reachableB
  · simp at tested
  simp only [ite_true, bind_eq_ok] at tested
  obtain ⟨preA, readA, preB, readB, tested⟩ := tested
  split at tested
  · rename_i earlier
    simp only [bind_eq_ok] at tested
    obtain ⟨finish, readEnd, tested⟩ := tested
    have upper : preB ≤ finish := of_decide_eq_true (Result.ok_injective tested)
    have lower : preA ≤ preB := earlier
    have atA := read_label readA
    have atB := read_label readB
    obtain ⟨realA, markedA⟩ := intervals.numbered dominator
      ((production_rpo_reachable built order dominator).mp reachA)
    obtain ⟨realB, markedB⟩ := intervals.numbered target
      ((production_rpo_reachable built order target).mp reachB)
    have sameA := Option.some.inj (markedA.1.symm.trans atA)
    have sameB := Option.some.inj (markedB.1.symm.trans atB)
    exact production_block_parent_dominates built nonempty fits
      (intervals.ancestry dominator target preA preB finish
        ⟨atA, sameA ▸ markedA.2⟩ ⟨atB, sameB ▸ markedB.2⟩ (read_label readEnd) lower upper)
  · simp at tested

/-- The production comparison accepts the entry as dominator of every
reachable block. -/
theorem production_entry_dominates {f : ssa.SsaFunction} {graph : opt.cfg.Cfg}
    (built : opt.cfg.build f = ok graph) (nonempty : 0 < graph.succs.val.length)
    (fits : graph.succs.val.length ≤ opt.cfg.NONE.val) {target : U32}
    (reached : opt.cfg.Cfg.reachable graph (UScalar.cast .Usize target) = ok true) :
    opt.cfg.Cfg.dominates graph 0#usize (UScalar.cast .Usize target) = ok true := by
  have intervals := production_block_intervals built nonempty fits
  have order := order_fits built fits
  have visitedEntry : (0#u32 : U32) ∈ graph.rpo.val := by
    exact production_block_rpo_complete (production_cfg_rpo built) (production_cfg_arrays built).1
      (.entry nonempty)
  have reachedEntry := (production_rpo_reachable built order 0#u32).mpr visitedEntry
  have castZero : UScalar.cast .Usize (0#u32 : U32) = 0#usize := by
    apply UScalar.eq_of_val_eq
    rw [cast_usize, UScalar.ofNatCore_val_eq, UScalar.ofNatCore_val_eq]
  rw [castZero] at reachedEntry
  obtain ⟨label, found⟩ := intervals.numbered target
    ((production_rpo_reachable built order target).mp reached)
  obtain ⟨finish, rootAt, bound⟩ := intervals.rootCovers found
  have preEntry := lookup_label (node := 0#u32) intervals.rootZero
  have lastEntry := lookup_label rootAt.1
  rw [castZero] at preEntry lastEntry
  have lower : (0#u32 : U32) ≤ label := by
    rw [UScalar.le_equiv, UScalar.ofNatCore_val_eq]
    exact Nat.zero_le _
  have upper : label ≤ finish := bound
  simp only [opt.cfg.Cfg.dominates, reachedEntry, reached, preEntry, lookup_label found.1,
    bind_ok, ite_true, ite_eq_left lower, lastEntry, decide_eq_true upper]

end BeamcProofs.Opt.FullPassSound.Licm
