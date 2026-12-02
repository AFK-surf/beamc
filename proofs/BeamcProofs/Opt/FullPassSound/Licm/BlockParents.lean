import BeamcProofs.Opt.FullPassSound.Licm.BlockNumbering
import BeamcProofs.Opt.FullPassSound.Licm.RankLoops
import BeamcProofs.Opt.FullPassSound.Licm.Predecessors

namespace BeamcProofs.Opt.FullPassSound.Licm

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open BeamcProofs.Ssa (cast_usize vidx_ok)
open Gvn

private theorem ordered_pair_indices {α : Type} {left right : α} {nodes : List α}
    (ordered : [left, right].Sublist nodes) :
    ∃ i j : Nat, i < j ∧ nodes[i]? = some left ∧ nodes[j]? = some right := by
  induction nodes with
  | nil => cases ordered
  | cons node rest ih =>
    cases ordered with
    | cons _ skipped =>
      obtain ⟨i, j, before, atI, atJ⟩ := ih skipped
      exact ⟨i + 1, j + 1, by omega, atI, atJ⟩
    | cons_cons _ remaining =>
      have member : right ∈ rest := remaining.subset (by simp)
      obtain ⟨j, lookup⟩ := List.mem_iff_getElem?.mp member
      exact ⟨0, j + 1, by omega, rfl, lookup⟩

theorem block_predecessor_iff {f : ssa.SsaFunction} {graph : opt.cfg.Cfg}
    (built : opt.cfg.build f = ok graph) (fits : graph.succs.val.length ≤ opt.cfg.NONE.val)
    (source target : U32) :
    hasPredecessor graph target.val source ↔ BlockSuccessor graph.succs.deref source target := by
  have sentinel : opt.cfg.NONE.val = 2 ^ 32 - 1 := by unfold opt.cfg.NONE core.num.U32.MAX; rfl
  rw [production_predecessors built]
  unfold BlockSuccessor
  simp only [BeamcProofs.Ssa.deref_val]
  constructor
  · rintro ⟨position, inside, fromCast, row, lookup, dest, found, id⟩
    have cast : (UScalar.cast .U32 position).val = position.val := by
      rw [UScalar.cast_val_eq, UScalarTy.U32_numBits_eq, Nat.mod_eq_of_lt (by omega)]
    have sourceAt := congrArg UScalar.val fromCast
    rw [cast] at sourceAt
    exact ⟨row, sourceAt.symm ▸ lookup, UScalar.eq_of_val_eq id ▸ found⟩
  · rintro ⟨row, lookup, edge⟩
    have backCast : UScalar.cast .U32 (UScalar.cast .Usize source) = source := by
      apply UScalar.eq_of_val_eq
      rw [UScalar.cast_val_eq, UScalarTy.U32_numBits_eq, cast_usize, Nat.mod_eq_of_lt (show source.val < 2 ^ 32 from source.bv.isLt)]
    exact ⟨UScalar.cast .Usize source, by simpa only [cast_usize] using
      (List.getElem?_eq_some_iff.mp lookup).1, backCast.symm,
      row, by simpa only [cast_usize] using lookup, target, edge, rfl⟩

theorem reversed_postorder (order : alloc.vec.Vec U32) :
    ∃ post : alloc.vec.Vec U32, post.val = order.val.reverse ∧ order.val = post.val.reverse := by
  let post : alloc.vec.Vec U32 := ⟨Slice.from order.val.reverse (by
    rw [List.length_reverse]
    exact order.slice.property)⟩
  have postAt : post.val = order.val.reverse := by
    change (Slice.from _ _).val = _
    exact Slice.from_val _ _
  have reversed : order.val = post.val.reverse := by rw [postAt, List.reverse_reverse]
  exact ⟨post, postAt, reversed⟩

theorem block_order_ranked {f : ssa.SsaFunction} {graph : opt.cfg.Cfg}
    (built : opt.cfg.build f = ok graph) (nonempty : 0 < graph.succs.val.length)
    (fits : graph.succs.val.length ≤ opt.cfg.NONE.val) :
    graph.rpo_index.val.length = graph.succs.val.length ∧
      BlockSolverRows graph.rpo graph.rpo_index graph.preds ∧
      ∀ node : U32, node.val < graph.succs.val.length → node ∉ graph.rpo.val →
        rpoRank graph.rpo_index.deref node = opt.cfg.NONE.val := by
  obtain ⟨succ, ordered, _, initial, _, _, allocated, ranked⟩ := production_cfg_arrays built
  obtain ⟨post, postAt, reversed⟩ := reversed_postorder graph.rpo
  have postSize : post.val.length = graph.rpo.val.length := by rw [postAt, List.length_reverse]
  have unique : post.val.Nodup := by
    rw [postAt]
    exact List.nodup_reverse.mpr (production_block_rpo_nodup ordered)
  rw [block_rank_loop_shared reversed] at ranked
  obtain ⟨length, unwritten, readRank⟩ := production_reverse_indices unique ranked
  have spec := alloc.vec.Vec.resize_spec core.clone.CloneU32 (alloc.vec.Vec.new U32)
    graph.succs.len opt.cfg.NONE rfl
  rw [allocated] at spec
  have tableLength : graph.rpo_index.val.length = graph.succs.val.length := by
    rw [length, (WP.spec_ok initial).mp spec, List.resize_length, alloc.vec.Vec.len_val]
  have orderBound := production_block_rpo_length ordered succ
  have exactRank {rank : Nat} {node : U32} (located : graph.rpo.val[rank]? = some node) :
      rpoRank graph.rpo_index.deref node = rank := by
    have valid := (List.getElem?_eq_some_iff.mp located).1
    have inPost : rank < post.val.length := by omega
    have atPost : post.val[post.val.length - 1 - rank]? = some node := by
      rwa [reversed, List.getElem?_reverse inPost] at located
    have indexed := readRank rank (by change 0 ≤ rank; exact Nat.zero_le rank) inPost node atPost
    have sentinel : opt.cfg.NONE.val = 2 ^ 32 - 1 := by unfold opt.cfg.NONE core.num.U32.MAX; rfl
    rw [Nat.mod_eq_of_lt (by omega)] at indexed
    cases atIndex : graph.rpo_index.val[node.val]? with
    | none => simp [atIndex] at indexed
    | some code =>
      rw [atIndex, Option.map_some] at indexed
      have codeAt := Option.some.inj indexed
      have known : code ≠ opt.cfg.NONE := by
        intro invalid
        rw [invalid] at codeAt
        omega
      simpa [rpoRank, atIndex, known] using codeAt
  obtain ⟨root, discovery⟩ := production_block_rpo_discovery ordered succ
  have entry : graph.rpo.val[0]? = some 0#u32 := by
    have present := root nonempty
    cases rows : graph.rpo.val <;> simp only [rows] at present <;> exact present
  refine ⟨tableLength, ⟨exactRank entry, exactRank, ?_, ?_⟩, ?_⟩
  · intro node member
    obtain ⟨i, located⟩ := List.mem_iff_getElem?.mp member
    rw [exactRank located]
    exact (List.getElem?_eq_some_iff.mp located).1
  · intro node member nonroot
    obtain ⟨pred, edge, appears⟩ := discovery node member nonroot
    obtain ⟨i, j, before, atI, atJ⟩ := ordered_pair_indices appears
    obtain ⟨row, lookup, inRow⟩ := (block_predecessor_iff built fits pred node).mpr edge
    obtain ⟨position, located⟩ := List.mem_iff_getElem?.mp inRow
    refine ⟨pred, row, position, List.mem_of_getElem? atI, ?_, ?_, located⟩
    · rwa [exactRank atI, exactRank atJ]
    · obtain ⟨valid, rowAt⟩ := List.getElem?_eq_some_iff.mp lookup
      rw [alloc.vec.Vec.index_slice_index]
      simp [alloc.vec.Vec.index_usize, valid, rowAt]

  · intro node inside missing
    have initialContents : initial.val = List.replicate graph.succs.val.length opt.cfg.NONE := by
      simpa [alloc.vec.Vec.new, alloc.vec.Vec.val, alloc.vec.Vec.from, Slice.from_val, List.resize]
        using (WP.spec_ok initial).mp spec
    have outsidePost : node ∉ post.val := by simpa only [postAt, List.mem_reverse] using missing
    unfold rpoRank
    rw [BeamcProofs.Ssa.deref_val, unwritten node outsidePost, initialContents,
      List.getElem?_replicate, ite_eq_left inside, Option.getD_some]

/-- Every path from entry to the target visits the dominator. -/
def BlockDominates (graph : opt.cfg.Cfg) (dominator target : U32) : Prop :=
  dominator = 0#u32 ∨
    ¬ Relation.ReflTransGen
      (fun source next => BlockSuccessor graph.succs.deref source next ∧ next ≠ dominator)
      0#u32 target

private theorem root_ancestor {parents : Slice U32}
    (root : ParentEdge parents 0#u32 0#u32) {dominator target : U32}
    (path : ParentAncestor parents dominator target) :
    target = 0#u32 → dominator = 0#u32 := by
  induction path with
  | refl => exact id
  | tail _ edge previous =>
    intro entry
    rw [entry] at edge
    exact previous (Option.some.inj (edge.symm.trans root))

/-- Every genuine ancestor in the production parent table dominates in the
actual block graph, including both normal and failure edges. -/
theorem production_block_parent_dominates {f : ssa.SsaFunction} {graph : opt.cfg.Cfg}
    (built : opt.cfg.build f = ok graph) (nonempty : 0 < graph.succs.val.length)
    (fits : graph.succs.val.length ≤ opt.cfg.NONE.val)
    {dominator target : U32} (ancestry : ParentAncestor graph.idom.deref dominator target) :
    BlockDominates graph dominator target := by
  by_cases isRoot : dominator = 0#u32
  · exact .inl isRoot
  obtain ⟨numbering⟩ := production_block_numbering built nonempty
  obtain ⟨_, _, _, allocated, entryAt, solved⟩ := numbering.solved
  obtain ⟨orderSize, order, _⟩ := block_order_ranked built nonempty fits
  obtain ⟨_, root, assigned, monotone, chains⟩ :=
    production_block_assigned_parents (count := graph.succs.len) order orderSize fits allocated entryAt solved
  have fixed := production_block_dominator_fixed_point solved
  have propagate {src dest : U32} (incoming : BlockSuccessor graph.succs.deref src dest)
      (source : src ∈ graph.rpo.val) (destination : dest ∈ graph.rpo.val)
      (distinct : dominator ≠ dest) (path : ParentAncestor graph.idom.deref dominator dest) :
      ParentAncestor graph.idom.deref dominator src := by
    have notEntry : dest ≠ 0#u32 := fun entry => isRoot (root_ancestor root path entry)
    obtain ⟨rank, destAt⟩ := List.mem_iff_getElem?.mp destination
    have rankVal := order.ordered destAt
    obtain ⟨_, _, _, _, earlier, _, _⟩ := order.earlierAt dest destination notEntry
    have nonzero : 1 ≤ rank := by omega
    obtain ⟨node, parent, nodeAt, parentAt, calculated⟩ :=
      fixed rank nonzero (List.getElem?_eq_some_iff.mp destAt).1
    have same : node = dest := Option.some.inj (nodeAt.symm.trans destAt)
    subst node
    obtain ⟨row, lookup, predecessor⟩ := (block_predecessor_iff built fits src dest).mpr incoming
    obtain ⟨index, listed⟩ := List.mem_iff_getElem?.mp predecessor
    obtain ⟨rowIndex, rowAt⟩ := List.getElem?_eq_some_iff.mp lookup
    have readRow : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _) graph.preds
        (UScalar.cast .Usize dest) = ok row := by
      rw [alloc.vec.Vec.index_slice_index]
      simp [alloc.vec.Vec.index_usize, rowIndex, rowAt]
    obtain ⟨prev, sourceAt, previousKnown⟩ := assigned src source
    have parentAncestor : ParentAncestor graph.idom.deref dominator parent := by
      cases path with
      | refl => exact (distinct rfl).elim
      | tail prior edge =>
        have recorded : ParentEdge graph.idom.deref parent dest := by
          simpa only [ParentEdge, BeamcProofs.Ssa.deref_val] using parentAt
        have equal := Option.some.inj (edge.symm.trans recorded)
        exact equal ▸ prior
    obtain ⟨_, common⟩ := production_block_predecessor_ancestor readRow monotone
      (fun h known => (chains h known).2) listed sourceAt previousKnown calculated
    exact parentAncestor.trans common
  have members {node : U32} (reached : Extracted.Reaches graph.succs node.val) :
      node ∈ graph.rpo.val :=
    production_block_rpo_complete (production_cfg_rpo built) (production_cfg_arrays built).1 reached
  refine .inr (fun avoids => ?_)
  have removed {node : U32}
      (path : Relation.ReflTransGen
        (fun source next => BlockSuccessor graph.succs.deref source next ∧ next ≠ dominator)
          0#u32 node) :
      Extracted.Reaches graph.succs node.val ∧ ¬ ParentAncestor graph.idom.deref dominator node := by
    induction path with
    | refl => exact ⟨.entry nonempty, fun h => isRoot (root_ancestor root h rfl)⟩
    | tail _ step before =>
      obtain ⟨row, sourceRow, recorded⟩ := step.1
      have reached := Extracted.Reaches.next (graph := graph.succs)
        (by simpa only [BeamcProofs.Ssa.deref_val] using sourceRow) recorded before.1
      exact ⟨reached, fun h => before.2 (propagate step.1 (members before.1) (members reached) step.2.symm h)⟩
  exact (removed avoids).2 ancestry

end BeamcProofs.Opt.FullPassSound.Licm
