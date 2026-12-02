import BeamcProofs.Opt.FullPassSound.Gvn.Intervals
import BeamcProofs.Opt.FullPassSound.Gvn.ScanOrder

namespace BeamcProofs.Opt.FullPassSound.Licm

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok)

private abbrev Words := alloc.vec.Vec U32
private abbrev TreeStack := opt.util.Stack (U32 × U32)
private abbrev ReadWord := core.slice.index.SliceIndexUsizeSlice U32

/-- The block and segmented CFG builders use exactly the same extracted
stack walk to number the dominator tree. -/
theorem block_numbering_is_shared (starts children pre last : Words) (count : U32)
    (stack : TreeStack) :
    opt.cfg.build_graph_loop9 starts children pre last count stack =
      opt.cfg.dom_intervals_loop9 pre last starts children count stack := rfl

/-- The actual tables passed to the production block dominance interval walk. -/
structure BlockNumbering (graph : opt.cfg.Cfg) where
  initialInDegree : Words
  childStarts : Words
  children : Words
  solved : ∃ initialParents prior setRoot,
    alloc.vec.Vec.resize core.clone.CloneU32 (alloc.vec.Vec.new U32)
      graph.succs.len opt.cfg.NONE = ok initialParents ∧
    alloc.vec.Vec.index_mut ReadWord initialParents 0#usize = ok (prior, setRoot) ∧
    opt.cfg.build_graph_loop4 graph.preds graph.rpo graph.rpo_index (setRoot 0#u32) true =
      ok graph.idom
  indexed : ∃ length zero counts cursor childCount initialChildren,
    graph.succs.len + 1#usize = ok length ∧
    alloc.vec.Vec.resize core.clone.CloneU32 (alloc.vec.Vec.new U32) length 0#u32 = ok zero ∧
    opt.cfg.build_graph_loop5 graph.rpo 1#usize graph.idom zero = ok counts ∧
    opt.cfg.build_graph_loop6 graph.succs.len 0#usize counts = ok childStarts ∧
    opt.cfg.build_graph_loop7 graph.succs.len initialInDegree 0#usize childStarts = ok cursor ∧
    alloc.vec.Vec.index ReadWord childStarts graph.succs.len = ok childCount ∧
    alloc.vec.Vec.resize core.clone.CloneU32 (alloc.vec.Vec.new U32)
      (UScalar.cast .Usize childCount) 0#u32 = ok initialChildren ∧
    opt.cfg.build_graph_loop8 cursor graph.rpo 1#usize graph.idom initialChildren = ok children
  numbered : ∃ initial before setEntry emptyStack counter stack,
    alloc.vec.Vec.resize core.clone.CloneU32 (alloc.vec.Vec.new U32)
      graph.succs.len opt.cfg.NONE = ok initial ∧
    alloc.vec.Vec.index_mut ReadWord initial 0#usize = ok (before, setEntry) ∧
    opt.util.Stack.new (BuiltinCopy (U32 × U32)) = ok emptyStack ∧
    0#u32 + 1#u32 = ok counter ∧
    opt.util.Stack.push (BuiltinCopy (U32 × U32)) emptyStack (0#u32, 0#u32) = ok stack ∧
    opt.cfg.dom_intervals_loop9 (setEntry 0#u32) initial childStarts children counter stack =
      ok (graph.dom_pre, graph.dom_last)

theorem production_block_numbering {f : ssa.SsaFunction} {graph : opt.cfg.Cfg}
    (built : opt.cfg.build f = ok graph) (nonempty : 0 < graph.succs.val.length) :
    Nonempty (BlockNumbering graph) := by
  have rows := (Gvn.production_cfg_arrays built).1
  simp only [opt.cfg.build, rows, bind_ok] at built
  unfold opt.cfg.build_graph at built
  simp only [alloc.vec.Vec.deref_mut, lift, bind_ok] at built
  have positive : graph.succs.len > 0#usize := by simpa using nonempty
  rw [bind_eq_ok] at built
  obtain ⟨_, _, built⟩ := built
  rw [bind_eq_ok] at built
  obtain ⟨indeg, _, built⟩ := built
  rw [bind_eq_ok] at built
  obtain ⟨_, _, built⟩ := built
  rw [bind_eq_ok] at built
  obtain ⟨preds, _, built⟩ := built
  rw [bind_eq_ok] at built
  obtain ⟨post, _, built⟩ := built
  change Std.bind (opt.cfg.reverse_in_place post.slice) _ = _ at built
  rw [bind_eq_ok] at built
  obtain ⟨reversed, _, built⟩ := built
  rw [bind_eq_ok] at built
  obtain ⟨initialIndices, indicesAllocated, built⟩ := built
  change Std.bind (opt.cfg.build_graph_loop3 ⟨reversed⟩ initialIndices 0#usize) _ = _ at built
  rw [bind_eq_ok] at built
  obtain ⟨indices, ranked, built⟩ := built
  rw [bind_eq_ok] at built
  obtain ⟨initialParents, parentsAllocated, built⟩ := built
  rw [ite_eq_left positive] at built
  rw [bind_eq_ok] at built
  obtain ⟨⟨oldRoot, setRoot⟩, rootRead, built⟩ := built
  change Std.bind (opt.cfg.build_graph_loop4 preds ⟨reversed⟩ indices (setRoot 0#u32) true)
    _ = _ at built
  simp only [bind_eq_ok] at built
  obtain ⟨parents, solved, length, checked, emptyChildren, startZero, counts, childCounts,
    starts, accumulated, cursor, filled, childCount, total, initialChildren, childrenAllocated,
    children, childList, initial, preAllocated, built⟩ := built
  rw [ite_eq_left positive] at built
  simp only [bind_eq_ok] at built
  obtain ⟨emptyStack, created, ⟨oldEntry, setEntry⟩, entryRead, built⟩ := built
  change Std.bind (0#u32 + 1#u32) _ = _ at built
  simp only [bind_eq_ok] at built
  obtain ⟨counter, started, stack, stacked, ⟨pre, last⟩, numbered, result⟩ := built
  let emitted : opt.cfg.Cfg :=
    ⟨graph.succs, preds, ⟨reversed⟩, indices, parents, pre, last⟩
  have output : emitted = graph := Result.ok_injective result
  have certificate : BlockNumbering emitted :=
    ⟨indeg, starts, children, ⟨initialParents, oldRoot, setRoot, parentsAllocated, rootRead, solved⟩,
    ⟨length, emptyChildren, counts, cursor, childCount, initialChildren,
      checked, startZero, childCounts, accumulated, filled, total, childrenAllocated, childList⟩,
    ⟨initial, oldEntry, setEntry, emptyStack, counter, stack, preAllocated, entryRead, created, started,
      stacked, by simpa only [block_numbering_is_shared] using numbered⟩⟩
  exact ⟨output ▸ certificate⟩

end BeamcProofs.Opt.FullPassSound.Licm
