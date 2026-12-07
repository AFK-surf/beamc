import BeamcProofs.Opt.Extracted.MergeBlocks
import BeamcProofs.Opt.Extracted.RemoveUnreachable

namespace BeamcProofs.Sim.BeamToSsa.LiftReachableFrames

open Aeneas.Std Result BeamcCore.Opt beamc_core
open BeamcProofs.Opt.Extracted

/-- A call in the spliced successor keeps its instruction and the point
immediately after it, at offsets relative to the predecessor's body.
This is the row location before the merge's value substitution. -/
theorem merged_continuation_site {before after : alloc.vec.Vec ssa.SsaBlock} {atBlock : Usize}
    {oldSlots newSlots : alloc.vec.Vec ssa.ValId} (join : MergeBlocks.Join before after atBlock oldSlots newSlots)
    {i : Nat} {call : ssa.SsaInstr} (found : join.successor.instrs.val[i]? = some call) :
    join.result.instrs.val[join.predecessor.instrs.val.length + i]? = some call ∧
    join.predecessor.instrs.val.length + (i + 1) ≤ join.result.instrs.val.length := by
  have bound := (List.getElem?_eq_some_iff.mp found).1
  rw [join.instructions]
  exact ⟨by simpa only [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left] using found,
    by simp only [List.length_append]; omega⟩

/-- A reachable protected call retains its instruction offset under
compaction, and its side exit follows the retained handler row. Both ids
come from the same production layout. -/
theorem compacted_protected_call_site {before after : ssa.SsaFunction}
    (layout : RemoveUnreachable.Layout before after) {row offset : Nat} {caller handler : ssa.SsaBlock}
    {destinations : alloc.vec.Vec ssa.ValId} {args : alloc.vec.Vec ssa.ValId}
    {callee : ssa.FuncId} {oldHandler : U32}
    (callerAt : before.blocks.val[row]? = some caller) (live : Reaches layout.graph row)
    (handlerAt : before.blocks.val[oldHandler.val]? = some handler)
    (inRange : oldHandler < UScalar.cast .U32 before.blocks.len)
    (callAt : caller.instrs.val[offset]? = some (.CallDirect destinations callee args (some oldHandler))) :
    ∃ (callRow handlerRow : U32) (newCaller newHandler : ssa.SsaBlock) (call : ssa.SsaInstr),
      layout.ids.val[row]? = some callRow ∧ layout.ids.val[oldHandler.val]? = some handlerRow ∧
      after.blocks.val[callRow.val]? = some newCaller ∧ after.blocks.val[handlerRow.val]? = some newHandler ∧
      newCaller.instrs.val.length = caller.instrs.val.length ∧ newCaller.instrs.val[offset]? = some call ∧
      ssa.verify.instr_edge call = ok (some handlerRow) ∧
      LiftEdges.RemappedInstruction layout.ids.deref (.CallDirect destinations callee args (some oldHandler)) call := by
  have liveHandler := layout.edge_reachable callerAt live inRange
    (.inl ⟨_, List.mem_of_getElem? callAt, rfl⟩)
  obtain ⟨handlerRow, newHandler, _, mappedHandler, handlerAfter, _, _, _, _⟩ := layout.retained handlerAt liveHandler
  obtain ⟨callRow, newCaller, _, mappedCaller, callerAfter, _, _, rows, _⟩ := layout.retained callerAt live
  obtain ⟨length, sites⟩ := RemoveUnreachable.remapped_instruction_rows rows
  obtain ⟨call, atOffset, relocated⟩ := sites offset _ callAt
  refine ⟨callRow, handlerRow, newCaller, newHandler, call, mappedCaller, mappedHandler, callerAfter,
    handlerAfter, length, atOffset, ?_, relocated⟩
  have edge : ssa.verify.instr_edge (.CallDirect destinations callee args (some oldHandler)) =
      ok (some oldHandler) := rfl
  rcases relocated.1 with ⟨missing, _⟩ | ⟨old, new, oldEdge, newEdge, mapped⟩
  · exact nomatch Result.ok_injective (edge.symm.trans missing)
  · have sameOld : oldHandler = old := Option.some.inj (Result.ok_injective (edge.symm.trans oldEdge))
    subst old
    have mappedHandlerDeref : layout.ids.deref.val[oldHandler.val]? = some handlerRow := by
      simpa only [BeamcProofs.Ssa.deref_val] using mappedHandler
    have sameNew : new = handlerRow := Option.some.inj (mapped.symm.trans mappedHandlerDeref)
    subst new
    exact newEdge

end BeamcProofs.Sim.BeamToSsa.LiftReachableFrames
