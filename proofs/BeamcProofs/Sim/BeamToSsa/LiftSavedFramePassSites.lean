import BeamcProofs.Opt.Extracted.MergeBlocks
import BeamcProofs.Opt.Extracted.RemoveUnreachable
import BeamcProofs.Sim.BeamToSsa.LiftSsaExt

namespace BeamcProofs.Sim.BeamToSsa.LiftReachableFrames

open Aeneas.Std Result BeamcCore.Opt beamc_core
open BeamcProofs.Opt.Extracted
open Spec FullMachine

/-- A certified optimizer row can be used directly at the PC computed by
the extended linker, including instructions with an exceptional successor. -/
theorem linked_instruction_at {core : ssa.SsaProgram} {external : Exports} {program : LiftSsaExt.Program}
    {fn : ssa.SsaFunction} {base row offset : Nat} {entry block : ssa.SsaBlock}
    {instruction : ssa.SsaInstr} {actual : LiftSsaExt.Block}
    (linked : LiftSsaExt.program core external = some program)
    (member : fn ∈ core.functions.val) (placement : CoreToFullSsa.ModuleFunctionAt core fn base)
    (entryAt : fn.blocks.val.head? = some entry) (rowAt : fn.blocks.val[row]? = some block)
    (instructionAt : block.instrs.val[offset]? = some instruction)
    (lowered : program.lowerInstr core.atom_table.val fn base entry.params.val instruction
      (CoreToFullSsa.programLink core) = some actual) :
    program.fetch ⟨fn.mod_atom.val, CoreToFullSsa.blockPc fn base row + offset⟩ = some actual := by
  obtain ⟨placedEntry, _, foundEntry, _, _, fetch⟩ := LiftSsaExt.linked_rows_at linked member placement row block rowAt
  obtain rfl := Option.some.inj (foundEntry.symm.trans entryAt)
  obtain ⟨body, translated, fetched⟩ := fetch offset instruction instructionAt
  obtain rfl := Option.some.inj (translated.symm.trans lowered)
  exact fetched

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

/-- A concrete successful splice supplies the old and new offsets directly.
The chosen successor is the actual target of the predecessor's jump. -/
theorem merged_entry_instruction {before after : alloc.vec.Vec ssa.SsaBlock}
    {n : Usize} {preds : alloc.vec.Vec U32} {oldSlots newSlots : alloc.vec.Vec ssa.ValId}
    {predecessor successor result : ssa.SsaBlock} {target : U32} {args : alloc.vec.Vec ssa.ValId}
    {i : Nat} {instruction : ssa.SsaInstr}
    (run : opt.rewrite.merge_blocks_loop0_loop0.body n preds 0#usize before 0#u32 oldSlots true 0#usize =
      ok (.cont (after, 1#u32, newSlots, true, 1#usize)))
    (entry : before.val[0]? = some predecessor) (jump : predecessor.term = .Jump target args)
    (successorAt : before.val[target.val]? = some successor) (output : after.val[0]? = some result)
    (atInstruction : successor.instrs.val[i]? = some instruction) :
    result.instrs.val[predecessor.instrs.val.length + i]? = some instruction ∧
    predecessor.instrs.val.length + (i + 1) ≤ result.instrs.val.length := by
  obtain ⟨join, _, _, _⟩ := MergeBlocks.join_step run
  have old : join.predecessor = predecessor := Option.some.inj (join.beforePred.symm.trans entry)
  have edge := join.jump
  rw [old] at edge
  have dest := (ssa.SsaTerm.Jump.inj (jump.symm.trans edge)).1
  have index : join.b.val = target.val := join.indexVal.symm.trans (congrArg UScalar.val dest).symm
  have found := join.beforeSucc
  rw [index] at found
  have same : join.successor = successor := Option.some.inj (found.symm.trans successorAt)
  have placed : join.result = result := Option.some.inj (join.afterPred.symm.trans output)
  have moved := merged_continuation_site join (by rw [same]; exact atInstruction)
  rwa [old, placed] at moved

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

/-- Compaction retains a protected entry instruction at the same offset
in row zero, while its exceptional edge names the new handler row. -/
theorem compacted_protected_entry {before after : ssa.SsaFunction}
    (run : opt.rewrite.remove_unreachable before = ok after) (removed : after ≠ before)
    {offset : Nat} {caller handler : ssa.SsaBlock}
    {destinations args : alloc.vec.Vec ssa.ValId} {callee : ssa.FuncId} {oldHandler : U32}
    (callerAt : before.blocks.val[0]? = some caller) (handlerAt : before.blocks.val[oldHandler.val]? = some handler)
    (inRange : oldHandler < UScalar.cast .U32 before.blocks.len)
    (callAt : caller.instrs.val[offset]? = some (.CallDirect destinations callee args (some oldHandler))) :
    ∃ (handlerRow : U32) (newCaller newHandler : ssa.SsaBlock) (call : ssa.SsaInstr),
      after.blocks.val[0]? = some newCaller ∧ after.blocks.val[handlerRow.val]? = some newHandler ∧
      newCaller.instrs.val[offset]? = some call ∧ ssa.verify.instr_edge call = ok (some handlerRow) := by
  rcases RemoveUnreachable.production_layout run with same | ⟨⟨layout⟩⟩
  · exact (removed same).elim
  have nonempty := (List.getElem?_eq_some_iff.mp callerAt).1
  have graphWidth := (BeamcProofs.Opt.FullPassSound.Gvn.production_block_successors layout.graphRun).1
  have live : Reaches layout.graph 0 := .entry (by omega)
  obtain ⟨row, edge, body, pad, call, mapped, _, placed, padAt, _, atCall, failure, _⟩ :=
    compacted_protected_call_site layout callerAt live handlerAt inRange callAt
  have first : (liveIndices layout.live before.blocks.val.length)[0]? = some 0 := by
    obtain ⟨n, size⟩ : ∃ n, before.blocks.val.length = n + 1 := ⟨_, (Nat.sub_add_cancel nonempty).symm⟩
    have rangeZero : List.range (n + 1) = 0 :: List.range' 1 n := by rw [List.range_eq_range']; rfl
    simp [liveIndices, size, rangeZero, (layout.reach 0).mpr live]
  obtain ⟨zero, mappedZero, atZero⟩ := layout.indexed 0 0 first
  have same := Option.some.inj (mapped.symm.trans mappedZero)
  rw [same, atZero] at placed
  exact ⟨edge, body, pad, call, placed, padAt, atCall, failure⟩

end BeamcProofs.Sim.BeamToSsa.LiftReachableFrames
