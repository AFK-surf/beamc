import BeamcProofs.Opt.Extracted.MergeBlocks
import BeamcProofs.Opt.Extracted.RemoveUnreachable
import BeamcProofs.Sim.BeamToSsa.LiftSsaExt

namespace BeamcProofs.Sim.BeamToSsa.LiftReachableFrames

open Aeneas Aeneas.Std Result BeamcCore.Opt beamc_core
open BeamcProofs.Opt.Escape (loop_success vidx_mut_ok)
open BeamcProofs.Ssa (add1_ok bind_eq_ok cast_usize sidx_ok)
open BeamcProofs.Opt.Extracted.RebaseLiterals (PrefixRel prefix_start prefix_set)
open BeamcProofs.Opt.Extracted
open Spec FullMachine

/-- A certified optimizer row can be used directly at the PC computed by
the extended linker, including instructions with an exceptional successor. -/
theorem linked_instruction_at {core : ssa.SsaProgram} {external : Exports} {program : LiftSsaExt.Program}
    {fn : ssa.SsaFunction} {base row offset : Nat} {entry block : ssa.SsaBlock}
    {instruction : ssa.SsaInstr} {actual : LiftSsaExt.Block}
    (linked : LiftSsaExt.program (funIndex := none) core external = some program)
    (member : fn ∈ core.functions.val) (placement : CoreToFullSsa.ModuleFunctionAt core fn base)
    (entryAt : fn.blocks.val.head? = some entry) (rowAt : fn.blocks.val[row]? = some block)
    (instructionAt : block.instrs.val[offset]? = some instruction)
    (lowered : program.lowerInstr (.ofProgram core) fn base entry.params.val instruction
      (CoreToFullSsa.programLink (funIndex := none) core) = some actual) :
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

/-- The verifier changes only the exceptional successor of a protected
direct call, using the same block map as the optimizer. -/
theorem set_instr_edge_call_direct {ids : Slice U32} {destinations args : alloc.vec.Vec ssa.ValId}
    {callee : ssa.FuncId} {oldHandler : U32} {output : ssa.SsaInstr}
    (run : ssa.verify.set_instr_edge (.CallDirect destinations callee args (some oldHandler)) ids = ok output) :
    ∃ handler, ids.val[oldHandler.val]? = some handler ∧
      output = .CallDirect destinations callee args (some handler) := by
  simp only [ssa.verify.set_instr_edge, lift, bind_ok] at run
  obtain ⟨handler, indexed, finished⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨inside, rfl⟩ := sidx_ok _ _ _ indexed
  exact ⟨_, by simpa only [cast_usize] using List.getElem?_eq_getElem inside,
    (Result.ok_injective finished).symm⟩

/-- Preserve the exact rewrite equation at each instruction index in the
production compaction loop. The equation retains the instruction's constructor. -/
theorem compacted_instruction_rows {ids : alloc.vec.Vec U32}
    {source output : alloc.vec.Vec ssa.SsaInstr}
    (run : opt.rewrite.remove_unreachable_loop1_loop0 ids source 0#usize = ok output) :
    output.val.length = source.val.length ∧
      ∀ (i : Nat) instr, source.val[i]? = some instr →
        ∃ updated, output.val[i]? = some updated ∧ ssa.verify.set_instr_edge instr ids.deref = ok updated := by
  let rel := fun before after => ssa.verify.set_instr_edge before ids.deref = ok after
  unfold opt.rewrite.remove_unreachable_loop1_loop0 at run
  suffices complete : PrefixRel rel source.val output.val source.val.length by
    exact ⟨complete.2.1, fun i instr read =>
      complete.2.2.2 i (List.getElem?_eq_some_iff.mp read).1 instr read⟩
  refine loop_success _
    (fun (items, i) => PrefixRel rel source.val items.val i.val)
    (fun result => PrefixRel rel source.val result.val source.val.length)
    ?_ ?_ _ _ (prefix_start _ _) run
  · rintro ⟨items, i⟩ result inv step
    simp only [opt.rewrite.remove_unreachable_loop1_loop0.body] at step
    split at step
    · obtain ⟨⟨current, put⟩, read, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨inside, atCursor, rfl⟩ := vidx_mut_ok _ _ _ _ read
      obtain ⟨updated, mapping, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨i', advance, step⟩ := (bind_eq_ok _ _ _).mp step
      have same : (items.set i updated, i') = result := by simpa using step
      subst result
      have readSome : items.val[i.val]? = some current := by
        simp [List.getElem?_eq_getElem inside, atCursor]
      rw [RemoveUnreachable.optimizer_remap_instruction] at mapping
      simpa only [alloc.vec.Vec.set_val_eq, add1_ok _ _ advance] using prefix_set inv inside readSome mapping
    · simp at step
  · rintro ⟨items, i⟩ result inv step
    simp only [opt.rewrite.remove_unreachable_loop1_loop0.body] at step
    split at step
    · simp [bind_eq_ok] at step
    · rename_i pastEnd
      have past : items.val.length ≤ i.val := by simpa using pastEnd
      have doneAt : i.val = source.val.length := by
        have := inv.1
        have := inv.2.1
        omega
      have same : items = result := by simpa using step
      subst result
      exact doneAt ▸ inv

/-- A reachable protected call retains its instruction offset, callee,
arguments, and destinations. The exceptional successor follows the retained
handler row computed by the same production layout. -/
theorem compacted_protected_call_site {before after : ssa.SsaFunction}
    (layout : RemoveUnreachable.Layout before after) {row offset : Nat} {caller handler : ssa.SsaBlock}
    {destinations args : alloc.vec.Vec ssa.ValId} {callee : ssa.FuncId} {oldHandler : U32}
    (callerAt : before.blocks.val[row]? = some caller) (live : Reaches layout.graph row)
    (handlerAt : before.blocks.val[oldHandler.val]? = some handler)
    (inRange : oldHandler < UScalar.cast .U32 before.blocks.len)
    (callAt : caller.instrs.val[offset]? = some (.CallDirect destinations callee args (some oldHandler))) :
    ∃ (callRow handlerRow : U32) (newCaller newHandler : ssa.SsaBlock),
      layout.ids.val[row]? = some callRow ∧ layout.ids.val[oldHandler.val]? = some handlerRow ∧
      after.blocks.val[callRow.val]? = some newCaller ∧ after.blocks.val[handlerRow.val]? = some newHandler ∧
      newCaller.instrs.val.length = caller.instrs.val.length ∧
      newCaller.instrs.val[offset]? = some (.CallDirect destinations callee args (some handlerRow)) ∧
      (oldHandler.val ≠ row → handlerRow.val ≠ callRow.val) := by
  have liveHandler := layout.edge_reachable callerAt live inRange
    (.inl ⟨_, List.mem_of_getElem? callAt, rfl⟩)
  obtain ⟨handlerRow, newHandler, handlerIndex, mappedHandler, handlerAfter, _, _, _, _⟩ :=
    layout.retained handlerAt liveHandler
  obtain ⟨callRow, newCaller, callIndex, mappedCaller, callerAfter, _, _, rows, _⟩ :=
    layout.retained callerAt live
  obtain ⟨length, sites⟩ := compacted_instruction_rows rows
  obtain ⟨call, atOffset, relocated⟩ := sites offset _ callAt
  obtain ⟨edge, atEdge, rfl⟩ := set_instr_edge_call_direct relocated
  have mappedHandlerDeref : layout.ids.deref.val[oldHandler.val]? = some handlerRow := by
    simpa only [BeamcProofs.Ssa.deref_val] using mappedHandler
  obtain rfl := Option.some.inj (mappedHandlerDeref.symm.trans atEdge)
  refine ⟨callRow, handlerRow, newCaller, newHandler, mappedCaller, mappedHandler, callerAfter,
    handlerAfter, length, atOffset, ?_⟩
  intro different same
  rw [same] at handlerIndex
  exact different (Option.some.inj (handlerIndex.symm.trans callIndex))

/-- A successful compaction keeps a protected entry call in row zero,
including the fast path where no blocks are removed. -/
theorem compacted_protected_entry {before after : ssa.SsaFunction}
    (run : opt.rewrite.remove_unreachable before = ok after)
    {offset : Nat} {caller handler : ssa.SsaBlock}
    {destinations args : alloc.vec.Vec ssa.ValId} {callee : ssa.FuncId} {oldHandler : U32}
    (callerAt : before.blocks.val[0]? = some caller) (handlerAt : before.blocks.val[oldHandler.val]? = some handler)
    (inRange : oldHandler < UScalar.cast .U32 before.blocks.len)
    (callAt : caller.instrs.val[offset]? = some (.CallDirect destinations callee args (some oldHandler))) :
    ∃ (handlerRow : U32) (newCaller newHandler : ssa.SsaBlock),
      after.blocks.val[0]? = some newCaller ∧ after.blocks.val[handlerRow.val]? = some newHandler ∧
      newCaller.instrs.val[offset]? = some (.CallDirect destinations callee args (some handlerRow)) ∧
      (oldHandler.val ≠ 0 → handlerRow.val ≠ 0) := by
  rcases RemoveUnreachable.production_layout run with rfl | ⟨⟨layout⟩⟩
  · exact ⟨oldHandler, caller, handler, callerAt, handlerAt, callAt, fun distinct => distinct⟩
  have nonempty := (List.getElem?_eq_some_iff.mp callerAt).1
  have graphWidth := (BeamcProofs.Opt.FullPassSound.Gvn.production_block_successors layout.graphRun).1
  have live : Reaches layout.graph 0 := .entry (by omega)
  obtain ⟨row, edge, body, pad, mapped, _, placed, padAt, _, atCall, distinct⟩ :=
    compacted_protected_call_site layout callerAt live handlerAt inRange callAt
  have first : (liveIndices layout.live before.blocks.val.length)[0]? = some 0 := by
    obtain ⟨n, size⟩ : ∃ n, before.blocks.val.length = n + 1 := ⟨_, (Nat.sub_add_cancel nonempty).symm⟩
    have rangeZero : List.range (n + 1) = 0 :: List.range' 1 n := by rw [List.range_eq_range']; rfl
    simp [liveIndices, size, rangeZero, (layout.reach 0).mpr live]
  obtain ⟨zero, mappedZero, atZero⟩ := layout.indexed 0 0 first
  have rowZero : row.val = 0 := (congrArg UScalar.val (Option.some.inj (mapped.symm.trans mappedZero))).trans atZero
  exact ⟨edge, body, pad, rowZero ▸ placed, padAt, atCall, fun different => rowZero ▸ distinct different⟩

end BeamcProofs.Sim.BeamToSsa.LiftReachableFrames
