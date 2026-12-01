import BeamcProofs.Opt.Extracted.CoreToFullSsa
import BeamcProofs.Opt.Extracted.Gvn
import BeamcProofs.Opt.FullPassSound.Gvn

namespace BeamcProofs.Opt.FullPassSound.Gvn

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.Opt
open Spec FullMachine FullSsa
open BeamcProofs.Ssa (bind_eq_ok)

private theorem widen_id (id : ssa.ValId) :
    (UScalar.cast .U64 id).val = id.val := by simp

private theorem ordered_ids {left right : ssa.ValId} {low high : Std.U64}
    (ordered : opt.gvn.ordered left right = ok (low, high)) :
    (low.val = left.val ∧ high.val = right.val) ∨
      (low.val = right.val ∧ high.val = left.val) := by
  by_cases ascending : left ≤ right
  · have pair : (UScalar.cast .U64 left, UScalar.cast .U64 right) = (low, high) := by
      apply Result.ok_injective
      simpa [opt.gvn.ordered, ascending, lift] using ordered
    cases pair
    exact .inl ⟨widen_id left, widen_id right⟩
  · have pair : (UScalar.cast .U64 right, UScalar.cast .U64 left) = (low, high) := by
      apply Result.ok_injective
      simpa [opt.gvn.ordered, ascending, lift] using ordered
    cases pair
    exact .inr ⟨widen_id right, widen_id left⟩

private theorem ordered_same_inputs {left right left' right' : ssa.ValId} {low high : Std.U64}
    (first : opt.gvn.ordered left right = ok (low, high))
    (second : opt.gvn.ordered left' right' = ok (low, high)) :
    (left = left' ∧ right = right') ∨ (left = right' ∧ right = left') := by
  rcases ordered_ids first with ⟨l, r⟩ | ⟨r, l⟩ <;>
    rcases ordered_ids second with ⟨l', r'⟩ | ⟨r', l'⟩
  · exact .inl ⟨UScalar.eq_of_val_eq (l.symm.trans l'), UScalar.eq_of_val_eq (r.symm.trans r')⟩
  · exact .inr ⟨UScalar.eq_of_val_eq (l.symm.trans r'), UScalar.eq_of_val_eq (r.symm.trans l')⟩
  · exact .inr ⟨UScalar.eq_of_val_eq (l.symm.trans r'), UScalar.eq_of_val_eq (r.symm.trans l')⟩
  · exact .inl ⟨UScalar.eq_of_val_eq (l.symm.trans l'), UScalar.eq_of_val_eq (r.symm.trans r')⟩

private theorem add_key_operands {types : Slice ssa.ValType} {dst left right : ssa.ValId}
    {failure : Option ssa.BlockId} {key : opt.gvn.Key}
    (numbered : opt.gvn.key_of types (.Add dst left right failure) = ok (some (key, dst))) :
    opt.gvn.ordered left right = ok (key.a, key.b) := by
  simp only [opt.gvn.key_of, bind_eq_ok] at numbered
  obtain ⟨⟨low, high⟩, ordered, numbered⟩ := numbered
  change Std.bind (opt.gvn.tc types dst) _ = _ at numbered
  rw [bind_eq_ok] at numbered
  obtain ⟨ty, _, matched⟩ := numbered
  have same : ({ op := 7#u8, ty, a := low, b := high, c := 0#u64 } : opt.gvn.Key) = key :=
    congrArg Prod.fst (Option.some.inj (Result.ok_injective matched))
  subst key
  exact ordered

/-- Two additions that produce the same key in the extracted Rust pass
compute the same boxed value for any environment of their typed SSA inputs. -/
theorem production_add_key_agrees {types : Slice ssa.ValType}
    {dst dst' left right left' right' : ssa.ValId} {failure failure' : Option ssa.BlockId}
    {key : opt.gvn.Key}
    (first : opt.gvn.key_of types (.Add dst left right failure) = ok (some (key, dst)))
    (second : opt.gvn.key_of types (.Add dst' left' right' failure') = ok (some (key, dst')))
    (runtime : Runtime World) (modAtom : Nat) (process : Process World) (values : ssa.ValId → Int) :
    Prim.eval runtime modAtom process .add [.int (values left), .int (values right)] =
      Prim.eval runtime modAtom process .add [.int (values left'), .int (values right')] := by
  rcases ordered_same_inputs (add_key_operands first) (add_key_operands second) with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact (boxed_add_mul_operand_order runtime modAtom process _ _).1

/-- The boxed-add path of the production key can drop its duplicate
instruction once the live representative still holds the earlier result. -/
theorem production_erase_boxed_add {types : Slice ssa.ValType}
    {dst dst' left right left' right' : ssa.ValId} {failure failure' : Option ssa.BlockId}
    {key : opt.gvn.Key}
    (first : opt.gvn.key_of types (.Add dst left right failure) = ok (some (key, dst)))
    (second : opt.gvn.key_of types (.Add dst' left' right' failure') = ok (some (key, dst')))
    (runtime : Runtime World) (state : State World) (entry : List ssa.ValId) (exit : Option Nat)
    (values : ssa.ValId → Int)
    (leftRead : (Extracted.CoreToFullSsa.operand entry left').read state.frame.regs =
      some (.int (values left')))
    (rightRead : (Extracted.CoreToFullSsa.operand entry right').read state.frame.regs =
      some (.int (values right')))
    (cached : state.frame.regs (Extracted.CoreToFullSsa.slot entry dst) = some (.int result))
    (evaluated : Prim.eval runtime state.currentModule state.process .add
      [.int (values left), .int (values right)] = .values [.int result] state.process []) :
    let redundant := Extracted.CoreToFullSsa.slot entry dst'
    let representative := Extracted.CoreToFullSsa.slot entry dst
    execPrim runtime state ⟨.add, [Extracted.CoreToFullSsa.operand entry left',
        Extracted.CoreToFullSsa.operand entry right'], [redundant], exit⟩ =
      .next [] (state.advance.withRegs (restoreAlias state.frame.regs redundant representative)) := by
  apply erase_duplicate runtime state _ _ _ _ _ rfl
  exact ⟨⟨[.int (values left'), .int (values right')], .int result, state.process,
    by simp [leftRead, rightRead], cached,
    (production_add_key_agrees first second runtime state.currentModule state.process values).symm.trans
      evaluated⟩⟩

/-- The production availability test uses the segment following a side exit
as the definition point. A same-segment use requires the same block, and
requires strict instruction order when the definition has no side exit. -/
theorem production_instruction_availability {segments : opt.cfg.SegCfg} {f : ssa.SsaFunction}
    {defBlock defIndex useBlock useIndex : Std.U32}
    (available : segments.available f (.Instr defBlock defIndex) useBlock useIndex = ok true) :
    ∃ (block : ssa.SsaBlock) (instruction : ssa.SsaInstr) (failure : Option ssa.BlockId)
      (base offset instructionSegment definitionSegment useSegment : Std.U32),
      segments.point_seg useBlock useIndex = ok useSegment ∧
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SsaBlock)
        f.blocks (UScalar.cast .Usize defBlock) = ok block ∧
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SsaInstr)
        block.instrs (UScalar.cast .Usize defIndex) = ok instruction ∧
      opt.ir.instr_side_exit instruction = ok failure ∧
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        segments.ibase (UScalar.cast .Usize defBlock) = ok base ∧
      base + defIndex = ok offset ∧
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        segments.iseg (UScalar.cast .Usize offset) = ok instructionSegment ∧
      (if failure.isSome then instructionSegment + 1#u32 else ok instructionSegment) = ok definitionSegment ∧
      ((definitionSegment = useSegment ∧ defBlock = useBlock ∧ (failure.isSome ∨ defIndex < useIndex)) ∨
        (definitionSegment ≠ useSegment ∧ segments.dominates (UScalar.cast .Usize definitionSegment)
          (UScalar.cast .Usize useSegment) = ok true)) := by
  simp only [opt.cfg.SegCfg.available, lift, bind_ok, bind_eq_ok] at available
  obtain ⟨useSegment, used, block, blockRead, instruction, instructionRead,
    failure, sideExit, base, baseRead, offset, added, instructionSegment, segmentRead,
    definitionSegment, definitionAt, checked⟩ := available
  refine ⟨block, instruction, failure, base, offset, instructionSegment, definitionSegment, useSegment,
    used, blockRead, instructionRead, sideExit, baseRead, added, segmentRead, definitionAt, ?_⟩
  by_cases sameSegment : definitionSegment = useSegment
  · simp only [sameSegment, ite_true] at checked
    by_cases sameBlock : defBlock = useBlock
    · simp only [sameBlock, ite_true] at checked
      refine .inl ⟨sameSegment, sameBlock, ?_⟩
      by_cases side : failure.isSome
      · exact .inl side
      · change (if failure.isSome then ok true else ok (decide (defIndex < useIndex))) = ok true at checked
        rw [ite_eq_right side] at checked
        exact .inr (of_decide_eq_true (Result.ok_injective checked))
    · simp [sameBlock] at checked
  · exact .inr ⟨sameSegment, by simpa only [ite_eq_right sameSegment, lift, bind_ok] using checked⟩

/-- The extracted test checks that both segments were numbered and that
the use's preorder lies in the definition's inclusive dominance interval. -/
theorem production_segment_dominance {segments : opt.cfg.SegCfg} {definition use : Std.Usize}
    (checked : segments.dominates definition use = ok true) :
    ∃ first current last : Std.U32,
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        segments.dom_pre definition = ok first ∧
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        segments.dom_pre use = ok current ∧
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        segments.dom_last definition = ok last ∧
      first ≠ opt.cfg.NONE ∧ current ≠ opt.cfg.NONE ∧ first ≤ current ∧ current ≤ last := by
  rw [opt.cfg.SegCfg.dominates, bind_eq_ok] at checked
  obtain ⟨first, firstRead, checked⟩ := checked
  by_cases missingDefinition : first = opt.cfg.NONE
  · simp [missingDefinition] at checked
  rw [ite_eq_right missingDefinition, bind_eq_ok] at checked
  obtain ⟨current, currentRead, checked⟩ := checked
  by_cases missingUse : current = opt.cfg.NONE
  · simp [missingUse] at checked
  rw [ite_eq_right missingUse] at checked
  by_cases ordered : first ≤ current
  · rw [ite_eq_left ordered, bind_eq_ok] at checked
    obtain ⟨last, lastRead, checked⟩ := checked
    exact ⟨first, current, last, firstRead, currentRead, lastRead, missingDefinition, missingUse,
      ordered, of_decide_eq_true (Result.ok_injective checked)⟩
  · simp [ordered] at checked

/-- When the actual per-instruction Rust loop increments the deletion count,
its retained table supplies an equal key and an available representative. -/
theorem production_removal_uses_available_entry {f : ssa.SsaFunction} {segments : opt.cfg.SegCfg}
    {capacity blockIndex instrCount instrIndex nextIndex : Std.Usize}
    {table nextTable : alloc.vec.Vec Std.U32} {entries nextEntries : alloc.vec.Vec opt.gvn.Entry}
    {aliases nextAliases : alloc.vec.Vec ssa.ValId} {removed nextRemoved : Std.U32}
    {gone nextGone : alloc.vec.Vec (alloc.vec.Vec Bool)} {blocks : alloc.vec.Vec ssa.SsaBlock}
    (run : opt.gvn.gvn_loop2_loop0.body f.id f.mod_atom f.fun_atom f.arity f.conv
      f.param_types f.ret_types f.val_types segments capacity blockIndex instrCount f.blocks
      table entries aliases removed gone instrIndex =
        ok (cont (blocks, nextTable, nextEntries, nextAliases, nextRemoved, nextGone, nextIndex)))
    (deleted : nextRemoved ≠ removed) :
    ∃ (block : ssa.SsaBlock) (instruction : ssa.SsaInstr) (key : opt.gvn.Key) (dst : ssa.ValId),
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SsaBlock) blocks blockIndex =
        ok block ∧
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SsaInstr) block.instrs instrIndex =
        ok instruction ∧
      opt.gvn.key_of f.val_types.deref instruction = ok (some (key, dst)) ∧
      ∃ entry ∈ entries.val, entry.key = key ∧
        segments.available { f with blocks } (.Instr entry.block entry.idx)
          (UScalar.cast .U32 blockIndex) (UScalar.cast .U32 instrIndex) = ok true ∧
        nextAliases.val[dst.val]? = some entry.val ∧
        ∃ marks : alloc.vec.Vec Bool, nextGone.val[blockIndex.val]? = some marks ∧
          marks.val[instrIndex.val]? = some true := by
  simp only [opt.gvn.gvn_loop2_loop0.body] at run
  split at run
  · rw [bind_eq_ok] at run
    obtain ⟨⟨before, setBlock⟩, _, run⟩ := run
    change Std.bind (alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice ssa.SsaInstr)
      before.instrs instrIndex) _ = _ at run
    rw [bind_eq_ok] at run
    obtain ⟨⟨original, setInstruction⟩, _, run⟩ := run
    change Std.bind (opt.ir.instr_subst_uses original aliases.deref) _ = _ at run
    rw [bind_eq_ok] at run
    obtain ⟨rewritten, _, run⟩ := run
    let patched := setBlock { before with instrs := setInstruction rewritten }
    change Std.bind (alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SsaBlock)
      patched blockIndex) _ = _ at run
    rw [bind_eq_ok] at run
    obtain ⟨block, blockRead, run⟩ := run
    rw [bind_eq_ok] at run
    obtain ⟨instruction, instructionRead, run⟩ := run
    rw [bind_eq_ok] at run
    obtain ⟨numbered, numberedBy, run⟩ := run
    cases numbered with
    | none =>
      rw [bind_eq_ok] at run
      obtain ⟨_, _, run⟩ := run
      simp at run
      obtain ⟨_, _, _, _, same, _, _⟩ := run
      exact (deleted same.symm).elim
    | some pair =>
      obtain ⟨key, dst⟩ := pair
      change Std.bind (opt.gvn.hash key) _ = _ at run
      rw [bind_eq_ok] at run
      obtain ⟨hash, _, run⟩ := run
      simp only [lift, bind_ok] at run
      rw [bind_eq_ok] at run
      obtain ⟨mask, _, run⟩ := run
      rw [bind_eq_ok] at run
      obtain ⟨⟨slot, found⟩, probe, run⟩ := run
      cases found with
      | none =>
        change Std.bind _ _ = _ at run
        rw [bind_eq_ok] at run
        obtain ⟨⟨_, _, _, insertedCount, _⟩, inserted, run⟩ := run
        change Std.bind (instrIndex + 1#usize) _ = _ at run
        rw [bind_eq_ok] at run
        obtain ⟨_, _, run⟩ := run
        simp at run
        obtain ⟨_, _, _, _, same, _, _⟩ := run
        simp [bind_eq_ok] at inserted
        have previous : insertedCount = removed := by aesop
        exact (deleted (same.symm.trans previous)).elim
      | some representative =>
        change opt.gvn.gvn_loop2_loop0_loop0 f.id f.mod_atom f.fun_atom f.arity f.conv
          f.param_types f.ret_types patched f.val_types segments capacity table entries
          blockIndex instrIndex key _ none true = ok (slot, some representative) at probe
        obtain ⟨entry, member, represented, keyMatches, available⟩ :=
          Extracted.Gvn.probe_replacement (f := { f with blocks := patched }) probe
        change Std.bind _ _ = _ at run
        rw [bind_eq_ok] at run
        obtain ⟨⟨afterTable, afterEntries, afterAliases, afterRemoved, afterGone⟩, writes, run⟩ := run
        change Std.bind (instrIndex + 1#usize) _ = _ at run
        rw [bind_eq_ok] at run
        obtain ⟨_, _, run⟩ := run
        simp at run
        obtain ⟨rfl, _, _, rfl, _, rfl, _⟩ := run
        change Std.bind (alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice ssa.ValId)
          aliases (UScalar.cast .Usize dst)) _ = _ at writes
        rw [bind_eq_ok] at writes
        obtain ⟨⟨previous, putAlias⟩, aliasRead, writes⟩ := writes
        obtain ⟨aliasIndex, _, rfl⟩ := BeamcProofs.Opt.Escape.vidx_mut_ok _ _ previous putAlias aliasRead
        change Std.bind (alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec Bool))
          gone blockIndex) _ = _ at writes
        rw [bind_eq_ok] at writes
        obtain ⟨oldMarks, _, writes⟩ := writes
        rw [bind_eq_ok] at writes
        obtain ⟨empty, _, writes⟩ := writes
        rw [bind_eq_ok] at writes
        obtain ⟨⟨updatedAliases, rows⟩, allocated, writes⟩ := writes
        have setAlias : updatedAliases = aliases.set (UScalar.cast .Usize dst) representative := by
          cases empty <;> simp [bind_eq_ok] at allocated
          all_goals aesop
        change Std.bind (alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec Bool))
          rows blockIndex) _ = _ at writes
        rw [bind_eq_ok] at writes
        obtain ⟨⟨row, putRow⟩, rowRead, writes⟩ := writes
        obtain ⟨rowIndex, _, rfl⟩ := BeamcProofs.Opt.Escape.vidx_mut_ok _ _ row putRow rowRead
        change Std.bind (alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Bool)
          row instrIndex) _ = _ at writes
        rw [bind_eq_ok] at writes
        obtain ⟨⟨flag, putFlag⟩, flagRead, writes⟩ := writes
        obtain ⟨flagIndex, _, rfl⟩ := BeamcProofs.Opt.Escape.vidx_mut_ok _ _ flag putFlag flagRead
        change Std.bind (removed + 1#u32) _ = _ at writes
        rw [bind_eq_ok] at writes
        obtain ⟨_, _, writes⟩ := writes
        simp at writes
        obtain ⟨_, _, rfl, _, rfl⟩ := writes
        refine ⟨block, instruction, key, dst, blockRead, instructionRead, numberedBy,
          entry, member, keyMatches, available, ?_, row.set instrIndex true, ?_, ?_⟩
        · have indexVal : (UScalar.cast .Usize dst).val = dst.val := by simp
          rw [← indexVal, setAlias, alloc.vec.Vec.set_val_eq, List.getElem?_set_self aliasIndex, represented]
        · simp only [alloc.vec.Vec.set_val_eq, List.getElem?_set_self rowIndex]
        · simp only [alloc.vec.Vec.set_val_eq, List.getElem?_set_self flagIndex]
  · simp at run

private def functionParts (f : ssa.SsaFunction) :=
  (f.id, f.mod_atom, f.fun_atom, f.arity, f.conv, f.param_types, f.ret_types, f.blocks, f.val_types)

private theorem substitute_loop_frame {f : ssa.SsaFunction} {aliases : Slice ssa.ValId}
    {start : Std.Usize} {output}
    (actual : opt.rewrite.apply_subst_loop0 f aliases start = ok output) :
    ∃ blocks, output = functionParts { f with blocks } := by
  unfold opt.rewrite.apply_subst_loop0 at actual
  refine Extracted.loop_partial
    (fun (current, index) => opt.rewrite.apply_subst_loop0.body aliases current index)
    (fun (current, _) => ∃ blocks, current = { f with blocks })
    (fun parts => ∃ blocks, parts = functionParts { f with blocks })
    ?_ _ ⟨_, rfl⟩ _ actual
  rintro ⟨current, index⟩ ⟨blocks, rfl⟩
  constructor
  · intro result step
    simp only [opt.rewrite.apply_subst_loop0.body] at step
    split at step
    · simp [bind_eq_ok] at step
    · simp at step
      subst result
      exact ⟨blocks, rfl⟩
  · intro result step
    simp only [opt.rewrite.apply_subst_loop0.body] at step
    split at step
    · rw [bind_eq_ok] at step
      obtain ⟨body, _, step⟩ := step
      rw [bind_eq_ok] at step
      obtain ⟨⟨block, put⟩, _, step⟩ := step
      change Std.bind (opt.ir.term_subst_uses block.term aliases) _ = _ at step
      rw [bind_eq_ok] at step
      obtain ⟨term, _, step⟩ := step
      rw [bind_eq_ok] at step
      obtain ⟨next, _, step⟩ := step
      simp at step
      subst result
      exact ⟨_, rfl⟩
    · simp at step

/-- The compiler's use substitution updates the block bodies and leaves
all fields used for export and worker entry matching intact. -/
theorem production_substitution_preserves_function {f updated : ssa.SsaFunction}
    {aliases resolved : Slice ssa.ValId}
    (actual : opt.rewrite.apply_subst f aliases = ok (updated, resolved)) :
    ∃ blocks, updated = { f with blocks } := by
  unfold opt.rewrite.apply_subst at actual
  rw [bind_eq_ok] at actual
  obtain ⟨substitution, _, actual⟩ := actual
  rw [bind_eq_ok] at actual
  obtain ⟨parts, loop, actual⟩ := actual
  obtain ⟨blocks, same⟩ := substitute_loop_frame loop
  subst parts
  exact ⟨blocks, (congrArg Prod.fst (Result.ok_injective actual)).symm⟩

private theorem gvn_count_keeps_function (f : ssa.SsaFunction) {output}
    (actual : opt.gvn.gvn_loop0 f 0#usize 0#usize = ok output) :
    ∃ total, output =
      (f.id, f.mod_atom, f.fun_atom, f.arity, f.conv, f.param_types, f.ret_types,
        f.blocks, f.val_types, total) := by
  unfold opt.gvn.gvn_loop0 at actual
  refine Extracted.loop_partial (fun (total, index) => opt.gvn.gvn_loop0.body f total index)
    (fun _ => True) (fun parts => ∃ total, parts =
      (f.id, f.mod_atom, f.fun_atom, f.arity, f.conv, f.param_types, f.ret_types,
        f.blocks, f.val_types, total)) ?_ _ trivial _ actual
  rintro ⟨total, index⟩ _
  refine ⟨?_, fun _ _ => trivial⟩
  intro result step
  simp only [opt.gvn.gvn_loop0.body] at step
  split at step
  · simp [bind_eq_ok] at step
  · simp at step
    subst result
    exact ⟨total, rfl⟩

/-- A successful production GVN run changes the blocks at one function
index. Its ID, module, arity, ABI and value types remain those of the input. -/
theorem production_gvn_preserves_function {input optimized : ssa.SsaProgram} {fi : Std.Usize}
    {removed : Std.U32} (actual : opt.gvn.gvn input fi = ok (removed, optimized)) :
    ∃ original blocks, input.functions.val[fi.val]? = some original ∧
      optimized = { input with functions := input.functions.set fi { original with blocks } } := by
  unfold opt.gvn.gvn at actual
  rw [bind_eq_ok] at actual
  obtain ⟨⟨original, put⟩, lookup, actual⟩ := actual
  obtain ⟨inside, atFunction, rfl⟩ := BeamcProofs.Opt.Escape.vidx_mut_ok _ _ _ _ lookup
  change Std.bind (opt.cfg.rpo original) _ = _ at actual
  rw [bind_eq_ok] at actual
  obtain ⟨rpo, _, actual⟩ := actual
  change Std.bind (opt.cfg.build_seg original) _ = _ at actual
  rw [bind_eq_ok] at actual
  obtain ⟨segments, _, actual⟩ := actual
  change Std.bind (opt.gvn.gvn_loop0 original 0#usize 0#usize) _ = _ at actual
  rw [bind_eq_ok] at actual
  obtain ⟨parts, counted, actual⟩ := actual
  obtain ⟨total, sameParts⟩ := gvn_count_keeps_function original counted
  subst parts
  change Std.bind (opt.gvn.gvn_loop1 16#usize total) _ = _ at actual
  rw [bind_eq_ok] at actual
  obtain ⟨capacity, _, actual⟩ := actual
  change Std.bind (alloc.vec.Vec.resize core.clone.CloneU32
    (alloc.vec.Vec.new Std.U32) capacity 0#u32) _ = _ at actual
  rw [bind_eq_ok] at actual
  obtain ⟨table, _, actual⟩ := actual
  change Std.bind (opt.rewrite.identity_subst original.val_types.len) _ = _ at actual
  rw [bind_eq_ok] at actual
  obtain ⟨aliases, _, actual⟩ := actual
  change Std.bind (alloc.vec.Vec.resize (core.clone.CloneallocvecVec core.clone.CloneBool)
    (alloc.vec.Vec.new (alloc.vec.Vec Bool)) original.blocks.len (alloc.vec.Vec.new Bool)) _ = _ at actual
  rw [bind_eq_ok] at actual
  obtain ⟨gone, _, actual⟩ := actual
  change Std.bind (opt.gvn.gvn_loop2 original.id original.mod_atom original.fun_atom original.arity
    original.conv original.param_types original.ret_types original.blocks original.val_types
    rpo segments capacity table (alloc.vec.Vec.new _) aliases 0#u32 gone 0#usize) _ = _ at actual
  rw [bind_eq_ok] at actual
  obtain ⟨⟨substituted, aliases', count, gone'⟩, _, actual⟩ := actual
  change Std.bind (opt.gvn.gvn_loop3 substituted gone' 0#usize) _ = _ at actual
  rw [bind_eq_ok] at actual
  obtain ⟨compacted, _, actual⟩ := actual
  change Std.bind (lift aliases'.deref_mut) _ = _ at actual
  generalize aliases'.deref_mut = dereferenced at actual
  obtain ⟨slice, _⟩ := dereferenced
  simp only [lift, bind_ok] at actual
  change Std.bind (opt.rewrite.apply_subst { original with blocks := compacted } slice) _ = _ at actual
  rw [bind_eq_ok] at actual
  obtain ⟨⟨updated, resolved⟩, applied, actual⟩ := actual
  obtain ⟨blocks, sameFunction⟩ := production_substitution_preserves_function applied
  refine ⟨original, blocks, ?_, ?_⟩
  · exact (List.getElem?_eq_getElem inside).trans (congrArg some atFunction.symm)
  · have replaced : optimized = { input with functions := input.functions.set fi updated } :=
      (congrArg Prod.snd (Result.ok_injective actual)).symm
    rw [replaced, sameFunction]

private theorem translated_atoms {core : ssa.SsaProgram} {externals : Exports} {program : Program}
    (translation : Extracted.CoreToFullSsa.program core externals = some program) :
    program.atomTable = core.atom_table.val := by
  change Option.bind _ _ = some program at translation
  rw [Option.bind_eq_some_iff] at translation
  obtain ⟨_, _, translated⟩ := translation
  exact (congrArg Program.atomTable (Option.some.inj translated)).symm

/-- Run the extracted Rust GVN and translate both programs. Builtin
linkage is preserved independently of the location of surviving code. -/
theorem production_preserves_linkage {core optimized : ssa.SsaProgram} {fi : Std.Usize}
    {removed : Std.U32} {externals : Exports} {source target : Program}
    (actual : opt.gvn.gvn core fi = ok (removed, optimized))
    (before : Extracted.CoreToFullSsa.program core externals = some source)
    (after : Extracted.CoreToFullSsa.program optimized externals = some target) :
    target.atomTable = source.atomTable := by
  obtain ⟨_, rfl⟩ := Extracted.Gvn.gvn_program_frame actual
  exact (translated_atoms after).trans (translated_atoms before).symm

end BeamcProofs.Opt.FullPassSound.Gvn
