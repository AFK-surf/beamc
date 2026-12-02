import BeamcProofs.Opt.FullPassSound.Gvn.ScannedChoice
import BeamcProofs.Opt.FullPassSound.Gvn.Marking

namespace BeamcProofs.Opt.FullPassSound.Gvn

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.Opt
open Spec FullMachine FullSsa
open BeamcProofs.Ssa (add1_ok bind_eq_ok cast_usize deref_val vidx_ok)

/-- Read an uncompressed scan coordinate in a block arena. -/
private def instructionAt (blocks : alloc.vec.Vec ssa.SsaBlock) (row column : Nat) :
    Option ssa.SsaInstr :=
  (blocks.val[row]?).bind (fun block => block.instrs.val[column]?)

/-- Every scanned instruction is either unchanged or the result of one
operand substitution using the scoped alias table at its original position. -/
def ScannedOperands {program : Program} {f : ssa.SsaFunction} {base : Nat}
    (code : ReferenceFunctionCode program f base) (runtime : Runtime World)
    (blocks : alloc.vec.Vec ssa.SsaBlock) : Prop :=
  ∀ row column instruction, instructionAt blocks row column = some instruction →
    ∃ source, instructionAt f.blocks row column = some source ∧
      (instruction = source ∨ ∃ aliases, ScopedAliases code runtime aliases ∧
        opt.ir.instr_subst_uses source aliases = ok instruction)

theorem ScannedOperands.lookup {program : Program} {f : ssa.SsaFunction} {base : Nat}
    {code : ReferenceFunctionCode program f base} {runtime : Runtime World}
    {blocks : alloc.vec.Vec ssa.SsaBlock} (scanned : ScannedOperands code runtime blocks)
    {row column : Nat} {block : ssa.SsaBlock} {instruction : ssa.SsaInstr}
    (atBlock : blocks.val[row]? = some block)
    (atInstruction : block.instrs.val[column]? = some instruction) :
    ∃ original source, f.blocks.val[row]? = some original ∧
      original.instrs.val[column]? = some source ∧
      (instruction = source ∨ ∃ aliases, ScopedAliases code runtime aliases ∧
        opt.ir.instr_subst_uses source aliases = ok instruction) := by
  obtain ⟨source, fromSource, rewrite⟩ := scanned row column instruction
    (by simpa only [instructionAt, atBlock, Option.bind_some] using atInstruction)
  unfold instructionAt at fromSource
  cases read : f.blocks.val[row]? with
  | none => simp [read] at fromSource
  | some original =>
    exact ⟨original, source, rfl, by simpa only [read, Option.bind_some] using fromSource, rewrite⟩

private def RecordedScanKey {program : Program} {f : ssa.SsaFunction} {base : Nat}
    (code : ReferenceFunctionCode program f base) (runtime : Runtime World) (entry : opt.gvn.Entry) : Prop :=
  Nonempty (ScannedKeySite code runtime entry.block entry.idx entry.key entry.val) ∧
    (entry.key.op ∈ [6#u8, 14#u8, 15#u8, 16#u8] →
      f.val_types.val[entry.val.val]? = some (if entry.key.op == 6#u8 then .I64 else .Term))

private theorem vec_index_to_lookup {α : Type} {values : alloc.vec.Vec α}
    {index : Std.Usize} {result : α}
    (atIndex : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) values index = ok result) :
    values.val[index.val]? = some result := by
  obtain ⟨inside, found⟩ := vidx_ok _ _ _ atIndex
  exact (List.getElem?_eq_getElem inside).trans (congrArg some found.symm)

private theorem block_instruction_width {f : ssa.SsaFunction} {block : ssa.SsaBlock}
    (present : block ∈ f.blocks.val) : block.instrs.val.length ≤ instructionCount f.blocks.val := by
  obtain ⟨before, after, layout⟩ := List.append_of_mem present
  simp only [layout, instructionCount, List.map_append, List.map_cons, List.sum_append, List.sum_cons]
  omega

private structure ScanHypotheses (f : ssa.SsaFunction) (segments : opt.cfg.SegCfg) : Prop where
  verified : ssa.verify.verify_code f = ok 0#u8
  representations : checkGvnResultRepresentations f = true
  built : opt.cfg.build_seg f = ok segments
  instructionsFit : instructionCount f.blocks.val < 2 ^ 32
  gvnEdgesFit : ∀ starts edges : alloc.vec.Vec Std.U32,
    opt.cfg.dom_intervals (UScalar.cast .Usize segments.total) starts.deref edges.deref =
      ok (segments.dom_pre, segments.dom_last) → edges.val.length < 2 ^ 32
  verifierEdgesFit : ∀ graph, ssa.verify.build_segments f = ok graph → graph.slist.val.length < 2 ^ 32

open Extracted.CoreToFullSsa (blockPc slot)

/-- At each marked location, the real reference instruction can replay a
successful evaluation from the representative already in the frame. -/
def CachedDeletionMarks {program : Program} {f : ssa.SsaFunction} {base : Nat}
    (code : ReferenceFunctionCode program f base) (runtime : Runtime World)
    (marks : alloc.vec.Vec (alloc.vec.Vec Bool)) : Prop :=
  ∀ row column, Marked marks row column →
    ∀ {process : Process World} {args : List FullVal} {callers : List Continuation} {state : State World},
      ReferenceRun code.cfg runtime program process args callers state →
      state.frame.point.pc = blockPc f base row + column →
      ∃ (body : PrimBlock) (destination representative : ssa.ValId),
        (program.blocks state.currentModule)[state.frame.point.pc]? = some (.prim body) ∧
        body.op.valueNumberable = true ∧
        body.replacements = [slot code.entry.params.val destination] ∧
        Available runtime state.currentModule state.frame.regs
          (slot code.entry.params.val representative) body.op body.args

/-- An exact extracted scan step preserves the semantic alias relation and
records the original and rewritten expression of any inserted key. -/
private theorem scoped_scan_step {program : Program} {f : ssa.SsaFunction} {base : Nat}
    {runtime : Runtime World} {segments : opt.cfg.SegCfg}
    (code : ReferenceFunctionCode program f base) (checks : ScanHypotheses f segments)
    {current blocks : alloc.vec.Vec ssa.SsaBlock}
    {capacity blockIndex instrCount instrIndex nextIndex : Std.Usize}
    {table nextTable : alloc.vec.Vec Std.U32} {entries nextEntries : alloc.vec.Vec opt.gvn.Entry}
    {aliases nextAliases : alloc.vec.Vec ssa.ValId} {removed nextRemoved : Std.U32}
    {gone nextGone : alloc.vec.Vec (alloc.vec.Vec Bool)}
    (shaped : scanShape current = scanShape f.blocks)
    (original : instructionAt current blockIndex.val instrIndex.val =
      instructionAt f.blocks blockIndex.val instrIndex.val)
    (known : ∀ entry ∈ entries.val, RecordedScanKey code runtime entry)
    (sound : ScopedAliases code runtime aliases.deref)
    (cached : CachedDeletionMarks code runtime gone)
    (step : opt.gvn.gvn_loop2_loop0.body f.id f.mod_atom f.fun_atom f.arity f.conv
      f.param_types f.ret_types f.val_types segments capacity blockIndex instrCount current
      table entries aliases removed gone instrIndex =
      ok (cont (blocks, nextTable, nextEntries, nextAliases, nextRemoved, nextGone, nextIndex))) :
    ScopedAliases code runtime nextAliases.deref ∧
      (∀ entry ∈ nextEntries.val, RecordedScanKey code runtime entry) ∧ CachedDeletionMarks code runtime nextGone := by
  obtain ⟨oldBlock, source, patched, oldAt, oldInstr, rewrite, changed, _⟩ :=
    production_gvn_scan_updates_current (f := { f with blocks := current }) step
  have sourceAt : instructionAt f.blocks blockIndex.val instrIndex.val = some source := by
    rw [← original]
    simp [instructionAt, oldAt, oldInstr]
  unfold instructionAt at sourceAt
  cases blockAt : f.blocks.val[blockIndex.val]? with
  | none => simp [blockAt] at sourceAt
  | some block =>
    rw [blockAt] at sourceAt
    change block.instrs.val[instrIndex.val]? = some source at sourceAt
    have rowValue : (UScalar.cast .U32 blockIndex).val = blockIndex.val := by
      rw [UScalar.cast_val_eq]
      exact Nat.mod_eq_of_lt ((List.getElem?_eq_some_iff.mp blockAt).1.trans
        (production_block_count_fits checks.built))
    have indexValue : (UScalar.cast .U32 instrIndex).val = instrIndex.val := by
      rw [UScalar.cast_val_eq]
      exact Nat.mod_eq_of_lt ((List.getElem?_eq_some_iff.mp sourceAt).1.trans_le
        (block_instruction_width (f := f) (List.mem_of_getElem? blockAt)) |>.trans checks.instructionsFit)
    have updatedShape : scanShape blocks = scanShape f.blocks := by
      rw [changed]
      exact (scanShape_update oldAt oldInstr rewrite).trans shaped
    let updatedBlock := { oldBlock with instrs := oldBlock.instrs.set instrIndex patched }
    have updatedRow : blocks.val[blockIndex.val]? = some updatedBlock := by
      rw [changed, alloc.vec.Vec.set_val_eq, List.getElem?_set_self (List.getElem?_eq_some_iff.mp oldAt).1]
    have updatedInstr : updatedBlock.instrs.val[instrIndex.val]? = some patched := by
      change (oldBlock.instrs.set instrIndex patched).val[instrIndex.val]? = some patched
      rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_self (List.getElem?_eq_some_iff.mp oldInstr).1]
    have records {key dst}
        (numbered : opt.gvn.key_of f.val_types.deref patched = ok (some (key, dst))) :
        RecordedScanKey code runtime
          ⟨key, dst, UScalar.cast .U32 blockIndex, UScalar.cast .U32 instrIndex⟩ :=
      ⟨⟨⟨block, source, patched, aliases.deref, by simpa only [rowValue] using blockAt,
         by simpa only [indexValue] using sourceAt, sound, rewrite, numbered⟩⟩,
       checked_scan_key_result checks.representations updatedShape updatedRow updatedInstr numbered⟩
    rcases production_scan_alias_update (f := { f with blocks := current }) step with preserved | duplicate
    · refine ⟨preserved.1.symm ▸ sound, ?_, ?_⟩
      · intro entry member
        rcases preserved.2.2 entry member with earlier | added
        · exact known entry earlier
        · obtain ⟨rowAt, indexAt, observed, instruction, readBlock, readInstr, numbered⟩ := added
          have sameBlock := Option.some.inj ((vec_index_to_lookup readBlock).symm.trans updatedRow)
          subst observed
          have sameInstr := Option.some.inj ((vec_index_to_lookup readInstr).symm.trans updatedInstr)
          subst instruction
          cases entry
          simp only at rowAt indexAt
          subst_vars
          exact records numbered
      · intro row column marked
        by_cases already : Marked gone row column
        · exact cached row column already
        · exact ((production_new_mark (f := { f with blocks := current }) step marked already).2.2
            preserved.2.1).elim
    · obtain ⟨observed, instruction, key, dst, readBlock, readInstr, numbered, entry, inserted, keyAt,
        available, written, _, _, entriesAt, _⟩ := duplicate
      have sameBlock := Option.some.inj ((vec_index_to_lookup readBlock).symm.trans updatedRow)
      subst observed
      have sameInstr := Option.some.inj ((vec_index_to_lookup readInstr).symm.trans updatedInstr)
      subst instruction
      subst key
      obtain ⟨⟨prior⟩, priorResult⟩ := known entry inserted
      obtain ⟨⟨site⟩, annotation⟩ := records numbered
      have representation := equal_key_result_representation numbered prior.numbered annotation priorResult
      have availableOriginal := scanShape_available updatedShape available
      have traceAliases := site.alias_of_match prior checks.verified checks.built checks.instructionsFit
        checks.gvnEdgesFit checks.verifierEdgesFit availableOriginal
      refine ⟨written.symm ▸ sound.set representation traceAliases, fun e member => known e (entriesAt ▸ member), ?_⟩
      intro row column marked process args callers state reached located
      by_cases already : Marked gone row column
      · exact cached row column already reached located
      · obtain ⟨rowAt, indexAt, _⟩ :=
          production_new_mark (f := { f with blocks := current }) step marked already
        have observedPc : state.frame.point.pc =
            blockPc f base (UScalar.cast .U32 blockIndex).val + (UScalar.cast .U32 instrIndex).val := by
          simpa only [rowValue, indexValue, rowAt, indexAt] using located
        obtain ⟨body, atPc, numberedBody, writes, representativeValue⟩ :=
          site.cached_match prior checks.verified checks.built checks.instructionsFit
            checks.gvnEdgesFit checks.verifierEdgesFit availableOriginal reached observedPc
        exact ⟨body, dst, entry.val, atPc, numberedBody, writes, representativeValue⟩

private theorem scoped_scan_block {program : Program} {f : ssa.SsaFunction} {base : Nat}
    {runtime : Runtime World} {segments : opt.cfg.SegCfg}
    (code : ReferenceFunctionCode program f base) (checks : ScanHypotheses f segments)
    {input output : alloc.vec.Vec ssa.SsaBlock} {capacity row count start : Std.Usize}
    {table finalTable : alloc.vec.Vec Std.U32} {entries finalEntries : alloc.vec.Vec opt.gvn.Entry}
    {aliases finalAliases : alloc.vec.Vec ssa.ValId} {removed finalRemoved : Std.U32}
    {marks finalMarks : alloc.vec.Vec (alloc.vec.Vec Bool)}
    (initialShape : scanShape input = scanShape f.blocks)
    (pending : ∀ column ≥ start.val,
      instructionAt input row.val column = instructionAt f.blocks row.val column)
    (aliasesSound : ScopedAliases code runtime aliases.deref)
    (recorded : ∀ entry ∈ entries.val, RecordedScanKey code runtime entry)
    (cached : CachedDeletionMarks code runtime marks)
    (operands : ScannedOperands code runtime input)
    (run : opt.gvn.gvn_loop2_loop0 f.id f.mod_atom f.fun_atom f.arity f.conv
      f.param_types f.ret_types input f.val_types segments capacity table entries aliases removed
      marks row count start = ok (output, finalTable, finalEntries, finalAliases, finalRemoved, finalMarks)) :
    ScopedAliases code runtime finalAliases.deref ∧
      (∀ entry ∈ finalEntries.val, RecordedScanKey code runtime entry) ∧
      CachedDeletionMarks code runtime finalMarks ∧
      scanShape output = scanShape f.blocks ∧
      (∀ other ≠ row.val, output.val[other]? = input.val[other]?) ∧
      ScannedOperands code runtime output := by
  unfold opt.gvn.gvn_loop2_loop0 at run
  refine Extracted.loop_partial _
    (fun (blocks, _, entries, aliases, _, currentMarks, index) =>
      ScopedAliases code runtime aliases.deref ∧
      (∀ entry ∈ entries.val, RecordedScanKey code runtime entry) ∧
      CachedDeletionMarks code runtime currentMarks ∧
      scanShape blocks = scanShape f.blocks ∧
      (∀ other ≠ row.val, blocks.val[other]? = input.val[other]?) ∧
      ScannedOperands code runtime blocks ∧
      ∀ column ≥ index.val, instructionAt blocks row.val column = instructionAt f.blocks row.val column)
    (fun (blocks, _, entries, aliases, _, currentMarks) =>
      ScopedAliases code runtime aliases.deref ∧
      (∀ entry ∈ entries.val, RecordedScanKey code runtime entry) ∧
      CachedDeletionMarks code runtime currentMarks ∧
      scanShape blocks = scanShape f.blocks ∧
      (∀ other ≠ row.val, blocks.val[other]? = input.val[other]?) ∧
      ScannedOperands code runtime blocks)
    ?_ _ ⟨aliasesSound, recorded, cached, initialShape, fun _ _ => rfl, operands, pending⟩ _ run
  rintro ⟨blocks, table, entries, aliases, removed, marks, index⟩
    ⟨aliasesSound, known, cached, shape, frame, operands, pending⟩
  constructor
  · intro result done
    simp only [opt.gvn.gvn_loop2_loop0.body] at done
    split at done
    · rw [bind_eq_ok] at done
      obtain ⟨⟨block, putBlock⟩, _, done⟩ := done
      change Std.bind (alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice ssa.SsaInstr)
        block.instrs index) _ = _ at done
      rw [bind_eq_ok] at done
      obtain ⟨⟨instruction, putInstruction⟩, _, done⟩ := done
      change Std.bind (opt.ir.instr_subst_uses instruction aliases.deref) _ = _ at done
      rw [bind_eq_ok] at done
      obtain ⟨rewritten, _, done⟩ := done
      change Std.bind (alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SsaBlock)
        (putBlock { block with instrs := putInstruction rewritten }) row) _ = _ at done
      rw [bind_eq_ok] at done
      obtain ⟨_, _, done⟩ := done
      rw [bind_eq_ok] at done
      obtain ⟨_, _, done⟩ := done
      rw [bind_eq_ok] at done
      obtain ⟨key, _, done⟩ := done
      cases key with
      | none => simp [bind_eq_ok] at done
      | some pair =>
        obtain ⟨key, _⟩ := pair
        change Std.bind (opt.gvn.hash key) _ = _ at done
        rw [bind_eq_ok] at done
        obtain ⟨_, _, done⟩ := done
        simp only [lift, bind_ok] at done
        rw [bind_eq_ok] at done
        obtain ⟨_, _, done⟩ := done
        rw [bind_eq_ok] at done
        obtain ⟨⟨_, _⟩, _, done⟩ := done
        change Std.bind _ _ = _ at done
        rw [bind_eq_ok] at done
        obtain ⟨⟨_, _, _, _, _⟩, _, done⟩ := done
        change Std.bind (index + 1#usize) _ = _ at done
        simp [bind_eq_ok] at done
    · cases Result.ok_injective done
      exact ⟨aliasesSound, known, cached, shape, frame, operands⟩
  · rintro ⟨next, nextTable, nextEntries, nextAliases, nextRemoved, nextMarks, cursor⟩ step
    obtain ⟨nowSound, nowKnown, nowCached⟩ :=
      scoped_scan_step code checks shape (pending index.val le_rfl) known aliasesSound cached step
    obtain ⟨block, source, rewritten, blockAt, instrAt, rewrite, changed, advances⟩ :=
      production_gvn_scan_updates_current (f := { f with blocks }) step
    have nextShape : scanShape next = scanShape f.blocks := by
      rw [changed]
      exact (scanShape_update blockAt instrAt rewrite).trans shape
    have nextRow : next.val[row.val]? = some { block with instrs := block.instrs.set index rewritten } := by
      rw [changed, alloc.vec.Vec.set_val_eq, List.getElem?_set_self (List.getElem?_eq_some_iff.mp blockAt).1]
    have sameColumn {column : Nat} (different : index.val ≠ column) :
        instructionAt next row.val column = instructionAt blocks row.val column := by
      rw [instructionAt, instructionAt, nextRow, blockAt]
      change (block.instrs.set index rewritten).val[column]? = block.instrs.val[column]?
      rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_ne different]
    refine ⟨nowSound, nowKnown, nowCached, nextShape, ?_, ?_, ?_⟩
    · intro other outside
      rw [changed, alloc.vec.Vec.set_val_eq, List.getElem?_set_ne (Ne.symm outside)]
      exact frame other outside
    · intro other column instruction read
      by_cases atRow : other = row.val
      · subst other
        by_cases atColumn : column = index.val
        · subst column
          have found : instructionAt next row.val index.val = some rewritten := by
            rw [instructionAt, nextRow]
            change (block.instrs.set index rewritten).val[index.val]? = some rewritten
            rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_self (List.getElem?_eq_some_iff.mp instrAt).1]
          cases Option.some.inj (read.symm.trans found)
          have original : instructionAt f.blocks row.val index.val = some source := by
            rw [← pending index.val le_rfl, instructionAt, blockAt]
            exact instrAt
          exact ⟨source, original, .inr ⟨aliases.deref, aliasesSound, rewrite⟩⟩
        · exact operands row.val column instruction (sameColumn (Ne.symm atColumn) ▸ read)
      · have unchanged : instructionAt next other column = instructionAt blocks other column := by
          simp only [instructionAt, changed, alloc.vec.Vec.set_val_eq, List.getElem?_set_ne (Ne.symm atRow)]
        exact operands other column instruction (unchanged ▸ read)
    · intro column notYet
      exact (sameColumn (by omega)).trans (pending column (by omega))

private theorem scoped_scan_function {program : Program} {f : ssa.SsaFunction} {base : Nat}
    {runtime : Runtime World} {segments : opt.cfg.SegCfg}
    (code : ReferenceFunctionCode program f base) (checks : ScanHypotheses f segments)
    {order : alloc.vec.Vec Std.U32} (rpo : opt.cfg.rpo f = ok order)
    {capacity : Std.Usize} {table : alloc.vec.Vec Std.U32}
    {aliases finalAliases : alloc.vec.Vec ssa.ValId} {marks finalMarks : alloc.vec.Vec (alloc.vec.Vec Bool)}
    {output : alloc.vec.Vec ssa.SsaBlock} {removed : Std.U32}
    (identity : opt.rewrite.identity_subst f.val_types.len = ok aliases)
    (noMarks : ∀ row column, ¬ Marked marks row column)
    (run : opt.gvn.gvn_loop2 f.id f.mod_atom f.fun_atom f.arity f.conv
      f.param_types f.ret_types f.blocks f.val_types order segments capacity table
      (alloc.vec.Vec.new opt.gvn.Entry) aliases 0#u32 marks 0#usize = ok (output, finalAliases, removed, finalMarks)) :
    ScopedAliases code runtime finalAliases.deref ∧ CachedDeletionMarks code runtime finalMarks ∧
      ScannedOperands code runtime output := by
  have unique := production_block_rpo_nodup rpo
  unfold opt.gvn.gvn_loop2 at run
  refine Extracted.loop_partial _
    (fun (blocks, _, entries, aliases, _, currentMarks, index) =>
      ScopedAliases code runtime aliases.deref ∧
      (∀ entry ∈ entries.val, RecordedScanKey code runtime entry) ∧
      CachedDeletionMarks code runtime currentMarks ∧
      scanShape blocks = scanShape f.blocks ∧
      ScannedOperands code runtime blocks ∧
      ∀ row ∈ order.val.drop index.val, blocks.val[row.val]? = f.blocks.val[row.val]?)
    (fun (blocks, aliases, _, marks) => ScopedAliases code runtime aliases.deref ∧
      CachedDeletionMarks code runtime marks ∧ ScannedOperands code runtime blocks)
    ?_ _ ⟨ScopedAliases.initial identity, by simp [alloc.vec.Vec.new],
      fun row column marked => (noMarks row column marked).elim, rfl,
      fun _ _ instruction read => ⟨instruction, read, .inl rfl⟩, fun _ _ => rfl⟩ _ run
  rintro ⟨blocks, table, entries, aliases, removed, marks, index⟩
    ⟨aliasesSound, known, cached, shape, operands, untouched⟩
  constructor
  · intro result done
    simp only [opt.gvn.gvn_loop2.body] at done
    split at done
    · simp [bind_eq_ok] at done
    · cases Result.ok_injective done
      exact ⟨aliasesSound, cached, operands⟩
  · intro next step
    simp only [opt.gvn.gvn_loop2.body] at step
    split at step
    · rw [bind_eq_ok] at step
      obtain ⟨row, readRow, step⟩ := step
      simp only [lift, bind_ok] at step
      rw [bind_eq_ok] at step
      obtain ⟨block, _, step⟩ := step
      rw [bind_eq_ok] at step
      obtain ⟨⟨nextBlocks, nextTable, nextEntries, nextAliases, nextRemoved, nextMarks⟩, visited, step⟩ := step
      change Std.bind (index + 1#usize) _ = _ at step
      rw [bind_eq_ok] at step
      obtain ⟨cursor, advances, step⟩ := step
      cases Result.ok_injective step
      obtain ⟨inside, selected⟩ := vidx_ok _ _ _ readRow
      have remaining : order.val.drop index.val = row :: order.val.drop (index.val + 1) := by
        rw [List.drop_eq_getElem_cons inside, ← selected]
      have first : row ∈ order.val.drop index.val := by rw [remaining]; exact List.mem_cons_self
      have initial : ∀ column ≥ (0#usize : Std.Usize).val,
          instructionAt blocks (UScalar.cast .Usize row).val column =
            instructionAt f.blocks (UScalar.cast .Usize row).val column := by
        intro column _
        unfold instructionAt
        rw [cast_usize, untouched row first]
      obtain ⟨soundAfter, tableAfter, cacheAfter, shapeAfter, frame, operandsAfter⟩ :=
        scoped_scan_block code checks shape initial aliasesSound known cached operands visited
      refine ⟨soundAfter, tableAfter, cacheAfter, shapeAfter, operandsAfter, ?_⟩
      intro other later
      rw [add1_ok _ _ advances] at later
      have remainingUnique : (row :: order.val.drop (index.val + 1)).Nodup :=
        remaining ▸ unique.sublist (List.drop_sublist index.val order.val)
      have different : other.val ≠ (UScalar.cast .Usize row).val := by
        rw [cast_usize]
        intro same
        have equal : other = row := UScalar.eq_of_val_eq same
        subst other
        exact (List.nodup_cons.mp remainingUnique).1 later
      rw [frame _ different]
      exact untouched other (by rw [remaining]; exact List.mem_cons_of_mem _ later)
    · simp at step

/-- The actual production scan and its subsequent alias resolution preserve
the reference values and representations of all checked source operands. -/
theorem GvnExecution.scan_certified {program : Program} {base : Nat} {runtime : Runtime World}
    {input optimized : ssa.SsaProgram} {fi : Std.Usize} {removed : Std.U32}
    (execution : GvnExecution input optimized fi removed)
    (code : ReferenceFunctionCode program execution.original base)
    (checked : ssa.verify.verify_code execution.original = ok 0#u8)
    (representations : checkGvnResultRepresentations execution.original = true)
    (fits : instructionCount execution.original.blocks.val < 2 ^ 32)
    (gvnEdgesFit : ∀ starts edges : alloc.vec.Vec Std.U32,
      opt.cfg.dom_intervals (UScalar.cast .Usize execution.segments.total) starts.deref edges.deref =
        ok (execution.segments.dom_pre, execution.segments.dom_last) → edges.val.length < 2 ^ 32)
    (verifierEdgesFit : ∀ graph, ssa.verify.build_segments execution.original = ok graph →
      graph.slist.val.length < 2 ^ 32) :
    ScopedAliases code runtime execution.resolved ∧ CachedDeletionMarks code runtime execution.marks ∧
      ScannedOperands code runtime execution.scanned := by
  obtain ⟨sound, cached, operands⟩ := scoped_scan_function (runtime := runtime) code
    ⟨checked, representations, execution.segmentGraph, fits, gvnEdgesFit, verifierEdgesFit⟩
    execution.blockOrder execution.initializeAliases (initial_gvn_bitmap_empty execution.initializeMarks) execution.scan
  have tableSound : ScopedAliases code runtime execution.aliases.slice := by
    intro source target found
    exact sound source target (by simpa only [deref_val, alloc.vec.Vec.val] using found)
  exact ⟨tableSound.resolve (production_apply_substitution execution.substitution).1, cached, operands⟩


/-- A bitmap deletion replays one silent original step. The representative
supplies the source write at that PC. -/
theorem CachedDeletionMarks.source_step {program : Program} {f : ssa.SsaFunction} {base : Nat}
    {code : ReferenceFunctionCode program f base} {runtime : Runtime World}
    {marks : alloc.vec.Vec (alloc.vec.Vec Bool)} (certified : CachedDeletionMarks code runtime marks)
    {row column : Nat} (marked : Marked marks row column)
    {process : Process World} {args : List FullVal} {callers : List Continuation} {state : State World}
    (run : ReferenceRun code.cfg runtime program process args callers state)
    (located : state.frame.point.pc = blockPc f base row + column) :
    ∃ destination representative : ssa.ValId,
      FullSsa.step runtime program state = .next []
        (state.advance.withRegs (restoreAlias state.frame.regs (slot code.entry.params.val destination)
          (slot code.entry.params.val representative))) := by
  obtain ⟨⟨op, operands, destinations, failure⟩, destination, representative, atPc, numbered, writes, cached⟩ :=
    certified row column marked run located
  change destinations = [slot code.entry.params.val destination] at writes
  subst destinations
  refine ⟨destination, representative, ?_⟩
  simpa only [FullSsa.step, atPc, FullSsa.exec] using
    erase_duplicate runtime state op operands (slot code.entry.params.val destination)
      (slot code.entry.params.val representative) failure numbered cached

end BeamcProofs.Opt.FullPassSound.Gvn
