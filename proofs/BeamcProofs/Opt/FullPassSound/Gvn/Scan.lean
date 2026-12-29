import BeamcProofs.Opt.FullPassSound.Gvn.ScanOrder
import BeamcProofs.Opt.FullPassSound.Gvn.SubstitutionLayout
import BeamcProofs.Opt.FullPassSound.Gvn.Compaction

namespace BeamcProofs.Opt.FullPassSound.Gvn

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.Opt
open BeamcProofs.Ssa (add1_ok bind_eq_ok)
open BeamcProofs.Opt.Escape (vidx_mut_ok)

/-- An iteration of the extracted GVN scan changes at most the current
instruction's operands. It keeps the original CFG locations until the
separate bitmap compaction phase. -/
theorem production_gvn_scan_updates_current {f : ssa.SsaFunction} {segments : opt.cfg.SegCfg}
    {capacity blockIndex instrCount instrIndex nextIndex : Std.Usize}
    {table nextTable : alloc.vec.Vec Std.U32} {entries nextEntries : alloc.vec.Vec opt.gvn.Entry}
    {aliases nextAliases : alloc.vec.Vec ssa.ValId} {removed nextRemoved : Std.U32}
    {gone nextGone : alloc.vec.Vec (alloc.vec.Vec Bool)} {blocks : alloc.vec.Vec ssa.SsaBlock}
    (run : opt.gvn.gvn_loop2_loop0.body f.id f.mod_atom f.fun_atom f.arity f.conv
      f.param_types f.ret_types f.val_types segments capacity blockIndex instrCount f.blocks
      table entries aliases removed gone instrIndex =
        ok (.cont (blocks, nextTable, nextEntries, nextAliases, nextRemoved, nextGone, nextIndex))) :
    ∃ (block : ssa.SsaBlock) (instruction rewritten : ssa.SsaInstr),
      f.blocks.val[blockIndex.val]? = some block ∧
      block.instrs.val[instrIndex.val]? = some instruction ∧
      opt.ir.instr_subst_uses instruction aliases.deref = ok rewritten ∧
      blocks = f.blocks.set blockIndex
        { block with instrs := block.instrs.set instrIndex rewritten } ∧
      nextIndex.val = instrIndex.val + 1 := by
  simp only [opt.gvn.gvn_loop2_loop0.body] at run
  split at run
  · rw [bind_eq_ok] at run
    obtain ⟨⟨before, putBlock⟩, readBlock, run⟩ := run
    obtain ⟨blockInBounds, blockAt, rfl⟩ := vidx_mut_ok _ _ _ _ readBlock
    change Std.bind (alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice ssa.SsaInstr)
      before.instrs instrIndex) _ = _ at run
    rw [bind_eq_ok] at run
    obtain ⟨⟨instruction, putInstruction⟩, readInstruction, run⟩ := run
    obtain ⟨instrInBounds, instrAt, rfl⟩ := vidx_mut_ok _ _ _ _ readInstruction
    change Std.bind (opt.ir.instr_subst_uses instruction aliases.deref) _ = _ at run
    rw [bind_eq_ok] at run
    obtain ⟨rewritten, rewrite, run⟩ := run
    let updated := f.blocks.set blockIndex { before with instrs := before.instrs.set instrIndex rewritten }
    change Std.bind (alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SsaBlock)
      updated blockIndex) _ = _ at run
    rw [bind_eq_ok] at run
    obtain ⟨_, _, run⟩ := run
    rw [bind_eq_ok] at run
    obtain ⟨_, _, run⟩ := run
    rw [bind_eq_ok] at run
    obtain ⟨key, _, run⟩ := run
    refine ⟨before, instruction, rewritten,
      (List.getElem?_eq_getElem blockInBounds).trans (congrArg some blockAt.symm),
      (List.getElem?_eq_getElem instrInBounds).trans (congrArg some instrAt.symm),
      rewrite, ?_⟩
    let Finished := alloc.vec.Vec ssa.SsaBlock × alloc.vec.Vec Std.U32 × alloc.vec.Vec opt.gvn.Entry ×
      alloc.vec.Vec ssa.ValId × Std.U32 × alloc.vec.Vec (alloc.vec.Vec Bool)
    have result_frame {position : Std.Usize} {t e s c g}
        (step : instrIndex + 1#usize = ok position)
        (result : ok (cont (updated, t, e, s, c, g, position) : ControlFlow _ Finished) =
          ok (.cont (blocks, nextTable, nextEntries, nextAliases, nextRemoved, nextGone, nextIndex))) :
        blocks = updated ∧ nextIndex.val = instrIndex.val + 1 := by
      simp at result
      obtain ⟨sameBlocks, _, _, _, _, _, samePosition⟩ := result
      exact ⟨sameBlocks.symm, samePosition ▸ add1_ok _ _ step⟩
    cases key with
    | none =>
      change Std.bind (instrIndex + 1#usize) _ = _ at run
      rw [bind_eq_ok] at run
      obtain ⟨_, step, result⟩ := run
      exact result_frame step result
    | some pair =>
      obtain ⟨key, destination⟩ := pair
      change Std.bind (opt.gvn.hash key) _ = _ at run
      rw [bind_eq_ok] at run
      obtain ⟨hash, _, run⟩ := run
      simp only [lift, bind_ok] at run
      rw [bind_eq_ok] at run
      obtain ⟨mask, _, run⟩ := run
      rw [bind_eq_ok] at run
      obtain ⟨⟨slot, selected⟩, _, run⟩ := run
      change Std.bind _ _ = _ at run
      rw [bind_eq_ok] at run
      obtain ⟨⟨_, _, _, _, _⟩, _, run⟩ := run
      change Std.bind (instrIndex + 1#usize) _ = _ at run
      rw [bind_eq_ok] at run
      obtain ⟨_, step, result⟩ := run
      exact result_frame step result
  · simp at run

/-- The reference linker uses each closure's identity and capture count;
operand substitutions leave both fields intact. -/
def closureCapture : ssa.SsaInstr → Option (Nat × Nat)
  | .MakeFun _ identity captures => some (identity.val, captures.val.length)
  | _ => none

theorem closureCapture_substitution {source target : ssa.SsaInstr} {aliases : Slice ssa.ValId}
    (run : opt.ir.instr_subst_uses source aliases = ok target) :
    closureCapture target = closureCapture source := by
  cases source <;>
    simp only [opt.ir.instr_subst_uses, lift, alloc.vec.Vec.deref_mut, bind_ok, bind_eq_ok] at run
  case' RecvWait timeout destination => cases timeout <;> simp only [bind_eq_ok] at run
  all_goals
    repeat' first
      | obtain ⟨_, changed, run⟩ := run
      | change Std.bind (opt.ir.r_all _ aliases) _ = _ at run
        rw [bind_eq_ok] at run
    cases Result.ok_injective run
  all_goals try rfl
  case MakeFun.refl _ _ _ _ =>
    simp only [closureCapture, alloc.vec.Vec.val]
    rw [production_operand_list_replacement (by assumption), List.length_map]

private def instructionShape (instruction : ssa.SsaInstr) :=
  (opt.ir.instr_side_exit instruction, opt.ir.instr_defs instruction (alloc.vec.Vec.new ssa.ValId),
    (keyOperands instruction).map Prod.fst, closureCapture instruction)

private def blockShape (block : ssa.SsaBlock) :=
  (block.id, block.params, block.term, block.instrs.val.map instructionShape)

/-- The pre-compaction control skeleton of CoreSSA. Each instruction contributes
its failure edge and definitions at its original index. -/
def scanShape (blocks : alloc.vec.Vec ssa.SsaBlock) :=
  blocks.val.map blockShape

theorem scanShape_instruction_count {before after : alloc.vec.Vec ssa.SsaBlock}
    {row : Nat} {first second : ssa.SsaBlock}
    (same : scanShape before = scanShape after)
    (atFirst : before.val[row]? = some first) (atSecond : after.val[row]? = some second) :
    first.instrs.val.length = second.instrs.val.length := by
  have atRow := congrArg (fun shape => shape[row]?) same
  simp only [scanShape, List.getElem?_map, atFirst, atSecond, Option.map_some,
    Option.some.injEq] at atRow
  have width := congrArg (fun shape => shape.2.2.2.length) atRow
  simpa only [blockShape, List.length_map] using width

/-- Updating a scanned instruction's use operands leaves the original
control and definition skeleton intact. -/
theorem scanShape_update {blocks : alloc.vec.Vec ssa.SsaBlock}
    {block : ssa.SsaBlock} {instruction rewritten : ssa.SsaInstr}
    {blockIndex instrIndex : Std.Usize} {aliases : Slice ssa.ValId}
    (blockAt : blocks.val[blockIndex.val]? = some block)
    (instrAt : block.instrs.val[instrIndex.val]? = some instruction)
    (rewrite : opt.ir.instr_subst_uses instruction aliases = ok rewritten) :
    scanShape (blocks.set blockIndex { block with instrs := block.instrs.set instrIndex rewritten }) =
      scanShape blocks := by
  obtain ⟨side, defs, op⟩ := production_operand_substitution_frame rewrite
  have rewriteShape : instructionShape rewritten = instructionShape instruction :=
    Prod.ext side (Prod.ext defs (Prod.ext op (closureCapture_substitution rewrite)))
  have instrShape : (block.instrs.set instrIndex rewritten).val.map instructionShape =
      block.instrs.val.map instructionShape := by
    rw [alloc.vec.Vec.set_val_eq, List.map_set, rewriteShape]
    obtain ⟨inside, same⟩ := List.getElem?_eq_some_iff.mp instrAt
    have mappedInside : instrIndex.val < (block.instrs.val.map instructionShape).length := by
      simpa using inside
    have atIndex : instructionShape instruction =
        (block.instrs.val.map instructionShape)[instrIndex.val] := by
      simp only [List.getElem_map, same]
    rw [atIndex, List.set_getElem_self mappedInside]
  have blockShape_eq :
      blockShape { block with instrs := block.instrs.set instrIndex rewritten } =
        blockShape block := by
    simp only [blockShape, instrShape]
  unfold scanShape
  rw [alloc.vec.Vec.set_val_eq, List.map_set, blockShape_eq]
  obtain ⟨inside, same⟩ := List.getElem?_eq_some_iff.mp blockAt
  have mappedInside : blockIndex.val < (blocks.val.map blockShape).length := by
    simpa using inside
  have atIndex : blockShape block = (blocks.val.map blockShape)[blockIndex.val] := by
    simp only [List.getElem_map, same]
  rw [atIndex, List.set_getElem_self mappedInside]

/-- The per-block production scan preserves the function's control skeleton. -/
theorem scan_block_shape {f : ssa.SsaFunction} {segments : opt.cfg.SegCfg}
    {capacity blockIndex instrCount start : Std.Usize} {table : alloc.vec.Vec Std.U32}
    {entries : alloc.vec.Vec opt.gvn.Entry} {aliases : alloc.vec.Vec ssa.ValId}
    {removed : Std.U32} {gone : alloc.vec.Vec (alloc.vec.Vec Bool)} {output}
    (run : opt.gvn.gvn_loop2_loop0 f.id f.mod_atom f.fun_atom f.arity f.conv
      f.param_types f.ret_types f.blocks f.val_types segments capacity table entries
      aliases removed gone blockIndex instrCount start = ok output) :
    scanShape output.1 = scanShape f.blocks := by
  unfold opt.gvn.gvn_loop2_loop0 at run
  refine Extracted.loop_partial _
    (fun state => scanShape state.1 = scanShape f.blocks)
    (fun result => scanShape result.1 = scanShape f.blocks) ?_ _ rfl _ run
  rintro ⟨blocks, t, e, s, c, g, position⟩ shape
  constructor
  · intro result done
    simp only [opt.gvn.gvn_loop2_loop0.body] at done
    split at done
    · rw [bind_eq_ok] at done
      obtain ⟨⟨block, putBlock⟩, _, done⟩ := done
      change Std.bind (alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice ssa.SsaInstr)
        block.instrs position) _ = _ at done
      rw [bind_eq_ok] at done
      obtain ⟨⟨instruction, putInstruction⟩, _, done⟩ := done
      change Std.bind (opt.ir.instr_subst_uses instruction s.deref) _ = _ at done
      rw [bind_eq_ok] at done
      obtain ⟨rewritten, _, done⟩ := done
      change Std.bind (alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SsaBlock)
        (putBlock { block with instrs := putInstruction rewritten }) blockIndex) _ = _ at done
      rw [bind_eq_ok] at done
      obtain ⟨_, _, done⟩ := done
      rw [bind_eq_ok] at done
      obtain ⟨_, _, done⟩ := done
      rw [bind_eq_ok] at done
      obtain ⟨key, _, done⟩ := done
      cases key with
      | none => simp [bind_eq_ok] at done
      | some pair =>
        obtain ⟨k, dst⟩ := pair
        change Std.bind (opt.gvn.hash k) _ = _ at done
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
        change Std.bind (position + 1#usize) _ = _ at done
        simp [bind_eq_ok] at done
    · cases Result.ok_injective done
      exact shape
  · rintro ⟨next, nextTable, nextEntries, nextAliases, nextRemoved, nextGone, nextIndex⟩ more
    have scan := production_gvn_scan_updates_current (f := { f with blocks }) more
    obtain ⟨block, instruction, rewritten, blockAt, instrAt, rewrite, rfl, _⟩ := scan
    exact (scanShape_update blockAt instrAt rewrite).trans shape

/-- A complete successful production scan preserves all block headers,
terminators, failure edges, and definition sites before bitmap compaction. -/
theorem production_gvn_scan_shape {f : ssa.SsaFunction} {segments : opt.cfg.SegCfg}
    {rpo : alloc.vec.Vec Std.U32} {capacity start : Std.Usize} {table : alloc.vec.Vec Std.U32}
    {entries : alloc.vec.Vec opt.gvn.Entry} {aliases : alloc.vec.Vec ssa.ValId}
    {removed : Std.U32} {gone : alloc.vec.Vec (alloc.vec.Vec Bool)} {output}
    (run : opt.gvn.gvn_loop2 f.id f.mod_atom f.fun_atom f.arity f.conv
      f.param_types f.ret_types f.blocks f.val_types rpo segments capacity table
      entries aliases removed gone start = ok output) :
    scanShape output.1 = scanShape f.blocks := by
  unfold opt.gvn.gvn_loop2 at run
  refine Extracted.loop_partial _
    (fun state => scanShape state.1 = scanShape f.blocks)
    (fun result => scanShape result.1 = scanShape f.blocks) ?_ _ rfl _ run
  rintro ⟨blocks, t, e, s, c, g, position⟩ shape
  constructor
  · intro result done
    simp only [opt.gvn.gvn_loop2.body] at done
    split at done
    · simp [bind_eq_ok] at done
    · cases Result.ok_injective done
      exact shape
  · intro next more
    simp only [opt.gvn.gvn_loop2.body] at more
    split at more
    · rw [bind_eq_ok] at more
      obtain ⟨index, _, more⟩ := more
      simp only [lift, bind_ok] at more
      rw [bind_eq_ok] at more
      obtain ⟨block, _, more⟩ := more
      rw [bind_eq_ok] at more
      obtain ⟨⟨updated, _, _, _, _, _⟩, scan, more⟩ := more
      change Std.bind (position + 1#usize) _ = _ at more
      rw [bind_eq_ok] at more
      obtain ⟨_, _, more⟩ := more
      cases Result.ok_injective more
      exact (scan_block_shape (f := { f with blocks }) scan).trans shape
    · simp at more

/-- The control skeleton and bitmap filter describe consecutive phases of
the same production result. -/
theorem GvnExecution.scan_and_compaction {input optimized : ssa.SsaProgram}
    {fi : Std.Usize} {removed : Std.U32} (run : GvnExecution input optimized fi removed) :
    scanShape run.scanned = scanShape run.original.blocks ∧
      ∀ index : Nat,
        CompactedBlock run.marks.val[index]? run.scanned.val[index]? run.compacted.val[index]? :=
  ⟨production_gvn_scan_shape run.scan, production_compacts_blocks run.compaction⟩

/-- Each original block has a scanned, compacted, and final row at the same
index. The final code is the computed bitmap filter followed by the actual
resolved substitution, with the original block identity and parameters. -/
theorem GvnExecution.final_block {input optimized : ssa.SsaProgram}
    {fi : Std.Usize} {removed : Std.U32}
    (run : GvnExecution input optimized fi removed) {index : Nat} {original : ssa.SsaBlock}
    (sourceAt : run.original.blocks.val[index]? = some original) :
    ∃ scanned compacted mid final : ssa.SsaBlock,
      run.scanned.val[index]? = some scanned ∧ scanShape run.scanned = scanShape run.original.blocks ∧
      run.compacted.val[index]? = some compacted ∧
      CompactedBlock run.marks.val[index]? (some scanned) (some compacted) ∧
      run.afterSubst.blocks.val[index]? = some mid ∧ RewrittenBlock run.resolved compacted mid ∧
      run.updated.blocks.val[index]? = some final ∧
      final.id = original.id ∧ final.params = original.params ∧ final.instrs = mid.instrs ∧
      (∀ b : Usize, b.val = index → Fold.DomBranchChange run.afterSubst b mid.term final.term) := by
  obtain ⟨shapes, compact⟩ := run.scan_and_compaction
  have shapeAt := congrArg (fun shape => shape[index]?) shapes
  simp only [scanShape, List.getElem?_map, sourceAt, Option.map_some] at shapeAt
  cases scannedRead : run.scanned.val[index]? with
  | none => simp [scannedRead] at shapeAt
  | some scanned =>
    have shapeEq : blockShape scanned = blockShape original := by
      simpa only [scannedRead, Option.map_some, Option.some.injEq] using shapeAt
    have compactAt := compact index
    rw [scannedRead] at compactAt
    have existsRow : ∃ compacted, run.compacted.val[index]? = some compacted ∧
        compacted.id = scanned.id ∧ compacted.params = scanned.params := by
      cases marks : run.marks.val[index]? with
      | none =>
        refine ⟨scanned, ?_, rfl, rfl⟩
        simpa only [CompactedBlock, marks] using compactAt
      | some bitmap =>
        by_cases empty : bitmap.val = []
        · refine ⟨scanned, ?_, rfl, rfl⟩
          simpa only [CompactedBlock, marks, ite_eq_left empty] using compactAt
        · simp only [CompactedBlock, marks, ite_eq_right empty] at compactAt
          obtain ⟨source, instructions, same, _, after, _⟩ := compactAt
          cases Option.some.inj same
          exact ⟨{ scanned with instrs := instructions }, after, rfl, rfl⟩
    obtain ⟨compacted, compactedRead, id, params⟩ := existsRow
    obtain ⟨mid, midRead, rewritten⟩ := run.rewritten_blocks.2 index compacted compactedRead
    have idxBound : index < run.afterSubst.blocks.val.length :=
      (List.getElem?_eq_some_iff.mp midRead).1
    let bUsize : Usize := UScalar.ofNatCore index (by
      have hprop := run.afterSubst.blocks.property
      simp only [Usize.max, Usize.numBits, UScalar.max] at hprop
      omega)
    have hbVal : bUsize.val = index := UScalar.ofNatCore_val_eq ..
    obtain ⟨_, _, hdom⟩ := Fold.fold_dom_branches_spec run.domBranches
    obtain ⟨final, finalRead, fid, fparams, finstrs, fdom⟩ :=
      hdom (b := bUsize) (by simpa [hbVal] using midRead)
    rw [hbVal] at finalRead
    refine ⟨scanned, compacted, mid, final, rfl, shapes, compactedRead, ?_, midRead, rewritten,
      finalRead, ?_, ?_, finstrs, ?_⟩
    · simpa only [scannedRead, compactedRead] using compact index
    · exact fid.trans (rewritten.id.trans (id.trans (congrArg Prod.fst shapeEq)))
    · exact fparams.trans (rewritten.params.trans (params.trans (congrArg (fun row => row.2.1) shapeEq)))
    · intro b hb
      have hbEq : b = bUsize := UScalar.eq_of_val_eq (hb.trans hbVal.symm)
      subst hbEq
      exact fdom


/-- Reading an instruction at a known scan coordinate gives the same failure
edge and destinations in every function with that scan skeleton. -/
theorem scanShape_instruction {before after : alloc.vec.Vec ssa.SsaBlock}
    {row index : Nat} {block : ssa.SsaBlock} {instruction : ssa.SsaInstr}
    (same : scanShape before = scanShape after)
    (atBlock : before.val[row]? = some block)
    (atInstruction : block.instrs.val[index]? = some instruction) :
    ∃ other : ssa.SsaBlock, ∃ original : ssa.SsaInstr,
      after.val[row]? = some other ∧
      other.instrs.val[index]? = some original ∧
      opt.ir.instr_side_exit original = opt.ir.instr_side_exit instruction ∧
      opt.ir.instr_defs original (alloc.vec.Vec.new ssa.ValId) =
        opt.ir.instr_defs instruction (alloc.vec.Vec.new ssa.ValId) ∧
      (keyOperands original).map Prod.fst = (keyOperands instruction).map Prod.fst := by
  have rowShapes := congrArg (fun shapes => shapes[row]?) same
  simp only [scanShape, List.getElem?_map, atBlock, Option.map_some] at rowShapes
  cases atOther : after.val[row]? with
  | none => simp [atOther] at rowShapes
  | some other =>
    rw [atOther, Option.map_some] at rowShapes
    have codeShape : block.instrs.val.map instructionShape =
        other.instrs.val.map instructionShape :=
      congrArg (fun shape => shape.2.2.2) (Option.some.inj rowShapes)
    have instrShapes := congrArg (fun shapes => shapes[index]?) codeShape
    simp only [List.getElem?_map, atInstruction, Option.map_some] at instrShapes
    cases atOriginal : other.instrs.val[index]? with
    | none => simp [atOriginal] at instrShapes
    | some original =>
      rw [atOriginal, Option.map_some] at instrShapes
      have equal := Option.some.inj instrShapes
      exact ⟨other, original, rfl, atOriginal, (congrArg Prod.fst equal).symm,
        (congrArg (fun shape => shape.2.1) equal).symm,
        (congrArg (fun shape => shape.2.2.1) equal).symm⟩

theorem scanShape_closure_captures {before after : alloc.vec.Vec ssa.SsaBlock}
    {row : Nat} {source target : ssa.SsaBlock}
    (shape : scanShape before = scanShape after)
    (sourceAt : before.val[row]? = some source) (targetAt : after.val[row]? = some target) :
    source.instrs.val.map closureCapture = target.instrs.val.map closureCapture := by
  have both := congrArg (fun all => all[row]?) shape
  simp only [scanShape, List.getElem?_map, sourceAt, targetAt, Option.map_some] at both
  have captures := congrArg (fun shape => shape.2.2.2.map (fun item => item.2.2.2)) (Option.some.inj both)
  simpa only [blockShape, List.map_map, Function.comp_def, instructionShape] using captures

/-- Blocks with the same scan skeleton have the same id, parameters and terminator. -/
theorem scanShape_block_frame {before after : alloc.vec.Vec ssa.SsaBlock}
    {row : Nat} {source target : ssa.SsaBlock}
    (shape : scanShape before = scanShape after)
    (sourceAt : before.val[row]? = some source) (targetAt : after.val[row]? = some target) :
    source.id = target.id ∧ source.params = target.params ∧ source.term = target.term := by
  have both := congrArg (fun all => all[row]?) shape
  simp only [scanShape, List.getElem?_map, sourceAt, targetAt, Option.map_some] at both
  have e := Option.some.inj both
  exact ⟨congrArg Prod.fst e, congrArg (fun x => x.2.1) e, congrArg (fun x => x.2.2.1) e⟩

private theorem scan_vector_read {α : Type} {vec : alloc.vec.Vec α} {index : Std.Usize} {value : α}
    (found : vec.val[index.val]? = some value) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) vec index = ok value := by
  simp [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize, found]

/-- The availability test depends on the original positions and failure edges,
which the production operand substitutions preserve. -/
theorem scanShape_available {f : ssa.SsaFunction} {other : alloc.vec.Vec ssa.SsaBlock}
    {graph : opt.cfg.SegCfg} {defRow defIndex useRow useIndex : Std.U32}
    (same : scanShape other = scanShape f.blocks)
    (scanned : graph.available { f with blocks := other }
      (.Instr defRow defIndex) useRow useIndex = ok true) :
    graph.available f (.Instr defRow defIndex) useRow useIndex = ok true := by
  obtain ⟨block, instruction, failure, base, offset, tag, definition, use, useAt, blockAt,
    instrAt, failureAt, baseAt, offsetAt, tagAt, definitionAt, checked⟩ :=
    production_instruction_availability scanned
  obtain ⟨insideBlock, atBlock⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ blockAt
  obtain ⟨insideInstr, atInstr⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ instrAt
  have inOther : other.val[defRow.val]? = some block := by
    simpa only [BeamcProofs.Ssa.cast_usize] using
      (List.getElem?_eq_getElem insideBlock).trans (congrArg some atBlock.symm)
  have inBlock : block.instrs.val[defIndex.val]? = some instruction := by
    simpa only [BeamcProofs.Ssa.cast_usize] using
      (List.getElem?_eq_getElem insideInstr).trans (congrArg some atInstr.symm)
  obtain ⟨original, originalInstr, originalAt, point, originalSide, _, _⟩ :=
    scanShape_instruction same inOther inBlock
  have firstRead := scan_vector_read (index := UScalar.cast .Usize defRow)
    (by simpa only [BeamcProofs.Ssa.cast_usize] using originalAt)
  have secondRead := scan_vector_read (index := UScalar.cast .Usize defIndex)
    (by simpa only [BeamcProofs.Ssa.cast_usize] using point)
  simp only [opt.cfg.SegCfg.available, useAt, firstRead, secondRead,
    originalSide, failureAt, baseAt, offsetAt, tagAt, lift, bind_ok]
  change (do
    let dseg ← if failure.isSome then tag + 1#u32 else ok tag
    if dseg = use then
      if defRow = useRow then
        if failure.isSome then ok true else ok (defIndex < useIndex)
      else ok false
    else graph.dominates (UScalar.cast .Usize dseg) (UScalar.cast .Usize use)) =
      ok true
  rw [definitionAt, bind_ok]
  rcases checked with ⟨rfl, rfl, side | earlier⟩ | ⟨different, dominates⟩
  · simp [side]
  · simp [earlier]
  · simp [different, dominates]

end BeamcProofs.Opt.FullPassSound.Gvn
