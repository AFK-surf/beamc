import BeamcProofs.Opt.FullPassSound.Licm.Preheader
import BeamcProofs.Opt.FullPassSound.Shared.FunctionEdit

namespace BeamcProofs.Opt.FullPassSound.Licm

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok vidx_ok)
open BeamcProofs.Opt.Escape (vidx_mut_ok)

private abbrev Functions := alloc.vec.Vec ssa.SsaFunction

private def withoutBlocks (f : ssa.SsaFunction) : ssa.SsaFunction :=
  { f with blocks := alloc.vec.Vec.new _ }

private def withoutTypes (f : ssa.SsaFunction) : ssa.SsaFunction :=
  { f with val_types := alloc.vec.Vec.new _ }

private theorem new_value_fields {f result : ssa.SsaFunction} {fi : Usize}
    {fx fx' : opt.facts.Facts} {value : ssa.ValId} {ty : ssa.ValType} {fact : witness.ValFact}
    (run : opt.rewrite.new_val f fx fi ty fact = ok (value, result, fx')) :
    withoutTypes result = withoutTypes f := by
  simp only [opt.rewrite.new_val, lift, bind_ok, bind_eq_ok] at run
  obtain ⟨_, _, _, _, done⟩ := run
  cases Result.ok_injective done
  rfl

private theorem vec_set_selected {fs : Functions} {fi : Usize} {before after : ssa.SsaFunction}
    (located : fs.val[fi.val]? = some before) :
    (fs.set fi after).val[fi.val]? = some after := by
  rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_self (List.getElem?_eq_some_iff.mp located).1]

private theorem vec_set_twice (fs : Functions) (fi : Usize) (a b : ssa.SsaFunction) :
    (fs.set fi a).set fi b = fs.set fi b := by
  apply alloc.vec.Vec.ext
  simp only [alloc.vec.Vec.set_val_eq, List.set_set]

private theorem new_preheader_arena {original grown : Functions} {fi : Usize}
    {f : ssa.SsaFunction} {fx fx' : opt.facts.Facts} {params fresh : alloc.vec.Vec ssa.ValId}
    (located : original.val[fi.val]? = some f)
    (allocated : opt.licm.preheader_loop1 original fi fx 0#usize params
      (alloc.vec.Vec.with_capacity _ params.len) = ok (grown, fx', fresh)) :
    ∃ updated, grown = original.set fi updated ∧ withoutTypes updated = withoutTypes f := by
  let frame (fs : Functions) := ∃ updated, fs = original.set fi updated ∧ withoutTypes updated = withoutTypes f
  have unchanged : original.set fi f = original := by
    apply alloc.vec.Vec.ext
    rw [alloc.vec.Vec.set_val_eq]
    apply List.ext_getElem?
    intro i
    by_cases chosen : i = fi.val
    · subst i
      rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp located).1, located]
    · rw [List.getElem?_set_ne (Ne.symm chosen)]
  unfold opt.licm.preheader_loop1 at allocated
  refine Extracted.loop_partial _
    (fun (fs, _, _, _) => frame fs) (fun (fs, _, _) => frame fs) ?_ _
    ⟨f, unchanged.symm, rfl⟩ _ allocated
  rintro ⟨fs, facts, i, acc⟩ ⟨older, oldArena, oldCode⟩
  constructor
  · intro output done
    simp only [opt.licm.preheader_loop1.body] at done
    split at done
    · simp [bind_eq_ok] at done
    · cases Result.ok_injective done
      exact ⟨older, oldArena, oldCode⟩
  · intro output step
    simp only [opt.licm.preheader_loop1.body] at step
    split at step
    swap
    · cases Result.ok_injective step
    simp only [lift, bind_ok] at step
    iterate 4
      rw [bind_eq_ok] at step
      obtain ⟨_, _, step⟩ := step
    rw [bind_eq_ok] at step
    obtain ⟨⟨old, put⟩, read, step⟩ := step
    change Std.bind (opt.rewrite.new_val old facts fi _ _) _ = _ at step
    rw [bind_eq_ok] at step
    obtain ⟨⟨value, updated, facts'⟩, newValue, step⟩ := step
    change Std.bind (alloc.vec.Vec.push acc value) _ = _ at step
    rw [bind_eq_ok] at step
    obtain ⟨acc', _, step⟩ := step
    rw [bind_eq_ok] at step
    obtain ⟨index, _, step⟩ := step
    obtain ⟨bound, looked, rfl⟩ := vidx_mut_ok _ _ _ _ read
    change ok (cont (fs.set fi updated, facts', index, acc')) = ok (cont output) at step
    cases Result.ok_injective step
    change frame (fs.set fi updated)
    have same : old = older := by
      have oldAt : fs.val[fi.val]? = some old := List.getElem?_eq_some_iff.mpr ⟨bound, looked.symm⟩
      rw [oldArena, vec_set_selected located] at oldAt
      exact (Option.some.inj oldAt).symm
    exact ⟨updated, by rw [oldArena, vec_set_twice],
      (new_value_fields newValue).trans (same ▸ oldCode)⟩

private theorem taking_fields {source marked : ssa.SsaFunction} {coords : CandidatePositions}
    {taken start : alloc.vec.Vec ssa.SsaInstr} {cursor : Usize}
    (run : opt.licm.licm_loop0_loop2 coords source start cursor = ok (marked, taken)) :
    withoutBlocks marked = withoutBlocks source := by
  unfold opt.licm.licm_loop0_loop2 at run
  refine Extracted.loop_partial _
    (fun (f, _, _) => withoutBlocks f = withoutBlocks source)
    (fun (f, _) => withoutBlocks f = withoutBlocks source) ?_ _ rfl _ run
  rintro ⟨f, acc, c⟩ earlier
  constructor
  · intro output done
    simp only [opt.licm.licm_loop0_loop2.body] at done
    split at done
    · simp [bind_eq_ok] at done
    · cases Result.ok_injective done
      exact earlier
  · intro output step
    simp only [opt.licm.licm_loop0_loop2.body] at step
    split at step
    swap
    · cases Result.ok_injective step
    simp only [lift, bind_ok] at step
    rw [bind_eq_ok] at step
    obtain ⟨⟨row, col⟩, _, step⟩ := step
    change Std.bind (alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice _)
      f.blocks (UScalar.cast .Usize row)) _ = _ at step
    rw [bind_eq_ok] at step
    obtain ⟨⟨block, put⟩, _, step⟩ := step
    change Std.bind (alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice _)
      block.instrs (UScalar.cast .Usize col)) _ = _ at step
    rw [bind_eq_ok] at step
    obtain ⟨⟨instr, replace⟩, _, step⟩ := step
    change Std.bind (alloc.vec.Vec.push acc instr) _ = _ at step
    rw [bind_eq_ok] at step
    obtain ⟨newAcc, _, step⟩ := step
    rw [bind_eq_ok] at step
    obtain ⟨pos, _, step⟩ := step
    change ok (cont ({ f with blocks := put { block with instrs := replace .RecvRemove } }, newAcc, pos)) =
      ok (cont output) at step
    cases Result.ok_injective step
    exact earlier

private theorem compaction_fields {source : ssa.SsaFunction} {body : opt.util.BitSet}
    {coords : CandidatePositions} {cursor : Usize}
    {id : ssa.FuncId} {modAtom funAtom : U32} {arity : U16} {conv : ssa.CallConv}
    {params rets types : alloc.vec.Vec ssa.ValType} {blocks : alloc.vec.Vec ssa.SsaBlock}
    (run : opt.licm.licm_loop0_loop3 body coords source cursor =
      ok (id, modAtom, funAtom, arity, conv, params, rets, blocks, types)) :
    withoutBlocks (⟨id, modAtom, funAtom, arity, conv, params, rets, blocks, types⟩ : ssa.SsaFunction) =
      withoutBlocks source := by
  unfold opt.licm.licm_loop0_loop3 at run
  refine Extracted.loop_partial _
    (fun (f, _) => withoutBlocks f = withoutBlocks source)
    (fun (fn, m, a, k, cc, ps, rs, bs, ts) =>
      withoutBlocks (⟨fn, m, a, k, cc, ps, rs, bs, ts⟩ : ssa.SsaFunction) = withoutBlocks source)
    ?_ _ rfl _ run
  rintro ⟨f, index⟩ earlier
  constructor
  · intro result done
    simp only [opt.licm.licm_loop0_loop3.body] at done
    split at done
    · simp only [bind_eq_ok] at done
      obtain ⟨isMember, _, done⟩ := done
      cases isMember <;> simp [bind_eq_ok] at done
    · cases Result.ok_injective done
      cases f
      exact earlier
  · intro more step
    simp only [opt.licm.licm_loop0_loop3.body] at step
    split at step
    swap
    · cases Result.ok_injective step
    rw [bind_eq_ok] at step
    obtain ⟨isMember, _, step⟩ := step
    cases isMember
    · simp only [Bool.false_eq_true, ite_false, bind_eq_ok] at step
      obtain ⟨_, _, final⟩ := step
      cases Result.ok_injective final
      exact earlier
    · simp only [ite_true, bind_eq_ok] at step
      obtain ⟨⟨row, put⟩, _, step⟩ := step
      change Std.bind (opt.licm.licm_loop0_loop3_loop0 coords index row.instrs
        (alloc.vec.Vec.with_capacity _ row.instrs.len) 0#usize) _ = _ at step
      rw [bind_eq_ok] at step
      obtain ⟨kept, _, step⟩ := step
      change Std.bind (alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice _)
        (put { row with instrs := alloc.vec.Vec.new _ }) index) _ = _ at step
      rw [bind_eq_ok] at step
      obtain ⟨⟨previous, replace⟩, _, step⟩ := step
      change Std.bind (index + 1#usize) _ = _ at step
      rw [bind_eq_ok] at step
      obtain ⟨next, _, step⟩ := step
      change ok (cont ({ f with blocks := replace { previous with instrs := kept } }, next)) =
        ok (cont more) at step
      cases Result.ok_injective step
      exact earlier

/-- The production take, compact and append traversals change only code rows. -/
theorem motion_preserves_fields {source target : ssa.SsaFunction} {ph : Usize}
    {body : opt.util.BitSet} {positions : CandidatePositions} {count : U32}
    (run : moveCandidates source ph body positions = ok (target, count)) :
    withoutBlocks target = withoutBlocks source := by
  unfold moveCandidates at run
  rw [bind_eq_ok] at run
  obtain ⟨⟨marked, taken⟩, taking, run⟩ := run
  change Std.bind (opt.licm.licm_loop0_loop3 body positions marked 0#usize) _ = _ at run
  rw [bind_eq_ok] at run
  obtain ⟨⟨id, m, a, k, cc, ps, rs, bs, ts⟩, compaction, run⟩ := run
  change Std.bind (opt.licm.licm_loop0_loop4 ph bs taken 0#usize) _ = _ at run
  rw [bind_eq_ok] at run
  obtain ⟨⟨inserted, markedTaken⟩, _, run⟩ := run
  simp only [lift, bind_ok] at run
  change ok ((⟨id, m, a, k, cc, ps, rs, inserted, ts⟩ : ssa.SsaFunction), UScalar.cast .U32 markedTaken.len) = _ at run
  cases Result.ok_injective run
  exact (compaction_fields compaction).trans (taking_fields taking)

theorem motion_preserves_value_types {source target : ssa.SsaFunction} {ph : Usize}
    {body : opt.util.BitSet} {positions : CandidatePositions} {count : U32}
    (run : moveCandidates source ph body positions = ok (target, count)) :
    target.val_types = source.val_types := by
  have same := congrArg ssa.SsaFunction.val_types (motion_preserves_fields run)
  simpa only [withoutBlocks] using same

private theorem same_header_without_blocks {f g : ssa.SsaFunction}
    (same : withoutBlocks g = withoutBlocks f) : SameFunctionHeader f g := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [withoutBlocks] using congrArg ssa.SsaFunction.id same
  · simpa only [withoutBlocks] using congrArg ssa.SsaFunction.mod_atom same
  · simpa only [withoutBlocks] using congrArg ssa.SsaFunction.fun_atom same
  · simpa only [withoutBlocks] using congrArg ssa.SsaFunction.conv same
  · simpa only [withoutBlocks] using congrArg ssa.SsaFunction.param_types same
  · simpa only [withoutBlocks] using congrArg ssa.SsaFunction.ret_types same

private theorem same_header_without_types {f g : ssa.SsaFunction}
    (same : withoutTypes g = withoutTypes f) : SameFunctionHeader f g := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [withoutTypes] using congrArg ssa.SsaFunction.id same
  · simpa only [withoutTypes] using congrArg ssa.SsaFunction.mod_atom same
  · simpa only [withoutTypes] using congrArg ssa.SsaFunction.fun_atom same
  · simpa only [withoutTypes] using congrArg ssa.SsaFunction.conv same
  · simpa only [withoutTypes] using congrArg ssa.SsaFunction.param_types same
  · simpa only [withoutTypes] using congrArg ssa.SsaFunction.ret_types same

private theorem combine_header {f g h : ssa.SsaFunction}
    (first : SameFunctionHeader f g) (last : SameFunctionHeader g h) :
    SameFunctionHeader f h :=
  ⟨last.id.trans first.id, last.modAtom.trans first.modAtom, last.funAtom.trans first.funAtom,
    last.conv.trans first.conv, last.params.trans first.params, last.results.trans first.results⟩

/-- Each real LICM round is one function-arena replacement, including
when preparation allocates and links a new predecessor row. -/
theorem HoistRound.replacement {fi : Usize} {input output : ssa.SsaProgram}
    {fx fx' : opt.facts.Facts} (round : HoistRound fi input output fx fx') :
    ∃ edit : FunctionReplacement input output fi,
      edit.original = round.source ∧ edit.updated = round.result := by
  obtain ⟨sourceBound, actualSource⟩ := vidx_ok _ _ _ round.sourceRead
  have atSource : input.functions.val[fi.val]? = some round.source :=
    List.getElem?_eq_some_iff.mpr ⟨sourceBound, actualSource.symm⟩
  have finalHeader := same_header_without_blocks (motion_preserves_fields round.move)
  obtain ⟨_, _, _, _, _, _, prepared⟩ := production_preheader round.prepare
  have preparedShape :
      round.prepared = { input with functions := input.functions.set fi round.original } ∧
      SameFunctionHeader round.source round.original := by
    cases prepared with
    | reuse _ _ _ _ _ _ _ _ _ unchanged _ =>
      have originalEq : round.original = round.source := by
        have picked := round.functionAt
        rw [unchanged, atSource] at picked
        exact (Option.some.inj picked).symm
      refine ⟨?_, originalEq.symm ▸ SameFunctionHeader.refl _⟩
      rw [unchanged, originalEq]
      suffices input.functions.set fi round.source = input.functions by rw [this]
      apply alloc.vec.Vec.ext
      rw [alloc.vec.Vec.set_val_eq]
      apply List.ext_getElem?
      intro i
      by_cases here : i = fi.val
      · subst i
        rw [List.getElem?_set_self sourceBound, atSource]
      · rw [List.getElem?_set_ne (Ne.symm here)]
    | append built =>
      obtain ⟨created⟩ := built
      have originalEq : created.source = round.source :=
        Result.ok_injective (created.sourceRead.symm.trans round.sourceRead)
      have originalAt : input.functions.val[fi.val]? = some created.source := by rwa [originalEq]
      obtain ⟨grown, arena, unchanged⟩ := new_preheader_arena originalAt created.allocated
      have sameRow := created.updatedAt
      rw [arena, vec_set_selected originalAt] at sameRow
      have rowEq : created.updated = grown := (Option.some.inj sameRow).symm
      let fresh := { created.updated with blocks := created.retargeted }
      have preparedAs : round.prepared = { input with functions := input.functions.set fi fresh } := by
        rw [created.result, arena, vec_set_twice]
      have atPrepared := round.functionAt
      rw [preparedAs, vec_set_selected atSource] at atPrepared
      have preparedEq : fresh = round.original := Option.some.inj atPrepared
      refine ⟨preparedEq ▸ preparedAs, ?_⟩
      rw [← preparedEq, ← originalEq]
      have header : SameFunctionHeader created.source created.updated :=
        same_header_without_types (by rw [rowEq]; exact unchanged)
      exact combine_header header (same_header_without_blocks (show withoutBlocks fresh =
        withoutBlocks created.updated from rfl))
  refine ⟨⟨round.source, round.result, atSource, ?_, combine_header preparedShape.2 finalHeader⟩,
    rfl, rfl⟩
  refine round.output.trans ?_
  rw [preparedShape.1]
  simp only [vec_set_twice]


theorem AppendedPreheader.allocated_blocks {input output : ssa.SsaProgram} {fi header ph : Usize}
    {fx fx' : opt.facts.Facts} {outside : alloc.vec.Vec U32}
    (created : AppendedPreheader input output fi header ph fx fx' outside) :
    created.updated.blocks = created.source.blocks := by
  obtain ⟨fit, sourceAt⟩ := vidx_ok _ _ _ created.sourceRead
  have located : input.functions.val[fi.val]? = some created.source :=
    List.getElem?_eq_some_iff.mpr ⟨fit, sourceAt.symm⟩
  obtain ⟨f, table, code⟩ := new_preheader_arena located created.allocated
  have lookup := created.updatedAt
  rw [table, vec_set_selected located] at lookup
  have same := Option.some.inj lookup
  rw [← same]
  have blocksAgree := congrArg ssa.SsaFunction.blocks code
  exact blocksAgree

theorem AppendedPreheader.row_after_allocation {input output : ssa.SsaProgram} {fi header ph : Usize}
    {fx fx' : opt.facts.Facts} {outside : alloc.vec.Vec U32}
    (created : AppendedPreheader input output fi header ph fx fx' outside) :
    output.functions.val[fi.val]? = some { created.updated with blocks := created.retargeted } := by
  have arena := congrArg ssa.SsaProgram.functions created.result
  rw [arena]
  exact vec_set_selected created.updatedAt

end BeamcProofs.Opt.FullPassSound.Licm
