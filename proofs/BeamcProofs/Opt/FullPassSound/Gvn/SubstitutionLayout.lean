import BeamcProofs.Opt.FullPassSound.Gvn.Substitution

namespace BeamcProofs.Opt.FullPassSound.Gvn

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.Opt
open BeamcProofs.Ssa (add1_ok bind_eq_ok vidx_ok)
open BeamcProofs.Opt.Escape (vidx_mut_ok)

/-- The production rewrite at each surviving instruction index. -/
def RewrittenInstructions (aliases : Slice ssa.ValId)
    (old new : alloc.vec.Vec ssa.SsaInstr) : Prop :=
  new.val.length = old.val.length ∧
    ∀ (index : Nat) instruction, old.val[index]? = some instruction →
      ∃ output, new.val[index]? = some output ∧
        opt.ir.instr_subst_uses instruction aliases = ok output

private theorem apply_subst_block_code {blocks output : alloc.vec.Vec ssa.SsaBlock}
    {aliases : Slice ssa.ValId} {index : Std.Usize} {original : ssa.SsaBlock}
    (readOriginal : blocks.val[index.val]? = some original)
    (run : opt.rewrite.apply_subst_loop0_loop0 blocks aliases index 0#usize = ok output) :
    ∃ code, output = blocks.set index { original with instrs := code } ∧
      RewrittenInstructions aliases original.instrs code := by
  let substituted (code : alloc.vec.Vec ssa.SsaInstr) (k : Nat) (instruction : ssa.SsaInstr) :=
    ∃ output, code.val[k]? = some output ∧ opt.ir.instr_subst_uses instruction aliases = ok output
  obtain ⟨within, atRow⟩ := List.getElem?_eq_some_iff.mp readOriginal
  have unchanged : blocks.set index original = blocks := by
    apply alloc.vec.Vec.ext
    rw [alloc.vec.Vec.set_val_eq, ← atRow, List.set_getElem_self within]
  unfold opt.rewrite.apply_subst_loop0_loop0 at run
  refine Extracted.loop_partial _
    (fun (current, cursor) => ∃ code,
      current = blocks.set index { original with instrs := code } ∧
      code.val.length = original.instrs.val.length ∧
      ∀ (k : Nat) instruction, original.instrs.val[k]? = some instruction →
        if k < cursor.val then substituted code k instruction
        else code.val[k]? = some instruction)
    (fun result => ∃ code, result = blocks.set index { original with instrs := code } ∧
      RewrittenInstructions aliases original.instrs code) ?_ _ ?_ _ run
  · rintro ⟨current, cursor⟩ ⟨code, rfl, length, rows⟩
    let current := blocks.set index { original with instrs := code }
    have currentAt : current.val[index.val]? = some { original with instrs := code } := by
      simp only [current, alloc.vec.Vec.set_val_eq, List.getElem?_set_self within]
    constructor
    · intro result done
      simp only [opt.rewrite.apply_subst_loop0_loop0.body] at done
      rw [bind_eq_ok] at done
      obtain ⟨block, read, done⟩ := done
      obtain ⟨inside, readAt⟩ := vidx_ok _ _ _ read
      have actual : current.val[index.val]? = some block :=
        (List.getElem?_eq_getElem inside).trans (congrArg some readAt.symm)
      cases Option.some.inj (actual.symm.trans currentAt)
      split at done
      · simp [bind_eq_ok] at done
      · rename_i exhausted
        cases Result.ok_injective done
        refine ⟨code, rfl, length, ?_⟩
        intro k instruction atInstruction
        have inBounds := (List.getElem?_eq_some_iff.mp atInstruction).1
        have endOfBlock : code.val.length ≤ cursor.val := Nat.le_of_not_gt (by simpa using exhausted)
        have processed : k < cursor.val := by omega
        simpa only [processed, ite_true] using rows k instruction atInstruction
    · rintro ⟨next, later⟩ more
      simp only [opt.rewrite.apply_subst_loop0_loop0.body] at more
      rw [bind_eq_ok] at more
      obtain ⟨block, _, more⟩ := more
      split at more
      · rw [bind_eq_ok] at more
        obtain ⟨⟨opened, putBlock⟩, read, more⟩ := more
        obtain ⟨inside, readAt, rfl⟩ := vidx_mut_ok _ _ _ _ read
        have actual : current.val[index.val]? = some opened :=
          (List.getElem?_eq_getElem inside).trans (congrArg some readAt.symm)
        cases Option.some.inj (actual.symm.trans currentAt)
        change Std.bind (alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice ssa.SsaInstr)
          code cursor) _ = _ at more
        rw [bind_eq_ok] at more
        obtain ⟨⟨instruction, putInstruction⟩, readInstruction, more⟩ := more
        obtain ⟨instrInside, instrAt, rfl⟩ := vidx_mut_ok _ _ _ _ readInstruction
        change Std.bind (opt.ir.instr_subst_uses instruction aliases) _ = _ at more
        rw [bind_eq_ok] at more
        obtain ⟨rewritten, rewrote, more⟩ := more
        change Std.bind (cursor + 1#usize) _ = _ at more
        rw [bind_eq_ok] at more
        obtain ⟨advance, advanced, more⟩ := more
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective more))
        let updated := code.set cursor rewritten
        refine ⟨updated, ?_, ?_, ?_⟩
        · apply alloc.vec.Vec.ext
          simp only [alloc.vec.Vec.set_val_eq, List.set_set]
          rfl
        · simpa only [updated, alloc.vec.Vec.set_val_eq, List.length_set] using length
        · intro k input atInput
          have step := add1_ok _ _ advanced
          change (if k < advance.val then substituted updated k input else updated.val[k]? = some input)
          have old := rows k input atInput
          by_cases here : k = cursor.val
          · subst k
            have before : ¬ cursor.val < cursor.val := Nat.lt_irrefl _
            simp only [ite_eq_right before] at old
            have readSame : code.val[cursor.val]? = some instruction :=
              (List.getElem?_eq_getElem instrInside).trans (congrArg some instrAt.symm)
            have same := Option.some.inj (old.symm.trans readSame)
            subst input
            have processed : cursor.val < advance.val := by omega
            rw [ite_eq_left processed]
            exact ⟨rewritten, by simp only [updated, alloc.vec.Vec.set_val_eq,
              List.getElem?_set_self instrInside], rewrote⟩
          · have same : updated.val[k]? = code.val[k]? := by
              simp only [updated, alloc.vec.Vec.set_val_eq, List.getElem?_set_ne (Ne.symm here)]
            by_cases processed : k < cursor.val
            · have nowProcessed : k < advance.val := by omega
              simp only [ite_eq_left processed] at old
              simpa only [ite_eq_left nowProcessed, substituted, same] using old
            · have pending : ¬ k < advance.val := by omega
              simpa only [ite_eq_right pending, same, ite_eq_right processed] using old
      · simp at more
  · exact ⟨original.instrs, unchanged.symm, rfl, by intro k ins read; simpa using read⟩

/-- A successful substitution rewrites the uses of an existing block in place. -/
structure RewrittenBlock (aliases : Slice ssa.ValId) (source target : ssa.SsaBlock) : Prop where
  id : target.id = source.id
  params : target.params = source.params
  code : RewrittenInstructions aliases source.instrs target.instrs
  term : opt.ir.term_subst_uses source.term aliases = ok target.term

private theorem apply_subst_block_step {f next : ssa.SsaFunction}
    {aliases : Slice ssa.ValId} {index later : Std.Usize}
    (run : opt.rewrite.apply_subst_loop0.body aliases f index = ok (cont (next, later))) :
    later.val = index.val + 1 ∧ { next with blocks := f.blocks } = f ∧
      ∃ original output, f.blocks.val[index.val]? = some original ∧
        next.blocks = f.blocks.set index output ∧ RewrittenBlock aliases original output := by
  simp only [opt.rewrite.apply_subst_loop0.body] at run
  split at run
  · rename_i within
    rw [bind_eq_ok] at run
    obtain ⟨pasted, rewriteCode, run⟩ := run
    have inside : index.val < f.blocks.val.length := by simpa using within
    let original := f.blocks.val[index.val]
    have originalAt : f.blocks.val[index.val]? = some original := List.getElem?_eq_getElem inside
    obtain ⟨code, rfl, codeAt⟩ := apply_subst_block_code originalAt rewriteCode
    rw [bind_eq_ok] at run
    obtain ⟨⟨block, put⟩, read, run⟩ := run
    obtain ⟨replacedInside, afterAt, rfl⟩ := vidx_mut_ok _ _ _ _ read
    have currentAt : (f.blocks.set index { original with instrs := code }).val[index.val]? = some block :=
      (List.getElem?_eq_getElem replacedInside).trans (congrArg some afterAt.symm)
    have onlyUpdate : (f.blocks.set index { original with instrs := code }).val[index.val]? =
        some { original with instrs := code } := by
      simp only [alloc.vec.Vec.set_val_eq, List.getElem?_set_self inside]
    cases Option.some.inj (currentAt.symm.trans onlyUpdate)
    change Std.bind (opt.ir.term_subst_uses original.term aliases) _ = _ at run
    rw [bind_eq_ok] at run
    obtain ⟨term, rewriteTerm, run⟩ := run
    change Std.bind (index + 1#usize) _ = _ at run
    rw [bind_eq_ok] at run
    obtain ⟨advance, advanced, run⟩ := run
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective run))
    refine ⟨add1_ok _ _ advanced, rfl, original, { original with instrs := code, term := term },
      originalAt, ?_, ⟨rfl, rfl, codeAt, rewriteTerm⟩⟩
    apply alloc.vec.Vec.ext
    simp only [alloc.vec.Vec.set_val_eq, List.set_set]
  · simp at run

/-- Original and rewritten blocks have the same indices. -/
def RewrittenBlocks (aliases : Slice ssa.ValId)
    (source target : alloc.vec.Vec ssa.SsaBlock) : Prop :=
  target.val.length = source.val.length ∧
  ∀ (index : Nat) original, source.val[index]? = some original →
    ∃ output, target.val[index]? = some output ∧ RewrittenBlock aliases original output

private theorem apply_subst_blocks {aliases : Slice ssa.ValId} {f output : ssa.SsaFunction}
    (run : opt.rewrite.apply_subst_loop0 f aliases 0#usize =
      ok (output.id, output.mod_atom, output.fun_atom, output.arity, output.conv, output.param_types,
        output.ret_types, output.blocks, output.val_types)) :
    { output with blocks := f.blocks } = f ∧ RewrittenBlocks aliases f.blocks output.blocks := by
  let rewritten (blocks : alloc.vec.Vec ssa.SsaBlock) (k : Nat) (old : ssa.SsaBlock) :=
    ∃ new, blocks.val[k]? = some new ∧ RewrittenBlock aliases old new
  unfold opt.rewrite.apply_subst_loop0 at run
  refine Extracted.loop_partial _
    (fun (current, cursor) => { current with blocks := f.blocks } = f ∧
      current.blocks.val.length = f.blocks.val.length ∧
      ∀ (k : Nat) original, f.blocks.val[k]? = some original →
        if k < cursor.val then rewritten current.blocks k original
        else current.blocks.val[k]? = some original)
    (fun (id, m, n, arity, conv, params, returns, blocks, types) =>
      ssa.SsaFunction.mk id m n arity conv params returns f.blocks types = f ∧
        RewrittenBlocks aliases f.blocks blocks)
    ?_ _ ?_ _ run
  · rintro ⟨current, cursor⟩ ⟨fields, length, rows⟩
    constructor
    · intro result done
      simp only [opt.rewrite.apply_subst_loop0.body] at done
      split at done
      · simp [bind_eq_ok] at done
      · rename_i exhausted
        cases Result.ok_injective done
        refine ⟨fields, length, ?_⟩
        intro k before read
        have inBounds := (List.getElem?_eq_some_iff.mp read).1
        have atEnd : current.blocks.val.length ≤ cursor.val := Nat.le_of_not_gt (by simpa using exhausted)
        have processed : k < cursor.val := by omega
        simpa only [processed, ite_true] using rows k before read
    · rintro ⟨next, later⟩ more
      obtain ⟨advanced, nextFields, before, after, read, written, replaced⟩ := apply_subst_block_step more
      have same := congrArg (fun (fn : ssa.SsaFunction) => { fn with blocks := f.blocks }) nextFields
      refine ⟨same.trans fields, ?_⟩
      change next.blocks.val.length = f.blocks.val.length ∧ _
      rw [written]
      refine ⟨by simpa only [alloc.vec.Vec.set_val_eq, List.length_set] using length, ?_⟩
      intro k original atInput
      have old := rows k original atInput
      by_cases atCursor : k = cursor.val
      · subst k
        have pending : ¬ cursor.val < cursor.val := Nat.lt_irrefl _
        simp only [ite_eq_right pending] at old
        have same := Option.some.inj (old.symm.trans read)
        subst before
        have inside := (List.getElem?_eq_some_iff.mp read).1
        have processed : cursor.val < later.val := by omega
        rw [ite_eq_left processed]
        exact ⟨after, by simp only [alloc.vec.Vec.set_val_eq, List.getElem?_set_self inside], replaced⟩
      · have same : (current.blocks.set cursor after).val[k]? = current.blocks.val[k]? := by
          simp only [alloc.vec.Vec.set_val_eq, List.getElem?_set_ne (Ne.symm atCursor)]
        by_cases processed : k < cursor.val
        · have nowProcessed : k < later.val := by omega
          simp only [ite_eq_left processed] at old
          simpa only [ite_eq_left nowProcessed, rewritten, same] using old
        · have pending : ¬ k < later.val := by omega
          simpa only [ite_eq_right pending, same, ite_eq_right processed] using old
  · exact ⟨rfl, rfl, by intro k original read; simpa using read⟩

/-- Production substitution rewrites only block bodies and uses its own
resolved table for every instruction and terminator. -/
theorem production_substitution_frame {f output : ssa.SsaFunction}
    {aliases resolved : Slice ssa.ValId}
    (run : opt.rewrite.apply_subst f aliases = ok (output, resolved)) :
    opt.rewrite.resolve_subst aliases = ok resolved ∧
      { output with blocks := f.blocks } = f ∧ RewrittenBlocks resolved f.blocks output.blocks := by
  rw [opt.rewrite.apply_subst, bind_eq_ok] at run
  obtain ⟨table, resolvedTable, run⟩ := run
  rw [bind_eq_ok] at run
  obtain ⟨⟨fid, modAtom, funAtom, arity, conv, params, returns, blocks, types⟩, rewrite, run⟩ := run
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  exact ⟨resolvedTable, apply_subst_blocks rewrite⟩

/-- The exact replacement table consumed by the real substitution pass
is the resolved table returned by that same pass. -/
theorem production_apply_substitution {f output : ssa.SsaFunction}
    {aliases resolved : Slice ssa.ValId}
    (run : opt.rewrite.apply_subst f aliases = ok (output, resolved)) :
    opt.rewrite.resolve_subst aliases = ok resolved ∧
      RewrittenBlocks resolved f.blocks output.blocks := by
  obtain ⟨table, _, rewrites⟩ := production_substitution_frame run
  exact ⟨table, rewrites⟩

theorem GvnExecution.rewritten_blocks {input optimized : ssa.SsaProgram}
    {fi : Std.Usize} {removed : Std.U32}
    (execution : GvnExecution input optimized fi removed) :
    RewrittenBlocks execution.resolved execution.compacted execution.updated.blocks :=
  (production_apply_substitution execution.substitution).2

end BeamcProofs.Opt.FullPassSound.Gvn
