import BeamcProofs.Opt.Extracted.MergeBlocksMotionLink
/-
  The lowered output of a merge, PC by PC.

  A production run of `merge_blocks` that splices lowers to a program whose
  code at `motionPc pc` is the code of `f_A` at `pc`: instructions with their
  failure continuations moved, the terminator of each chain's last block with
  its edges moved, and nothing for the `Jump` that ends any other chain
  block. That `Jump` lands where its follower's first instruction moved.
-/

namespace BeamcProofs.Opt.Extracted.MergeBlocksEntry

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa
open BeamcProofs.Opt.FullPassSound
open BeamcProofs.Opt.FullPassSound.Gvn
open BeamcProofs.Opt.Extracted.CoreToFullSsa (blockPc)

/-- The last block of a chain ends where the whole row ends. -/
theorem chainOffset_last (width : Nat → Nat) :
    ∀ (l : List Nat) (last : Nat), l.Nodup → l.getLast? = some last →
      chainOffset width l last + width last = (l.map width).sum
  | [], _, _, found => by cases found
  | d :: rest, last, distinct, found => by
    have tail := (List.nodup_cons.mp distinct)
    by_cases same : d = last
    · subst same
      cases rest with
      | nil => simp [chainOffset]
      | cons e rest =>
        have inside : d ∈ e :: rest := by
          rw [List.getLast?_cons_cons] at found
          exact List.mem_of_getLast? found
        exact (tail.1 inside).elim
    · cases rest with
      | nil => simp at found; exact (same found).elim
      | cons e rest =>
        rw [List.getLast?_cons_cons] at found
        have := chainOffset_last width (e :: rest) last tail.2 found
        show (if d = last then 0 else width d + chainOffset width (e :: rest) last) + width last =
          width d + ((e :: rest).map width).sum
        rw [if_neg same]
        omega

/-- The code of the output at the moved PCs of `f_A`. -/
structure MotionCode (source target : Program) (fA out : ssa.SsaFunction) (chains : Nat → List Nat)
    (base : Nat) : Prop where
  instruction : ∀ {r c i : Nat} {blkA : ssa.SsaBlock} {x : ssa.SsaInstr}, c ∈ chains r →
    fA.blocks.val[c]? = some blkA → blkA.instrs.val[i]? = some x →
    ∃ actual, (source.blocks fA.mod_atom.val)[blockPc fA base c + i]? = some actual ∧
      (target.blocks fA.mod_atom.val)[motionPc fA out chains base (blockPc fA base c + i)]? =
        some (rewriteInstructionExits id (motionPc fA out chains base) actual)
  terminator : ∀ {r : Nat} {row : ssa.SsaBlock}, out.blocks.val[r]? = some row → chains r ≠ [] →
    ∃ (last : Nat) (blkA : ssa.SsaBlock) (actual : Term), (chains r).getLast? = some last ∧
      fA.blocks.val[last]? = some blkA ∧
      (source.blocks fA.mod_atom.val)[blockPc fA base last + blkA.instrs.val.length]? =
        some (.control actual) ∧
      (target.blocks fA.mod_atom.val)[motionPc fA out chains base
          (blockPc fA base last + blkA.instrs.val.length)]? =
        some (.control (motionTermFor (motionPc fA out chains base) row.term actual))
  hidden : ∀ {r c d : Nat} {l₁ l₂ : List Nat}, chains r = l₁ ++ c :: d :: l₂ →
    ∃ blkA : ssa.SsaBlock, fA.blocks.val[c]? = some blkA ∧
      (source.blocks fA.mod_atom.val)[blockPc fA base c + blkA.instrs.val.length]? =
        some (.control (.condBr (.constant (.bool true)) ⟨blockPc fA base d, []⟩ ⟨blockPc fA base d, []⟩)) ∧
      motionPc fA out chains base (blockPc fA base c + blkA.instrs.val.length) =
        motionPc fA out chains base (blockPc fA base d)

section Code

variable {f fs out : ssa.SsaFunction} {preds : alloc.vec.Vec U32} {rows : alloc.vec.Vec ssa.SsaBlock}
  {chains : Nat → List Nat} {resolved : Slice ssa.ValId}

local notation "fA" => absorbedFunction chains fs

/-- Every instruction of `f_A` is a substituted instruction of `f`. -/
theorem absorbed_instruction_origin (rewritten : RewrittenBlocks resolved f.blocks fs.blocks)
    {c k : Nat} {blkA : ssa.SsaBlock} {x : ssa.SsaInstr} (atC : (fA).blocks.val[c]? = some blkA)
    (atK : blkA.instrs.val[k]? = some x) :
    ∃ (blk : ssa.SsaBlock) (i : ssa.SsaInstr), f.blocks.val[c]? = some blk ∧ blk.instrs.val[k]? = some i ∧
      opt.ir.instr_subst_uses i resolved = ok x := by
  have inside := (List.getElem?_eq_some_iff.mp atC).1
  rw [absorbed_length, rewritten.1] at inside
  obtain ⟨blk, atF⟩ : ∃ blk, f.blocks.val[c]? = some blk := ⟨_, List.getElem?_eq_getElem inside⟩
  obtain ⟨blkS, atS, same⟩ := rewritten.2 c blk atF
  have dropped : (fA).blocks.val[c]? = some (dropBlock chains c blkS) := by
    change (dropBlocks chains fs.blocks).val[c]? = _
    rw [dropBlocks_at, atS, Option.map_some]
  cases Option.some.inj (atC.symm.trans dropped)
  change blkS.instrs.val[k]? = some x at atK
  rw [RewrittenInstructions.map_eq same.code, List.getElem?_map] at atK
  cases atI : blk.instrs.val[k]? with
  | none => rw [atI] at atK; cases atK
  | some i =>
    rw [atI, Option.map_some] at atK
    cases Option.some.inj atK
    exact ⟨blk, i, atF, atI, substInstr_spec resolved i⟩

theorem motion_entry_params (spliced : Spliced fs preds out.blocks chains) {entryA : ssa.SsaBlock}
    (entryRead : (fA).blocks.val.head? = some entryA) :
    ∃ entryOut : ssa.SsaBlock, out.blocks.val.head? = some entryOut ∧ entryOut.params = entryA.params := by
  rw [List.head?_eq_getElem?] at entryRead ⊢
  have params := motion_params spliced 0
  rw [entryRead] at params
  cases atO : out.blocks.val[0]? with
  | none => rw [atO] at params; cases params
  | some entryOut =>
    rw [atO] at params
    exact ⟨entryOut, rfl, Option.some.inj params⟩

/-- The output lowers wherever `f_A` lowers. -/
theorem motion_function_lowering (held : Spliced f preds rows chains)
    (counted : opt.rewrite.pred_counts f = ok preds)
    (rewritten : RewrittenBlocks resolved f.blocks fs.blocks) (spliced : Spliced fs preds out.blocks chains)
    (types : out.val_types = (fA).val_types) {source : Program} {base : Nat}
    (code : ReferenceFunctionCode source fA base) (resolve : code.resolve = fun _ => none)
    {newLink : CoreToFullSsa.Link} (moved : ReferenceLinkRelocation (fun _ => id) fA out code.link newLink) :
    ∃ body, CoreToFullSsa.function out base (fun _ => none) newLink = some body := by
  obtain ⟨entryOut, entryAt, entryParams⟩ := motion_entry_params spliced code.entryRead
  refine reference_function_success (entry := entryOut) entryAt ?_ ?_
  · intro row rowMem x xMem
    rw [entryParams]
    obtain ⟨blkA, blkMem, xMem'⟩ := (motion_instr_member spliced x).mp ⟨row, rowMem, xMem⟩
    obtain ⟨c, atC⟩ := List.getElem?_of_mem blkMem
    obtain ⟨k, atK⟩ := List.getElem?_of_mem xMem'
    obtain ⟨_, _, atF, atI, rewrite⟩ := absorbed_instruction_origin rewritten atC atK
    rw [motion_instruction_lowering held counted rewritten spliced types moved atF atI rewrite]
    obtain ⟨_, _, lowered⟩ := code.instruction_at atC atK
    rw [lowered]
    exact ⟨_, rfl⟩
  · intro row rowMem
    rw [entryParams]
    obtain ⟨r, atRow⟩ := List.getElem?_of_mem rowMem
    by_cases live : chains r = []
    · rcases spliced.shape r row atRow with ⟨_, emptied⟩ | ⟨_, _, _, _, chain, _⟩
      · rw [emptied.2]
        exact ⟨_, rfl⟩
      · rw [chain] at live; cases live
    · obtain ⟨_, _, _, atA, lowering⟩ := motion_last_terminator held counted rewritten spliced moved atRow live
      rw [lowering]
      obtain ⟨_, _, lowered⟩ := code.terminator_at atA
      rw [resolve] at lowered
      rw [lowered]
      exact ⟨_, rfl⟩

/-- The code of the output program at the moved PCs of `f_A`. -/
theorem motion_code (held : Spliced f preds rows chains) (counted : opt.rewrite.pred_counts f = ok preds)
    (rewritten : RewrittenBlocks resolved f.blocks fs.blocks) (spliced : Spliced fs preds out.blocks chains)
    (types : out.val_types = (fA).val_types) {source target : Program} {base : Nat}
    (codeA : ReferenceFunctionCode source fA base) (resolveA : codeA.resolve = fun _ => none)
    (codeOut : ReferenceFunctionCode target out base) (resolveOut : codeOut.resolve = fun _ => none)
    (moved : ReferenceLinkRelocation (fun _ => id) fA out codeA.link codeOut.link) :
    MotionCode source target fA out chains base := by
  have entries : codeOut.entry.params = codeA.entry.params := by
    obtain ⟨entryOut, entryAt, same⟩ := motion_entry_params spliced codeA.entryRead
    rw [codeOut.entryRead] at entryAt
    rw [Option.some.inj entryAt, same]
  have moduleAtom : out.mod_atom.val = (fA).mod_atom.val := by rw [moved.moduleAtom]
  have rowAt (r c : Nat) (member : c ∈ chains r) : ∃ row, out.blocks.val[r]? = some row := by
    have inside := (spliced.inside r c member).1
    rw [← spliced.length] at inside
    exact ⟨_, List.getElem?_eq_getElem inside⟩
  refine ⟨?_, ?_, ?_⟩
  · intro r c i blkA x member atC atI
    obtain ⟨row, atRow⟩ := rowAt r c member
    obtain ⟨insideC, sameC⟩ := List.getElem?_eq_some_iff.mp atC
    have within : i ≤ ((fA).blocks.val[c]'insideC).instrs.val.length := by
      rw [sameC]; exact Nat.le_of_lt (List.getElem?_eq_some_iff.mp atI).1
    have outAt : row.instrs.val[chainOffset (rowWidth fA) (chains r) c + i]? = some x := by
      rw [motion_instrs spliced atRow]
      have found := flatMap_at_offset (sourceInstrs fA) (chains r) c i member (by
        simp [sourceInstrs, atC]; exact (List.getElem?_eq_some_iff.mp atI).1)
      rw [show (chainOffset (rowWidth fA) (chains r) c) =
        chainOffset (fun d => (sourceInstrs fA d).length) (chains r) c from rfl, found]
      simpa [sourceInstrs, atC] using atI
    obtain ⟨_, _, atF, atI', rewrite⟩ := absorbed_instruction_origin rewritten atC atI
    obtain ⟨actualA, sourceCode, loweredA⟩ := codeA.instruction_at atC atI
    obtain ⟨actualOut, targetCode, loweredOut⟩ := codeOut.instruction_at atRow outAt
    rw [entries, motion_instruction_lowering held counted rewritten spliced types moved atF atI' rewrite,
      loweredA] at loweredOut
    refine ⟨actualA, sourceCode, ?_⟩
    rw [motionPc_at spliced.unique insideC within member, Nat.add_assoc, ← moduleAtom, targetCode]
    exact congrArg some (Option.some.inj loweredOut).symm
  · intro r row atRow live
    obtain ⟨last, blkA, lastOf, atA, lowering⟩ :=
      motion_last_terminator held counted rewritten spliced moved atRow live
    obtain ⟨actualA, sourceCode, loweredA⟩ := codeA.terminator_at atA
    obtain ⟨actualOut, targetCode, loweredOut⟩ := codeOut.terminator_at atRow
    rw [resolveA] at loweredA
    rw [resolveOut, entries, lowering, loweredA] at loweredOut
    refine ⟨last, blkA, actualA, lastOf, atA, sourceCode, ?_⟩
    have member : last ∈ chains r := List.mem_of_getLast? lastOf
    obtain ⟨insideL, sameL⟩ := List.getElem?_eq_some_iff.mp atA
    rw [motionPc_at spliced.unique insideL (by rw [sameL]) member, Nat.add_assoc]
    have ends : chainOffset (rowWidth fA) (chains r) last + blkA.instrs.val.length = row.instrs.val.length := by
      have whole := chainOffset_last (rowWidth fA) (chains r) last (spliced.distinct r) lastOf
      have width : rowWidth fA last = blkA.instrs.val.length := by simp [rowWidth, sourceInstrs, atA]
      rw [width] at whole
      rw [whole, motion_instrs spliced atRow, List.length_flatMap]
      rfl
    rw [ends, ← moduleAtom, targetCode]
    exact congrArg (some ∘ Block.control) (Option.some.inj loweredOut).symm
  · intro r c d l₁ l₂ split
    obtain ⟨blkA, _, atC, _, _, lowering⟩ := motion_hidden_jump spliced split
    obtain ⟨actualA, sourceCode, loweredA⟩ := codeA.terminator_at atC
    rw [resolveA, lowering] at loweredA
    refine ⟨blkA, atC, ?_, motionPc_next spliced base split atC⟩
    rw [sourceCode, Option.some.inj loweredA]

end Code

/-- **Code motion of a merge.** A splicing production run of `merge_blocks`
on a function of a lowered program yields `f_A` and the output side by side:
the program with `f_A` in place and the program with the output in place
both lower, and the output code at every moved PC is the `f_A` code there. -/
theorem merge_blocks_motion {World : Type} {input : ssa.SsaProgram} {fi : Usize}
    {f output : ssa.SsaFunction} {count : U32} {external : Exports} {source : Program}
    (run : opt.rewrite.merge_blocks f = ok (count, output)) (merged : 0#u32 < count)
    (sourceAt : input.functions.val[fi.val]? = some f)
    (before : CoreToFullSsa.program input external = some source)
    (accepted : ssa.verify.verify_code f = ok 0#u8) (fits : instructionCount f.blocks.val < 2 ^ 32)
    (edgesFit : ∀ graph, ssa.verify.build_segments f = ok graph → graph.slist.val.length < 2 ^ 32)
    (runtime : Runtime World) :
    ∃ (plan : MergeBlocks.Output f output count) (chains : Nat → List Nat) (fs : ssa.SsaFunction)
      (resolved : Slice ssa.ValId) (sameHeader : fs = { f with blocks := fs.blocks })
      (rewritten : RewrittenBlocks resolved f.blocks fs.blocks) (targetA targetOut : Program) (base : Nat),
      opt.rewrite.apply_subst f plan.table.slice = ok (fs, resolved) ∧
      Spliced fs plan.preds output.blocks chains ∧
      CoreToFullSsa.program (absorbedProgram input fi chains fs)
        ((absorbedEdit (chains := chains) sourceAt sameHeader rewritten).pcLayout.exports external) = some targetA ∧
      CoreToFullSsa.program (mergedProgram input fi output)
        ((absorbedEdit (chains := chains) sourceAt sameHeader rewritten).pcLayout.exports external) = some targetOut ∧
      MotionCode targetA targetOut (absorbedFunction chains fs) output chains base := by
  obtain ⟨plan⟩ := MergeBlocks.production_output run
  obtain ⟨chains, fs, resolved, applied, own, held, rewritten, spliced⟩ := merge_substituted_source plan merged
  have sameHeader := (RewriteSubst.apply_subst_rows own).2.1
  have outHeader : output = { f with blocks := output.blocks } := (RewriteSubst.apply_subst_rows applied).2.1
  -- `f → f_A`: the program with `f_A` in place lowers.
  let edit := absorbedEdit (chains := chains) sourceAt sameHeader rewritten
  obtain ⟨code, resolve, link⟩ := linked_reference_function_at before
    (List.mem_of_getElem? sourceAt) edit.selected_locations.1
  have aliases := (merge_resolved_aliases code accepted fits edgesFit run plan runtime applied).1
  obtain ⟨body, lowered⟩ := absorbed_function_lowering held plan.predCounts sourceAt sameHeader rewritten
    code resolve link (fun change => (aliases.rewrite_operand change).1)
  obtain ⟨targetA, afterA⟩ := reference_program_after_edit edit before
    (absorbed_closures sourceAt sameHeader rewritten) ⟨body, lowered⟩
  -- `f_A → output`: the program with the output in place lowers.
  let motion := motionReplacement (chains := chains) sourceAt sameHeader outHeader
  have relocates := motion_relocates sourceAt sameHeader outHeader spliced
  have moved := motion_link_relocation sourceAt sameHeader outHeader spliced afterA
  obtain ⟨codeA, resolveA, linkA⟩ := linked_reference_function_at afterA
    (List.mem_of_getElem? motion.sourceAt) motion.selected_locations.1
  have types : output.val_types = (absorbedFunction chains fs).val_types := by
    rw [outHeader, sameHeader]; rfl
  obtain ⟨bodyOut, loweredOut⟩ := motion_function_lowering held plan.predCounts rewritten spliced types codeA
    resolveA (linkA ▸ moved)
  obtain ⟨targetOut, afterOut⟩ := reference_program_after_replacement motion relocates
    (fun {_ _ _} paired _ _ => by cases relocates _ _ paired; rfl) afterA
    (motion_closures sourceAt sameHeader outHeader spliced afterA) ⟨bodyOut, loweredOut⟩
  rw [identity_exports] at afterOut
  have outAt : (mergedProgram input fi output).functions.val[fi.val]? = some output := by
    have inside := (List.getElem?_eq_some_iff.mp sourceAt).1
    simp only [alloc.vec.Vec.set_val_eq, List.getElem?_set_self inside]
  obtain ⟨codeOut, resolveOut, linkOut⟩ := linked_reference_function_at afterOut
    (List.mem_of_getElem? outAt) motion.selected_locations.2
  refine ⟨plan, chains, fs, resolved, sameHeader, rewritten, targetA, targetOut, motion.referenceBase,
    own, spliced, afterA, afterOut, ?_⟩
  exact motion_code held plan.predCounts rewritten spliced types codeA resolveA codeOut resolveOut
    (by rw [linkA, linkOut]; exact moved)

end BeamcProofs.Opt.Extracted.MergeBlocksEntry
