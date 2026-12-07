import BeamcProofs.Opt.Extracted.MergeBlocksLayout
import BeamcProofs.Opt.Extracted.RewriteSubstTotal
/-
  The production `merge_blocks` output is the splice of the substituted source.

  Running the production `apply_subst` on the source function itself, with the
  table of the merge plan, succeeds (`RewriteSubst.apply_subst_total`) and
  resolves the same table. The merge output rows are then the chains of the
  substituted source blocks. This intermediate function splits the merge
  simulation in two: substitution in place, then pure code motion.
-/

namespace BeamcProofs.Opt.Extracted.MergeBlocksEntry

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.Opt.FullPassSound.Gvn (RewrittenBlocks RewrittenBlock RewrittenInstructions
  production_apply_substitution)

/-- The production rewrite of one instruction. -/
noncomputable def substInstr (aliases : Slice ssa.ValId) (instruction : ssa.SsaInstr) : ssa.SsaInstr :=
  Classical.choose (RewriteSubst.instr_subst_total instruction aliases)

theorem substInstr_spec (aliases : Slice ssa.ValId) (instruction : ssa.SsaInstr) :
    opt.ir.instr_subst_uses instruction aliases = ok (substInstr aliases instruction) :=
  Classical.choose_spec (RewriteSubst.instr_subst_total instruction aliases)

theorem RewrittenInstructions.map_eq {aliases : Slice ssa.ValId} {old new : alloc.vec.Vec ssa.SsaInstr}
    (rewritten : RewrittenInstructions aliases old new) : new.val = old.val.map (substInstr aliases) := by
  apply List.ext_getElem?
  intro index
  rw [List.getElem?_map]
  cases atOld : old.val[index]? with
  | none =>
    have outside := List.getElem?_eq_none_iff.mp atOld
    exact List.getElem?_eq_none_iff.mpr (rewritten.1 ▸ outside)
  | some instruction =>
    obtain ⟨out, atNew, run⟩ := rewritten.2 index instruction atOld
    rw [atNew, Option.map_some, Result.ok_injective (run.symm.trans (substInstr_spec aliases instruction))]

private theorem jump_shape {term : ssa.SsaTerm} {aliases : Slice ssa.ValId} {target : ssa.BlockId}
    {args : alloc.vec.Vec ssa.ValId} {out : ssa.SsaTerm}
    (shape : term = .Jump target args) (run : opt.ir.term_subst_uses term aliases = ok out) :
    ∃ args', out = .Jump target args' := by
  subst shape
  simp only [opt.ir.term_subst_uses, lift, alloc.vec.Vec.deref_mut, bind_ok] at run
  obtain ⟨rewritten, _, run⟩ := (bind_eq_ok _ _ _).mp run
  cases Result.ok_injective run
  exact ⟨_, rfl⟩

private theorem unreachable_shape {aliases : Slice ssa.ValId} {out : ssa.SsaTerm}
    (run : opt.ir.term_subst_uses .Unreachable aliases = ok out) : out = .Unreachable := by
  simp only [opt.ir.term_subst_uses] at run
  exact (Result.ok_injective run).symm

/-- Substitution commutes with splicing: if the rows are chains of the
source blocks, the rewritten rows are the same chains of the rewritten
source blocks. -/
theorem Spliced.rewritten {f fs : ssa.SsaFunction} {preds : alloc.vec.Vec U32}
    {rows out : alloc.vec.Vec ssa.SsaBlock} {chains : Nat → List Nat} {aliases : Slice ssa.ValId}
    (held : Spliced f preds rows chains)
    (source : RewrittenBlocks aliases f.blocks fs.blocks) (target : RewrittenBlocks aliases rows out) :
    Spliced fs preds out chains := by
  have sourceAt : ∀ {c : Nat} {blk : ssa.SsaBlock}, f.blocks.val[c]? = some blk →
      ∃ blk', fs.blocks.val[c]? = some blk' ∧ RewrittenBlock aliases blk blk' :=
    fun found => source.2 _ _ found
  have sourceCode : ∀ c, sourceInstrs fs c = (sourceInstrs f c).map (substInstr aliases) := by
    intro c
    cases atC : f.blocks.val[c]? with
    | none =>
      have outside := List.getElem?_eq_none_iff.mp atC
      have outside' : fs.blocks.val[c]? = none := List.getElem?_eq_none_iff.mpr (source.1 ▸ outside)
      simp [sourceInstrs, atC, outside']
    | some blk =>
      obtain ⟨blk', at', same⟩ := sourceAt atC
      simp [sourceInstrs, atC, at', RewrittenInstructions.map_eq same.code]
  have rowAt : ∀ {r : Nat} {row' : ssa.SsaBlock}, out.val[r]? = some row' →
      ∃ row, rows.val[r]? = some row ∧ RewrittenBlock aliases row row' := by
    intro r row' found
    have inside : r < rows.val.length := target.1 ▸ (List.getElem?_eq_some_iff.mp found).1
    obtain ⟨other, at', same⟩ := target.2 r _ (List.getElem?_eq_getElem inside)
    cases Option.some.inj (at'.symm.trans found)
    exact ⟨_, List.getElem?_eq_getElem inside, same⟩
  refine ⟨target.1.trans held.length |>.trans source.1.symm, ?_, ?_, ?_, held.distinct, ?_, ?_, held.unique⟩
  · intro r row' found
    obtain ⟨row, atRow, same⟩ := rowAt found
    rcases held.shape r row atRow with ⟨empty, emptied⟩ | ⟨rest, last, lastBlk, blk, chain, lastIs, atLast,
      termIs, atR, params, ident⟩
    · refine .inl ⟨empty, ?_, ?_⟩
      · rw [same.params]; exact emptied.1
      · have term := same.term
        rw [emptied.2] at term
        exact unreachable_shape term
    · obtain ⟨lastBlk', atLast', lastSame⟩ := sourceAt atLast
      obtain ⟨blk', atR', rSame⟩ := sourceAt atR
      refine .inr ⟨rest, last, lastBlk', blk', chain, lastIs, atLast', ?_, atR', ?_, ?_⟩
      · have term := same.term
        rw [termIs] at term
        exact Result.ok_injective (term.symm.trans lastSame.term)
      · rw [same.params, params, rSame.params]
      · rw [same.id, ident, rSame.id]
  · intro r row' found
    obtain ⟨row, atRow, same⟩ := rowAt found
    rw [RewrittenInstructions.map_eq same.code, held.instrs r row atRow, List.map_flatMap]
    exact List.flatMap_congr (fun c _ => (sourceCode c).symm)
  · intro r
    refine (held.links r).imp ?_
    rintro c d ⟨blk, target', args, atC, jump, named, one, nonEntry⟩
    obtain ⟨blk', atC', same⟩ := sourceAt atC
    obtain ⟨args', shape⟩ := jump_shape jump same.term
    exact ⟨blk', target', args', atC', shape, named, one, nonEntry⟩
  · intro r c member
    rw [source.1]
    exact held.inside r c member
  · intro c inside
    exact held.cover c (source.1 ▸ inside)

private theorem resolve_deterministic {table first second : Slice ssa.ValId}
    (one : opt.rewrite.resolve_subst table = ok first) (two : opt.rewrite.resolve_subst table = ok second) :
    first = second := Result.ok_injective (one.symm.trans two)

/-- The substituted source for given chains of the plan rows. -/
theorem merge_substituted_source_of {f output : ssa.SsaFunction} {count : U32}
    (plan : MergeBlocks.Output f output count) (merged : 0#u32 < count) {chains : Nat → List Nat}
    (held : Spliced f plan.preds plan.rows chains) :
    ∃ (fs : ssa.SsaFunction) (resolved : Slice ssa.ValId),
      opt.rewrite.apply_subst { f with blocks := plan.rows } plan.table.slice = ok (output, resolved) ∧
      opt.rewrite.apply_subst f plan.table.slice = ok (fs, resolved) ∧
      RewrittenBlocks resolved f.blocks fs.blocks ∧
      Spliced fs plan.preds output.blocks chains := by
  obtain ⟨resolved, applied⟩ : ∃ resolved,
      opt.rewrite.apply_subst { f with blocks := plan.rows } plan.table.slice = ok (output, resolved) := by
    rcases plan.finish with ⟨_, resolved, applied⟩ | ⟨untouched, _⟩
    · exact ⟨resolved, applied⟩
    · exact (untouched merged).elim
  obtain ⟨⟨fs, resolved'⟩, run⟩ := RewriteSubst.apply_subst_total f plan.table.slice
  obtain ⟨outResolving, outRows⟩ := production_apply_substitution applied
  obtain ⟨sourceResolving, sourceRows⟩ := production_apply_substitution run
  cases resolve_deterministic sourceResolving outResolving
  exact ⟨fs, _, applied, run, sourceRows, held.rewritten sourceRows outRows⟩

/-- **Substituted source of a merge.** A production run that splices has an
intermediate function `fs`: the production substitution of the source with
the plan's table. It resolves the same table as the run, rewrites each
source block in place, and the output rows are chains of its blocks. -/
theorem merge_substituted_source {f output : ssa.SsaFunction} {count : U32}
    (plan : MergeBlocks.Output f output count) (merged : 0#u32 < count) :
    ∃ (chains : Nat → List Nat) (fs : ssa.SsaFunction) (resolved : Slice ssa.ValId),
      opt.rewrite.apply_subst { f with blocks := plan.rows } plan.table.slice = ok (output, resolved) ∧
      opt.rewrite.apply_subst f plan.table.slice = ok (fs, resolved) ∧
      Spliced f plan.preds plan.rows chains ∧
      RewrittenBlocks resolved f.blocks fs.blocks ∧
      Spliced fs plan.preds output.blocks chains := by
  obtain ⟨chains, held⟩ := MergeBlocks.Output.spliced plan
  obtain ⟨fs, resolved, applied, run, rewritten, spliced⟩ := merge_substituted_source_of plan merged held
  exact ⟨chains, fs, resolved, applied, run, held, rewritten, spliced⟩

/-- The production entry point: every splicing `merge_blocks` run factors
through the substituted source. -/
theorem merge_blocks_substituted_source {f output : ssa.SsaFunction} {count : U32}
    (run : opt.rewrite.merge_blocks f = ok (count, output)) (merged : 0#u32 < count) :
    ∃ (plan : MergeBlocks.Output f output count) (chains : Nat → List Nat) (fs : ssa.SsaFunction)
      (resolved : Slice ssa.ValId),
      opt.rewrite.apply_subst { f with blocks := plan.rows } plan.table.slice = ok (output, resolved) ∧
      opt.rewrite.apply_subst f plan.table.slice = ok (fs, resolved) ∧
      Spliced f plan.preds plan.rows chains ∧
      RewrittenBlocks resolved f.blocks fs.blocks ∧
      Spliced fs plan.preds output.blocks chains := by
  obtain ⟨plan⟩ := MergeBlocks.production_output run
  obtain ⟨chains, fs, resolved, facts⟩ := merge_substituted_source plan merged
  exact ⟨plan, chains, fs, resolved, facts⟩

end BeamcProofs.Opt.Extracted.MergeBlocksEntry
