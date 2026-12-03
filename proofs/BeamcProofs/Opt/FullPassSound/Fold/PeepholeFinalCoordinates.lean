import BeamcProofs.Opt.FullPassSound.Fold.PeepholeChunkSites
import BeamcProofs.Opt.FullPassSound.Gvn.SubstitutionLayout

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Gvn

/-- The actual final substitution retains the width and position of every
emitted instruction, even when an earlier source instruction emitted none. -/
theorem peephole_emitted_instruction {chunks : List (List ssa.SsaInstr)}
    {leading : List ssa.SsaInstr} {before after : alloc.vec.Vec ssa.SsaInstr}
    {aliases : Slice ssa.ValId} {column offset : Nat} {chunk : List ssa.SsaInstr}
    {instruction : ssa.SsaInstr}
    (emission : before.val = leading ++ chunks.flatten)
    (atChunk : chunks[column]? = some chunk)
    (atInstruction : chunk[offset]? = some instruction)
    (rewrites : RewrittenInstructions aliases before after) :
    ∃ output,
      after.val[leading.length + (chunks.take column).flatten.length + offset]? = some output ∧
      opt.ir.instr_subst_uses instruction aliases = ok output := by
  obtain ⟨within, read⟩ := List.getElem?_eq_some_iff.mp atChunk
  have joined := List.take_append_drop column chunks
  rw [List.drop_eq_getElem_cons within, read] at joined
  have contents : before.val =
      (leading ++ (chunks.take column).flatten) ++ (chunk ++ (chunks.drop (column + 1)).flatten) := by
    calc
      before.val = leading ++ chunks.flatten := emission
      _ = leading ++ ((chunks.take column) ++ chunk :: chunks.drop (column + 1)).flatten :=
        congrArg (fun rows => leading ++ rows.flatten) joined.symm
      _ = _ := by simp only [List.flatten_append, List.flatten_cons, List.append_assoc]
  have inside : offset < chunk.length := (List.getElem?_eq_some_iff.mp atInstruction).1
  have found : before.val[leading.length + (chunks.take column).flatten.length + offset]? =
      some instruction := by
    rw [contents, List.getElem?_append_right (by simp only [List.length_append]; omega),
      List.length_append]
    have position : leading.length + (chunks.take column).flatten.length + offset -
        (leading.length + (chunks.take column).flatten.length) = offset := by omega
    rw [position, List.getElem?_append_left inside]
    exact atInstruction
  exact rewrites.2 _ _ found

theorem PeepholeExecution.final_code {input output : ssa.SsaProgram} {fi : Usize}
    {initial final : opt.facts.Facts} (passes : PeepholeExecution input output fi initial final)
    {row : Nat} {block : ssa.SsaBlock}
    (atRow : passes.scanned.blocks.val[row]? = some block) :
    ∃ compiled, passes.updated.blocks.val[row]? = some compiled ∧
      RewrittenBlock passes.resolved block compiled :=
  (production_apply_substitution passes.applied).2.2 row block atRow

end BeamcProofs.Opt.FullPassSound.Fold
