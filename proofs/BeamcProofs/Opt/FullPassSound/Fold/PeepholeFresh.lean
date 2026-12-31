import BeamcProofs.Opt.FullPassSound.Fold.PeepholeBlocks
import BeamcProofs.Opt.FullPassSound.Gvn.SubstitutionLayout

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok push_ok cast_usize)
open BeamcProofs.Opt.Escape (vidx_mut_ok)

/-- Allocation in the actual Peephole inserts one new value type and one
new fact, leaving the code, function ABI and other fact rows intact. -/
theorem new_value_shape {f updated : ssa.SsaFunction} {facts learned : opt.facts.Facts}
    {fi : Usize} {ty : ssa.ValType} {fact : witness.ValFact} {id : ssa.ValId}
    (run : opt.rewrite.new_val f facts fi ty fact = ok (id, updated, learned)) :
    id = UScalar.cast .U32 f.val_types.len ∧
    updated.val_types.val = f.val_types.val ++ [ty] ∧
    { updated with val_types := f.val_types } = f ∧
    ∃ old new,
      facts.vals.val[fi.val]? = some old ∧ new.val = old.val ++ [fact] ∧
      learned = { facts with vals := facts.vals.set fi new } := by
  unfold opt.rewrite.new_val at run
  simp only [lift, bind_ok] at run
  rw [bind_eq_ok] at run
  obtain ⟨types, extended, run⟩ := run
  rw [bind_eq_ok] at run
  obtain ⟨facts', pushed, run⟩ := run
  cases Result.ok_injective run
  refine ⟨rfl, push_ok _ _ _ extended, rfl, ?_⟩
  unfold opt.facts.Facts.push_val at pushed
  rw [bind_eq_ok] at pushed
  obtain ⟨⟨old, put⟩, located, pushed⟩ := pushed
  change Std.bind (alloc.vec.Vec.push old fact) _ = _ at pushed
  rw [bind_eq_ok] at pushed
  obtain ⟨new, appended, pushed⟩ := pushed
  obtain ⟨inside, original, rfl⟩ := vidx_mut_ok _ _ _ _ located
  exact ⟨old, new, List.getElem?_eq_some_iff.mpr ⟨inside, original.symm⟩,
    push_ok _ _ _ appended, (Result.ok_injective pushed).symm⟩

/-- Original IDs keep their types when the production rule allocates a raw
operand or an intermediate arithmetic result. -/
theorem new_value_preserves_type {f updated : ssa.SsaFunction} {facts learned : opt.facts.Facts}
    {fi : Usize} {ty : ssa.ValType} {fact : witness.ValFact} {id : ssa.ValId}
    (run : opt.rewrite.new_val f facts fi ty fact = ok (id, updated, learned))
    {old : Nat} {oldType : ssa.ValType} (read : f.val_types.val[old]? = some oldType) :
    updated.val_types.val[old]? = some oldType := by
  rw [(new_value_shape run).2.1, List.getElem?_append_left (List.getElem?_eq_some_iff.mp read).1]
  exact read

theorem PeepholeExecution.rewritten_blocks {input output : ssa.SsaProgram} {fi : Usize}
    {initial final : opt.facts.Facts} (run : PeepholeExecution input output fi initial final) :
    opt.rewrite.resolve_subst run.completed.slice = ok run.resolved ∧
      Gvn.RewrittenBlocks run.resolved run.scanned.blocks run.updated.blocks :=
  Gvn.production_apply_substitution run.applied

end BeamcProofs.Opt.FullPassSound.Fold
