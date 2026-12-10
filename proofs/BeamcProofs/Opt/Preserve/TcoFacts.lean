import BeamcProofs.Opt.Preserve.TcoUses
/-
  `opt.tco.tco` preserves `VerifiedFacts`.
-/

namespace BeamcProofs.Opt.Preserve

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Ssa
open BeamcProofs.Opt.Extracted.TcoConcrete (TcoConcreteEdit tco_concrete_output)

/-- One transforming tco edit preserves `VerifiedFacts`. The size of the output is a premise
(`SizeOK`, an open premise on the output of a growing pass). -/
theorem tco_edit_preserves {p q : ssa.SsaProgram} {fi : Usize} (edit : TcoConcreteEdit p q fi)
    (h : VerifiedFacts edit.original) (rows : RowsFit edit.original.blocks.val)
    (size : SizeOK edit.rewritten) :
    VerifiedFacts edit.rewritten := by
  obtain ⟨struct, blocks, reds, rowsG, ⟨G', runG⟩, nodupG, inRangeG⟩ :=
    tco_shape edit h rows size
  obtain ⟨G, defs, runF, hcol, _, _⟩ := h.dom
  have fitsG : FullPassSound.Gvn.instructionCount edit.rewritten.blocks.val < 2 ^ 32 :=
    so_instr_sum_lt rowsG
  obtain ⟨defs', hcol', complete'⟩ := collect_defs_complete
    (FullPassSound.Gvn.verifier_definition_nodes_fit runG fitsG) (collect_defs_segments runG rowsG)
    nodupG inRangeG
  have sound' := collect_defs_sound _ G' defs' hcol'
  exact ⟨struct, blocks, reds, G', defs', runG, hcol', sound',
    tco_uses edit h runF runG rows rowsG hcol sound' nodupG complete'⟩

/-- **`opt.tco.tco` preserves `VerifiedFacts`** of the function it rewrites; the other functions
are unchanged.

`rewrite_tail` turns a self tail call into a jump only when its arguments pass the verifier's
own `check_args_types` against the old entry's parameters, so every new jump is well formed;
a self tail call that does not fit stays a tail call. The output's size bounds (`SizeOK`) are
an open premise on the output of a growing pass. -/
theorem tco_preserves {p q : ssa.SsaProgram} {fi : Usize} {fx fx' : opt.facts.Facts} {count : U32}
    (run : opt.tco.tco p fi fx = ok (count, q, fx'))
    (hblksBound : ∀ f, p.functions.val[fi.val]? = some f → f.blocks.val.length ≤ U32.max)
    (hvtBound : ∀ f eb, p.functions.val[fi.val]? = some f → f.blocks.val[0]? = some eb →
      f.val_types.val.length + eb.params.val.length ≤ U32.max)
    {f : ssa.SsaFunction} (hf : p.functions.val[fi.val]? = some f)
    (h : VerifiedFacts f) (rows : RowsFit f.blocks.val)
    (size : ∀ g, q.functions.val[fi.val]? = some g → SizeOK g) :
    ∀ g, q.functions.val[fi.val]? = some g → VerifiedFacts g := by
  intro g hg
  rcases tco_concrete_output hblksBound hvtBound run with ⟨_, rfl, _⟩ | ⟨⟨edit⟩⟩
  · rw [hf] at hg; cases Option.some.inj hg; exact h
  · have hfo : edit.original = f := Option.some.inj (edit.sourceFn.symm.trans hf)
    subst hfo
    have hgr : g = edit.rewritten := by
      rw [edit.qEq] at hg
      have hin := (List.getElem?_eq_some_iff.mp edit.sourceFn).1
      simp only [alloc.vec.Vec.set_val_eq, List.getElem?_set_self hin] at hg
      exact (Option.some.inj hg).symm
    subst hgr
    exact tco_edit_preserves edit h rows (size _ hg)

end BeamcProofs.Opt.Preserve
