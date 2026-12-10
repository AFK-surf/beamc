import BeamcProofs.Opt.Preserve.MergeUses
import BeamcProofs.Opt.Preserve.MergeShape
/-
  A splice preserves `VerifiedFacts`.
-/

namespace BeamcProofs.Opt.Preserve

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Ssa
open BeamcProofs.Opt.FullPassSound.Gvn (verifierBlockDefinitions)

/-- **Splicing preserves `VerifiedFacts`.** The output `g` of a splice of `fs` (rows of chains of
`fs` blocks, absorbed rows emptied) has the facts, provided every block of `fs` is reachable and
no use of `fs` reads a parameter of an absorbed block. -/
theorem splice_preserves {fs g : ssa.SsaFunction} {preds : alloc.vec.Vec U32}
    {chains : Nat → List Nat} (h : VerifiedFacts fs) (rows : RowsFit fs.blocks.val)
    (reach : AllReachable fs)
    (held : Extracted.MergeBlocksEntry.Spliced fs preds g.blocks chains)
    (header : g = { fs with blocks := g.blocks })
    (ids : ∀ r (hr : r < g.blocks.val.length) (hr' : r < fs.blocks.val.length),
      g.blocks.val[r].id = fs.blocks.val[r].id)
    (incoming : AbsorbedIncoming fs chains)
    (armsOk : ∀ blk ∈ fs.blocks.val, ∃ arms, opt.ir.term_arms blk.term (alloc.vec.Vec.new _) = ok arms)
    (keptI : ∀ b (hb : b < fs.blocks.val.length) i (hi : i < fs.blocks.val[b].instrs.val.length) uses,
      ssa.verify.instr_uses fs.blocks.val[b].instrs.val[i] (alloc.vec.Vec.new _) = ok uses →
      ∀ v ∈ uses.val, ¬ AbsorbedValue fs chains v)
    (keptT : ∀ b (hb : b < fs.blocks.val.length) uses,
      ssa.verify.term_uses fs.blocks.val[b].term (alloc.vec.Vec.new _) = ok uses →
      ∀ v ∈ uses.val, ¬ AbsorbedValue fs chains v) :
    VerifiedFacts g ∧ RowsFit g.blocks.val := by
  obtain ⟨struct, blocks, reds, rowsG, G', runG⟩ :=
    splice_shape h rows held header ids incoming armsOk
  obtain ⟨G, defs, runF, hcol, _, _⟩ := h.dom
  have cx : SpliceCtx fs g preds chains := ⟨held, incoming, armsOk, rows, rowsG, h.struct.1.1⟩
  have fitsF : FullPassSound.Gvn.instructionCount fs.blocks.val < 2 ^ 32 := so_instr_sum_lt rows
  have fitsG : FullPassSound.Gvn.instructionCount g.blocks.val < 2 ^ 32 := so_instr_sum_lt rowsG
  obtain ⟨distinct, inRange⟩ := FullPassSound.Gvn.collect_defs_layout
    (FullPassSound.Gvn.verifier_definition_nodes_fit runF fitsF) hcol
  obtain ⟨l, hperm, hsub⟩ := splice_defs_subperm held
  have distinctG := hperm.nodup_iff.mp (hsub.nodup distinct)
  have vt : g.val_types = fs.val_types := by rw [header]
  have inRangeG : ∀ v ∈ g.blocks.val.flatMap verifierBlockDefinitions,
      v.val < g.val_types.val.length := fun v hv => by
    rw [vt]; exact inRange v (hsub.subset (hperm.mem_iff.mpr hv))
  obtain ⟨defs', hcol', complete'⟩ := collect_defs_complete
    (FullPassSound.Gvn.verifier_definition_nodes_fit runG fitsG) (collect_defs_segments runG rowsG)
    distinctG inRangeG
  have sound' := collect_defs_sound g G' defs' hcol'
  exact ⟨⟨struct, blocks, reds, G', defs', runG, hcol', sound',
    cx.splice_uses h reach runF runG hcol sound' distinctG complete' keptI keptT⟩, rowsG⟩

end BeamcProofs.Opt.Preserve
