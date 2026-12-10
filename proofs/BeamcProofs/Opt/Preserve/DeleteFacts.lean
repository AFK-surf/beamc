import BeamcProofs.Opt.Preserve.DeleteUses
/-
  **Deleting instructions preserves `VerifiedFacts`.**

  The deleted instructions may carry side exits; what is required is that none of them is a
  charging `RedsCheck`, no kept use reads one of their destinations, and every block holding
  one is reachable. Without reachability the statement is false: in an unreachable block
  `[x = Add a b (fail→t)] [use v] [y = Add a b (fail→t)] [v = …]` the use is vacuously
  preceded, and deleting `y` merges the use's segment with `v`'s, putting the definition
  after the use in one segment.
-/

namespace BeamcProofs.Opt.Preserve

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Ssa
open BeamcProofs.Opt.FullPassSound.Gvn (verifierBlockDefinitions)

theorem delete_preserves {f g : ssa.SsaFunction} {keep : Nat → Nat → Bool} (d : Deletion f g keep)
    (h : VerifiedFacts f) (rows : RowsFit f.blocks.val)
    (keepCharge : ∀ b (hb : b < f.blocks.val.length) i (hi : i < f.blocks.val[b].instrs.val.length),
      IsCharge f.blocks.val[b].instrs.val[i] → keep b i = true)
    (reachDel : ∀ G, ssa.verify.build_segments f = ok G →
      ∀ b (hb : b < f.blocks.val.length) i (hi : i < f.blocks.val[b].instrs.val.length),
        keep b i = false → Reachable G (blockBase f b))
    (unusedI : ∀ b (hb : b < f.blocks.val.length) i (hi : i < f.blocks.val[b].instrs.val.length),
      keep b i = true → ∀ uses,
      ssa.verify.instr_uses f.blocks.val[b].instrs.val[i] (alloc.vec.Vec.new _) = ok uses →
      ∀ v ∈ uses.val, ¬ DeletedDef f keep v)
    (unusedT : ∀ b (hb : b < f.blocks.val.length) uses,
      ssa.verify.term_uses f.blocks.val[b].term (alloc.vec.Vec.new _) = ok uses →
      ∀ v ∈ uses.val, ¬ DeletedDef f keep v) :
    VerifiedFacts g ∧ RowsFit g.blocks.val := by
  obtain ⟨G, defs, runF, hcol, _, _⟩ := h.dom
  have rowsG := d.rows rows
  obtain ⟨G', runG⟩ := d.build_segments runF rows
  have fitsF : FullPassSound.Gvn.instructionCount f.blocks.val < 2 ^ 32 := so_instr_sum_lt rows
  have fitsG : FullPassSound.Gvn.instructionCount g.blocks.val < 2 ^ 32 := so_instr_sum_lt rowsG
  obtain ⟨distinct, inRange⟩ := FullPassSound.Gvn.collect_defs_layout
    (FullPassSound.Gvn.verifier_definition_nodes_fit runF fitsF) hcol
  have sub := d.defs_sublist
  have distinctG := sub.nodup distinct
  have inRangeG : ∀ v ∈ g.blocks.val.flatMap verifierBlockDefinitions,
      v.val < g.val_types.val.length := by
    intro v hv
    rw [d.val_types]
    exact inRange v (sub.subset hv)
  obtain ⟨defs', hcol', complete'⟩ := collect_defs_complete
    (FullPassSound.Gvn.verifier_definition_nodes_fit runG fitsG) (collect_defs_segments runG rowsG)
    distinctG inRangeG
  have sound' := collect_defs_sound g G' defs' hcol'
  refine ⟨⟨d.struct h.struct, by rw [d.length]; exact h.blocks, ?_, ?_⟩, rowsG⟩
  · obtain ⟨pos, hp⟩ := h.reds
    exact ⟨pos, d.reds keepCharge hp⟩
  · exact ⟨G', defs', runG, hcol', sound', d.delete_uses h runF runG rows (reachDel G runF) hcol
      sound' distinctG complete' unusedI unusedT⟩

end BeamcProofs.Opt.Preserve
