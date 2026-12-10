import BeamcProofs.Opt.Preserve.SchedulePrecede
import BeamcProofs.Opt.Preserve.SegEdges
/-
  `schedule_coalesce_adjacent_arith` preserves `VerifiedFacts`.
-/

namespace BeamcProofs.Opt.Preserve

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Ssa
open BeamcProofs.Opt.FullPassSound.Gvn (verifierDestinations verifierBlockDefinitions instructionCount)

theorem SwapFacts.setting {f g : ssa.SsaFunction} (sw : SwapFacts f g) :
    ∃ r j blk leftDst rightDst exit, SwapSetting f g r j blk leftDst rightDst exit := by
  obtain ⟨row, j, blk, l', leftDst, rightDst, lL, rL, lR, rR, exit, blockAt, inside, arithL,
    arithR, indepL, indepR, _, length', at', others, ⟨blk', hblk', hid, hpar, hterm, hins⟩, hlen,
    _⟩ := sw
  have hrow := (List.getElem?_eq_some_iff.mp blockAt).1
  have hblk : f.blocks.val[row] = blk := (List.getElem?_eq_some_iff.mp blockAt).2
  have hget : ∀ b (hf : b < f.blocks.val.length) (hg : b < g.blocks.val.length),
      g.blocks.val[b] = if b = row then blk' else f.blocks.val[b] := by
    intro b hf hg
    split
    · rename_i e; subst e
      exact Option.some.inj ((List.getElem?_eq_getElem hg).symm.trans hblk')
    · rename_i e
      exact Option.some.inj ((List.getElem?_eq_getElem hg).symm.trans
        ((others b e).trans (List.getElem?_eq_getElem hf)))
  refine ⟨row, j, blk, leftDst, rightDst, exit, ⟨blockAt, inside, arithL.edge, arithR.edge,
    arithL.dests, arithR.dests, hlen, fun b hf hg => ?_, fun b hf hg e => ?_, fun hg => ?_,
    fun hg i hi => ?_, fun b hf hg => ?_, fun u hu => ?_, fun u hu => ?_⟩⟩
  · rw [hget b hf hg]; split
    · rename_i e; subst e; rw [hblk]; exact hpar
    · rfl
  · rw [hget b hf hg, if_neg e]
  · rw [hget row hrow hg, if_pos rfl, hins, length']
  · rw [hget row hrow hg, if_pos rfl, hins]; exact at' i (by omega)
  · rw [hget b hf hg]; split
    · rename_i e; subst e; rw [hblk]; exact hterm
    · rfl
  · obtain ⟨u0, h0, v0⟩ := arithL.uses
    rw [h0] at hu; cases Result.ok_injective hu
    rw [v0]; exact indepR
  · obtain ⟨u0, h0, v0⟩ := arithR.uses
    rw [h0] at hu; cases Result.ok_injective hu
    rw [v0]; exact indepL


/-- A successful edge loop ran `term_succs` on every terminator. -/
theorem loop2_term_succs (v : alloc.vec.Vec ssa.SsaBlock) (nb : Std.Usize)
    (base : alloc.vec.Vec Std.U32) (hnb : nb.val = v.val.length) :
    ∀ (n : Nat) (b : Std.Usize) (sstart slist : alloc.vec.Vec Std.U32) out,
      nb.val - b.val = n →
      ssa.verify.build_segments_loop2 v nb base b sstart slist = ok out →
      ∀ i (hi : i < v.val.length), b.val ≤ i →
        ∃ ts, ssa.verify.term_succs v.val[i].term (alloc.vec.Vec.new _) = ok ts := by
  intro n
  induction n with
  | zero => intro b sstart slist out hn _ i hi hbi; omega
  | succ n ih =>
    intro b sstart slist out hn run i hi hbi
    have hlt : b < nb := by scalar_tac
    have hbv : b.val < v.val.length := by omega
    have hiv := vec_index_ok v b hbv
    rw [loop2_unfold] at run
    simp only [ssa.verify.build_segments_loop2.body, hlt, ↓reduceIte, hiv, loop2_inner_zero,
      lift] at run
    obtain ⟨r0, hr, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨blk, hblk, hr⟩ := (bind_eq_ok _ _ _).mp hr
    obtain ⟨_, _, hr⟩ := (bind_eq_ok _ _ _).mp hr
    obtain ⟨sstart1, _, hr⟩ := (bind_eq_ok _ _ _).mp hr
    obtain ⟨⟨sstart2, slist1, st⟩, hl0, hr⟩ := (bind_eq_ok _ _ _).mp hr
    obtain ⟨st0, _, hl0⟩ := (bind_eq_ok _ _ _).mp hl0
    have hst : st = blk.term := by
      have := Result.ok_injective hl0
      simp only [Prod.mk.injEq] at this
      exact this.2.2.symm
    have hblkv : blk = v.val[b.val] := (Result.ok_injective hblk).symm
    simp only [uncurry] at hr
    obtain ⟨ts, hts, hr⟩ := (bind_eq_ok _ _ _).mp hr
    obtain ⟨slist2, _, hr⟩ := (bind_eq_ok _ _ _).mp hr
    obtain ⟨b1, hb1, hr⟩ := (bind_eq_ok _ _ _).mp hr
    cases Result.ok_injective hr
    rw [hst, hblkv] at hts
    by_cases e : i = b.val
    · subst e; exact ⟨ts, hts⟩
    · have hb1v : b1.val = b.val + 1 := by
        have := UScalar.add_equiv b 1#usize
        rw [hb1] at this; simp at this; omega
      exact ih b1 _ _ out (by omega) run i hi (by omega)

/-- Every terminator of a function whose segments were built has a target list that fits. -/
theorem build_segments_small {f : ssa.SsaFunction} {G : ssa.verify.SegGraph}
    (run : ssa.verify.build_segments f = ok G) :
    ∀ i (hi : i < f.blocks.val.length), (termTargets f.blocks.val[i].term).length ≤ Usize.max := by
  unfold ssa.verify.build_segments at run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨_, _, _, _⟩, _, run⟩ := (bind_eq_ok _ _ _).mp run
  simp only [lift, bind_ok] at run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨_, _⟩, hloop2, _⟩ := (bind_eq_ok _ _ _).mp run
  intro i hi
  obtain ⟨ts, hts⟩ := loop2_term_succs f.blocks _ _ (by simp) _ 0#usize _ _ _ rfl hloop2 i hi
    (Nat.zero_le _)
  rw [← term_succs_targets_of_ok hts, List.length_map]
  exact ts.property


/-- The edges around a swap of two instructions that share the exception edge to `t`. -/
theorem swap_edges {f g : ssa.SsaFunction} {G : ssa.verify.SegGraph}
    (spec : BuildSegmentsSpec f G) (ef : SegEdgeFacts f G) (struct : StructOK f)
    {r j : Nat} {blk : ssa.SsaBlock} {leftDst rightDst : ssa.ValId} {exit : Option ssa.BlockId}
    (sw : SwapSetting f g r j blk leftDst rightDst exit) {t : ssa.BlockId} (hex : exit = some t) :
    SwapEdges G (blockBase f r + segOffset blk.instrs.val j) (blockBase f t.val) := by
  have hr := sw.hrow
  have hblk := sw.blk_eq
  have inside : j + 1 < (f.blocks.val[r]'hr).instrs.val.length := by rw [hblk]; exact sw.inside
  rw [show blk.instrs.val = (f.blocks.val[r]'hr).instrs.val by rw [hblk]]
  have eL : edgeOf ((f.blocks.val[r]'hr).instrs.val[j]'(by omega)) = some t := by
    have := sw.eL; simp only [← hblk] at this; rw [this, hex]
  have eR : edgeOf (f.blocks.val[r]'hr).instrs.val[j + 1] = some t := by
    have := sw.eR; simp only [← hblk] at this; rw [this, hex]
  obtain ⟨s1, s2⟩ := seg_steps inside
  have c1 : segEdgeCount ((f.blocks.val[r]'hr).instrs.val[j]'(by omega)) = 1 := by
    simp [segEdgeCount, eL]
  have c2 : segEdgeCount (f.blocks.val[r]'hr).instrs.val[j + 1] = 1 := by
    simp [segEdgeCount, eR]
  have hfull := segOffset_mono (instrs := (f.blocks.val[r]'hr).instrs.val)
    (show j + 2 ≤ (f.blocks.val[r]'hr).instrs.val.length by omega)
  obtain ⟨ht, _⟩ := (struct.2 r hr).2 j (by omega) t eL
  refine ⟨fun src he => ?_, fun src he => ?_, fun dst he => ?_, ?_, ?_, ?_, ?_⟩
  · exact ef.intoMid r hr _ (by omega) src he
  · have := ef.intoMid r hr (segOffset (f.blocks.val[r]'hr).instrs.val j + 1) (by omega) src
      (by rw [show blockBase f r + (segOffset (f.blocks.val[r]'hr).instrs.val j + 1) + 1 =
        blockBase f r + segOffset (f.blocks.val[r]'hr).instrs.val j + 2 by omega]; exact he)
    omega
  · have := ef.outMid r hr (j + 1) inside t eR dst (by rw [s1, c1, ← Nat.add_assoc]; exact he)
    rw [s1, c1] at this; omega
  · exact spec.fail_edge r hr j (by omega) t eL ht
  · exact spec.intra_edge r hr _ (by omega)
  · have := spec.intra_edge r hr (segOffset (f.blocks.val[r]'hr).instrs.val j + 1) (by omega)
    rwa [show blockBase f r + (segOffset (f.blocks.val[r]'hr).instrs.val j + 1) =
      blockBase f r + segOffset (f.blocks.val[r]'hr).instrs.val j + 1 by omega,
      show blockBase f r + segOffset (f.blocks.val[r]'hr).instrs.val j + 1 + 1 =
        blockBase f r + segOffset (f.blocks.val[r]'hr).instrs.val j + 2 by omega] at this
  · intro e
    have := node_same_block (List.getElem?_eq_getElem ht) (List.getElem?_eq_getElem hr)
      (Nat.zero_le _) (show j + 1 ≤ (f.blocks.val[r]'hr).instrs.val.length by omega)
      (by rw [segOffset_zero, s1, c1]; omega)
    subst this
    omega

/-- One accepted swap preserves the facts and the row budget. -/
theorem schedule_step {f g : ssa.SsaFunction}
    (sw : Extracted.ScheduleArithmetic.Swap f g) (h : VerifiedFacts f) (rows : RowsFit f.blocks.val) :
    VerifiedFacts g ∧ RowsFit g.blocks.val := by
  have ef : ∀ G, ssa.verify.build_segments f = ok G → SegEdgeFacts f G :=
    fun _ run => seg_edge_facts run rows
  have sf := swap_facts sw
  obtain ⟨io, struct, blocks, reds, rowsG, hsk, hperm⟩ := swap_basic sf h rows
  obtain ⟨r, j, blk, leftDst, rightDst, exit, st⟩ := sf.setting
  obtain ⟨G, defs, runF, hcol, _, hall⟩ := h.dom
  obtain ⟨G', runG, _, hss, hsl, _, _⟩ :=
    build_segments_skeleton runF io.length hsk rows rowsG (build_segments_small runF)
  have specF := build_segments_sound (so_instr_sum_lt rows) runF
  have specG := build_segments_sound (so_instr_sum_lt rowsG) runG
  have fitsF : instructionCount f.blocks.val < 2 ^ 32 := so_instr_sum_lt rows
  have fitsG : instructionCount g.blocks.val < 2 ^ 32 := so_instr_sum_lt rowsG
  obtain ⟨distinct, inRange⟩ := FullPassSound.Gvn.collect_defs_layout
    (FullPassSound.Gvn.verifier_definition_nodes_fit runF fitsF) hcol
  have distinctG := hperm.nodup_iff.mpr distinct
  have inRangeG : ∀ v ∈ g.blocks.val.flatMap verifierBlockDefinitions,
      v.val < g.val_types.val.length := fun v hv => by
    rw [io.val_types]; exact inRange v (hperm.subset hv)
  obtain ⟨defs', hcol', complete'⟩ := collect_defs_complete
    (FullPassSound.Gvn.verifier_definition_nodes_fit runG fitsG) (collect_defs_segments runG rowsG)
    distinctG inRangeG
  have sound' := collect_defs_sound g G' defs' hcol'
  have walks : ∀ n path, SegmentWalk G' n path → SegmentWalk G n path :=
    fun _ _ hw => segmentWalk_of_edges (fun a b he => by
      rw [segmentEdge_congr hss hsl] at he; exact he) hw
  exact ⟨⟨struct, blocks, reds, G', defs', runG, hcol', sound',
    st.uses_precede runG specF specG rows rowsG walks sound' distinctG complete'
      (fun t hex => swap_edges specF (ef G runF) h.struct st hex) hall⟩, rowsG⟩

/-- **`schedule_coalesce_adjacent_arith` preserves `VerifiedFacts`** (and the row budget). -/
theorem schedule_preserves {f g : ssa.SsaFunction} {count : U32} (h : VerifiedFacts f)
    (rows : RowsFit f.blocks.val)
    (run : opt.rewrite.schedule_coalesce_adjacent_arith f = ok (count, g)) :
    VerifiedFacts g ∧ RowsFit g.blocks.val := by
  have hist := Extracted.ScheduleArithmetic.schedule_history run
  clear run
  induction hist with
  | refl => exact ⟨h, rows⟩
  | tail _ hs ih =>
    obtain ⟨sw⟩ := hs
    exact schedule_step sw ih.1 ih.2

end BeamcProofs.Opt.Preserve
