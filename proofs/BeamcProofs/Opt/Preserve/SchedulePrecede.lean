import BeamcProofs.Opt.Preserve.ScheduleUses
/-
  Every use stays preceded by its definition after one scheduler swap: one use
  (`swap_precedes`), then every use of the output (`uses_precede`).
-/

namespace BeamcProofs.Opt.Preserve

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Ssa
open BeamcProofs.Opt.FullPassSound.Gvn (verifierDestinations verifierBlockDefinitions)

namespace SwapSetting

variable {f g : ssa.SsaFunction} {r j : Nat} {blk : ssa.SsaBlock} {leftDst rightDst : ssa.ValId}
  {exit : Option ssa.BlockId}

/-- One use stays preceded by its definition across the swap. The use sits at position `k` of
block `b` in `f` and at `back r j b k` in `g`. -/
theorem swap_precedes (sw : SwapSetting f g r j blk leftDst rightDst exit)
    {G G' : ssa.verify.SegGraph} {defs defs' : ssa.verify.Defs}
    (specF : BuildSegmentsSpec f G) (specG : BuildSegmentsSpec g G')
    (rowsF : RowsFit f.blocks.val) (rowsG : RowsFit g.blocks.val)
    (walks : ∀ n path, SegmentWalk G' n path → SegmentWalk G n path)
    (sound' : DefTableSound defs' (SsaDefSite g G'))
    (nodup' : (g.blocks.val.flatMap verifierBlockDefinitions).Nodup)
    (complete' : ∀ x ∈ g.blocks.val.flatMap verifierBlockDefinitions,
      ∃ node, defs'.node.val[x.val]? = some node ∧ node ≠ ssa.verify.NONE)
    (edges : ∀ t, exit = some t →
      SwapEdges G (blockBase f r + segOffset blk.instrs.val j) (blockBase f t.val))
    {b k : Nat} (hb : b < f.blocks.val.length) (hk : k ≤ f.blocks.val[b].instrs.val.length)
    {v : ssa.ValId} {uf ug : Std.U32} {upf upg : Std.I64}
    (huf : uf.val = blockBase f b + segOffset f.blocks.val[b].instrs.val k) (hupf : upf.val = k)
    (hug : ug.val = blockBase f b + segOffset f.blocks.val[b].instrs.val (back r j b k))
    (hupg : upg.val = back r j b k)
    (exclL : b = r → k = j + 1 → v ≠ leftDst) (exclR : b = r → k = j → v ≠ rightDst)
    (hf : Precedes f G defs v uf upf) : Precedes g G' defs' v ug upg := by
  obtain ⟨hv, hp, site, paths, order⟩ := hf
  obtain ⟨lf, hdf, hsf⟩ := site_loc site
  have hdg := sw.defined_map hdf
  obtain ⟨n'', hn'', hne''⟩ := complete' v (definedAt_mem hdg)
  obtain ⟨hlen', hsound'⟩ := sound'
  have hv' : v.val < defs'.node.val.length := (List.getElem?_eq_some_iff.mp hn'').1
  have hvp' : v.val < defs'.pos.val.length := by omega
  have site' := hsound' v.val _ _ hn'' (List.getElem?_eq_getElem hvp') hne''
  obtain ⟨lg, hdg', hsg⟩ := site_loc site'
  obtain rfl := definedAt_unique nodup' hdg' hdg
  have hnode'' : defs'.node.val[v.val] = n'' := (List.getElem?_eq_some_iff.mp hn'').2
  obtain ⟨b0, k0, hb0, hk0, nfv, hcase⟩ := sw.def_vals specF specG rowsF rowsG hdf hsf hsg
  have fkey : PrecedesAt G (defs.node.val[v.val]).val (defs.pos.val[v.val]).val uf.val upf.val :=
    ⟨paths, fun e => order (UScalar.eq_of_val_eq e)⟩
  suffices key : PrecedesAt G n''.val (defs'.pos.val[v.val]).val ug.val upg.val by
    refine ⟨hv', hvp', by rw [hnode'']; exact site', fun path hw => ?_, fun e => ?_⟩
    · rw [hnode'']; exact key.1 path (walks _ _ hw)
    · rw [hnode''] at e; exact key.2 (congrArg UScalar.val e)
  -- notation for the swap
  have hr := sw.hrow
  have inside := sw.inside
  have hjr : j + 1 < (f.blocks.val[r]'hr).instrs.val.length := by rw [sw.blk_eq]; exact inside
  have rowSeg : ∀ x, segOffset (f.blocks.val[r]'hr).instrs.val x = segOffset blk.instrs.val x := by
    intro x; rw [sw.blk_eq]
  obtain ⟨s1, s2⟩ := seg_steps inside
  have cLR : segEdgeCount (blk.instrs.val[j]'(by omega)) = segEdgeCount blk.instrs.val[j + 1] := by
    simp only [segEdgeCount, sw.eL, sw.eR]
  have cle := segEdgeCount_le (blk.instrs.val[j]'(by omega))
  have hcL : segEdgeCount (blk.instrs.val[j]'(by omega)) = (if exit.isSome then 1 else 0) := by
    simp only [segEdgeCount, sw.eL]
  have backL : back r j r j = j + 1 := by simp [back, swapIdx]
  have backR : back r j r (j + 1) = j := by simp [back, swapIdx]
  generalize hB : blockBase f r = B at *
  generalize hs : segOffset blk.instrs.val j = s at *
  generalize hc : segEdgeCount (blk.instrs.val[j]'(by omega)) = c at *
  -- the use
  have useC : (uf.val = B + s ∧ ug.val = B + s + c ∧ upf.val = j ∧ upg.val = j + 1 ∧ b = r ∧ k = j) ∨
      (uf.val = B + s + c ∧ ug.val = B + s ∧ upf.val = j + 1 ∧ upg.val = j ∧ b = r ∧ k = j + 1) ∨
      (ug.val = uf.val ∧ upg.val = upf.val ∧ 0 ≤ upf.val ∧
        (uf.val = B + s → upf.val ≠ j ∧ upf.val ≠ j + 1) ∧ (c = 1 → uf.val ≠ B + s + 1)) := by
    by_cases ul : b = r ∧ k = j
    · obtain ⟨rfl, rfl⟩ := ul
      have e1 := huf; have e2 := hug; rw [rowSeg] at e1 e2; rw [backL] at e2 hupg
      exact .inl ⟨by omega, by omega, hupf, by omega, rfl, rfl⟩
    by_cases ur : b = r ∧ k = j + 1
    · obtain ⟨rfl, rfl⟩ := ur
      have e1 := huf; have e2 := hug; rw [rowSeg] at e1 e2; rw [backR] at e2 hupg
      exact .inr (.inl ⟨by omega, by omega, hupf, by omega, rfl, rfl⟩)
    have hbk := sw.back_ne ul ur
    refine .inr (.inr ⟨by rw [hug, huf, hbk], by rw [hupg, hupf, hbk], by omega, fun e => ?_,
      fun hc1 e => ?_⟩)
    · have := node_block sw.blockAt hb hk (show j ≤ blk.instrs.val.length by omega) (by omega)
      subst this
      exact ⟨fun h => ul ⟨rfl, by omega⟩, fun h => ur ⟨rfl, by omega⟩⟩
    · have := node_block sw.blockAt hb hk (show j + 1 ≤ blk.instrs.val.length by omega) (by omega)
      subst this
      have e2 : segOffset blk.instrs.val k = segOffset blk.instrs.val j + 1 := by
        have := huf; rw [rowSeg] at this; omega
      exact ur ⟨rfl, seg_index_mid inside (by omega) (by omega) e2⟩
  -- the definition
  have hjL : j < blk.instrs.val.length := by omega
  have destsL : verifierDestinations ((f.blocks.val[r]'hr).instrs.val[j]'(by rw [sw.blk_eq]; omega)) =
      [leftDst] := by
    have := sw.dL; simp only [← sw.blk_eq] at this; exact this
  have destsR : verifierDestinations ((f.blocks.val[r]'hr).instrs.val[j + 1]'hjr) = [rightDst] := by
    have := sw.dR; simp only [← sw.blk_eq] at this; exact this
  have edgeLf : edgeOf ((f.blocks.val[r]'hr).instrs.val[j]'(by rw [sw.blk_eq]; omega)) = exit := by
    have := sw.eL; simp only [← sw.blk_eq] at this; exact this
  have edgeRf : edgeOf ((f.blocks.val[r]'hr).instrs.val[j + 1]'hjr) = exit := by
    have := sw.eR; simp only [← sw.blk_eq] at this; exact this
  have cntL : segEdgeCount ((f.blocks.val[r]'hr).instrs.val[j]'(by rw [sw.blk_eq]; omega)) = c := by
    rw [← hc]; simp only [segEdgeCount, edgeLf, sw.eL]
  have cntR : segEdgeCount ((f.blocks.val[r]'hr).instrs.val[j + 1]'hjr) = c := by
    rw [← hc]; simp only [segEdgeCount, edgeRf, sw.eL]
  have hcx : c = if exit.isSome then 1 else 0 := by
    rw [← hc]; simp only [segEdgeCount, sw.eL]
  have seg0 : ∀ (b1 : Nat) (h : b1 < f.blocks.val.length),
      segOffset (f.blocks.val[b1]'h).instrs.val 0 = 0 := fun _ _ => segOffset_zero _
  have defC :
      ((n''.val = (defs.node.val[v.val]).val ∧ (defs'.pos.val[v.val]).val = (defs.pos.val[v.val]).val ∧
        ((defs.node.val[v.val]).val = B + s → (defs.pos.val[v.val]).val ≠ j) ∧
        (c = 1 → (defs.node.val[v.val]).val ≠ B + s + 1 ∧
          ((defs.node.val[v.val]).val = B + s → (defs.pos.val[v.val]).val < j))) ∨
      (v = leftDst ∧ (defs.node.val[v.val]).val = B + s + c ∧ n''.val = B + s + c + c ∧
        (defs.pos.val[v.val]).val = (if exit.isSome then -1 else (j : Int)) ∧
        (defs'.pos.val[v.val]).val = (if exit.isSome then -1 else ((j + 1 : Nat) : Int))) ∨
      (v = rightDst ∧ (defs.node.val[v.val]).val = B + s + c + c ∧ n''.val = B + s + c ∧
        (defs.pos.val[v.val]).val = (if exit.isSome then -1 else ((j + 1 : Nat) : Int)) ∧
        (defs'.pos.val[v.val]).val = (if exit.isSome then -1 else (j : Int)))) := by
    rcases hcase with ⟨rfl, rfl, hng, hpf, hpg⟩ | ⟨i, hi, rfl, rfl, hng, hpf, hpg⟩
    · refine .inl ⟨hng, by omega, fun _ => by omega, fun hc1 => ⟨fun e => ?_, fun _ => by omega⟩⟩
      have := node_block sw.blockAt hb0 hk0 (show j + 1 ≤ blk.instrs.val.length by omega)
        (by omega)
      subst this
      have := seg0 b0 hb0
      rw [this] at nfv
      omega
    by_cases dl : b0 = r ∧ i = j
    · obtain ⟨rfl, rfl⟩ := dl
      obtain ⟨_, _, x, hx, ex⟩ := hdf
      rw [destsL] at hx
      have hvx : v = leftDst := by
        rw [List.mem_singleton] at hx; subst hx; exact valId_ext ex.symm
      refine .inr (.inl ⟨hvx, ?_, ?_, ?_, ?_⟩)
      · rw [nfv, rowSeg, s1]; try omega
      · rw [hng, backL, rowSeg, s1, cntL]; try omega
      · rw [hpf, edgeLf]
      · rw [hpg, edgeLf, backL]
    by_cases dr : b0 = r ∧ i = j + 1
    · obtain ⟨rfl, rfl⟩ := dr
      obtain ⟨_, _, x, hx, ex⟩ := hdf
      rw [destsR] at hx
      have hvx : v = rightDst := by
        rw [List.mem_singleton] at hx; subst hx; exact valId_ext ex.symm
      refine .inr (.inr ⟨hvx, ?_, ?_, ?_, ?_⟩)
      · rw [nfv, rowSeg, s2, ← cLR]; try omega
      · rw [hng, backR, rowSeg, cntR]; try omega
      · rw [hpf, edgeRf]
      · rw [hpg, edgeRf, backR]
    have hbi := sw.back_ne dl dr
    have hsucc := segOffset_succ hi
    rw [hbi] at hng hpg
    have edgeCase : (defs.pos.val[v.val]).val = -1 ∨
        (edgeOf (f.blocks.val[b0]'hb0).instrs.val[i] = none ∧ (defs.pos.val[v.val]).val = i) := by
      rw [hpf]; cases he : edgeOf (f.blocks.val[b0]'hb0).instrs.val[i] <;> simp
    refine .inl ⟨by omega, by rw [hpg, hpf], fun e hpj => ?_, fun hc1 => ⟨fun e => ?_, fun e => ?_⟩⟩
    · rcases edgeCase with h | ⟨_, h⟩
      · omega
      · have hij : i = j := by omega
        subst hij
        have := node_block sw.blockAt hb0 hk0 (show i ≤ blk.instrs.val.length by omega)
          (by omega)
        exact dl ⟨this, rfl⟩
    · have := node_block sw.blockAt hb0 hk0 (show j + 1 ≤ blk.instrs.val.length by omega)
        (by omega)
      subst this
      have e2 : segOffset blk.instrs.val (i + 1) = segOffset blk.instrs.val j + 1 := by
        rw [← rowSeg]; omega
      exact dl ⟨rfl, by have := seg_index_mid inside (by omega) (by omega) e2; omega⟩
    · rcases edgeCase with h | ⟨_, h⟩
      · omega
      · have := node_block sw.blockAt hb0 hk0 (show j ≤ blk.instrs.val.length by omega)
          (by omega)
        subst this
        have e2 : segOffset blk.instrs.val (i + 1) = segOffset blk.instrs.val j := by
          rw [← rowSeg]; omega
        have := seg_index_le inside (by omega) e2
        omega
  -- combine
  exact swap_combine (T := fun t => blockBase f t.val) (exit := exit) hcx edges useC defC
    (fun hU hV => exclL hU.1 hU.2 hV) (fun hU hV => exclR hU.1 hU.2 hV) fkey

end SwapSetting


namespace SwapSetting

variable {f g : ssa.SsaFunction} {r j : Nat} {blk : ssa.SsaBlock} {leftDst rightDst : ssa.ValId}
  {exit : Option ssa.BlockId}

theorem back_len (sw : SwapSetting f g r j blk leftDst rightDst exit) {b : Nat}
    (hb : b < f.blocks.val.length) :
    back r j b f.blocks.val[b].instrs.val.length = f.blocks.val[b].instrs.val.length := by
  unfold back
  split
  · rename_i e; subst e
    have := sw.inside; rw [← sw.blk_eq] at this
    unfold swapIdx; split_ifs <;> omega
  · rfl

/-- Every use stays preceded by its definition across the swap. -/
theorem uses_precede (sw : SwapSetting f g r j blk leftDst rightDst exit)
    {G G' : ssa.verify.SegGraph} {defs defs' : ssa.verify.Defs}
    (runG : ssa.verify.build_segments g = ok G')
    (specF : BuildSegmentsSpec f G) (specG : BuildSegmentsSpec g G')
    (rowsF : RowsFit f.blocks.val) (rowsG : RowsFit g.blocks.val)
    (walks : ∀ n path, SegmentWalk G' n path → SegmentWalk G n path)
    (sound' : DefTableSound defs' (SsaDefSite g G'))
    (nodup' : (g.blocks.val.flatMap verifierBlockDefinitions).Nodup)
    (complete' : ∀ x ∈ g.blocks.val.flatMap verifierBlockDefinitions,
      ∃ node, defs'.node.val[x.val]? = some node ∧ node ≠ ssa.verify.NONE)
    (edges : ∀ t, exit = some t →
      SwapEdges G (blockBase f r + segOffset blk.instrs.val j) (blockBase f t.val))
    (hall : UsesPrecede f G defs) : UsesPrecede g G' defs' := by
  intro bU hbg
  have hbf : bU.val < f.blocks.val.length := sw.len ▸ hbg
  have hlenFG := sw.instr_len bU.val hbf hbg
  have hilt := rows_instr_lt rowsF hbf
  have exclTerm : ∀ v, (bU.val = r → f.blocks.val[bU.val].instrs.val.length = j + 1 → v ≠ leftDst) ∧
      (bU.val = r → f.blocks.val[bU.val].instrs.val.length = j → v ≠ rightDst) := by
    intro v
    constructor <;> intro e h <;> subst e <;> have := sw.inside <;> rw [sw.blk_eq] at h <;> omega
  refine ⟨?_, fun iU hi => ?_⟩
  · -- terminator
    obtain ⟨uses, node, hu, hn, hp⟩ := (hall bU hbf).1
    obtain ⟨n', hn', hn'v⟩ := term_node_ok runG rowsG bU hbg
    have hnv := specF.term_node_val bU hbf node hn
    refine ⟨uses, n', by rw [sw.term bU.val hbf hbg]; exact hu, hn', fun v hv => ?_⟩
    refine sw.swap_precedes specF specG rowsF rowsG walks sound' nodup' complete' edges hbf
      (le_refl _) hnv ?_ ?_ ?_ (exclTerm v).1 (exclTerm v).2 (hp v hv)
    · rw [i64_cast_val _ (by simpa using hilt)]; simp
    · rw [hn'v, sw.blockBase_eq, sw.segOffset_eq bU.val hbf hbg, hlenFG, sw.back_len hbf]
    · rw [sw.back_len hbf, i64_cast_val _ (by simp; omega)]; simp [hlenFG]
  · -- instruction `iU` of `g`, `back` of it in `f`
    have hif : iU.val < f.blocks.val[bU.val].instrs.val.length := hlenFG ▸ hi
    have hk := sw.back_lt hbf hif
    let kU : Std.Usize := UScalar.ofNatCore (back r j bU.val iU.val) (by scalar_tac)
    have hkU : kU.val = back r j bU.val iU.val := UScalar.ofNatCore_val_eq ..
    have hkf : kU.val < f.blocks.val[bU.val].instrs.val.length := by rw [hkU]; exact hk
    obtain ⟨uses, base, seg, node, hu, hbase, hseg, hnode, hp⟩ := (hall bU hbf).2 kU hkf
    have eins := sw.instr_at bU.val hbf hbg iU.val hi
    have sameIns : g.blocks.val[bU.val].instrs.val[iU.val] = f.blocks.val[bU.val].instrs.val[kU.val] := by
      rw [eins]; simp only [hkU]
    obtain ⟨base', hbase', hsegs⟩ := collect_defs_segments runG rowsG bU g.blocks.val[bU.val]
      (so_index_usize_ok g.blocks bU hbg)
    obtain ⟨seg', hseg', hfit, _⟩ := hsegs iU _ (so_index_usize_ok _ iU hi)
    obtain ⟨node', hnode', hnode'v⟩ := add_u32_some base' seg' hfit
    refine ⟨uses, base', seg', node', by rw [sameIns]; exact hu, hbase', hseg', hnode', fun v hv => ?_⟩
    have bv := specF.base_val bU.val hbf
    have bv' := specG.base_val bU.val hbg
    obtain ⟨_, e1⟩ := index_usize_getElem hbase
    obtain ⟨_, e2⟩ := index_usize_getElem hbase'
    have sv := specF.seg_of_val bU kU hbf hkf _ hseg
    have sv' := specG.seg_of_val bU iU hbg hi _ hseg'
    have hnv := add_u32_val hnode
    refine sw.swap_precedes specF specG rowsF rowsG walks sound' nodup' complete' edges hbf
      (Nat.le_of_lt hk) (k := back r j bU.val iU.val) ?_ ?_ ?_ ?_ ?_ ?_ (hp v hv)
    · rw [hnv, e1, bv, sv, hkU]
    · rw [i64_cast_val kU (by rw [hkU]; omega), hkU]
    · rw [hnode'v, e2, bv', sv', sw.blockBase_eq, sw.segOffset_eq bU.val hbf hbg, back_back]
    · rw [back_back, i64_cast_val iU (by omega)]
    · intro e hk1 hvl
      subst e
      have hin := sw.inside
      have hkv : kU.val = j + 1 := by rw [hkU]; exact hk1
      have hq : f.blocks.val[bU.val].instrs.val[kU.val]? = blk.instrs.val[j + 1]? := by
        rw [hkv, sw.blk_eq]
      rw [List.getElem?_eq_getElem hkf, List.getElem?_eq_getElem hin] at hq
      have huR : ssa.verify.instr_uses blk.instrs.val[j + 1] (alloc.vec.Vec.new _) = ok uses := by
        rw [← Option.some.inj hq]; exact hu
      exact sw.usesR uses huR (hvl ▸ hv)
    · intro e hk1 hvr
      subst e
      have hin := sw.inside
      have hkv : kU.val = j := by rw [hkU]; exact hk1
      have hq : f.blocks.val[bU.val].instrs.val[kU.val]? = blk.instrs.val[j]? := by
        rw [hkv, sw.blk_eq]
      rw [List.getElem?_eq_getElem hkf, List.getElem?_eq_getElem (by omega : j < blk.instrs.val.length)] at hq
      have huL : ssa.verify.instr_uses (blk.instrs.val[j]'(by omega)) (alloc.vec.Vec.new _) = ok uses := by
        rw [← Option.some.inj hq]; exact hu
      exact sw.usesL uses huL (hvr ▸ hv)

end SwapSetting

end BeamcProofs.Opt.Preserve
