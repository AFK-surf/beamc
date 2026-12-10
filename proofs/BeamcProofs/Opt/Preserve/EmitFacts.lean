import BeamcProofs.Opt.Preserve.EmitUses
import BeamcProofs.Opt.Preserve.DeleteFacts
/-
  **Emitting instructions preserves `VerifiedFacts`.**

  `g` is `f` with every instruction expanded into fresh edge-free definitions and an optional
  replacement that defines what the source defined and keeps or drops the source's edge. What is
  required: every output use is accounted for by `EmitUseOK` (an input value still defined, whose
  input definition precedes the source position, or a fresh value defined before), terminator
  uses avoid dropped definitions, a charging `RedsCheck` is kept, the output's definitions are
  distinct and within `val_types`, its rows fit, and every block where an edge is dropped is
  reachable. Reachability is necessary (see `DeleteFacts.lean` for the counterexample).
-/

namespace BeamcProofs.Opt.Preserve

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Ssa
open BeamcProofs.Opt.FullPassSound.Gvn (verifierBlockDefinitions verifierDestinations)

namespace Emission

variable {f g : ssa.SsaFunction} {ex : Nat → Nat → Expansion} (d : Emission f g ex)
include d

/-- The output table row of a value defined at `lg` in the output. -/
theorem table_row {G' : ssa.verify.SegGraph} {defs' : ssa.verify.Defs}
    (sound' : DefTableSound defs' (SsaDefSite g G'))
    (nodup' : (g.blocks.val.flatMap verifierBlockDefinitions).Nodup)
    (complete' : ∀ x ∈ g.blocks.val.flatMap verifierBlockDefinitions,
      ∃ node, defs'.node.val[x.val]? = some node ∧ node ≠ ssa.verify.NONE)
    {v : ssa.ValId} {lg : DefLoc} (hdg : DefinedAt g v.val lg) :
    ∃ (hv' : v.val < defs'.node.val.length) (hvp' : v.val < defs'.pos.val.length),
      SsaDefSite g G' v.val defs'.node.val[v.val] defs'.pos.val[v.val] ∧
      SiteAt g G' lg defs'.node.val[v.val] defs'.pos.val[v.val] := by
  obtain ⟨n'', hn'', hne''⟩ := complete' v (definedAt_mem hdg)
  obtain ⟨hlen', hsound'⟩ := sound'
  have hv' : v.val < defs'.node.val.length := (List.getElem?_eq_some_iff.mp hn'').1
  have hvp' : v.val < defs'.pos.val.length := by omega
  have hnode'' : defs'.node.val[v.val] = n'' := (List.getElem?_eq_some_iff.mp hn'').2
  have site' := hsound' v.val _ _ hn'' (List.getElem?_eq_getElem hvp') hne''
  obtain ⟨lg', hdg', hsg⟩ := site_loc site'
  obtain rfl := definedAt_unique nodup' hdg' hdg
  exact ⟨hv', hvp', by rw [hnode'']; exact site', by rw [hnode'']; exact hsg⟩

/-- **One use.** -/
theorem emit_precedes {G G' : ssa.verify.SegGraph}
    (runF : ssa.verify.build_segments f = ok G) (runG : ssa.verify.build_segments g = ok G')
    (rowsF : RowsFit f.blocks.val) (rowsG : RowsFit g.blocks.val)
    (reachDrop : ∀ b (hb : b < f.blocks.val.length) i (hi : i < f.blocks.val[b].instrs.val.length),
      edgeTotal (ex b i).out = 0 → (edgeOf f.blocks.val[b].instrs.val[i]).isSome →
      Reachable G (blockBase f b))
    {defs defs' : ssa.verify.Defs}
    (sound' : DefTableSound defs' (SsaDefSite g G'))
    (nodup' : (g.blocks.val.flatMap verifierBlockDefinitions).Nodup)
    (complete' : ∀ x ∈ g.blocks.val.flatMap verifierBlockDefinitions,
      ∃ node, defs'.node.val[x.val]? = some node ∧ node ≠ ssa.verify.NONE)
    {c : Nat} (hc : c < f.blocks.val.length) {iu : Nat}
    (hiu : iu ≤ f.blocks.val[c].instrs.val.length) {ru : Nat} {v : ssa.ValId}
    (ok : EmitUseOK f ex G defs c iu ru v)
    {n' : Std.U32} {p' : Std.I64} (hnv' : n'.val = blockBase g c + eOff ex c iu)
    (hpp : p'.val = (emitList (fun j => (ex c j).out) iu).length + ru) :
    Precedes g G' defs' v n' p' := by
  have specF := build_segments_sound (so_instr_sum_lt rowsF) runF
  have specG := build_segments_sound (so_instr_sum_lt rowsG) runG
  have h0 : 0 < f.blocks.val.length := Nat.lt_of_le_of_lt (Nat.zero_le _) hc
  have hsU := srcNode_eq hc iu
  have preU : EmPre f g ex n'.val (srcNode f c iu) := ⟨c, hc, iu, hiu, hsU, hnv'⟩
  have hmonoU := segOffset_mono (instrs := f.blocks.val[c].instrs.val) hiu
  rcases ok with ⟨⟨n, p, hn, hp, hf⟩, kept⟩ | ⟨b', j, r', hfd, ord⟩
  · -- an input value
    obtain ⟨hv, _, site, paths, order⟩ := hf
    obtain ⟨lf, hdf, hsf⟩ := site_loc site
    obtain ⟨lg, hdg, hmap⟩ := d.def_map specF specG rowsF rowsG kept hdf
    obtain ⟨hv', hvp', site', hsg⟩ := d.table_row sound' nodup' complete' hdg
    obtain ⟨preD, hpos⟩ := hmap hsf hsg
    refine ⟨hv', hvp', site', fun path hw => ?_, fun e => ?_⟩
    · obtain ⟨q, hq, hcov⟩ := d.walk_lift' h0 runF runG rowsF rowsG hw n.val (by rw [hn]; exact preU)
      obtain ⟨y', hy', hpre⟩ := hcov _ (paths q hq)
      rw [d.pre_fun preD hpre]
      exact hy'
    · have e2 : (defs'.node.val[v.val]).val = n'.val := congrArg UScalar.val e
      rw [e2] at preD
      rcases hpos with hm1 | ⟨b, j, hb, hj, hfl, pgv, nfv, pfc⟩
      · rw [hm1, hpp]; omega
      have hmono := segOffset_mono (instrs := f.blocks.val[b].instrs.val)
        (show j + 1 ≤ f.blocks.val[b].instrs.val.length by omega)
      have hsucc := segOffset_succ hj
      suffices key : b = c ∧ j < iu by
        obtain ⟨rfl, hjl⟩ := key
        rw [pgv, hpp]
        have := d.emitLen_lt (b := b) hjl hfl
        omega
      by_cases same : (defs.node.val[v.val]'hv).val = n.val
      · have hbc : b = c := block_of_node hb hc hmono hmonoU (by omega)
        subst hbc
        refine ⟨rfl, ?_⟩
        rcases pfc with pf | ⟨_, h1⟩
        · have := order (UScalar.eq_of_val_eq same)
          omega
        · by_contra hcon
          have := segOffset_mono (instrs := f.blocks.val[b].instrs.val) (show iu ≤ j by omega)
          omega
      · have preD2 : EmPre f g ex (blockBase g b + eOff ex b (j + 1)) (defs.node.val[v.val]'hv).val :=
          ⟨b, hb, j + 1, hj, nfv, rfl⟩
        have hn2 := d.pre_fun preD preD2
        have hbc : b = c := block_of_node (f := g) (d.lenG hb) (d.lenG hc)
          (d.eOff_le hb (i := j + 1) hj) (d.eOff_le hc hiu) (by omega)
        subst hbc
        refine ⟨rfl, ?_⟩
        have hgo : eOff ex b iu = eOff ex b (j + 1) := by omega
        have hne : segOffset f.blocks.val[b].instrs.val iu ≠
            segOffset f.blocks.val[b].instrs.val (j + 1) := by
          intro h; exact same (by omega)
        rcases Nat.lt_or_gt_of_ne hne with lt | gt
        · exfalso
          by_cases hij : iu ≤ j + 1
          · exact d.no_reverse runF rowsF reachDrop hb hij hj hgo hne (fun path hw => by
              have := paths path (by rw [hn, hsU]; exact hw)
              rw [nfv] at this; exact this)
          · have := segOffset_mono (instrs := f.blocks.val[b].instrs.val) (show j + 1 ≤ iu by omega)
            omega
        · by_contra hcon
          have := segOffset_mono (instrs := f.blocks.val[b].instrs.val) (show iu ≤ j + 1 by omega)
          omega
  · -- a fresh value
    obtain ⟨hb', hj, hr', hvd⟩ := hfd
    obtain ⟨lg, hdg, hfmap⟩ := d.fresh_map specG rowsG ⟨hb', hj, hr', hvd⟩
    obtain ⟨hv', hvp', site', hsg⟩ := d.table_row sound' nodup' complete' hdg
    obtain ⟨ngv, pgv⟩ := hfmap hsg
    have preD : EmPre f g ex (defs'.node.val[v.val]).val (srcNode f b' j) :=
      ⟨b', hb', j, hj.le, srcNode_eq hb' j, ngv⟩
    have dom : ∀ path, SegmentWalk G (srcNode f c iu) path → srcNode f b' j ∈ path := by
      rcases ord with ⟨rfl, rfl, _⟩ | ⟨dom, _⟩
      · exact fun path hw => PathDom.refl G _ path hw
      · exact dom
    have hfl : r' < ((ex b' j).out).length := by simp [Expansion.out]; omega
    refine ⟨hv', hvp', site', fun path hw => ?_, fun e => ?_⟩
    · obtain ⟨q, hq, hcov⟩ := d.walk_lift' h0 runF runG rowsF rowsG hw _ preU
      obtain ⟨y', hy', hpre⟩ := hcov _ (dom q hq)
      rw [d.pre_fun preD hpre]
      exact hy'
    · have e2 : (defs'.node.val[v.val]).val = n'.val := congrArg UScalar.val e
      rw [e2] at preD
      have hsD := srcNode_eq hb' j
      have hmonoD := segOffset_mono (instrs := f.blocks.val[b'].instrs.val) hj.le
      suffices key : (b' = c ∧ j = iu ∧ r' < ru) ∨ (b' = c ∧ j < iu) by
        rcases key with ⟨rfl, rfl, hlt⟩ | ⟨rfl, hjl⟩
        · rw [pgv, hpp]; omega
        · rw [pgv, hpp]
          have := d.emitLen_lt (b := b') hjl hfl
          omega
      rcases ord with h1 | ⟨_, ord2⟩
      · exact .inl h1
      right
      by_cases same : srcNode f b' j = srcNode f c iu
      · have hbc : b' = c := block_of_node hb' hc hmonoD hmonoU (by omega)
        exact ⟨hbc, ord2 same⟩
      · have hbc : b' = c := block_of_node (f := g) (d.lenG hb') (d.lenG hc)
          (d.eOff_le hb' hj.le) (d.eOff_le hc hiu) (by omega)
        subst hbc
        refine ⟨rfl, ?_⟩
        have hgo : eOff ex b' iu = eOff ex b' j := by omega
        have hne : segOffset f.blocks.val[b'].instrs.val iu ≠ segOffset f.blocks.val[b'].instrs.val j := by
          intro h; exact same (by omega)
        rcases Nat.lt_or_gt_of_ne hne with lt | gt
        · exfalso
          by_cases hij : iu ≤ j
          · exact d.no_reverse runF rowsF reachDrop hb' hij hj.le hgo hne (fun path hw => by
              have := dom path (by rw [hsU]; exact hw)
              rw [hsD] at this; exact this)
          · have := segOffset_mono (instrs := f.blocks.val[b'].instrs.val) (show j ≤ iu by omega)
            omega
        · by_contra hcon
          have := segOffset_mono (instrs := f.blocks.val[b'].instrs.val) (show iu ≤ j by omega)
          omega

/-- **All uses.** -/
theorem emit_uses (h : VerifiedFacts f) {G G' : ssa.verify.SegGraph}
    (runF : ssa.verify.build_segments f = ok G) (runG : ssa.verify.build_segments g = ok G')
    (rowsF : RowsFit f.blocks.val) (rowsG : RowsFit g.blocks.val)
    (reachDrop : ∀ b (hb : b < f.blocks.val.length) i (hi : i < f.blocks.val[b].instrs.val.length),
      edgeTotal (ex b i).out = 0 → (edgeOf f.blocks.val[b].instrs.val[i]).isSome →
      Reachable G (blockBase f b))
    {defs defs' : ssa.verify.Defs} (hcol : ssa.verify.collect_defs f G = ok (some defs))
    (sound' : DefTableSound defs' (SsaDefSite g G'))
    (nodup' : (g.blocks.val.flatMap verifierBlockDefinitions).Nodup)
    (complete' : ∀ x ∈ g.blocks.val.flatMap verifierBlockDefinitions,
      ∃ node, defs'.node.val[x.val]? = some node ∧ node ≠ ssa.verify.NONE)
    (usesI : ∀ b (hb : b < f.blocks.val.length) i (hi : i < f.blocks.val[b].instrs.val.length)
      r (hr : r < ((ex b i).out).length), ∃ uses,
        ssa.verify.instr_uses ((ex b i).out)[r] (alloc.vec.Vec.new _) = ok uses ∧
        ∀ v ∈ uses.val, EmitUseOK f ex G defs b i r v)
    (unusedT : ∀ b (hb : b < f.blocks.val.length) uses,
      ssa.verify.term_uses f.blocks.val[b].term (alloc.vec.Vec.new _) = ok uses →
      ∀ v ∈ uses.val, ¬ DroppedDef f ex v) :
    UsesPrecede g G' defs' := by
  have specF := build_segments_sound (so_instr_sum_lt rowsF) runF
  have specG := build_segments_sound (so_instr_sum_lt rowsG) runG
  have hall := facts_at h runF hcol
  intro bU hbg
  have hbf : bU.val < f.blocks.val.length := d.length ▸ hbg
  have hlt := rows_instr_lt rowsG hbg
  have hltF := rows_instr_lt rowsF hbf
  obtain ⟨⟨uses, node, hu, hnode, hp⟩, _⟩ := hall bU hbf
  refine ⟨?_, fun kU hk => ?_⟩
  · -- the terminator
    obtain ⟨n', hn', hn'v⟩ := term_node_ok runG rowsG bU hbg
    have hnv := specF.term_node_val bU hbf node hnode
    refine ⟨uses, n', by rw [d.term bU.val hbf hbg]; exact hu, hn', fun v hv => ?_⟩
    have hlenG : (g.blocks.val[bU.val]).instrs.val.length =
        (emitList (fun j => (ex bU.val j).out) f.blocks.val[bU.val].instrs.val.length).length := by
      rw [d.instrs' hbf]
    refine d.emit_precedes runF runG rowsF rowsG reachDrop sound' nodup' complete' hbf
      (Nat.le_refl _) (ru := 0)
      (.inl ⟨⟨node, _, by rw [hnv, srcNode_eq hbf], by
        rw [i64_cast_val _ (by simpa using hltF)]; simp, hp v hv⟩, unusedT bU.val hbf uses hu v hv⟩)
      (by rw [hn'v, d.seg_end hbf]) ?_
    rw [i64_cast_val _ (by simpa using hlt)]
    simp only [alloc.vec.Vec.len_val]
    have e1 : g.blocks.val[bU.val].instrs.length = g.blocks.val[bU.val].instrs.val.length := rfl
    rw [e1, hlenG]; simp
  · -- an output instruction
    obtain ⟨i, hi, r, hr, hkv, hat⟩ := d.out_at hbf hk
    obtain ⟨uses, hu, hok⟩ := usesI bU.val hbf i hi r hr
    obtain ⟨base', hbase', hsegs⟩ := collect_defs_segments runG rowsG bU g.blocks.val[bU.val]
      (so_index_usize_ok g.blocks bU hbg)
    obtain ⟨seg', hseg', hfit, _⟩ := hsegs kU _ (so_index_usize_ok _ kU hk)
    obtain ⟨node', hnode', hnode'v⟩ := add_u32_some base' seg' hfit
    refine ⟨uses, base', seg', node', by rw [hat]; exact hu, hbase', hseg', hnode', fun v hv => ?_⟩
    have bv' := specG.base_val bU.val hbg
    obtain ⟨_, e2⟩ := index_usize_getElem hbase'
    have sv' := specG.seg_of_val bU kU hbg hk _ hseg'
    have hgs := d.seg_inside hbf hi hr.le
    rw [d.fresh_seg hbf hi hr, Nat.add_zero] at hgs
    refine d.emit_precedes runF runG rowsF rowsG reachDrop sound' nodup' complete' hbf hi.le
      (hok v hv) ?_ ?_
    · rw [hnode'v, e2, bv', sv', hkv]
      rw [← hgs]
    · rw [i64_cast_val _ (by omega), hkv]; push_cast; ring

/-! ### Reduction certificate -/

theorem uncharged {b : Nat} (hb : b < f.blocks.val.length) {s : List Std.U32}
    (h : UnchargedComplete f.blocks.val[b] s) : UnchargedComplete (g.blocks.val[b]'(d.lenG hb)) s := by
  obtain ⟨first, hfirst, hcharge, hedges, hterm⟩ := h
  set n := f.blocks.val[b].instrs.val.length with hn
  have hgl := d.instrs' hb
  have hglen : (g.blocks.val[b]'(d.lenG hb)).instrs.val.length =
      (emitList (fun j => (ex b j).out) n).length := by rw [hgl]
  by_cases hlt : first < n
  · have hc := hcharge hlt
    have hrep := d.charge b hb first hlt hc
    obtain ⟨hr, hrat⟩ := d.out_repl_at hrep
    obtain ⟨hk, hat⟩ := d.g_at hb hlt hr
    rw [hrat] at hat
    have hnext := emitList_length_succ (fun j => (ex b j).out) first
    have hmono := emitList_length_mono (fun j => (ex b j).out) (show first + 1 ≤ n by omega)
    have hol := d.out_length_repl hrep
    refine ⟨(emitList (fun j => (ex b j).out) first).length + (ex b first).fresh.length,
      by omega, fun _ => by rw [hat]; exact hc, fun j' hj' hle t ht => ?_, fun heq => by omega⟩
    obtain ⟨i, hi, r, hr', rfl, hat'⟩ := d.out_at hb hj'
    rw [hat'] at ht
    have hif : i ≤ first := by
      by_contra hcon
      have := emitList_length_mono (fun j => (ex b j).out) (show first + 1 ≤ i by omega)
      omega
    rcases d.out_cases hb hi hr' with ⟨hne, _⟩ | ⟨_, hrep'⟩
    · rw [hne] at ht; cases ht
    · rcases d.replEdge b hb i hi _ hrep' with e | e
      · exact hedges i hi hif t (by rw [← e]; exact ht)
      · rw [e] at ht; cases ht
  · have hfn : first = n := by omega
    refine ⟨(g.blocks.val[b]'(d.lenG hb)).instrs.val.length, Nat.le_refl _,
      fun hr => absurd hr (Nat.lt_irrefl _), fun j' hj' _ t ht => ?_, fun _ t ht => ?_⟩
    · obtain ⟨i, hi, r, hr', rfl, hat'⟩ := d.out_at hb hj'
      rw [hat'] at ht
      rcases d.out_cases hb hi hr' with ⟨hne, _⟩ | ⟨_, hrep'⟩
      · rw [hne] at ht; cases ht
      · rcases d.replEdge b hb i hi _ hrep' with e | e
        · exact hedges i hi (by omega) t (by rw [← e]; exact ht)
        · rw [e] at ht; cases ht
    · rw [d.term b hb (d.lenG hb)] at ht
      exact hterm hfn t ht

theorem reds {pos : List Std.U32} (h : PosCert f pos) : PosCert g pos := by
  intro b hb
  have hbf : b < f.blocks.val.length := d.length ▸ hb
  obtain ⟨hp, hmax, s, hs, hlt⟩ := h b hbf
  exact ⟨hp, hmax, s, d.uncharged hbf hs, fun t ht htb => hlt t ht (d.length ▸ htb)⟩

/-! ### The output's segment graph -/

theorem blockBase_le : ∀ b, b ≤ f.blocks.val.length → blockBase g b ≤ blockBase f b
  | 0, _ => by simp [blockBase_zero]
  | b + 1, hb => by
    have hbf : b < f.blocks.val.length := by omega
    rw [blockBase_succ hbf, blockBase_succ (d.lenG hbf)]
    have := blockBase_le b (by omega)
    have hseg : blockSegCount (g.blocks.val[b]'(d.lenG hbf)) ≤ blockSegCount f.blocks.val[b] := by
      unfold blockSegCount
      have e1 := d.seg_end hbf
      have e2 := d.eOff_sub hbf (Nat.zero_le _) (Nat.le_refl _)
      rw [eOff_zero, segOffset_zero] at e2
      omega
    omega

theorem build_segments {G : ssa.verify.SegGraph} (runF : ssa.verify.build_segments f = ok G)
    (rowsF : RowsFit f.blocks.val) (rowsG : RowsFit g.blocks.val) :
    ∃ G', ssa.verify.build_segments g = ok G' := by
  obtain ⟨hnb1, htot1⟩ := build_segments_run_bounds runF rowsF
  have hslF : slistCount f.blocks.val < 2 ^ 32 := by
    rw [← build_segments_slist_count runF]; exact build_segments_slist_lt runF
  have small := build_segments_small runF
  have hle := d.blockBase_le f.blocks.val.length (Nat.le_refl _)
  exact build_segments_exists rowsG (by rw [d.length]; exact hnb1)
    (by rw [d.length]; omega)
    (fun j hj => by
      have hjf : j < f.blocks.val.length := d.length ▸ hj
      rw [d.term j hjf hj]; exact small j hjf)
    (lt_of_le_of_lt d.slist_le hslF)

end Emission

/-- **Emitting instructions preserves `VerifiedFacts`.** -/
theorem emit_preserves {f g : ssa.SsaFunction} {ex : Nat → Nat → Expansion} (d : Emission f g ex)
    (h : VerifiedFacts f) (rows : RowsFit f.blocks.val) (rowsG : RowsFit g.blocks.val)
    (distinctG : (g.blocks.val.flatMap verifierBlockDefinitions).Nodup)
    (freshRange : ∀ b (hb : b < f.blocks.val.length) i (hi : i < f.blocks.val[b].instrs.val.length),
      ∀ x ∈ (ex b i).fresh, ∀ v ∈ verifierDestinations x, v.val < g.val_types.val.length)
    (reachDrop : ∀ G, ssa.verify.build_segments f = ok G →
      ∀ b (hb : b < f.blocks.val.length) i (hi : i < f.blocks.val[b].instrs.val.length),
        edgeTotal (ex b i).out = 0 → (edgeOf f.blocks.val[b].instrs.val[i]).isSome →
        Reachable G (blockBase f b))
    (usesI : ∀ G defs, ssa.verify.build_segments f = ok G →
      ssa.verify.collect_defs f G = ok (some defs) →
      ∀ b (hb : b < f.blocks.val.length) i (hi : i < f.blocks.val[b].instrs.val.length)
        r (hr : r < ((ex b i).out).length), ∃ uses,
        ssa.verify.instr_uses ((ex b i).out)[r] (alloc.vec.Vec.new _) = ok uses ∧
        ∀ v ∈ uses.val, EmitUseOK f ex G defs b i r v)
    (unusedT : ∀ b (hb : b < f.blocks.val.length) uses,
      ssa.verify.term_uses f.blocks.val[b].term (alloc.vec.Vec.new _) = ok uses →
      ∀ v ∈ uses.val, ¬ DroppedDef f ex v) :
    VerifiedFacts g := by
  obtain ⟨G, defs, runF, hcol, _, _⟩ := h.dom
  obtain ⟨G', runG⟩ := d.build_segments runF rows rowsG
  have fitsF : FullPassSound.Gvn.instructionCount f.blocks.val < 2 ^ 32 := so_instr_sum_lt rows
  have fitsG : FullPassSound.Gvn.instructionCount g.blocks.val < 2 ^ 32 := so_instr_sum_lt rowsG
  obtain ⟨_, inRange⟩ := FullPassSound.Gvn.collect_defs_layout
    (FullPassSound.Gvn.verifier_definition_nodes_fit runF fitsF) hcol
  have inRangeG : ∀ v ∈ g.blocks.val.flatMap verifierBlockDefinitions,
      v.val < g.val_types.val.length := by
    intro v hv
    obtain ⟨blk, hblk, hvb⟩ := List.mem_flatMap.mp hv
    obtain ⟨b, hbg, rfl⟩ := List.getElem_of_mem hblk
    have hbf : b < f.blocks.val.length := d.length ▸ hbg
    unfold verifierBlockDefinitions at hvb
    rcases List.mem_append.mp hvb with hp | hi
    · rw [d.params b hbf hbg] at hp
      have := inRange v (List.mem_flatMap.mpr ⟨_, List.getElem_mem hbf, List.mem_append_left _ hp⟩)
      exact (d.types _ this).1
    · obtain ⟨ins, hins, hvi⟩ := List.mem_flatMap.mp hi
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hins
      obtain ⟨i, hi', r, hr, rfl, hat⟩ := d.out_at hbf hk
      rw [hat] at hvi
      rcases d.out_cases hbf hi' hr with ⟨_, hrf⟩ | ⟨_, hrep⟩
      · obtain ⟨_, hfe⟩ := d.out_fresh_at hrf
        rw [hfe] at hvi
        exact freshRange b hbf i hi' _ (List.getElem_mem hrf) v hvi
      · rw [d.replDst b hbf i hi' _ hrep] at hvi
        have := inRange v (List.mem_flatMap.mpr ⟨_, List.getElem_mem hbf,
          List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, List.getElem_mem hi', hvi⟩)⟩)
        exact (d.types _ this).1
  obtain ⟨defs', hcol', complete'⟩ := collect_defs_complete
    (FullPassSound.Gvn.verifier_definition_nodes_fit runG fitsG) (collect_defs_segments runG rowsG)
    distinctG inRangeG
  have sound' := collect_defs_sound g G' defs' hcol'
  refine ⟨d.struct h.struct, by rw [d.length]; exact h.blocks, ?_, ?_⟩
  · obtain ⟨pos, hp⟩ := h.reds
    exact ⟨pos, d.reds hp⟩
  · exact ⟨G', defs', runG, hcol', sound', d.emit_uses h runF runG rows rowsG (reachDrop G runF)
      hcol sound' distinctG complete' (usesI G defs runF hcol) unusedT⟩

end BeamcProofs.Opt.Preserve
