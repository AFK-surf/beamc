import BeamcProofs.Opt.Preserve.MergeSplice
import BeamcProofs.Opt.Preserve.PruneUses
/-
  Path dominance after a splice.

  A use of the output sits in the output segment of its source segment, and its definition in
  the output segment of the source definition. An output walk to the use lifts to a source walk
  (`splice_walk_lift`), which meets the source definition, so the output walk meets the output
  definition. When definition and use share an output segment, they share a source segment (and
  keep their order) or lie in consecutive chain blocks with the definition first; the reverse
  order would make the use's segment dominate the definition's and be dominated by it, which
  reachability rules out. The parameters of absorbed blocks lose their definitions; the
  substitution has rewritten their uses away, which the caller provides as `kept`.
-/

namespace BeamcProofs.Opt.Preserve

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Ssa
open BeamcProofs.Opt.Extracted.MergeBlocksEntry (Spliced ChainLink sourceInstrs chainOffset
  flatMap_at_offset)
open BeamcProofs.Opt.FullPassSound.Gvn (verifierBlockDefinitions verifierDestinations)

namespace SpliceCtx

variable {fs g : ssa.SsaFunction} {preds : alloc.vec.Vec U32} {chains : Nat → List Nat}
  (cx : SpliceCtx fs g preds chains)
include cx

/-- Instruction `k` of chain block `b` is instruction `chainOffset + k` of its row. -/
theorem row_at {r b k : Nat} (hr : r < g.blocks.val.length) (hb : b ∈ chains r)
    (hbf : b < fs.blocks.val.length) (hk : k < fs.blocks.val[b].instrs.val.length) :
    ∃ hk' : chainOffset (segWidth fs) (chains r) b + k < g.blocks.val[r].instrs.val.length,
      g.blocks.val[r].instrs.val[chainOffset (segWidth fs) (chains r) b + k] =
        fs.blocks.val[b].instrs.val[k] := by
  obtain ⟨_, _, instrs⟩ := cx.live hr hb
  have hkS : k < (sourceInstrs fs b).length := by rw [sourceInstrs_at hbf]; exact hk
  have at_ := flatMap_at_offset (sourceInstrs fs) (chains r) b k hb hkS
  rw [← instrs, sourceInstrs_at hbf, List.getElem?_eq_getElem hk] at at_
  obtain ⟨hk', e⟩ := List.getElem?_eq_some_iff.mp at_
  exact ⟨hk', e⟩

/-- Where a kept source definition lands in the output. -/
theorem def_map {G G' : ssa.verify.SegGraph} (specF : BuildSegmentsSpec fs G)
    (specG : BuildSegmentsSpec g G') {v : ssa.ValId} (kept : ¬ AbsorbedValue fs chains v)
    {lf : DefLoc} (hdf : DefinedAt fs v.val lf) :
    ∃ lg, DefinedAt g v.val lg ∧ ∀ {nf pf ng pg}, SiteAt fs G lf nf pf → SiteAt g G' lg ng pg →
      SplicePre fs g chains ng.val nf.val ∧
      (pg.val = -1 ∨ ∃ r0 b k, b ∈ chains r0 ∧ k < segWidth fs b ∧ pf.val = k ∧
        pg.val = chainOffset (segWidth fs) (chains r0) b + k ∧
        nf.val = blockBase fs b + segOffset (sourceInstrs fs b) (k + 1)) := by
  cases lf with
  | param b =>
    obtain ⟨hb, x, hx, ex⟩ := hdf
    have live : chains b ≠ [] := by
      intro empty
      obtain ⟨k, hk, hxk⟩ := List.getElem_of_mem hx
      exact kept ⟨b, k, hb, empty, by rw [List.getElem?_eq_getElem hk, hxk, valId_ext ex]⟩
    have hbg : b < g.blocks.val.length := cx.length ▸ hb
    rcases spliced_row cx.held hbg with ⟨empty, _⟩ | ⟨rest, _, _, _, _, _, _, params, _⟩
    · exact absurd empty live
    refine ⟨.param b, ⟨hbg, x, by rw [params]; exact hx, ex⟩, fun hsf hsg => ?_⟩
    obtain ⟨nfv, _⟩ := site_param_vals specF hsf hb
    obtain ⟨ngv, pgv⟩ := site_param_vals specG hsg hbg
    rw [nfv, ngv]
    exact ⟨cx.pre_head hb live, .inl pgv⟩
  | instr b k =>
    obtain ⟨hb, hk, x, hx, ex⟩ := hdf
    obtain ⟨r0, hm⟩ := cx.held.cover b hb
    have hr0 := (cx.row_lt hm).1
    obtain ⟨hk', at_⟩ := cx.row_at hr0 hm hb hk
    refine ⟨.instr r0 (chainOffset (segWidth fs) (chains r0) b + k),
      ⟨hr0, hk', x, by rw [at_]; exact hx, ex⟩, fun hsf hsg => ?_⟩
    obtain ⟨_, _, nfv, pfv⟩ := site_instr_vals specF cx.rowsF hsf
    obtain ⟨_, _, ngv, pgv⟩ := site_instr_vals specG cx.rowsG hsg
    simp only [at_] at ngv pgv
    have hkw : k ≤ segWidth fs b := by unfold segWidth; rw [sourceInstrs_at hb]; omega
    have hseg := cx.row_seg hr0 hm hkw
    rw [sourceInstrs_at hb] at hseg
    have hsucc := segOffset_succ hk
    have hmono := segOffset_mono (instrs := fs.blocks.val[b].instrs.val)
      (show k + 1 ≤ fs.blocks.val[b].instrs.val.length by omega)
    refine ⟨⟨r0, b, segOffset fs.blocks.val[b].instrs.val k +
      segEdgeCount fs.blocks.val[b].instrs.val[k], hr0, hb, hm, ?_, ?_, ?_⟩, ?_⟩
    · rw [segEnd_eq hb]; omega
    · rw [ngv, hseg]; omega
    · rw [nfv]; omega
    · cases he : edgeOf fs.blocks.val[b].instrs.val[k] with
      | some t => left; rw [pgv]; simp [he]
      | none =>
        right
        refine ⟨r0, b, k, hm, by unfold segWidth; rw [sourceInstrs_at hb]; exact hk, ?_, ?_, ?_⟩
        · rw [pfv]; simp [he]
        · rw [pgv]; simp [he]
        · rw [nfv, sourceInstrs_at hb, hsucc]; omega

/-- **One use.** A use preceded in the source is preceded in the output. -/
theorem splice_precedes (reach : AllReachable fs) {G G' : ssa.verify.SegGraph}
    (runF : ssa.verify.build_segments fs = ok G) (runG : ssa.verify.build_segments g = ok G')
    {defs defs' : ssa.verify.Defs}
    (sound' : DefTableSound defs' (SsaDefSite g G'))
    (nodup' : (g.blocks.val.flatMap verifierBlockDefinitions).Nodup)
    (complete' : ∀ x ∈ g.blocks.val.flatMap verifierBlockDefinitions,
      ∃ node, defs'.node.val[x.val]? = some node ∧ node ≠ ssa.verify.NONE)
    {r c : Nat} (hr : r < g.blocks.val.length) (hc : c ∈ chains r) {su : Nat}
    (hsu : su ≤ segEnd fs c) {v : ssa.ValId} (kept : ¬ AbsorbedValue fs chains v)
    {n n' : Std.U32} {p p' : Std.I64} (hnv : n.val = blockBase fs c + su)
    (hnv' : n'.val = blockBase g r + chainOffset (segEnd fs) (chains r) c + su)
    (hp0 : 0 ≤ p.val) (hpp : p'.val = (chainOffset (segWidth fs) (chains r) c : Int) + p.val)
    (hf : Precedes fs G defs v n p) : Precedes g G' defs' v n' p' := by
  have specF := build_segments_sound (so_instr_sum_lt cx.rowsF) runF
  have specG := build_segments_sound (so_instr_sum_lt cx.rowsG) runG
  have hcf := (cx.row_lt hc).2
  have preU : SplicePre fs g chains n'.val n.val := ⟨r, c, su, hr, hcf, hc, hsu, hnv', hnv⟩
  obtain ⟨hv, hp, site, paths, order⟩ := hf
  obtain ⟨lf, hdf, hsf⟩ := site_loc site
  obtain ⟨lg, hdg, hmap⟩ := cx.def_map specF specG kept hdf
  -- the output table's row for `v`
  obtain ⟨n'', hn'', hne''⟩ := complete' v (definedAt_mem hdg)
  obtain ⟨hlen', hsound'⟩ := sound'
  have hv' : v.val < defs'.node.val.length := (List.getElem?_eq_some_iff.mp hn'').1
  have hvp' : v.val < defs'.pos.val.length := by omega
  have site' := hsound' v.val _ _ hn'' (List.getElem?_eq_getElem hvp') hne''
  obtain ⟨lg', hdg', hsg⟩ := site_loc site'
  obtain rfl := definedAt_unique nodup' hdg' hdg
  have hnode'' : defs'.node.val[v.val] = n'' := (List.getElem?_eq_some_iff.mp hn'').2
  obtain ⟨preD, hpos⟩ := hmap hsf hsg
  refine ⟨hv', hvp', by rw [hnode'']; exact site', fun path hw => ?_, fun e => ?_⟩
  · -- walks
    obtain ⟨q, hq, hcov⟩ := cx.splice_walk_lift runF runG hw n.val preU
    obtain ⟨y', hy', hpre⟩ := hcov _ (paths q hq)
    rw [hnode'', cx.pre_inj preD hpre]
    exact hy'
  · -- positions in a shared segment
    rw [hnode''] at e
    have e2 : n''.val = n'.val := congrArg UScalar.val e
    rw [e2] at preD
    rcases hpos with hm1 | ⟨r0, b, k, hb, hkw, pfv, pgv, nfv⟩
    · omega
    have hbf := (cx.row_lt hb).2
    have hkf : k < fs.blocks.val[b].instrs.val.length := by
      unfold segWidth at hkw; rw [sourceInstrs_at hbf] at hkw; exact hkw
    rw [sourceInstrs_at hbf] at nfv
    have hmono := segOffset_mono (instrs := fs.blocks.val[b].instrs.val)
      (show k + 1 ≤ fs.blocks.val[b].instrs.val.length by omega)
    have hsuf : su ≤ segOffset fs.blocks.val[c].instrs.val fs.blocks.val[c].instrs.val.length := by
      rw [← segEnd_eq hcf]; exact hsu
    by_cases same : (defs.node.val[v.val]'hv).val = n.val
    · -- one source segment: the source order carries over
      have hbc : b = c := block_of_node hbf hcf hmono hsuf (by omega)
      subst hbc
      have hrr : r0 = r := cx.held.unique b r0 r hb hc
      subst hrr
      have := order (UScalar.eq_of_val_eq same)
      rw [pfv] at this
      rw [pgv, hpp]
      omega
    · -- two source segments of one output segment
      obtain ⟨r1, c1, s1, c2, s2, m1, m2, hs1, hs2, heq, x1, x2⟩ := cx.pre_row preD preU
      have hs1' := hs1
      rw [segEnd_eq ((cx.row_lt m1).2)] at hs1'
      have hs2' := hs2
      rw [segEnd_eq ((cx.row_lt m2).2)] at hs2'
      have hc1 : c1 = b := block_of_node (cx.row_lt m1).2 hbf hs1' hmono (by omega)
      have hc2 : c2 = c := block_of_node (cx.row_lt m2).2 hcf hs2' hsuf (by omega)
      subst hc1 hc2
      have hr1 : r1 = r := cx.held.unique c2 r1 r m2 hc
      rw [hr1] at m1 m2 heq
      have hr0 : r0 = r := cx.held.unique c1 r0 r hb m1
      rw [hr0] at pgv
      have hne : c1 ≠ c2 := by
        intro h; subst h
        exact same (by omega)
      rcases chain_order (fun c s => blockBase fs c + s) (SpliceLink fs chains) (segWidth fs)
          (segEnd fs) (chains r) (cx.held.distinct r)
          (fun c d h => by
            have hcm : c ∈ chains r := by obtain ⟨pre, post, split⟩ := h; rw [split]; simp
            have hdm : d ∈ chains r := by obtain ⟨pre, post, split⟩ := h; rw [split]; simp
            exact ⟨r, c, d, (cx.row_lt hcm).2, (cx.row_lt hdm).2, h, rfl, rfl⟩)
          c1 c2 s1 s2 m1 m2 hne hs1 hs2 heq with ⟨before, _, _, _⟩ | ⟨_, hs2e, hs1z, links⟩
      · -- the definition's block comes first
        rw [pgv, hpp]
        unfold segWidth at hkw before ⊢
        omega
      · -- the use's block comes first: its segment would dominate the definition's
        exfalso
        have hdf' : (defs.node.val[v.val]'hv).val = blockBase fs c1 + s1 := by omega
        have hn' : n.val = blockBase fs c2 + s2 := by omega
        rw [← hdf', ← hn'] at links
        have domDN : PathDom G (defs.node.val[v.val]'hv).val n.val := fun path hw => paths path hw
        have domND : PathDom G n.val (defs.node.val[v.val]'hv).val := fun path hw => by
          obtain ⟨r', hs, hr'⟩ := rtg_backward (fun h => cx.link_unique runF h) links hw
          exact hs.subset (List.mem_of_mem_head? (walk_head hr'))
        have reachN : Reachable G n.val := by
          have h0 := reach.reach runF c2 hcf
          rw [hnv]
          exact reach_intra specF hcf h0 su hsuf
        exact PathDom.antisymm same domDN domND reachN

/-- The row's instructions end with its last chain block's. -/
theorem row_len_eq {r : Nat} (hr : r < g.blocks.val.length) {rest : List Nat} {L : Nat}
    (chain : chains r = r :: rest) (last : (r :: rest).getLast? = some L) :
    chainOffset (segWidth fs) (chains r) L + segWidth fs L = g.blocks.val[r].instrs.val.length := by
  have hL : L ∈ chains r := by rw [chain]; exact List.mem_of_getLast? last
  obtain ⟨_, _, instrs⟩ := cx.live hr hL
  rw [instrs, List.length_flatMap, chain]
  exact chainOffset_last (segWidth fs) (r :: rest) L (chain ▸ cx.held.distinct r) last

/-- **All uses.** -/
theorem splice_uses (h : VerifiedFacts fs) (reach : AllReachable fs) {G G' : ssa.verify.SegGraph}
    (runF : ssa.verify.build_segments fs = ok G) (runG : ssa.verify.build_segments g = ok G')
    {defs defs' : ssa.verify.Defs} (hcol : ssa.verify.collect_defs fs G = ok (some defs))
    (sound' : DefTableSound defs' (SsaDefSite g G'))
    (nodup' : (g.blocks.val.flatMap verifierBlockDefinitions).Nodup)
    (complete' : ∀ x ∈ g.blocks.val.flatMap verifierBlockDefinitions,
      ∃ node, defs'.node.val[x.val]? = some node ∧ node ≠ ssa.verify.NONE)
    (keptI : ∀ b (hb : b < fs.blocks.val.length) i (hi : i < fs.blocks.val[b].instrs.val.length) uses,
      ssa.verify.instr_uses fs.blocks.val[b].instrs.val[i] (alloc.vec.Vec.new _) = ok uses →
      ∀ v ∈ uses.val, ¬ AbsorbedValue fs chains v)
    (keptT : ∀ b (hb : b < fs.blocks.val.length) uses,
      ssa.verify.term_uses fs.blocks.val[b].term (alloc.vec.Vec.new _) = ok uses →
      ∀ v ∈ uses.val, ¬ AbsorbedValue fs chains v) :
    UsesPrecede g G' defs' := by
  have specF := build_segments_sound (so_instr_sum_lt cx.rowsF) runF
  have specG := build_segments_sound (so_instr_sum_lt cx.rowsG) runG
  have hall := facts_at h runF hcol
  have toU : ∀ x, x < fs.blocks.val.length → ∃ xU : Std.Usize, xU.val = x := fun x hx => by
    have hxB : x < 2 ^ UScalarTy.Usize.numBits := by
      have := fs.blocks.property; scalar_tac
    exact ⟨UScalar.ofNatCore x hxB, UScalar.ofNatCore_val_eq hxB⟩
  intro bU hbg
  rcases spliced_row cx.held hbg with ⟨_, _, term, instrsE⟩ |
    ⟨rest, L, hL, _, chain, last, term, _, instrs⟩
  · -- an absorbed row: no uses
    refine ⟨?_, fun iU hi => ?_⟩
    · obtain ⟨n', hn', _⟩ := term_node_ok runG cx.rowsG bU hbg
      refine ⟨alloc.vec.Vec.new _, n', by rw [term]; rfl, hn', fun v hv => ?_⟩
      simp [alloc.vec.Vec.new] at hv
    · rw [instrsE] at hi; cases hi
  have hLm : L ∈ chains bU.val := by rw [chain]; exact List.mem_of_getLast? last
  refine ⟨?_, fun kU hk => ?_⟩
  · -- the terminator: the last chain block's
    obtain ⟨LU, hLU⟩ := toU L hL
    subst hLU
    obtain ⟨⟨uses, node, hu, hnode, hp⟩, _⟩ := hall LU hL
    obtain ⟨n', hn', hn'v⟩ := term_node_ok runG cx.rowsG bU hbg
    have hnv := specF.term_node_val LU hL node hnode
    refine ⟨uses, n', by rw [term]; exact hu, hn', fun v hv => ?_⟩
    have hlen := cx.row_len_eq hbg chain last
    have hlt := rows_instr_lt cx.rowsG hbg
    have hltF := rows_instr_lt cx.rowsF hL
    refine cx.splice_precedes reach runF runG sound' nodup' complete' hbg hLm (le_refl _)
      (keptT LU.val hL uses hu v hv) (by rw [hnv, segEnd_eq hL]) ?_ ?_ ?_ (hp v hv)
    · rw [hn'v, cx.row_end_eq hbg chain last]; omega
    · rw [i64_cast_val _ (by simpa using hltF)]; simp
    · rw [i64_cast_val _ (by simpa using hlt), i64_cast_val _ (by simpa using hltF)]
      have e1 : g.blocks.val[bU.val].instrs.length = g.blocks.val[bU.val].instrs.val.length := rfl
      have e2 : fs.blocks.val[LU.val].instrs.length = fs.blocks.val[LU.val].instrs.val.length := rfl
      have e3 : segWidth fs LU.val = fs.blocks.val[LU.val].instrs.val.length := by
        unfold segWidth; rw [sourceInstrs_at hL]
      simp only [alloc.vec.Vec.len_val]
      omega
  · -- an instruction: one of a chain block's
    obtain ⟨c, hc, hcf, i, hi, hki, at_⟩ := cx.row_instr hbg hk
    obtain ⟨cU, hcU⟩ := toU c hcf
    subst hcU
    have hiB : i < 2 ^ UScalarTy.Usize.numBits := by
      have := rows_instr_lt cx.rowsF hcf; scalar_tac
    let iU : Std.Usize := UScalar.ofNatCore i hiB
    have hiv : iU.val = i := UScalar.ofNatCore_val_eq hiB
    have hiU : iU.val < fs.blocks.val[cU.val].instrs.val.length := by rw [hiv]; exact hi
    obtain ⟨_, hinstrs⟩ := hall cU hcf
    obtain ⟨uses, base, seg, node, hu, hbase, hseg, hnode, hp⟩ := hinstrs iU hiU
    obtain ⟨base', hbase', hsegs⟩ := collect_defs_segments runG cx.rowsG bU g.blocks.val[bU.val]
      (so_index_usize_ok g.blocks bU hbg)
    obtain ⟨seg', hseg', hfit, _⟩ := hsegs kU _ (so_index_usize_ok _ kU hk)
    obtain ⟨node', hnode', hnode'v⟩ := add_u32_some base' seg' hfit
    have hsame : g.blocks.val[bU.val].instrs.val[kU.val] = fs.blocks.val[cU.val].instrs.val[iU.val] := by
      simp only [hiv]; exact at_
    refine ⟨uses, base', seg', node', by rw [hsame]; exact hu, hbase', hseg', hnode', fun v hv => ?_⟩
    have bv := specF.base_val cU.val hcf
    have bv' := specG.base_val bU.val hbg
    obtain ⟨_, e1⟩ := index_usize_getElem hbase
    obtain ⟨_, e2⟩ := index_usize_getElem hbase'
    have sv := specF.seg_of_val cU iU hcf hiU _ hseg
    have sv' := specG.seg_of_val bU kU hbg hk _ hseg'
    have hnv := add_u32_val hnode
    have hiw : i ≤ segWidth fs cU.val := by unfold segWidth; rw [sourceInstrs_at hcf]; omega
    have hrs := cx.row_seg hbg hc hiw
    rw [sourceInstrs_at hcf, ← hki] at hrs
    have hmono := segOffset_mono (instrs := fs.blocks.val[cU.val].instrs.val)
      (show i ≤ fs.blocks.val[cU.val].instrs.val.length by omega)
    have hlt := rows_instr_lt cx.rowsG hbg
    have hltF := rows_instr_lt cx.rowsF hcf
    refine cx.splice_precedes reach runF runG sound' nodup' complete' hbg hc
      (su := segOffset fs.blocks.val[cU.val].instrs.val i) (by rw [segEnd_eq hcf]; exact hmono)
      (keptI cU.val hcf iU.val hiU uses hu v hv) ?_ ?_ ?_ ?_ (hp v hv)
    · rw [hnv, e1, bv, sv, hiv]
    · rw [hnode'v, e2, bv', sv', hrs]; omega
    · rw [i64_cast_val _ (by omega)]; simp
    · rw [i64_cast_val _ (by omega), i64_cast_val _ (by omega), hiv, hki]; push_cast; ring

end SpliceCtx

end BeamcProofs.Opt.Preserve
