import BeamcProofs.Opt.Preserve.DeleteWalks
import BeamcProofs.Opt.Preserve.MergeUses
/-
  Deleting instructions keeps every use preceded by its definition.

  A kept use sits in the output segment of its input segment, its definition (a parameter, or a
  kept instruction: the deleted ones define nothing that is still read) in the output segment
  of the input definition. An output walk to the use lifts to an input walk (`walk_lift'`),
  which meets the input definition, so the output walk meets the output definition. When the
  two share an output segment they share an input segment (and keep their order), or the
  definition's segment comes first in the block; the reverse order would make the use's
  segment and the definition's dominate each other, which reachability of the block rules
  out. The block is reachable because it holds a deleted instruction (`reachDel`).
-/

namespace BeamcProofs.Opt.Preserve

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Ssa
open BeamcProofs.Opt.FullPassSound.Gvn (verifierBlockDefinitions verifierDestinations)
open BeamcProofs.Opt.FullPassSound.Compaction (compact position position_next compact_length)

/-- `v` is a destination of a deleted instruction. -/
def DeletedDef (f : ssa.SsaFunction) (keep : Nat → Nat → Bool) (v : ssa.ValId) : Prop :=
  ∃ b, ∃ hb : b < f.blocks.val.length, ∃ i, ∃ hi : i < f.blocks.val[b].instrs.val.length,
    keep b i = false ∧ v ∈ verifierDestinations f.blocks.val[b].instrs.val[i]

namespace Deletion

variable {f g : ssa.SsaFunction} {keep : Nat → Nat → Bool} (d : Deletion f g keep)
include d

/-- The output instruction at the image of a kept input instruction. -/
theorem kept_at {b : Nat} (hb : b < f.blocks.val.length) {k : Nat}
    (hk : k < f.blocks.val[b].instrs.val.length) (hp : keep b k = true) :
    ∃ hk' : position (keep b) k < (g.blocks.val[b]'(d.lenG hb)).instrs.val.length,
      (g.blocks.val[b]'(d.lenG hb)).instrs.val[position (keep b) k] = f.blocks.val[b].instrs.val[k] := by
  obtain ⟨h, he⟩ := compact_getElem (keep b) f.blocks.val[b].instrs.val hk hp
  have hgl := d.instrs' hb
  exact ⟨by rw [hgl]; exact h, by rw [← he]; exact List.getElem_of_eq hgl _⟩

/-- Where a still-defined input definition lands in the output. -/
theorem def_map {G G' : ssa.verify.SegGraph} (specF : BuildSegmentsSpec f G)
    (specG : BuildSegmentsSpec g G') (rowsF : RowsFit f.blocks.val) (rowsG : RowsFit g.blocks.val)
    {v : ssa.ValId} (kept : ¬ DeletedDef f keep v) {lf : DefLoc} (hdf : DefinedAt f v.val lf) :
    ∃ lg, DefinedAt g v.val lg ∧ ∀ {nf pf ng pg}, SiteAt f G lf nf pf → SiteAt g G' lg ng pg →
      DelPre f g keep ng.val nf.val ∧
      (pg.val = -1 ∨ ∃ b k, ∃ hb : b < f.blocks.val.length,
        ∃ hk : k < f.blocks.val[b].instrs.val.length, keep b k = true ∧ pf.val = k ∧
        pg.val = position (keep b) k ∧
        nf.val = blockBase f b + segOffset f.blocks.val[b].instrs.val (k + 1)) := by
  cases lf with
  | param b =>
    obtain ⟨hb, x, hx, ex⟩ := hdf
    have hbg := d.lenG hb
    refine ⟨.param b, ⟨hbg, x, by rw [d.params b hb hbg]; exact hx, ex⟩, fun hsf hsg => ?_⟩
    obtain ⟨nfv, _⟩ := site_param_vals specF hsf hb
    obtain ⟨ngv, pgv⟩ := site_param_vals specG hsg hbg
    refine ⟨⟨b, hb, 0, Nat.zero_le _, by rw [nfv, segOffset_zero, Nat.add_zero], ?_⟩, .inl pgv⟩
    rw [ngv, gOff_zero, Nat.add_zero]
  | instr b k =>
    obtain ⟨hb, hk, x, hx, ex⟩ := hdf
    have hp : keep b k = true := by
      cases e : keep b k
      · exact absurd ⟨b, hb, k, hk, e, valId_ext ex ▸ hx⟩ kept
      · rfl
    obtain ⟨hk', at_⟩ := d.kept_at hb hk hp
    refine ⟨.instr b (position (keep b) k), ⟨d.lenG hb, hk', x, by rw [at_]; exact hx, ex⟩,
      fun hsf hsg => ?_⟩
    obtain ⟨_, _, nfv, pfv⟩ := site_instr_vals specF rowsF hsf
    obtain ⟨_, _, ngv, pgv⟩ := site_instr_vals specG rowsG hsg
    simp only [at_] at ngv pgv
    have hsucc := segOffset_succ hk
    have g1 := gOff_succ (keep := keep) hb hk
    rw [hp, if_pos rfl] at g1
    have g0 : segOffset (g.blocks.val[b]'(d.lenG hb)).instrs.val (position (keep b) k) =
        gOff f keep b hb k := by unfold gOff; rw [d.instrs' hb]
    refine ⟨⟨b, hb, k + 1, hk, by rw [nfv, hsucc]; omega, by rw [ngv, g0, g1]; omega⟩, ?_⟩
    cases he : edgeOf f.blocks.val[b].instrs.val[k] with
    | some t => left; rw [pgv]; simp [he]
    | none =>
      right
      refine ⟨b, k, hb, hk, hp, ?_, ?_, ?_⟩
      · rw [pfv]; simp [he]
      · rw [pgv]; simp [he]
      · rw [nfv, hsucc]; omega

/-- **One use.** A use preceded in the input is preceded in the output. -/
theorem delete_precedes {G G' : ssa.verify.SegGraph}
    (runF : ssa.verify.build_segments f = ok G) (runG : ssa.verify.build_segments g = ok G')
    (rowsF : RowsFit f.blocks.val)
    (reachDel : ∀ b (hb : b < f.blocks.val.length) i (hi : i < f.blocks.val[b].instrs.val.length),
      keep b i = false → Reachable G (blockBase f b))
    {defs defs' : ssa.verify.Defs}
    (sound' : DefTableSound defs' (SsaDefSite g G'))
    (nodup' : (g.blocks.val.flatMap verifierBlockDefinitions).Nodup)
    (complete' : ∀ x ∈ g.blocks.val.flatMap verifierBlockDefinitions,
      ∃ node, defs'.node.val[x.val]? = some node ∧ node ≠ ssa.verify.NONE)
    {c : Nat} (hc : c < f.blocks.val.length) {iu : Nat}
    (hiu : iu ≤ f.blocks.val[c].instrs.val.length) {v : ssa.ValId} (kept : ¬ DeletedDef f keep v)
    {n n' : Std.U32} {p p' : Std.I64}
    (hnv : n.val = blockBase f c + segOffset f.blocks.val[c].instrs.val iu)
    (hnv' : n'.val = blockBase g c + gOff f keep c hc iu)
    (hpv : p.val = iu) (hpp : p'.val = position (keep c) iu)
    (hf : Precedes f G defs v n p) : Precedes g G' defs' v n' p' := by
  have rowsG := d.rows rowsF
  have specF := build_segments_sound (so_instr_sum_lt rowsF) runF
  have specG := build_segments_sound (so_instr_sum_lt rowsG) runG
  have h0 : 0 < f.blocks.val.length := Nat.lt_of_le_of_lt (Nat.zero_le _) hc
  have preU : DelPre f g keep n'.val n.val := ⟨c, hc, iu, hiu, hnv, hnv'⟩
  obtain ⟨hv, hp, site, paths, order⟩ := hf
  obtain ⟨lf, hdf, hsf⟩ := site_loc site
  obtain ⟨lg, hdg, hmap⟩ := d.def_map specF specG rowsF rowsG kept hdf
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
    obtain ⟨q, hq, hcov⟩ := d.walk_lift' h0 runF runG rowsF hw n.val preU
    obtain ⟨y', hy', hpre⟩ := hcov _ (paths q hq)
    rw [hnode'', d.pre_fun preD hpre]
    exact hy'
  · -- positions in a shared output segment
    rw [hnode''] at e
    have e2 : n''.val = n'.val := congrArg UScalar.val e
    rw [e2] at preD
    rcases hpos with hm1 | ⟨b, k, hb, hk, hkeep, pfv, pgv, nfv⟩
    · rw [hm1, hpp]; omega
    have hmono := segOffset_mono (instrs := f.blocks.val[b].instrs.val)
      (show k + 1 ≤ f.blocks.val[b].instrs.val.length by omega)
    have hmonoU := segOffset_mono (instrs := f.blocks.val[c].instrs.val) hiu
    by_cases same : (defs.node.val[v.val]'hv).val = n.val
    · -- one input segment: the input order carries over
      have hbc : b = c := block_of_node hb hc hmono hmonoU (by omega)
      subst hbc
      have := order (UScalar.eq_of_val_eq same)
      rw [pfv, hpv] at this
      rw [pgv, hpp]
      have := position_lt_of_keep (keep b) hkeep (show k < iu by omega)
      omega
    · -- two input segments of one output segment, both in block `c`
      have preD2 : DelPre f g keep (blockBase g b + gOff f keep b hb (k + 1))
          (defs.node.val[v.val]'hv).val := ⟨b, hb, k + 1, hk, nfv, rfl⟩
      have hn2 := d.pre_fun preD preD2
      have hbc : b = c := block_of_node (f := g) (d.lenG hb) (d.lenG hc) (d.gOff_le hb (i := k + 1) hk)
        (d.gOff_le hc hiu) (by omega)
      subst hbc
      have hgo : gOff f keep b hb (k + 1) = gOff f keep b hb iu := by omega
      have hne : segOffset f.blocks.val[b].instrs.val (k + 1) ≠ segOffset f.blocks.val[b].instrs.val iu := by
        intro h; exact same (by omega)
      rcases Nat.lt_or_gt_of_ne hne with lt | gt
      · -- the definition's segment comes first
        have hki : k + 1 < iu ∨ k + 1 = iu := by
          by_contra hcon
          have := segOffset_mono (instrs := f.blocks.val[b].instrs.val) (show iu ≤ k + 1 by omega)
          omega
        rw [pgv, hpp]
        have := position_lt_of_keep (keep b) hkeep (show k < iu by omega)
        omega
      · -- the use's segment comes first: it would dominate the definition's
        exfalso
        have hik : iu ≤ k + 1 := by
          by_contra hcon
          have := segOffset_mono (instrs := f.blocks.val[b].instrs.val) (show k + 1 ≤ iu by omega)
          omega
        obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hik
        have links := d.chain_rtg hb iu m (by omega) (by rw [← hm]; exact hgo.symm)
        rw [← hm, ← nfv, ← hnv] at links
        have domDN : PathDom G (defs.node.val[v.val]'hv).val n.val := fun path hw => paths path hw
        have domND : PathDom G n.val (defs.node.val[v.val]'hv).val := fun path hw => by
          obtain ⟨r', hs, hr'⟩ := rtg_backward (fun h => d.link_unique runF rowsF h) links hw
          exact hs.subset (List.mem_of_mem_head? (walk_head hr'))
        have reachN : Reachable G n.val := by
          rcases Relation.ReflTransGen.cases_head links with eq | ⟨z, step, _⟩
          · exact absurd eq.symm same
          · obtain ⟨b2, hb2, i2, hi2, hk2, _, hx2, _⟩ := step
            have hmono2 := segOffset_mono (instrs := f.blocks.val[b2].instrs.val) hi2.le
            rw [hx2]
            exact reach_intra specF hb2 (reachDel b2 hb2 i2 hi2 hk2) _ hmono2
        exact PathDom.antisymm same domDN domND reachN

/-- **All uses.** -/
theorem delete_uses (h : VerifiedFacts f) {G G' : ssa.verify.SegGraph}
    (runF : ssa.verify.build_segments f = ok G) (runG : ssa.verify.build_segments g = ok G')
    (rowsF : RowsFit f.blocks.val)
    (reachDel : ∀ b (hb : b < f.blocks.val.length) i (hi : i < f.blocks.val[b].instrs.val.length),
      keep b i = false → Reachable G (blockBase f b))
    {defs defs' : ssa.verify.Defs} (hcol : ssa.verify.collect_defs f G = ok (some defs))
    (sound' : DefTableSound defs' (SsaDefSite g G'))
    (nodup' : (g.blocks.val.flatMap verifierBlockDefinitions).Nodup)
    (complete' : ∀ x ∈ g.blocks.val.flatMap verifierBlockDefinitions,
      ∃ node, defs'.node.val[x.val]? = some node ∧ node ≠ ssa.verify.NONE)
    (unusedI : ∀ b (hb : b < f.blocks.val.length) i (hi : i < f.blocks.val[b].instrs.val.length),
      keep b i = true → ∀ uses,
      ssa.verify.instr_uses f.blocks.val[b].instrs.val[i] (alloc.vec.Vec.new _) = ok uses →
      ∀ v ∈ uses.val, ¬ DeletedDef f keep v)
    (unusedT : ∀ b (hb : b < f.blocks.val.length) uses,
      ssa.verify.term_uses f.blocks.val[b].term (alloc.vec.Vec.new _) = ok uses →
      ∀ v ∈ uses.val, ¬ DeletedDef f keep v) :
    UsesPrecede g G' defs' := by
  have rowsG := d.rows rowsF
  have specF := build_segments_sound (so_instr_sum_lt rowsF) runF
  have specG := build_segments_sound (so_instr_sum_lt rowsG) runG
  have hall := facts_at h runF hcol
  intro bU hbg
  have hbf : bU.val < f.blocks.val.length := d.length ▸ hbg
  have hlt := rows_instr_lt rowsG hbg
  have hltF := rows_instr_lt rowsF hbf
  have hlenG := d.instr_len hbf
  obtain ⟨⟨uses, node, hu, hnode, hp⟩, hinstrs⟩ := hall bU hbf
  refine ⟨?_, fun kU hk => ?_⟩
  · -- the terminator
    obtain ⟨n', hn', hn'v⟩ := term_node_ok runG rowsG bU hbg
    have hnv := specF.term_node_val bU hbf node hnode
    refine ⟨uses, n', by rw [d.term bU.val hbf hbg]; exact hu, hn', fun v hv => ?_⟩
    refine d.delete_precedes runF runG rowsF reachDel sound' nodup' complete' hbf (Nat.le_refl _)
      (unusedT bU.val hbf uses hu v hv) hnv ?_ ?_ ?_ (hp v hv)
    · rw [hn'v, d.gOff_end hbf]
    · rw [i64_cast_val _ (by simpa using hltF)]; simp
    · rw [i64_cast_val _ (by simpa using hlt)]
      simp only [alloc.vec.Vec.len_val]
      have e1 : g.blocks.val[bU.val].instrs.length = g.blocks.val[bU.val].instrs.val.length := rfl
      rw [e1, hlenG]
  · -- a kept instruction
    have hgl := d.instrs' hbf
    have hk' : kU.val < (compact (keep bU.val) f.blocks.val[bU.val].instrs.val).length := by
      rw [← hgl]; exact hk
    obtain ⟨i, hi, hkeep, hpos, hat⟩ := compact_preimage' (keep bU.val) f.blocks.val[bU.val].instrs.val hk'
    have hiB : i < 2 ^ UScalarTy.Usize.numBits := by scalar_tac
    let iU : Std.Usize := UScalar.ofNatCore i hiB
    have hiv : iU.val = i := UScalar.ofNatCore_val_eq hiB
    have hiU : iU.val < f.blocks.val[bU.val].instrs.val.length := by rw [hiv]; exact hi
    obtain ⟨uses, base, seg, node, hu, hbase, hseg, hnode, hp⟩ := hinstrs iU hiU
    obtain ⟨base', hbase', hsegs⟩ := collect_defs_segments runG rowsG bU g.blocks.val[bU.val]
      (so_index_usize_ok g.blocks bU hbg)
    obtain ⟨seg', hseg', hfit, _⟩ := hsegs kU _ (so_index_usize_ok _ kU hk)
    obtain ⟨node', hnode', hnode'v⟩ := add_u32_some base' seg' hfit
    have hsame : g.blocks.val[bU.val].instrs.val[kU.val] = f.blocks.val[bU.val].instrs.val[iU.val] := by
      simp only [hiv]; rw [← hat]; exact List.getElem_of_eq hgl hk
    refine ⟨uses, base', seg', node', by rw [hsame]; exact hu, hbase', hseg', hnode', fun v hv => ?_⟩
    have bv := specF.base_val bU.val hbf
    have bv' := specG.base_val bU.val hbg
    obtain ⟨_, e1⟩ := index_usize_getElem hbase
    obtain ⟨_, e2⟩ := index_usize_getElem hbase'
    have sv := specF.seg_of_val bU iU hbf hiU _ hseg
    have sv' := specG.seg_of_val bU kU hbg hk _ hseg'
    have hnv := add_u32_val hnode
    refine d.delete_precedes runF runG rowsF reachDel sound' nodup' complete' hbf hi.le
      (unusedI bU.val hbf iU.val hiU (by rw [hiv]; exact hkeep) uses hu v hv) ?_ ?_ ?_ ?_ (hp v hv)
    · rw [hnv, e1, bv, sv, hiv]
    · rw [hnode'v, e2, bv', sv']
      unfold gOff
      rw [hpos, hgl]
    · rw [i64_cast_val _ (by omega), hiv]
    · rw [i64_cast_val _ (by omega), hpos]

end Deletion

end BeamcProofs.Opt.Preserve
