import BeamcProofs.Opt.Preserve.TcoRank
import BeamcProofs.Opt.Preserve.TcoWalks
/-
  Path dominance after `opt.tco.tco`.

  Every output edge other than the trampoline's and the rewritten tail calls' (both enter the
  old entry, now at segment `H = blockBase g n`) is the image under `tcoNode` of an input edge
  (`tco_edge_map`). An output walk to a kept segment thus lifts, from its last visit of `H`,
  to an input walk (`walk_lift_entry`), which meets the input definition; its preimage is the
  output definition. Positions only grow (an appended `RedsCheck` moves the terminator), so the
  input order carries over. The trampoline's own uses are its parameters.
-/

namespace BeamcProofs.Opt.Preserve

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Ssa
open BeamcProofs.Opt.Extracted.TcoConcrete (TcoConcreteEdit)
open BeamcProofs.Opt.FullPassSound.Gvn (verifierBlockDefinitions verifierDestinations)

section

variable {p q : ssa.SsaProgram} {fi : Usize} (edit : TcoConcreteEdit p q fi)
include edit

/-- Output block `j ≥ 1` starts after the trampoline. -/
theorem tco_base_pos {j : Nat} (hj : 1 ≤ j) (hjg : j < edit.rewritten.blocks.val.length) :
    1 ≤ blockBase edit.rewritten j := by
  have h0 : 0 < edit.rewritten.blocks.val.length := by omega
  have hs : blockBase edit.rewritten 1 = blockBase edit.rewritten 0 +
      blockSegCount (edit.rewritten.blocks.val[0]'h0) := blockBase_succ h0
  have hm := blockBase_mono (f := edit.rewritten) hj
  unfold blockSegCount at hs
  rw [blockBase_zero] at hs
  omega

theorem tco_H_ne (h0 : 0 < edit.original.blocks.val.length) :
    blockBase edit.rewritten edit.original.blocks.val.length ≠ 0 := by
  have := tco_base_pos edit (j := edit.original.blocks.val.length) h0 (by rw [tco_len edit]; omega)
  omega

theorem tco_H_node (h0 : 0 < edit.original.blocks.val.length) :
    tcoNode edit (blockBase edit.rewritten edit.original.blocks.val.length) = 0 := by
  have := tcoNode_eq edit (b := 0) h0 (s := 0) (Nat.zero_le _)
  simpa [tcoIdx, blockBase_zero] using this

/-- Output block `j ≥ 1` is input block `tcoInv n j`. -/
theorem tco_inv {j : Nat} (hj : 1 ≤ j) (hjg : j < edit.rewritten.blocks.val.length) :
    tcoIdx edit.original.blocks.val.length (tcoInv edit.original.blocks.val.length j) = j ∧
      tcoInv edit.original.blocks.val.length j < edit.original.blocks.val.length :=
  tcoIdx_inv hj (by rw [tco_len edit] at hjg; omega)

/-- **Output edges.** Every output edge not entering the old entry is the image of an input
edge, and does not leave the trampoline. -/
theorem tco_edge_map {G G' : ssa.verify.SegGraph} (specF : BuildSegmentsSpec edit.original G)
    (runG : ssa.verify.build_segments edit.rewritten = ok G')
    (rowsG : RowsFit edit.rewritten.blocks.val) {a b : Nat} (he : SegmentEdge G' a b)
    (hb : b ≠ blockBase edit.rewritten edit.original.blocks.val.length) :
    a ≠ 0 ∧ SegmentEdge G (tcoNode edit a) (tcoNode edit b) := by
  have hhead : edit.header.val = edit.original.blocks.val.length := edit.headerVal
  obtain ⟨j, hj, ⟨s, hs, ha, hb'⟩ | ⟨k, hk, t, het, ht, ha, hb'⟩ | ⟨t, htm, ht, ha, hb'⟩⟩ :=
    segment_edge_cases runG rowsG he
  all_goals by_cases hj0 : j = 0
  · -- the trampoline has no instructions
    subst hj0
    obtain ⟨_, htr⟩ := tco_trampoline edit
    simp [htr, segOffset] at hs
  · obtain ⟨hidx, hi⟩ := tco_inv edit (j := j) (by omega) hj
    generalize hI : tcoInv edit.original.blocks.val.length j = i at hidx hi
    subst hidx
    subst ha hb'
    have hseg := tco_segOffset edit hi hj
    rw [hseg.2] at hs
    have hbase := tco_base_pos edit (j := tcoIdx edit.original.blocks.val.length i) (by omega) hj
    refine ⟨by omega, ?_⟩
    rw [tcoNode_eq edit hi (le_of_lt hs), show
      blockBase edit.rewritten (tcoIdx edit.original.blocks.val.length i) + s + 1 =
        blockBase edit.rewritten (tcoIdx edit.original.blocks.val.length i) + (s + 1) by omega,
      tcoNode_eq edit hi hs]
    exact specF.intra_edge i hi s hs
  · subst hj0
    obtain ⟨_, htr⟩ := tco_trampoline edit
    simp [htr] at hk
  · obtain ⟨hidx, hi⟩ := tco_inv edit (j := j) (by omega) hj
    generalize hI : tcoInv edit.original.blocks.val.length j = i at hidx hi
    subst hidx
    subst ha hb'
    obtain ⟨_, _, _, ⟨pre, hins, hplen, hpre⟩, _⟩ := tco_block edit hi
    -- the instruction is a renumbered input instruction
    have hkp : k < pre.length := by
      by_contra hge
      have hx : (edit.rewritten.blocks.val[tcoIdx edit.original.blocks.val.length i]'hj).instrs.val[k]'hk ∈
          tailExtra edit.original.id edit.fits edit.charges (edit.original.blocks.val[i]'hi).term := by
        have := List.getElem_mem hk
        simp only [hins, List.getElem_append_right (Nat.le_of_not_gt hge)] at this ⊢
        exact List.getElem_mem _
      rw [tailExtra_edge hx] at het
      cases het
    have hkf : k < (edit.original.blocks.val[i]'hi).instrs.val.length := hplen ▸ hkp
    have hget : (edit.rewritten.blocks.val[tcoIdx edit.original.blocks.val.length i]'hj).instrs.val[k]'hk =
        pre[k]'hkp := by
      simp only [hins, List.getElem_append_left hkp]
    rw [hget] at het
    obtain ⟨t0, het0, hid⟩ := tco_instr_edge edit (hpre k hkf hkp) het
    have ht0 := tco_mapped_lt edit hid
    have htv := tco_map_at edit ht0 hid
    have hseg := tco_segOffset edit hi hj
    have hbase := tco_base_pos edit (j := tcoIdx edit.original.blocks.val.length i) (by omega) hj
    by_cases h00 : t0.val = 0
    · exfalso; apply hb; rw [htv, h00]; rfl
    · have hidxt : tcoIdx edit.original.blocks.val.length t0.val = t0.val := by simp [tcoIdx, h00]
      refine ⟨by omega, ?_⟩
      have hle : segOffset (edit.original.blocks.val[i]'hi).instrs.val k ≤
          segOffset (edit.original.blocks.val[i]'hi).instrs.val
            (edit.original.blocks.val[i]'hi).instrs.val.length := segOffset_mono (by omega)
      rw [hseg.1 k (by omega), tcoNode_eq edit hi hle, htv, hidxt]
      have := tcoNode_eq edit ht0 (s := 0) (Nat.zero_le _)
      rw [hidxt, Nat.add_zero, Nat.add_zero] at this
      rw [this]
      exact specF.fail_edge i hi k hkf t0 het0 ht0
  · subst hj0
    obtain ⟨_, htr⟩ := tco_trampoline edit
    simp only [htr, termTargets, List.mem_singleton] at htm
    exfalso; apply hb; rw [hb', htm, hhead]
  · obtain ⟨hidx, hi⟩ := tco_inv edit (j := j) (by omega) hj
    generalize hI : tcoInv edit.original.blocks.val.length j = i at hidx hi
    subst hidx
    subst ha hb'
    obtain ⟨_, _, _, _, hterm⟩ := tco_block edit hi
    have hseg := tco_segOffset edit hi hj
    have hbase := tco_base_pos edit (j := tcoIdx edit.original.blocks.val.length i) (by omega) hj
    rcases hterm with ⟨args, _, _, hjump⟩ | ⟨_, hremap⟩
    · rw [hjump] at htm
      simp only [termTargets, List.mem_singleton] at htm
      exfalso; apply hb; rw [htm, hhead]
    · obtain ⟨y, hy, hid⟩ := (remap_term_facts hremap).2.1 t htm
      have hy0 := tco_mapped_lt edit hid
      have htv := tco_map_at edit hy0 hid
      by_cases h00 : y.val = 0
      · exfalso; apply hb; rw [htv, h00]; rfl
      · have hidxt : tcoIdx edit.original.blocks.val.length y.val = y.val := by simp [tcoIdx, h00]
        refine ⟨by omega, ?_⟩
        rw [hseg.2, tcoNode_eq edit hi (le_refl _), htv, hidxt]
        have := tcoNode_eq edit hy0 (s := 0) (Nat.zero_le _)
        rw [hidxt, Nat.add_zero, Nat.add_zero] at this
        rw [this]
        exact specF.term_edge i hi y hy hy0


/-- Where an input definition lands in the output. -/
def tcoLoc (n : Nat) : DefLoc → DefLoc
  | .param b => .param (tcoIdx n b)
  | .instr b k => .instr (tcoIdx n b) k

theorem tco_def_map {G G' : ssa.verify.SegGraph} (specF : BuildSegmentsSpec edit.original G)
    (specG : BuildSegmentsSpec edit.rewritten G') (rowsF : RowsFit edit.original.blocks.val)
    (rowsG : RowsFit edit.rewritten.blocks.val) {v : Nat} {lf : DefLoc}
    (hdf : DefinedAt edit.original v lf) :
    DefinedAt edit.rewritten v (tcoLoc edit.original.blocks.val.length lf) ∧
      ∀ {nf pf ng pg}, SiteAt edit.original G lf nf pf →
        SiteAt edit.rewritten G' (tcoLoc edit.original.blocks.val.length lf) ng pg →
        ∃ (b : Nat) (hb : b < edit.original.blocks.val.length) (off : Nat),
          off ≤ segOffset (edit.original.blocks.val[b]'hb).instrs.val
            (edit.original.blocks.val[b]'hb).instrs.val.length ∧
          nf.val = blockBase edit.original b + off ∧
          ng.val = blockBase edit.rewritten (tcoIdx edit.original.blocks.val.length b) + off ∧
          pg.val = pf.val := by
  cases lf with
  | param b =>
    obtain ⟨hb, x, hx, ex⟩ := hdf
    obtain ⟨hj, hpar, -⟩ := tco_block edit hb
    refine ⟨⟨hj, x, by rw [hpar]; exact hx, ex⟩, fun hsf hsg => ?_⟩
    obtain ⟨nfv, pfv⟩ := site_param_vals specF hsf hb
    obtain ⟨ngv, pgv⟩ := site_param_vals specG hsg hj
    exact ⟨b, hb, 0, Nat.zero_le _, by rw [nfv]; rfl, by rw [ngv]; rfl, by rw [pgv, pfv]⟩
  | instr b k =>
    obtain ⟨hb, hk, x, hx, ex⟩ := hdf
    obtain ⟨hj, -, -, ⟨pre, hins, hplen, hpre⟩, -⟩ := tco_block edit hb
    have hkp : k < pre.length := hplen ▸ hk
    have hkg : k < (edit.rewritten.blocks.val[tcoIdx edit.original.blocks.val.length b]'hj).instrs.val.length := by
      rw [hins, List.length_append]; omega
    have hget : (edit.rewritten.blocks.val[tcoIdx edit.original.blocks.val.length b]'hj).instrs.val[k]'hkg =
        pre[k]'hkp := by
      simp only [hins, List.getElem_append_left hkp]
    have hset := hpre k hk hkp
    refine ⟨⟨hj, hkg, x, by rw [hget, set_edge_dests hset]; exact hx, ex⟩, fun hsf hsg => ?_⟩
    obtain ⟨_, _, nfv, pfv⟩ := site_instr_vals specF rowsF hsf
    obtain ⟨_, _, ngv, pgv⟩ := site_instr_vals specG rowsG hsg
    have hseg := (tco_segOffset edit hb hj).1 k (le_of_lt hk)
    have hcnt := segEdgeCount_set hset
    have hsucc := segOffset_succ hk
    have hmono := segOffset_mono (instrs := (edit.original.blocks.val[b]'hb).instrs.val)
      (show k + 1 ≤ (edit.original.blocks.val[b]'hb).instrs.val.length by omega)
    obtain ⟨_, hnone, hsome, _⟩ := set_edge_facts hset
    have hsomeEq : (edgeOf ((edit.rewritten.blocks.val[tcoIdx edit.original.blocks.val.length b]'hj).instrs.val[k]'hkg)).isSome =
        (edgeOf ((edit.original.blocks.val[b]'hb).instrs.val[k]'hk)).isSome := by
      rw [hget]
      cases he : edgeOf ((edit.original.blocks.val[b]'hb).instrs.val[k]'hk) with
      | none => rw [hnone he, he]
      | some t => obtain ⟨t', he', _⟩ := hsome t he; rw [he']; rfl
    refine ⟨b, hb, segOffset (edit.original.blocks.val[b]'hb).instrs.val k +
      segEdgeCount ((edit.original.blocks.val[b]'hb).instrs.val[k]'hk), by omega, by rw [nfv]; omega, ?_, ?_⟩
    · rw [ngv, hseg, hget, hcnt]; omega
    · rw [pgv, pfv, hsomeEq]

omit edit in
theorem tcoIdx_inj {n b i : Nat} (hb : b < n) (hi : i < n) (h : tcoIdx n b = tcoIdx n i) : b = i := by
  unfold tcoIdx at h; split_ifs at h <;> omega

/-- **One use.** A use preceded in the input is preceded at the same place in the output, at a
position no earlier. -/
theorem tco_precedes {G G' : ssa.verify.SegGraph}
    (runF : ssa.verify.build_segments edit.original = ok G)
    (runG : ssa.verify.build_segments edit.rewritten = ok G')
    (rowsF : RowsFit edit.original.blocks.val) (rowsG : RowsFit edit.rewritten.blocks.val)
    {defs defs' : ssa.verify.Defs}
    (sound' : DefTableSound defs' (SsaDefSite edit.rewritten G'))
    (nodup' : (edit.rewritten.blocks.val.flatMap verifierBlockDefinitions).Nodup)
    (complete' : ∀ x ∈ edit.rewritten.blocks.val.flatMap verifierBlockDefinitions,
      ∃ node, defs'.node.val[x.val]? = some node ∧ node ≠ ssa.verify.NONE)
    {i : Nat} (hi : i < edit.original.blocks.val.length) {su : Nat}
    (hsu : su ≤ segOffset (edit.original.blocks.val[i]'hi).instrs.val
      (edit.original.blocks.val[i]'hi).instrs.val.length)
    {v : ssa.ValId} {u u' : Std.U32} {pu pu' : Std.I64}
    (hnv : u.val = blockBase edit.original i + su)
    (hnv' : u'.val = blockBase edit.rewritten (tcoIdx edit.original.blocks.val.length i) + su)
    (hpp : pu.val ≤ pu'.val)
    (hf : Precedes edit.original G defs v u pu) : Precedes edit.rewritten G' defs' v u' pu' := by
  have specF := build_segments_sound (so_instr_sum_lt rowsF) runF
  have specG := build_segments_sound (so_instr_sum_lt rowsG) runG
  have h0 : 0 < edit.original.blocks.val.length := by omega
  obtain ⟨hv, hp, site, paths, order⟩ := hf
  obtain ⟨lf, hdf, hsf⟩ := site_loc site
  obtain ⟨hdg, hmap⟩ := tco_def_map edit specF specG rowsF rowsG hdf
  obtain ⟨n'', hn'', hne''⟩ := complete' v (definedAt_mem hdg)
  obtain ⟨hlen', hsound'⟩ := sound'
  have hv' : v.val < defs'.node.val.length := (List.getElem?_eq_some_iff.mp hn'').1
  have hvp' : v.val < defs'.pos.val.length := by omega
  have site' := hsound' v.val _ _ hn'' (List.getElem?_eq_getElem hvp') hne''
  obtain ⟨lg', hdg', hsg⟩ := site_loc site'
  obtain rfl := definedAt_unique nodup' hdg' hdg
  have hnode'' : defs'.node.val[v.val] = n'' := (List.getElem?_eq_some_iff.mp hn'').2
  obtain ⟨b, hb, off, hoff, hdfv, hdgv, hpos⟩ := hmap hsf hsg
  have hjg := (tco_block edit hi).1
  have hjb := (tco_block edit hb).1
  have hu'0 : u'.val ≠ 0 := by
    have := tco_base_pos edit (j := tcoIdx edit.original.blocks.val.length i)
      (by unfold tcoIdx; split <;> omega) hjg
    omega
  have hoffg : off ≤ segOffset (edit.rewritten.blocks.val[tcoIdx edit.original.blocks.val.length b]'hjb).instrs.val
      (edit.rewritten.blocks.val[tcoIdx edit.original.blocks.val.length b]'hjb).instrs.val.length := by
    rw [(tco_segOffset edit hb hjb).2]; exact hoff
  have hsug : su ≤ segOffset (edit.rewritten.blocks.val[tcoIdx edit.original.blocks.val.length i]'hjg).instrs.val
      (edit.rewritten.blocks.val[tcoIdx edit.original.blocks.val.length i]'hjg).instrs.val.length := by
    rw [(tco_segOffset edit hi hjg).2]; exact hsu
  refine ⟨hv', hvp', by rw [hnode'']; exact site', fun path hw => ?_, fun e => ?_⟩
  · -- walks
    obtain ⟨q, hq, hcov⟩ := walk_lift_entry (tco_H_ne edit h0) (tco_H_node edit h0)
      (fun a b he hb => tco_edge_map edit specF runG rowsG he hb) hw hu'0
    have hψ : tcoNode edit u'.val = u.val := by rw [hnv', tcoNode_eq edit hi hsu, hnv]
    rw [hψ] at hq
    obtain ⟨y, hy, hy0, hyv⟩ := hcov _ (paths q hq)
    obtain ⟨j', s', hj', hs', rfl⟩ := walk_valid runG rowsG (by rw [tco_len edit]; omega) hw y hy
    have hj'0 : j' ≠ 0 := by
      rintro rfl
      obtain ⟨_, htr⟩ := tco_trampoline edit
      simp [htr, segOffset] at hs'
      rw [blockBase_zero] at hy0
      omega
    obtain ⟨hidx, hi'⟩ := tco_inv edit (j := j') (by omega) hj'
    generalize hI : tcoInv edit.original.blocks.val.length j' = i' at hidx hi'
    subst hidx
    rw [(tco_segOffset edit hi' hj').2] at hs'
    rw [tcoNode_eq edit hi' hs', hdfv] at hyv
    have hbb : i' = b := block_of_node hi' hb hs' hoff hyv
    subst hbb
    have hss : s' = off := by omega
    subst hss
    rw [hnode'', hdgv]
    exact hy
  · -- positions in a shared segment
    rw [hnode''] at e
    have e2 : n''.val = u'.val := congrArg UScalar.val e
    rw [hdgv, hnv'] at e2
    have hjj := block_of_node hjb hjg hoffg hsug e2
    have hbi : b = i := tcoIdx_inj hb hi hjj
    subst hbi
    have hss : off = su := by omega
    subst hss
    have hd : defs.node.val[v.val] = u := UScalar.eq_of_val_eq (by rw [hdfv, hnv])
    have := order hd
    rw [hpos]
    omega


/-- **All uses.** -/
theorem tco_uses (h : VerifiedFacts edit.original) {G G' : ssa.verify.SegGraph}
    (runF : ssa.verify.build_segments edit.original = ok G)
    (runG : ssa.verify.build_segments edit.rewritten = ok G')
    (rowsF : RowsFit edit.original.blocks.val) (rowsG : RowsFit edit.rewritten.blocks.val)
    {defs defs' : ssa.verify.Defs} (hcol : ssa.verify.collect_defs edit.original G = ok (some defs))
    (sound' : DefTableSound defs' (SsaDefSite edit.rewritten G'))
    (nodup' : (edit.rewritten.blocks.val.flatMap verifierBlockDefinitions).Nodup)
    (complete' : ∀ x ∈ edit.rewritten.blocks.val.flatMap verifierBlockDefinitions,
      ∃ node, defs'.node.val[x.val]? = some node ∧ node ≠ ssa.verify.NONE) :
    UsesPrecede edit.rewritten G' defs' := by
  have specF := build_segments_sound (so_instr_sum_lt rowsF) runF
  have specG := build_segments_sound (so_instr_sum_lt rowsG) runG
  have hall := facts_at h runF hcol
  have h0 : 0 < edit.original.blocks.val.length := h.struct.1.1
  have toU : ∀ x, x < edit.original.blocks.val.length → ∃ xU : Std.Usize, xU.val = x := fun x hx => by
    have hxB : x < 2 ^ UScalarTy.Usize.numBits := by
      have := edit.original.blocks.property; scalar_tac
    exact ⟨UScalar.ofNatCore x hxB, UScalar.ofNatCore_val_eq hxB⟩
  intro bU hbg
  by_cases hb0 : bU.val = 0
  · -- the trampoline: its terminator passes its own parameters
    obtain ⟨hg0, htr⟩ := tco_trampoline edit
    have hblk : edit.rewritten.blocks.val[bU.val]'hbg = edit.rewritten.blocks.val[0]'hg0 := by
      simp only [hb0]
    refine ⟨?_, fun iU hi => ?_⟩
    · obtain ⟨n', hn', hn'v⟩ := term_node_ok runG rowsG bU hbg
      obtain ⟨w, hw, hwv⟩ := tu_extend_ok (alloc.vec.Vec.new ssa.ValId) edit.params.deref (by simp)
      refine ⟨w, n', by rw [hblk, htr]; simp only [ssa.verify.term_uses]; exact hw, hn',
        fun v hv => ?_⟩
      have hvp : v ∈ edit.params.val := by
        rw [hwv] at hv; simpa [alloc.vec.Vec.new] using hv
      have hdg : DefinedAt edit.rewritten v.val (.param 0) := ⟨hg0, v, by rw [htr]; exact hvp, rfl⟩
      obtain ⟨n'', hn'', hne''⟩ := complete' v (definedAt_mem hdg)
      obtain ⟨hlen', hsound'⟩ := sound'
      have hv' : v.val < defs'.node.val.length := (List.getElem?_eq_some_iff.mp hn'').1
      have hvp' : v.val < defs'.pos.val.length := by omega
      have site' := hsound' v.val _ _ hn'' (List.getElem?_eq_getElem hvp') hne''
      obtain ⟨lg, hdg', hsg⟩ := site_loc site'
      obtain rfl := definedAt_unique nodup' hdg' hdg
      obtain ⟨ngv, pgv⟩ := site_param_vals specG hsg hg0
      have hnode'' : defs'.node.val[v.val] = n'' := (List.getElem?_eq_some_iff.mp hn'').2
      refine ⟨hv', hvp', by rw [hnode'']; exact site', fun path hw' => ?_, fun _ => ?_⟩
      · rw [hnode'', ngv, blockBase_zero]
        exact walk_mem_zero hw'
      · rw [pgv, hblk, htr, i64_cast_val _ (by simp [alloc.vec.Vec.new])]
        simp [alloc.vec.Vec.new]
    · rw [hblk, htr] at hi
      simp [alloc.vec.Vec.new] at hi
  -- a kept block
  obtain ⟨hidx, hi⟩ := tco_inv edit (j := bU.val) (by omega) hbg
  generalize hI : tcoInv edit.original.blocks.val.length bU.val = i at hidx hi
  obtain ⟨iU, hiU⟩ := toU i hi
  subst hiU
  obtain ⟨hj, hpar, -, ⟨pre, hins, hplen, hpre⟩, hterm⟩ := tco_block edit hi
  have hseg := tco_segOffset edit hi hj
  obtain ⟨hterm0, hinstrs0⟩ := hall iU hi
  have hblk : edit.rewritten.blocks.val[bU.val]'hbg =
      edit.rewritten.blocks.val[tcoIdx edit.original.blocks.val.length iU.val]'hj := by
    simp only [hidx]
  have hltF := rows_instr_lt rowsF hi
  have hltG := rows_instr_lt rowsG hbg
  refine ⟨?_, fun kU hk => ?_⟩
  · -- the terminator
    obtain ⟨uses, node, hu, hnode, hp⟩ := hterm0
    obtain ⟨n', hn', hn'v⟩ := term_node_ok runG rowsG bU hbg
    have hnv := specF.term_node_val iU hi node hnode
    have hu' : ssa.verify.term_uses (edit.rewritten.blocks.val[bU.val]'hbg).term
        (alloc.vec.Vec.new _) = ok uses := by
      rw [hblk]
      rcases hterm with ⟨args, hf, _, hg⟩ | ⟨_, hremap⟩
      · rw [hg]; rw [hf] at hu; simp only [ssa.verify.term_uses] at hu ⊢; exact hu
      · rw [(remap_term_facts hremap).1]; exact hu
    refine ⟨uses, n', hu', hn', fun v hv => ?_⟩
    have hlenG : (edit.rewritten.blocks.val[bU.val]'hbg).instrs.val.length ≥
        (edit.original.blocks.val[iU.val]'hi).instrs.val.length := by
      rw [hblk, hins, List.length_append]; omega
    refine tco_precedes edit runF runG rowsF rowsG sound' nodup' complete' hi (le_refl _)
      hnv ?_ ?_ (hp v hv)
    · rw [hn'v, hblk, hseg.2, hidx]
    · rw [i64_cast_val _ (by simpa using hltF), i64_cast_val _ (by simpa using hltG)]
      simp only [alloc.vec.Vec.len_val]
      exact_mod_cast hlenG
  · -- an instruction
    obtain ⟨base', hbase', hsegs⟩ := collect_defs_segments runG rowsG bU
      edit.rewritten.blocks.val[bU.val] (so_index_usize_ok edit.rewritten.blocks bU hbg)
    obtain ⟨seg', hseg', hfit, _⟩ := hsegs kU _ (so_index_usize_ok _ kU hk)
    obtain ⟨node', hnode', hnode'v⟩ := add_u32_some base' seg' hfit
    have hkG : kU.val < (edit.rewritten.blocks.val[tcoIdx edit.original.blocks.val.length iU.val]'hj).instrs.val.length := by
      rw [← hblk]; exact hk
    by_cases hkp : kU.val < pre.length
    · -- a renumbered input instruction
      have hkf : kU.val < (edit.original.blocks.val[iU.val]'hi).instrs.val.length := hplen ▸ hkp
      have hget : (edit.rewritten.blocks.val[bU.val]'hbg).instrs.val[kU.val]'hk = pre[kU.val]'hkp := by
        simp only [hblk, hins, List.getElem_append_left hkp]
      obtain ⟨uses, base, seg, node, hu, hbase, hsegf, hnode, hp⟩ := hinstrs0 kU hkf
      refine ⟨uses, base', seg', node', ?_, hbase', hseg', hnode', fun v hv => ?_⟩
      · rw [hget, (set_edge_facts (hpre kU.val hkf hkp)).2.2.2]; exact hu
      have bv := specF.base_val iU.val hi
      have bv' := specG.base_val bU.val hbg
      obtain ⟨_, e1⟩ := index_usize_getElem hbase
      obtain ⟨_, e2⟩ := index_usize_getElem hbase'
      have sv := specF.seg_of_val iU kU hi hkf _ hsegf
      have sv' := specG.seg_of_val bU kU hbg hk _ hseg'
      have hnv := add_u32_val hnode
      have hle : segOffset (edit.original.blocks.val[iU.val]'hi).instrs.val kU.val ≤
          segOffset (edit.original.blocks.val[iU.val]'hi).instrs.val
            (edit.original.blocks.val[iU.val]'hi).instrs.val.length := segOffset_mono (by omega)
      refine tco_precedes edit runF runG rowsF rowsG sound' nodup' complete' hi hle
        (by rw [hnv, e1, bv, sv]) ?_ (le_refl _) (hp v hv)
      rw [hnode'v, e2, bv', sv']
      have := hseg.1 kU.val (by omega)
      simp only [hblk]
      rw [this, hidx]
    · -- the appended `RedsCheck`: no uses
      have hmem : (edit.rewritten.blocks.val[bU.val]'hbg).instrs.val[kU.val]'hk ∈
          tailExtra edit.original.id edit.fits edit.charges (edit.original.blocks.val[iU.val]'hi).term := by
        simp only [hblk, hins, List.getElem_append_right (Nat.le_of_not_gt hkp)]
        exact List.getElem_mem _
      have hrc : (edit.rewritten.blocks.val[bU.val]'hbg).instrs.val[kU.val]'hk = .RedsCheck 1#u32 := by
        unfold tailExtra at hmem
        split at hmem
        · simpa using hmem
        · cases hmem
      refine ⟨alloc.vec.Vec.new _, base', seg', node', by rw [hrc]; rfl, hbase', hseg', hnode',
        fun v hv => ?_⟩
      simp [alloc.vec.Vec.new] at hv

end

end BeamcProofs.Opt.Preserve
