import BeamcProofs.Opt.Preserve.GvnDom
import BeamcProofs.Opt.Preserve.DeleteFacts
import BeamcProofs.Opt.Preserve.GvnEdges
/-
  GVN preserves `VerifiedFacts`.

  The final function of a production GVN run is `apply_subst` (by the resolved table) of the
  scanned blocks compacted by the marks. Since every scanned operand is the original one
  rewritten by an earlier version of the final table, and the final table is idempotent, this
  is the compaction by the marks of `substFn ρ f`, `ρ` the resolved table (`gvn_shape`).
  `substFn ρ f` keeps the facts (`substFn_preserves`, with `evidence_precedes` for the
  dominance of every representative), and the compaction is a deletion of keyed, hence
  charge-free, instructions in rows listed by `cfg::rpo`, whose destinations no longer occur
  (`delete_preserves`).
-/

namespace BeamcProofs.Opt.Preserve

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Ssa
open BeamcProofs.Opt.FullPassSound.Gvn (GvnExecution DefinesAt DeletedValue Marked retainedAt
  replacementId verifierDestinations verifierBlockDefinitions verifierInstructionUses_eq
  SegmentEdgesFit CompactedBlock scanShape)
open BeamcProofs.Opt.FullPassSound.Compaction (compact)

/-! ### Pure lemmas -/

theorem compact_map {α β : Type} (g : α → β) :
    ∀ (p : Nat → Bool) (l : List α), compact p (l.map g) = (compact p l).map g
  | _, [] => rfl
  | p, x :: l => by
    simp only [List.map_cons, compact, compact_map g (fun i => p (i + 1)) l]
    split <;> simp

theorem vmap_comp (ρ σ : ssa.ValId → ssa.ValId) (v : alloc.vec.Vec ssa.ValId) :
    vmap ρ (vmap σ v) = vmap (ρ ∘ σ) v := by
  apply alloc.vec.Vec.ext; simp

theorem substInstr_comp (ρ σ : ssa.ValId → ssa.ValId) (ins : ssa.SsaInstr) :
    substInstr ρ (substInstr σ ins) = substInstr (ρ ∘ σ) ins := by
  cases ins with
  | RecvWait t o => cases t <;> simp [substInstr]
  | _ => simp [substInstr, vmap_comp]

theorem gvn_blockBase_subst (ρ : ssa.ValId → ssa.ValId) (f : ssa.SsaFunction) (b : Nat) :
    blockBase (substFn ρ f) b = blockBase f b := by
  have hm : (substFn ρ f).blocks.val.map blockSegCount = f.blocks.val.map blockSegCount := by
    rw [substFn_blocks_val, List.map_map]
    congr 1
    funext blk
    simp [blockSegCount, segOffset_subst]
  unfold blockBase
  rw [List.map_take, List.map_take, hm]

theorem compacted_block {bm : Option (alloc.vec.Vec Bool)} {s : ssa.SsaBlock}
    {t : Option ssa.SsaBlock} (h : CompactedBlock bm (some s) t) :
    ∃ out, t = some out ∧ out.id = s.id ∧ out.params = s.params ∧ out.term = s.term ∧
      out.instrs.val = compact (retainedAt bm) s.instrs.val := by
  have shape : ∃ out, t = some out ∧ out.id = s.id ∧ out.params = s.params ∧ out.term = s.term := by
    cases bm with
    | none => exact ⟨s, h, rfl, rfl, rfl⟩
    | some marks =>
      by_cases empty : marks.val = []
      · simp only [CompactedBlock, empty, ite_true] at h
        exact ⟨s, h, rfl, rfl, rfl⟩
      · simp only [CompactedBlock, ite_eq_right empty] at h
        obtain ⟨source, instructions, same, _, after, _⟩ := h
        cases Option.some.inj same
        exact ⟨_, after, rfl, rfl, rfl⟩
  obtain ⟨out, rfl, hid, hp, ht⟩ := shape
  exact ⟨out, rfl, hid, hp, ht, h.instructions⟩

theorem compacted_none {bm : Option (alloc.vec.Vec Bool)} {t : Option ssa.SsaBlock}
    (h : CompactedBlock bm none t) : t = none := by
  cases bm with
  | none => exact h
  | some marks =>
    by_cases empty : marks.val = []
    · simp only [CompactedBlock, empty, ite_true] at h; exact h
    · simp only [CompactedBlock, ite_eq_right empty] at h
      obtain ⟨_, _, same, _⟩ := h
      cases same

theorem length_eq_of_none {α β : Type} {l : List α} {m : List β}
    (h : ∀ i : Nat, l[i]? = none ↔ m[i]? = none) : l.length = m.length := by
  have h1 := (h l.length).mp (List.getElem?_eq_none_iff.mpr (le_refl _))
  have h2 := (h m.length).mpr (List.getElem?_eq_none_iff.mpr (le_refl _))
  rw [List.getElem?_eq_none_iff] at h1 h2
  omega

/-! ### The final table -/

section Run

variable {input optimized : ssa.SsaProgram} {fi : Std.Usize} {removed : Std.U32}

/-- `opt.fold.fold_dom_branches` preserves `VerifiedFacts` and `RowsFit`:
it keeps header, block count, block ids, params, and instructions identical,
and only replaces some `.Branch cond tb ta eb ea` terminators with `.Jump tb ta`
or `.Jump eb ea`, strictly reducing both CFG edges and terminator uses. -/
theorem fold_dom_branches_preserves_facts {f g : ssa.SsaFunction} {folded : Std.U32}
    (domRun : opt.fold.fold_dom_branches f = ok (folded, g))
    (h : VerifiedFacts f) (rows : RowsFit f.blocks.val) :
    VerifiedFacts g ∧ RowsFit g.blocks.val := by
  obtain ⟨sameHdr, hlen, hrows⟩ := FullPassSound.Fold.fold_dom_branches_spec domRun
  have hValTypes : g.val_types = f.val_types := by simpa using congrArg ssa.SsaFunction.val_types sameHdr
  have hArity : g.arity = f.arity := by simpa using congrArg ssa.SsaFunction.arity sameHdr
  have hParamTypes : g.param_types = f.param_types := by simpa using congrArg ssa.SsaFunction.param_types sameHdr
  have bFitsOf : ∀ b, b < f.blocks.val.length → b < 2 ^ UScalarTy.Usize.numBits := by
    intro b hf; scalar_tac
  have hrow : ∀ b (hf : b < f.blocks.val.length) (hg : b < g.blocks.val.length),
      g.blocks.val[b].id = f.blocks.val[b].id ∧
      g.blocks.val[b].params = f.blocks.val[b].params ∧
      g.blocks.val[b].instrs = f.blocks.val[b].instrs ∧
      (∀ bU : Usize, bU.val = b →
        FullPassSound.Fold.DomBranchChange f bU f.blocks.val[b].term g.blocks.val[b].term) := by
    intro b hf hg
    let bU : Usize := UScalar.ofNatCore b (bFitsOf b hf)
    have hbU : bU.val = b := UScalar.ofNatCore_val_eq ..
    obtain ⟨gb, hgb, hid, hpar, hins, hdom⟩ := hrows (b := bU) (by rw [hbU]; exact List.getElem?_eq_getElem hf)
    have hgb' : g.blocks.val[b]? = some gb := by rw [← hbU]; exact hgb
    have hgbEq : gb = g.blocks.val[b] := Option.some.inj (hgb'.symm.trans (List.getElem?_eq_getElem hg))
    subst hgbEq
    refine ⟨hid, hpar, hins, fun bU' hbU' => ?_⟩
    have : bU' = bU := UScalar.eq_of_val_eq (hbU'.trans hbU.symm)
    subst this; exact hdom
  have htermSub : ∀ b (hf : b < f.blocks.val.length) (hg : b < g.blocks.val.length),
      (termTargets g.blocks.val[b].term).Sublist (termTargets f.blocks.val[b].term) := by
    intro b hf hg
    have hdom := (hrow b hf hg).2.2.2 (UScalar.ofNatCore b (bFitsOf b hf)) (UScalar.ofNatCore_val_eq ..)
    generalize htg : g.blocks.val[b].term = tg at hdom
    cases hdom with
    | unchanged => exact List.Sublist.refl _
    | @folded _ _ cond tb eb ta ea _ _ truth _ _ _ _ _ oldEq =>
      rw [oldEq]
      cases truth
      · simp only [Bool.false_eq_true, ite_false, termTargets]
        exact List.Sublist.cons tb (List.Sublist.refl [eb])
      · simp only [ite_true, termTargets]
        exact List.Sublist.cons_cons tb (List.nil_sublist _)
  have hrowsG : RowsFit g.blocks.val := by
    unfold RowsFit at rows ⊢
    refine Nat.lt_of_le_of_lt (sum_le_pointwise _ _ _ _ hlen (fun i hg hf => ?_)) rows
    rw [(hrow i hf hg).2.2.1]
  have hstructG : StructOK g := by
    obtain ⟨⟨h0, hids, hel, hpl, hety⟩, hblocks⟩ := h.struct
    have h0g : 0 < g.blocks.val.length := hlen ▸ h0
    have hp0 := (hrow 0 h0 h0g).2.1
    refine ⟨⟨h0g, fun b hg => ?_, ?_, ?_, fun k hk hk' => ?_⟩, fun b hg => ⟨?_, fun i hi => ?_⟩⟩
    · have hf : b < f.blocks.val.length := hlen ▸ hg
      rw [(hrow b hf hg).1]; exact hids b hf
    · rw [hp0, hArity]; exact hel
    · rw [hParamTypes, hArity]; exact hpl
    · have hk2 : k < f.blocks.val[0].params.val.length := by rwa [hp0] at hk
      have e : g.blocks.val[0].params.val[k] = f.blocks.val[0].params.val[k] :=
        List.getElem_of_eq (congrArg (·.val) hp0) hk
      obtain ⟨hvv, he⟩ := hety k hk2 (by rwa [hParamTypes] at hk')
      refine ⟨by rw [e, hValTypes]; exact hvv, ?_⟩
      simp only [e, hValTypes, hParamTypes]
      exact he
    · have hf : b < f.blocks.val.length := hlen ▸ hg
      have htF := (hblocks b hf).1
      have hdom := (hrow b hf hg).2.2.2 (UScalar.ofNatCore b (bFitsOf b hf)) (UScalar.ofNatCore_val_eq ..)
      have hargOk : ∀ (t : ssa.BlockId) (a : alloc.vec.Vec ssa.ValId),
          EdgeOK f t a → EdgeOK g t a := by
        intro t a ⟨ht, hlenA, hty⟩
        have ht' : t.val < g.blocks.val.length := hlen ▸ ht
        refine ⟨ht', ?_, ?_⟩
        · rw [(hrow t.val ht ht').2.1]; exact hlenA
        · intro k hk
          rw [hValTypes, (hrow t.val ht ht').2.1]
          exact hty k hk
      generalize htg : g.blocks.val[b].term = tg at hdom
      cases hdom with
      | unchanged =>
        cases htf : f.blocks.val[b].term <;> simp only [htf, TermOK] at htF ⊢
        · exact hargOk _ _ htF
        · exact ⟨⟨by rw [hValTypes]; exact htF.1.1, by simp only [hValTypes]; exact htF.1.2⟩,
            hargOk _ _ htF.2.1, hargOk _ _ htF.2.2⟩
        · exact ⟨fun c hc => hargOk _ _ (htF.1 c hc), hargOk _ _ htF.2⟩
        all_goals exact htF
      | @folded _ _ cond tb eb ta ea _ _ truth _ _ _ _ _ oldEq =>
        rw [oldEq] at htF
        cases truth
        · exact hargOk _ _ htF.2.2
        · exact hargOk _ _ htF.2.1
    · have hf : b < f.blocks.val.length := hlen ▸ hg
      have hinsEq : g.blocks.val[b].instrs = f.blocks.val[b].instrs := (hrow b hf hg).2.2.1
      have hiF : i < f.blocks.val[b].instrs.val.length := by rw [← hinsEq]; exact hi
      have heF := (hblocks b hf).2 i hiF
      have hinsAt : g.blocks.val[b].instrs.val[i] = f.blocks.val[b].instrs.val[i] :=
        List.getElem_of_eq (congrArg (·.val) hinsEq) hi
      rw [hinsAt]
      intro t ht
      obtain ⟨htf, hp⟩ := heF t ht
      have htg : t.val < g.blocks.val.length := hlen ▸ htf
      exact ⟨htg, by rw [(hrow t.val htf htg).2.1]; exact hp⟩
  have hredsG : ∃ pos : List Std.U32, PosCert g pos := by
    obtain ⟨pos, hp⟩ := h.reds
    refine ⟨pos, fun b hg => ?_⟩
    have hf : b < f.blocks.val.length := hlen ▸ hg
    obtain ⟨hpb, hmax, s, ⟨first, hfirst, hcharge, hedges, hterm⟩, hord⟩ := hp b hf
    have hinsEq : g.blocks.val[b].instrs = f.blocks.val[b].instrs := (hrow b hf hg).2.2.1
    refine ⟨hpb, hmax, s, ⟨first, ?_, ?_, ?_, ?_⟩, fun t ht htg => hord t ht (hlen ▸ htg)⟩
    · rw [hinsEq]; exact hfirst
    · intro hlt
      have hltF : first < f.blocks.val[b].instrs.val.length := by rw [← hinsEq]; exact hlt
      have hinsAt : g.blocks.val[b].instrs.val[first] = f.blocks.val[b].instrs.val[first] :=
        List.getElem_of_eq (congrArg (·.val) hinsEq) hlt
      rw [hinsAt]; exact hcharge hltF
    · intro i hi hlt
      have hiF : i < f.blocks.val[b].instrs.val.length := by rw [← hinsEq]; exact hi
      have hinsAt : g.blocks.val[b].instrs.val[i] = f.blocks.val[b].instrs.val[i] :=
        List.getElem_of_eq (congrArg (·.val) hinsEq) hi
      rw [hinsAt]; exact hedges i hiF hlt
    · intro hlenE t ht; rw [hinsEq] at hlenE
      exact hterm hlenE t ((htermSub b hf hg).subset ht)
  obtain ⟨G, defs, runF, hcolF, hsoundF, husesF⟩ := h.dom
  have hblockBase : ∀ k, k ≤ f.blocks.val.length → blockBase g k = blockBase f k := by
    intro k hk
    induction k with
    | zero => simp [blockBase_zero]
    | succ k ih =>
      have hkf : k < f.blocks.val.length := by omega
      have hkg : k < g.blocks.val.length := hlen ▸ hkf
      rw [blockBase_succ hkf, blockBase_succ hkg, ih (by omega)]
      congr 1
      unfold blockSegCount
      rw [(hrow k hkf hkg).2.2.1]
  have hslistLe : slistCount g.blocks.val ≤ slistCount f.blocks.val := by
    rw [slistCount_eq, slistCount_eq, hlen]
    refine sum_le_pointwise _ _ _ _ hlen (fun i hg hf => ?_)
    unfold blockCount
    rw [(hrow i hf hg).2.2.1]
    have := sublist_sum_le ((htermSub i hf hg).map (termCost f.blocks.val.length))
    omega
  obtain ⟨hnb1, htot1⟩ := build_segments_run_bounds runF rows
  have hslF : slistCount f.blocks.val < 2 ^ 32 := by
    rw [← build_segments_slist_count runF]; exact build_segments_slist_lt runF
  have smallF := build_segments_small runF
  obtain ⟨G', runG⟩ := build_segments_exists hrowsG (by rw [hlen]; exact hnb1)
    (by rw [hlen, hblockBase _ (Nat.le_refl _)]; exact htot1)
    (fun j hj => by
      have hjf : j < f.blocks.val.length := hlen ▸ hj
      have hle := (htermSub j hjf hj).length_le
      exact le_trans hle (smallF j hjf))
    (lt_of_le_of_lt hslistLe hslF)
  have fitsF : FullPassSound.Gvn.instructionCount f.blocks.val < 2 ^ 32 := so_instr_sum_lt rows
  have fitsG : FullPassSound.Gvn.instructionCount g.blocks.val < 2 ^ 32 := so_instr_sum_lt hrowsG
  have specF := build_segments_sound fitsF runF
  have specG := build_segments_sound fitsG runG
  obtain ⟨distinctF, inRangeF⟩ := FullPassSound.Gvn.collect_defs_layout
    (FullPassSound.Gvn.verifier_definition_nodes_fit runF fitsF) hcolF
  have hdefsEq : g.blocks.val.flatMap verifierBlockDefinitions =
      f.blocks.val.flatMap verifierBlockDefinitions := by
    have : g.blocks.val.map verifierBlockDefinitions = f.blocks.val.map verifierBlockDefinitions := by
      apply List.ext_getElem (by simp [hlen])
      intro i hi1 hi2
      have hf : i < f.blocks.val.length := by simpa using hi2
      have hg : i < g.blocks.val.length := by simpa using hi1
      simp only [List.getElem_map, verifierBlockDefinitions, (hrow i hf hg).2.1, (hrow i hf hg).2.2.1]
    simp only [List.flatMap_def, this]
  obtain ⟨defs', hcolG, completeG⟩ := collect_defs_complete
    (FullPassSound.Gvn.verifier_definition_nodes_fit runG fitsG) (collect_defs_segments runG hrowsG)
    (hdefsEq ▸ distinctF) (fun v hv => by rw [hValTypes]; exact inRangeF v (hdefsEq ▸ hv))
  have hsoundG := collect_defs_sound g G' defs' hcolG
  have hbaseEq : ∀ (b : Usize) (hb : b.val < g.blocks.val.length) (base : Std.U32),
      alloc.vec.Vec.index_usize G.base b = ok base →
      alloc.vec.Vec.index_usize G'.base b = ok base := by
    intro b hbg base hbaseF
    have hbf : b.val < f.blocks.val.length := hlen ▸ hbg
    obtain ⟨base', hbaseG, _⟩ := collect_defs_segments runG hrowsG b g.blocks.val[b.val]
      (so_index_usize_ok g.blocks b hbg)
    have hbaseFVal : base = G.base.val[b.val]'(by have := specF.base_len; omega) :=
      Result.ok_injective (hbaseF.symm.trans (so_index_usize_ok G.base b (by have := specF.base_len; omega)))
    have hbaseGVal : base' = G'.base.val[b.val]'(by have := specG.base_len; omega) :=
      Result.ok_injective (hbaseG.symm.trans (so_index_usize_ok G'.base b (by have := specG.base_len; omega)))
    have hvF := specF.base_val b.val hbf
    have hvG := specG.base_val b.val hbg
    have : base' = base := UScalar.eq_of_val_eq (by
      rw [hbaseGVal, hbaseFVal, hvG, hvF, hblockBase b.val (Nat.le_of_lt hbf)])
    rwa [this] at hbaseG
  have hsegOfEq : ∀ (b i : Usize) (hbg : b.val < g.blocks.val.length)
      (hig : i.val < g.blocks.val[b.val].instrs.val.length) (seg : Std.U32),
      ssa.verify.SegGraph.seg_of G b i = ok seg →
      ssa.verify.SegGraph.seg_of G' b i = ok seg := by
    intro b i hbg hig seg hsegF
    have hbf : b.val < f.blocks.val.length := hlen ▸ hbg
    have hif : i.val < f.blocks.val[b.val].instrs.val.length := by rw [← (hrow b.val hbf hbg).2.2.1]; exact hig
    obtain ⟨_, _, hsegsG⟩ := collect_defs_segments runG hrowsG b g.blocks.val[b.val]
      (so_index_usize_ok g.blocks b hbg)
    obtain ⟨seg', hsegG, _, _⟩ := hsegsG i _ (so_index_usize_ok _ i hig)
    have hvF := specF.seg_of_val b i hbf hif seg hsegF
    have hvG := specG.seg_of_val b i hbg hig seg' hsegG
    have : seg' = seg := UScalar.eq_of_val_eq (by rw [hvG, hvF, (hrow b.val hbf hbg).2.2.1])
    rwa [this] at hsegG
  have hedgeMap : ∀ a b, SegmentEdge G' a b → SegmentEdge G a b := by
    intro a b he
    obtain ⟨blk, hblk, hcases⟩ := segment_edge_cases runG hrowsG he
    have hblkF : blk < f.blocks.val.length := hlen ▸ hblk
    rcases hcases with
      ⟨x, hx, rfl, rfl⟩ |
      ⟨k, hk, t, ht, htlt, rfl, rfl⟩ |
      ⟨t, ht, htlt, rfl, rfl⟩
    · rw [hblockBase blk (Nat.le_of_lt hblkF)]
      exact specF.intra_edge blk hblkF x (by rw [← (hrow blk hblkF hblk).2.2.1]; exact hx)
    · have htF : t.val < f.blocks.val.length := hlen ▸ htlt
      rw [hblockBase blk (Nat.le_of_lt hblkF), hblockBase t.val (Nat.le_of_lt htF),
        (hrow blk hblkF hblk).2.2.1]
      exact specF.fail_edge blk hblkF k (by rw [← (hrow blk hblkF hblk).2.2.1]; exact hk) t
        (by simpa [(hrow blk hblkF hblk).2.2.1] using ht) htF
    · have htF : t.val < f.blocks.val.length := hlen ▸ htlt
      rw [hblockBase blk (Nat.le_of_lt hblkF), hblockBase t.val (Nat.le_of_lt htF),
        (hrow blk hblkF hblk).2.2.1]
      exact specF.term_edge blk hblkF t ((htermSub blk hblkF hblk).subset ht) htF
  have hwalkMap : ∀ n path, SegmentWalk G' n path → SegmentWalk G n path :=
    fun _ _ hw => segmentWalk_of_edges hedgeMap hw
  have hprecMap : ∀ {v node pos}, Precedes f G defs v node pos → Precedes g G' defs' v node pos := by
    intro v node pos hc
    refine precedes_transfer hsoundG (hdefsEq ▸ distinctF) completeG hwalkMap hc ?_
    intro l n p hdef hsite
    refine ⟨l, p, ?_, ?_, fun _ hlt => hlt⟩
    · cases l with
      | param b =>
        obtain ⟨hbf, hmem⟩ := hdef
        have hbg : b < g.blocks.val.length := hlen ▸ hbf
        exact ⟨hbg, by rw [(hrow b hbf hbg).2.1]; exact hmem⟩
      | instr b i =>
        obtain ⟨hbf, hif, hmem⟩ := hdef
        have hbg : b < g.blocks.val.length := hlen ▸ hbf
        have hig : i < g.blocks.val[b].instrs.val.length := by rw [(hrow b hbf hbg).2.2.1]; exact hif
        refine ⟨hbg, hig, ?_⟩
        have hinsEq : g.blocks.val[b].instrs.val[i] = f.blocks.val[b].instrs.val[i] :=
          List.getElem_of_eq (congrArg (·.val) (hrow b hbf hbg).2.2.1) hig
        rw [hinsEq]; exact hmem
    · cases l with
      | param b =>
        obtain ⟨bU, hbU, hbaseF, hpos⟩ := hsite
        obtain ⟨hbf, _⟩ := hdef
        have hbg : bU.val < g.blocks.val.length := by rw [hbU, hlen]; exact hbf
        exact ⟨bU, hbU, hbaseEq bU hbg n hbaseF, hpos⟩
      | instr b i =>
        obtain ⟨bU, iU, hbf, hif, base, seg, hbU, hiU, hbaseF, hsegF, hdp⟩ := hsite
        have hbg : b < g.blocks.val.length := hlen ▸ hbf
        have hig : i < g.blocks.val[b].instrs.val.length := by rw [(hrow b hbf hbg).2.2.1]; exact hif
        have hinsEq : g.blocks.val[b].instrs.val[i] = f.blocks.val[b].instrs.val[i] :=
          List.getElem_of_eq (congrArg (·.val) (hrow b hbf hbg).2.2.1) hig
        exact ⟨bU, iU, hbg, hig, base, seg, hbU, hiU,
          hbaseEq bU (hbU ▸ hbg) base hbaseF,
          hsegOfEq bU iU (hbU ▸ hbg) (by simpa [hbU, hiU] using hig) seg hsegF,
          hinsEq ▸ hdp⟩
  refine ⟨⟨hstructG, by rw [hlen]; exact h.blocks, hredsG, ⟨G', defs', runG, hcolG, hsoundG, ?_⟩⟩, hrowsG⟩
  intro b hbg
  have hbf : b.val < f.blocks.val.length := hlen ▸ hbg
  obtain ⟨⟨usesF, nodeF, huF, hnodeF, hprecTF⟩, hinstF⟩ := husesF b hbf
  constructor
  · have hnodeG : ssa.verify.term_node G' g.blocks.val[b.val] b = ok nodeF := by
      have hnF := specF.term_node_val b hbf nodeF hnodeF
      obtain ⟨nodeG, hng, hvalG⟩ := term_node_ok runG hrowsG b hbg
      have : nodeG = nodeF := UScalar.eq_of_val_eq (by
        rw [hvalG, hnF, hblockBase b.val (Nat.le_of_lt hbf), (hrow b.val hbf hbg).2.2.1])
      rwa [this] at hng
    have hdom := (hrow b.val hbf hbg).2.2.2 b rfl
    generalize htg : g.blocks.val[b.val].term = tg at hdom
    cases hdom with
    | unchanged =>
      refine ⟨usesF, nodeF, by rw [htg]; exact huF, hnodeG, fun v hv => ?_⟩
      rw [(hrow b.val hbf hbg).2.2.1]
      exact hprecMap (hprecTF v hv)
    | @folded _ _ cond tb eb ta ea _ _ truth _ _ _ _ _ oldEq =>
      rw [oldEq] at huF
      have huFeq := verify_term_uses_eq huF
      simp only [FullPassSound.Gvn.verifierTerminatorUses] at huFeq
      have husesJump : ∃ usesG, ssa.verify.term_uses
          (if truth then ssa.SsaTerm.Jump tb ta else ssa.SsaTerm.Jump eb ea)
          (alloc.vec.Vec.new ssa.ValId) = ok usesG ∧
          ∀ v ∈ usesG.val, v ∈ usesF.val := by
        cases truth
        · simp only [Bool.false_eq_true, ite_false, ssa.verify.term_uses]
          obtain ⟨usesG, huG, huGval⟩ := tu_extend_ok (alloc.vec.Vec.new ssa.ValId) ea.deref (by simp)
          refine ⟨usesG, huG, fun v hv => ?_⟩
          simp only [huGval, alloc.vec.Vec.new, List.nil_append, BeamcProofs.Ssa.deref_val] at hv
          rw [huFeq]; simp only [List.mem_cons, List.mem_append]; exact .inr (.inr hv)
        · simp only [ite_true, ssa.verify.term_uses]
          obtain ⟨usesG, huG, huGval⟩ := tu_extend_ok (alloc.vec.Vec.new ssa.ValId) ta.deref (by simp)
          refine ⟨usesG, huG, fun v hv => ?_⟩
          simp only [huGval, alloc.vec.Vec.new, List.nil_append, BeamcProofs.Ssa.deref_val] at hv
          rw [huFeq]; simp only [List.mem_cons, List.mem_append]; exact .inr (.inl hv)
      obtain ⟨usesG, huG, hsub⟩ := husesJump
      refine ⟨usesG, nodeF, by rw [htg]; exact huG, hnodeG, fun v hv => ?_⟩
      rw [(hrow b.val hbf hbg).2.2.1]
      exact hprecMap (hprecTF v (hsub v hv))
  · intro i hig
    have hif : i.val < f.blocks.val[b.val].instrs.val.length := by
      rw [← (hrow b.val hbf hbg).2.2.1]; exact hig
    obtain ⟨uses, base, seg, node, hu, hbase, hseg, hadd, hprecIF⟩ := hinstF i hif
    have hinsEq : g.blocks.val[b.val].instrs.val[i.val] = f.blocks.val[b.val].instrs.val[i.val] :=
      List.getElem_of_eq (congrArg (·.val) (hrow b.val hbf hbg).2.2.1) hig
    refine ⟨uses, base, seg, node, hinsEq ▸ hu, hbaseEq b hbg base hbase,
      hsegOfEq b i hbg hig seg hseg, hadd, fun v hv => hprecMap (hprecIF v hv)⟩

/-- **GVN preserves `VerifiedFacts`.** The bound on the optimizer's own segment edge buffer,
which its dominance test needs to be read as path dominance, follows from the facts and the row
budget (`segment_edges_fit`). -/
theorem gvn_preserves (run : GvnExecution input optimized fi removed)
    (h : VerifiedFacts run.original) (rows : RowsFit run.original.blocks.val) :
    VerifiedFacts run.updated ∧ RowsFit run.updated.blocks.val := by
  suffices hAfter : VerifiedFacts run.afterSubst ∧ RowsFit run.afterSubst.blocks.val from
    fold_dom_branches_preserves_facts run.domBranches hAfter.1 hAfter.2
  have fits : SegmentEdgesFit run.original run.segments := segment_edges_fit h rows run.segments
  have hn := h.blocks
  have hi : ∀ blk ∈ run.original.blocks.val, blk.instrs.val.length < 2 ^ 32 := by
    intro blk hblk
    obtain ⟨b, hb, rfl⟩ := List.getElem_of_mem hblk
    exact rows_instr_lt rows hb
  have fitsI : FullPassSound.Gvn.instructionCount run.original.blocks.val < 2 ^ 32 :=
    so_instr_sum_lt rows
  have unique := FullPassSound.Gvn.verified_unique_destinations h fitsI
  obtain ⟨entries, inv⟩ := scan_inv (segments := run.segments) hn hi unique run.blockOrder
    run.initializeAliases (FullPassSound.Gvn.initial_gvn_bitmap_empty run.initializeMarks) run.scan
  obtain ⟨resolveRun, frame, rewritten⟩ :=
    FullPassSound.Gvn.production_substitution_frame run.substitution
  -- the resolved table agrees with the scan's on every `ValId` row
  have low := resolve_subst_low (table := run.aliases.slice) (fun i hi x hx y hy => by
    change run.aliases.val[i]? = some x at hx
    change run.aliases.val[x.val]? = some y at hy
    by_cases same : x.val = i
    · rw [same, hx] at hy; exact (Option.some.inj hy).symm
    · obtain ⟨v, hv⟩ := u32_of_lt hi
      have hrow : run.aliases.val[v.val]? = some x := by rw [hv]; exact hx
      have hne : x ≠ v := fun e => same (by rw [e, hv])
      rcases inv.targetRows v x hrow hne with none | some
      · rw [none] at hy; cases hy
      · rw [some] at hy; exact (Option.some.inj hy).symm) resolveRun
  set ρ := replacementId run.resolved with hρ
  have ρ_eq : ∀ v : ssa.ValId, ρ v = run.aliases.val[v.val]?.getD v := by
    intro v
    have hlt : v.val < 2 ^ 32 := by have := v.hBounds; simpa using this
    simp only [hρ, replacementId, low v.val hlt]
    rfl
  -- `ρ` absorbs every earlier version of the table
  have absorb : ∀ (s : List ssa.ValId), AliasSub s run.aliases.val →
      ∀ x : ssa.ValId, ρ (s[x.val]?.getD x) = ρ x := by
    intro s sub x
    cases hs : s[x.val]? with
    | none => rfl
    | some w =>
      rcases sub x w hs with rfl | hw
      · rfl
      · simp only [Option.getD_some]
        rw [ρ_eq x, hw, ρ_eq w]
        simp only [Option.getD_some]
        by_cases same : w = x
        · subst same; rw [hw]; rfl
        · rcases inv.targetRows x w hw same with none | some
          · rw [none]; rfl
          · rw [some]; rfl
  -- the substituted input keeps the facts
  have substFacts : VerifiedFacts (substFn ρ run.original) ∧
      RowsFit (substFn ρ run.original).blocks.val := by
    refine substFn_preserves h rows (fun v hv => ?_) (fun G defs runG hcolG v node pos hp => ?_)
    · rw [ρ_eq v]
      cases ha : run.aliases.val[v.val]? with
      | none => exact ⟨hv, rfl⟩
      | some w =>
        simp only [Option.getD_some]
        by_cases same : w = v
        · subst same; exact ⟨hv, rfl⟩
        · obtain ⟨_, _, _, _, _, ⟨e, he, _, types, _⟩, _⟩ := inv.rows v w ha same
          have e2 := types.symm.trans (List.getElem?_eq_getElem hv)
          obtain ⟨hw, hwe⟩ := List.getElem?_eq_some_iff.mp e2
          exact ⟨hw, hwe⟩
    · rw [ρ_eq v]
      cases ha : run.aliases.val[v.val]? with
      | none => exact hp
      | some w =>
        simp only [Option.getD_some]
        by_cases same : w = v
        · subst same; exact hp
        · obtain ⟨r, c, _, ⟨x, hxo, hxr⟩, hd, hev, _⟩ := inv.rows v w ha same
          have reach := rpo_reachable run.blockOrder runG rows hn x hxo
          rw [hxr] at reach
          exact evidence_precedes h rows run.segmentGraph fits runG hcolG hd hev reach hp
  obtain ⟨hF1, rowsF1⟩ := substFacts
  have hlenS : run.scanned.val.length = run.original.blocks.val.length := by
    have := congrArg List.length inv.shape; simpa [scanShape] using this
  -- each final block is the compaction of the substituted original block
  have blockFacts : ∀ b (hb : b < run.original.blocks.val.length), ∃ cb,
      run.compacted.val[b]? = some cb ∧
      cb.id = run.original.blocks.val[b].id ∧ cb.params = run.original.blocks.val[b].params ∧
      cb.term = run.original.blocks.val[b].term ∧
      cb.instrs.val.map (substInstr ρ) = compact (retainedAt run.marks.val[b]?)
        (run.original.blocks.val[b].instrs.val.map (substInstr ρ)) := by
    intro b hb
    have hsb := List.getElem?_eq_getElem (show b < run.scanned.val.length by omega)
    have cbl := run.scan_and_compaction.2 b
    rw [hsb] at cbl
    obtain ⟨cb, hcb, cid, cpar, cterm, cins⟩ := compacted_block cbl
    obtain ⟨fid, fpar, fterm⟩ :=
      FullPassSound.Gvn.scanShape_block_frame inv.shape hsb (List.getElem?_eq_getElem hb)
    refine ⟨cb, hcb, cid.trans fid, cpar.trans fpar, cterm.trans fterm, ?_⟩
    rw [cins, ← compact_map]
    congr 1
    have hl := FullPassSound.Gvn.scanShape_instruction_count inv.shape hsb
      (List.getElem?_eq_getElem hb)
    apply List.ext_getElem?
    intro c
    simp only [List.getElem?_map]
    cases hc : run.scanned.val[b].instrs.val[c]? with
    | none =>
      have : run.original.blocks.val[b].instrs.val[c]? = none := by
        rw [List.getElem?_eq_none_iff] at hc ⊢; omega
      rw [this]
    | some ins =>
      have hat : instrAt run.scanned.val b c = some ins := by simp [instrAt, hsb, hc]
      obtain ⟨ins0, h0, _, hrel⟩ := inv.code b c ins hat
      have h0' : run.original.blocks.val[b].instrs.val[c]? = some ins0 := by
        simpa [instrAt, List.getElem?_eq_getElem hb] using h0
      rw [h0']
      simp only [Option.map_some, Option.some.injEq]
      rcases hrel with rfl | ⟨s, hs, hsub⟩
      · rfl
      · rw [instr_subst_eq hs, substInstr_comp]
        congr 1
        funext x
        exact absorb s.val hsub x
  have hlenC : run.compacted.val.length = run.original.blocks.val.length := by
    rw [← hlenS]
    apply length_eq_of_none
    intro i
    have cbl := run.scan_and_compaction.2 i
    cases hs : run.scanned.val[i]? with
    | none => rw [hs] at cbl; simp [compacted_none cbl]
    | some sb =>
      rw [hs] at cbl
      obtain ⟨cb, hcb, _⟩ := compacted_block cbl
      simp [hcb]
  have updatedEq := subst_fn_eq frame rewritten
  have hU : run.afterSubst.blocks.val = run.compacted.val.map (substBlock ρ) := by
    rw [updatedEq, substFn_blocks_val]
  have hF1len : (substFn ρ run.original).blocks.val.length = run.original.blocks.val.length := by
    simp
  have hUlen : run.afterSubst.blocks.val.length = run.original.blocks.val.length := by
    rw [hU, List.length_map, hlenC]
  have updAt : ∀ b (hb : b < run.original.blocks.val.length) (hg : b < run.afterSubst.blocks.val.length),
      ∃ cb, run.afterSubst.blocks.val[b] = substBlock ρ cb ∧
      cb.id = run.original.blocks.val[b].id ∧ cb.params = run.original.blocks.val[b].params ∧
      cb.term = run.original.blocks.val[b].term ∧
      cb.instrs.val.map (substInstr ρ) = compact (retainedAt run.marks.val[b]?)
        (run.original.blocks.val[b].instrs.val.map (substInstr ρ)) := by
    intro b hb hg
    obtain ⟨cb, hcb, rest⟩ := blockFacts b hb
    refine ⟨cb, ?_, rest⟩
    have e : run.afterSubst.blocks.val[b]? = some (substBlock ρ cb) := by
      rw [hU, List.getElem?_map, hcb]; rfl
    exact Option.some.inj ((List.getElem?_eq_getElem hg).symm.trans e)
  have f1At : ∀ b (hb : b < (substFn ρ run.original).blocks.val.length),
      (substFn ρ run.original).blocks.val[b] =
        substBlock ρ (run.original.blocks.val[b]'(by simpa using hb)) := by
    intro b hb; simp
  have d : Deletion (substFn ρ run.original) run.afterSubst (fun b => retainedAt run.marks.val[b]?) := {
    header := by rw [updatedEq]; rfl
    length := by rw [hUlen, hF1len]
    id := fun b hf hg => by
      obtain ⟨cb, e, cid, _⟩ := updAt b (by simpa using hf) hg
      rw [e, f1At b hf]; simpa using cid
    params := fun b hf hg => by
      obtain ⟨cb, e, _, cpar, _⟩ := updAt b (by simpa using hf) hg
      rw [e, f1At b hf]; simpa using cpar
    term := fun b hf hg => by
      obtain ⟨cb, e, _, _, cterm, _⟩ := updAt b (by simpa using hf) hg
      rw [e, f1At b hf]; simp [cterm]
    instrs := fun b hf hg => by
      obtain ⟨cb, e, _, _, _, cins⟩ := updAt b (by simpa using hf) hg
      rw [e, f1At b hf]; simpa using cins }
  -- the deleted instructions
  have markedOf : ∀ b i, retainedAt run.marks.val[b]? i = false → Marked run.marks b i :=
    fun b i hk => FullPassSound.Gvn.retainedAt_false_iff.mp hk
  have notDeleted : ∀ x : ssa.ValId,
      ¬ DeletedDef (substFn ρ run.original) (fun b => retainedAt run.marks.val[b]?) (ρ x) := by
    rintro x ⟨b, hb, i, hi, hk, hmem⟩
    have hb' : b < run.original.blocks.val.length := by simpa using hb
    have hi' : i < run.original.blocks.val[b].instrs.val.length := by simpa using hi
    have hmem' : ρ x ∈ verifierDestinations run.original.blocks.val[b].instrs.val[i] := by
      simpa using hmem
    apply run.replacement_retained h fitsI x
    exact ⟨b, i, markedOf b i hk, run.original.blocks.val[b], run.original.blocks.val[b].instrs.val[i],
      List.getElem?_eq_getElem hb', List.getElem?_eq_getElem hi', hmem'⟩
  obtain ⟨G0, _, runOrig, _⟩ := h.dom
  refine delete_preserves d hF1 rowsF1 ?_ ?_ ?_ ?_
  · -- marked instructions are keyed, so none is a charge
    intro b hb i hi hc
    by_contra hk
    have hk' : retainedAt run.marks.val[b]? i = false := by simpa using hk
    have hb' : b < run.original.blocks.val.length := by simpa using hb
    have hi' : i < run.original.blocks.val[b].instrs.val.length := by simpa using hi
    obtain ⟨blocks', atBlock, ins, entry, dst, bI, iI, shape, _, hbI, hiI, atB, atI, keyed, _⟩ :=
      run.mark_origin (markedOf b i hk')
    subst hbI hiI
    obtain ⟨other, orig, atO, atOI, _, _, tag⟩ := FullPassSound.Gvn.scanShape_instruction shape atB atI
    have hkey := (FullPassSound.Gvn.production_key_components keyed).1
    rw [hkey] at tag
    have eo : other = run.original.blocks.val[bI.val] :=
      Option.some.inj (atO.symm.trans (List.getElem?_eq_getElem hb'))
    subst eo
    have ei : orig = run.original.blocks.val[bI.val].instrs.val[iI.val] :=
      Option.some.inj (atOI.symm.trans (List.getElem?_eq_getElem hi'))
    subst ei
    have hc' : IsCharge run.original.blocks.val[bI.val].instrs.val[iI.val] := by
      have := (isCharge_subst ρ _).mp (by simpa using hc)
      exact this
    obtain ⟨cc, heq, _⟩ := hc'
    rw [heq] at tag
    simp [FullPassSound.Gvn.keyOperands] at tag
  · -- marked rows are listed by `cfg::rpo`, hence reachable
    intro G runG b hb i hi hk
    have hb' : b < run.original.blocks.val.length := by simpa using hb
    obtain ⟨⟨x, hxo, hxr⟩, _⟩ := inv.markRows b i (markedOf b i hk)
    have reach0 := rpo_reachable run.blockOrder runOrig rows hn x hxo
    rw [hxr] at reach0
    obtain ⟨G', runG', _, hss, hsl, _, _⟩ := build_segments_skeleton runOrig hF1len
      (fun i hv hw => by simp) rows rowsF1 (build_segments_small runOrig)
    cases Result.ok_injective (runG'.symm.trans runG)
    rw [gvn_blockBase_subst]
    obtain ⟨path, hw⟩ := reach0
    exact ⟨path, segmentWalk_of_edges (fun a b he => by rw [segmentEdge_congr hss hsl]; exact he) hw⟩
  · -- no kept instruction reads a deleted destination
    intro b hb i hi _ uses hu v hv
    have hb' : b < run.original.blocks.val.length := by simpa using hb
    have e := verifierInstructionUses_eq hu
    simp only [substFn_blocks_val, List.getElem_map, substBlock_instrs_val] at e
    rw [e, uses_subst] at hv
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hv
    exact notDeleted x
  · intro b hb uses hu v hv
    have e := verify_term_uses_eq hu
    simp only [substFn_blocks_val, List.getElem_map, substBlock_term] at e
    rw [e, termUses_subst] at hv
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hv
    exact notDeleted x

end Run

end BeamcProofs.Opt.Preserve
