import BeamcProofs.Opt.Preserve.SubstShape
/-
  Substitution in place preserves `VerifiedFacts`.

  `opt.rewrite.apply_subst` (used by `merge_blocks` and GVN) maps every block through
  `substBlock` (`SubstShape`): block ids, parameters, exception edges, destinations, charges
  and terminator targets are unchanged, and every operand `v` becomes `ρ v`. So the segment
  graph keeps its skeleton, the definition list is literally equal (hence the same table
  sites), and each use of the output is the image `ρ v` of a use `v` of the input at the same
  node and position. When `ρ v` is preceded wherever `v` is (`dom`), the use stays preceded.
  Edge argument and branch condition types carry over when `ρ` keeps value types (`types`).
-/

namespace BeamcProofs.Opt.Preserve

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Ssa
open BeamcProofs.Opt.FullPassSound.Gvn (replacementId verifierBlockDefinitions instructionCount
  RewrittenBlocks)

/-- The function with every operand replaced by `ρ`. -/
def substFn (ρ : ssa.ValId → ssa.ValId) (f : ssa.SsaFunction) : ssa.SsaFunction :=
  { f with blocks := substBlocks ρ f.blocks }

section
variable (ρ : ssa.ValId → ssa.ValId) (f : ssa.SsaFunction)

@[simp] theorem substFn_blocks_val : (substFn ρ f).blocks.val = f.blocks.val.map (substBlock ρ) := by
  simp [substFn]
@[simp] theorem substFn_val_types : (substFn ρ f).val_types = f.val_types := rfl
@[simp] theorem substFn_arity : (substFn ρ f).arity = f.arity := rfl
@[simp] theorem substFn_param_types : (substFn ρ f).param_types = f.param_types := rfl

variable (blk : ssa.SsaBlock)
@[simp] theorem substBlock_id : (substBlock ρ blk).id = blk.id := rfl
@[simp] theorem substBlock_params : (substBlock ρ blk).params = blk.params := rfl
@[simp] theorem substBlock_instrs_val :
    (substBlock ρ blk).instrs.val = blk.instrs.val.map (substInstr ρ) := by
  simp [substBlock]
@[simp] theorem substBlock_term : (substBlock ρ blk).term = substTerm ρ blk.term := rfl
end

/-- The production frame: a successful substitution is `substFn` of its resolved table. -/
theorem subst_fn_eq {f fs : ssa.SsaFunction} {aliases : Slice ssa.ValId}
    (frame : { fs with blocks := f.blocks } = f)
    (rewritten : RewrittenBlocks aliases f.blocks fs.blocks) :
    fs = substFn (replacementId aliases) f := by
  have hb := rewritten_blocks_eq rewritten
  rcases fs with ⟨id, m, n, a, c, p, r, bl, vt⟩
  rcases f with ⟨id', m', n', a', c', p', r', bl', vt'⟩
  simp only [ssa.SsaFunction.mk.injEq, true_and] at frame
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := frame
  simp only at hb
  subst hb
  rfl

/-! ### Structure -/

section
variable {ρ : ssa.ValId → ssa.ValId} {f : ssa.SsaFunction}
  (types : ∀ v (hv : v.val < f.val_types.val.length),
    ∃ hw : (ρ v).val < f.val_types.val.length, f.val_types.val[(ρ v).val] = f.val_types.val[v.val])
include types

theorem edgeOK_subst {t : ssa.BlockId} {args : List ssa.ValId} (e : EdgeOK f t args) :
    EdgeOK (substFn ρ f) t (args.map ρ) := by
  obtain ⟨ht, hlen, hk⟩ := e
  unfold EdgeOK
  simp only [substFn_blocks_val, List.getElem_map, List.length_map, substBlock_params,
    substFn_val_types]
  refine ⟨ht, hlen, fun k hk1 hk2 => ?_⟩
  obtain ⟨ha, hp, he⟩ := hk k hk1 hk2
  obtain ⟨hw, hwe⟩ := types _ ha
  exact ⟨hw, hp, hwe.trans he⟩

theorem termOK_subst {t : ssa.SsaTerm} (e : TermOK f t) : TermOK (substFn ρ f) (substTerm ρ t) := by
  cases t <;> simp only [TermOK, substTerm] at e ⊢
  case Jump => rw [vmap_val]; exact edgeOK_subst types e
  case Branch c a aa b ba =>
    obtain ⟨⟨hc, hb⟩, e1, e2⟩ := e
    obtain ⟨hw, hwe⟩ := types c hc
    refine ⟨⟨hw, hwe.trans hb⟩, ?_, ?_⟩
    · rw [vmap_val]; exact edgeOK_subst types e1
    · rw [vmap_val]; exact edgeOK_subst types e2
  case Switch v k cs d da =>
    obtain ⟨hcs, hd⟩ := e
    refine ⟨fun c hc => ?_, by rw [vmap_val]; exact edgeOK_subst types hd⟩
    rw [armsMap_val] at hc
    obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hc
    simp only [substArm, vmap_val]
    exact edgeOK_subst types (hcs c0 hc0)
end

theorem excOK_subst {ρ : ssa.ValId → ssa.ValId} {f : ssa.SsaFunction} {ins : ssa.SsaInstr}
    (e : ExcOK f ins) : ExcOK (substFn ρ f) (substInstr ρ ins) := by
  intro t ht
  rw [edgeOf_subst] at ht
  obtain ⟨htf, hp⟩ := e t ht
  refine ⟨by simpa using htf, ?_⟩
  simpa using hp

theorem struct_subst {ρ : ssa.ValId → ssa.ValId} {f : ssa.SsaFunction}
    (types : ∀ v (hv : v.val < f.val_types.val.length),
      ∃ hw : (ρ v).val < f.val_types.val.length, f.val_types.val[(ρ v).val] = f.val_types.val[v.val])
    (hs : StructOK f) : StructOK (substFn ρ f) := by
  obtain ⟨⟨h0, hids, hel, hpl, hety⟩, hblocks⟩ := hs
  have h0g : 0 < (substFn ρ f).blocks.val.length := by simpa using h0
  have hp0 : ((substFn ρ f).blocks.val[0]'h0g).params = f.blocks.val[0].params := by simp
  refine ⟨⟨h0g, fun b hb => ?_, by rw [hp0]; exact hel, hpl, fun k hk hk' => ?_⟩,
    fun b hb => ⟨?_, fun i hi => ?_⟩⟩
  · simpa using hids b (by simpa using hb)
  · have hk2 : k < f.blocks.val[0].params.val.length := by rwa [hp0] at hk
    have e : ((substFn ρ f).blocks.val[0]'h0g).params.val[k] = f.blocks.val[0].params.val[k] :=
      List.getElem_of_eq (congrArg (·.val) hp0) hk
    obtain ⟨hvv, he⟩ := hety k hk2 hk'
    refine ⟨by rw [e]; exact hvv, ?_⟩
    simp only [e, substFn_val_types, substFn_param_types]
    exact he
  · have hbf : b < f.blocks.val.length := by simpa using hb
    have := termOK_subst types (hblocks b hbf).1
    simpa using this
  · have hbf : b < f.blocks.val.length := by simpa using hb
    have hif : i < f.blocks.val[b].instrs.val.length := by simpa using hi
    have := excOK_subst (ρ := ρ) ((hblocks b hbf).2 i hif)
    simpa using this

theorem uncharged_subst {ρ : ssa.ValId → ssa.ValId} {blk : ssa.SsaBlock} {s : List Std.U32}
    (h : UnchargedComplete blk s) : UnchargedComplete (substBlock ρ blk) s := by
  obtain ⟨first, hle, hch, hedge, hterm⟩ := h
  refine ⟨first, by simpa using hle, fun hr => ?_, fun j hj hjf t ht => ?_, fun he t ht => ?_⟩
  · have hr' : first < blk.instrs.val.length := by simpa using hr
    simp only [substBlock_instrs_val, List.getElem_map]
    exact (isCharge_subst ρ _).mpr (hch hr')
  · simp only [substBlock_instrs_val, List.getElem_map, edgeOf_subst] at ht
    exact hedge j (by simpa using hj) hjf t ht
  · simp only [substBlock_term, termTargets_subst] at ht
    exact hterm (by simpa using he) t ht

theorem reds_subst {ρ : ssa.ValId → ssa.ValId} {f : ssa.SsaFunction} {pos : List Std.U32}
    (hp : PosCert f pos) : PosCert (substFn ρ f) pos := by
  intro b hb
  have hbf : b < f.blocks.val.length := by simpa using hb
  obtain ⟨hpl, hne, s, hs, hlt⟩ := hp b hbf
  refine ⟨hpl, hne, s, ?_, fun t ht tin => hlt t ht (by simpa using tin)⟩
  have e : (substFn ρ f).blocks.val[b] = substBlock ρ f.blocks.val[b] := by simp
  rw [e]
  exact uncharged_subst hs

theorem rows_subst {ρ : ssa.ValId → ssa.ValId} {f : ssa.SsaFunction} (rows : RowsFit f.blocks.val) :
    RowsFit (substFn ρ f).blocks.val := by
  unfold RowsFit at rows ⊢
  simpa [Function.comp_def] using rows

/-! ### Dominance -/

section
variable {ρ : ssa.ValId → ssa.ValId} {f : ssa.SsaFunction} {G G' : ssa.verify.SegGraph}
  (runF : ssa.verify.build_segments f = ok G)
  (runG : ssa.verify.build_segments (substFn ρ f) = ok G')
  (rows : RowsFit f.blocks.val) (rowsG : RowsFit (substFn ρ f).blocks.val)
  (baseEq : G'.base = G.base)
include runF runG rows rowsG

theorem subst_seg_of (bU iU : Std.Usize) (hb : bU.val < f.blocks.val.length)
    (hi : iU.val < f.blocks.val[bU.val].instrs.val.length) {s : Std.U32}
    (hs : ssa.verify.SegGraph.seg_of G bU iU = ok s) :
    ssa.verify.SegGraph.seg_of G' bU iU = ok s := by
  have specF := build_segments_sound (so_instr_sum_lt rows) runF
  have specG := build_segments_sound (so_instr_sum_lt rowsG) runG
  have hb' : bU.val < (substFn ρ f).blocks.val.length := by simpa using hb
  have hi' : iU.val < ((substFn ρ f).blocks.val[bU.val]'hb').instrs.val.length := by simpa using hi
  obtain ⟨base, -, hsegs⟩ := collect_defs_segments runG rowsG bU _ (so_index_usize_ok _ bU hb')
  obtain ⟨s', hs', -⟩ := hsegs iU _ (so_index_usize_ok _ iU hi')
  have e1 := specG.seg_of_val bU iU hb' hi' s' hs'
  have e2 := specF.seg_of_val bU iU hb hi s hs
  have : s' = s := UScalar.eq_of_val_eq (by rw [e1, e2]; simp [segOffset_subst])
  rw [← this]
  exact hs'

include baseEq

theorem subst_image {v : Nat} {l : DefLoc} {n : Std.U32} {p : Std.I64}
    (hdef : DefinedAt f v l) (hsite : SiteAt f G l n p) :
    DefinedAt (substFn ρ f) v l ∧ SiteAt (substFn ρ f) G' l n p := by
  cases l with
  | param b =>
    obtain ⟨hb, x, hx, hxv⟩ := hdef
    obtain ⟨bU, e, hbase, hp⟩ := hsite
    exact ⟨⟨by simpa using hb, x, by simpa using hx, hxv⟩, ⟨bU, e, by rw [baseEq]; exact hbase, hp⟩⟩
  | instr b i =>
    obtain ⟨hb, hi, x, hx, hxv⟩ := hdef
    obtain ⟨bU, iU, hb2, hi2, base, seg, eb, ei, hbase, hseg, hpos⟩ := hsite
    have hb' : b < (substFn ρ f).blocks.val.length := by simpa using hb
    have hi' : i < ((substFn ρ f).blocks.val[b]'hb').instrs.val.length := by simpa using hi
    have hins : ((substFn ρ f).blocks.val[b]'hb').instrs.val[i]'hi' =
        substInstr ρ f.blocks.val[b].instrs.val[i] := by simp
    refine ⟨⟨hb', hi', x, by rw [hins, dests_subst]; exact hx, hxv⟩,
      ⟨bU, iU, hb', hi', base, seg, eb, ei, by rw [baseEq]; exact hbase, ?_, ?_⟩⟩
    · subst eb ei
      exact subst_seg_of runF runG rows rowsG bU iU hb hi hseg
    · rw [hins]
      unfold DefinitionPosition at hpos ⊢
      rw [instr_edge_eq, edgeOf_subst, ← instr_edge_eq]
      exact hpos

theorem subst_uses {defs defs' : ssa.verify.Defs} (hall : UsesPrecede f G defs)
    (sound' : DefTableSound defs' (SsaDefSite (substFn ρ f) G'))
    (nodup' : ((substFn ρ f).blocks.val.flatMap verifierBlockDefinitions).Nodup)
    (complete' : ∀ x ∈ (substFn ρ f).blocks.val.flatMap verifierBlockDefinitions,
      ∃ node, defs'.node.val[x.val]? = some node ∧ node ≠ ssa.verify.NONE)
    (walks : ∀ n path, SegmentWalk G' n path → SegmentWalk G n path)
    (dom : ∀ v node pos, Precedes f G defs v node pos → Precedes f G defs (ρ v) node pos) :
    UsesPrecede (substFn ρ f) G' defs' := by
  have specF := build_segments_sound (so_instr_sum_lt rows) runF
  have specG := build_segments_sound (so_instr_sum_lt rowsG) runG
  have transfer : ∀ w node pos, Precedes f G defs w node pos →
      Precedes (substFn ρ f) G' defs' w node pos := fun w node pos hc =>
    precedes_transfer sound' nodup' complete' walks hc (fun l n p hdef hsite =>
      have ⟨d, s⟩ := subst_image runF runG rows rowsG baseEq hdef hsite
      ⟨l, p, d, s, fun _ h => h⟩)
  intro bU hb'
  have hb : bU.val < f.blocks.val.length := by simpa using hb'
  have hblk : (substFn ρ f).blocks.val[bU.val] = substBlock ρ f.blocks.val[bU.val] := by simp
  constructor
  · obtain ⟨uses, node, hu, hn, hc⟩ := (hall bU hb).1
    obtain ⟨uses', hu', huv⟩ := term_uses_subst ρ hu
    obtain ⟨n', hn', hn'v⟩ := term_node_ok runG rowsG bU hb'
    have hnv := specF.term_node_val bU hb node hn
    have hbb : blockBase (substFn ρ f) bU.val = blockBase f bU.val := by
      have e1 := specG.base_val bU.val hb'
      have e2 := specF.base_val bU.val hb
      simp only [baseEq] at e1
      rw [← e1, ← e2]
    have hnn : n' = node := UScalar.eq_of_val_eq (by
      rw [hn'v, hnv, hbb]; simp [segOffset_subst])
    subst hnn
    have hlenEq : alloc.vec.Vec.len ((substFn ρ f).blocks.val[bU.val]).instrs =
        alloc.vec.Vec.len f.blocks.val[bU.val].instrs := UScalar.eq_of_val_eq (by simp)
    refine ⟨uses', n', by rw [hblk]; exact hu', hn', fun v' hv' => ?_⟩
    rw [hlenEq]
    rw [huv] at hv'
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hv'
    exact transfer _ _ _ (dom _ _ _ (hc v hv))
  · intro iU hi'
    have hi : iU.val < f.blocks.val[bU.val].instrs.val.length := by simpa using hi'
    obtain ⟨uses, base, seg, node, hu, hbase, hseg, hnode, hp⟩ := (hall bU hb).2 iU hi
    obtain ⟨uses', hu', huv⟩ := instr_uses_subst ρ hu
    have hins : ((substFn ρ f).blocks.val[bU.val]).instrs.val[iU.val] =
        substInstr ρ f.blocks.val[bU.val].instrs.val[iU.val] := by simp
    refine ⟨uses', base, seg, node, by rw [hins]; exact hu', by rw [baseEq]; exact hbase,
      subst_seg_of runF runG rows rowsG bU iU hb hi hseg, hnode, fun v' hv' => ?_⟩
    rw [huv] at hv'
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hv'
    exact transfer _ _ _ (dom _ _ _ (hp v hv))
end

/-! ### The facts -/

/-- `substFn ρ` preserves `VerifiedFacts` and the row budget, when `ρ` keeps value types and
`ρ v` is preceded wherever `v` is. -/
theorem substFn_preserves {ρ : ssa.ValId → ssa.ValId} {f : ssa.SsaFunction} (h : VerifiedFacts f)
    (rows : RowsFit f.blocks.val)
    (types : ∀ v (hv : v.val < f.val_types.val.length),
      ∃ hw : (ρ v).val < f.val_types.val.length, f.val_types.val[(ρ v).val] = f.val_types.val[v.val])
    (dom : ∀ G defs, ssa.verify.build_segments f = ok G → ssa.verify.collect_defs f G = ok (some defs) →
      ∀ v node pos, Precedes f G defs v node pos → Precedes f G defs (ρ v) node pos) :
    VerifiedFacts (substFn ρ f) ∧ RowsFit (substFn ρ f).blocks.val := by
  have rowsG := rows_subst (ρ := ρ) rows
  refine ⟨⟨struct_subst types h.struct, by simpa using h.blocks, ?_, ?_⟩, rowsG⟩
  · obtain ⟨pos, hp⟩ := h.reds
    exact ⟨pos, reds_subst hp⟩
  obtain ⟨G, defs, runF, hcol, _, hall⟩ := h.dom
  obtain ⟨G', runG, hbase, hss, hsl, _, _⟩ := build_segments_skeleton runF (by simp)
    (fun i hv hw => by simp) rows rowsG (build_segments_small runF)
  have fitsF : instructionCount f.blocks.val < 2 ^ 32 := so_instr_sum_lt rows
  have fitsG : instructionCount (substFn ρ f).blocks.val < 2 ^ 32 := so_instr_sum_lt rowsG
  obtain ⟨distinct, inRange⟩ := FullPassSound.Gvn.collect_defs_layout
    (FullPassSound.Gvn.verifier_definition_nodes_fit runF fitsF) hcol
  have defsEq : (substFn ρ f).blocks.val.flatMap verifierBlockDefinitions =
      f.blocks.val.flatMap verifierBlockDefinitions := by
    simp [List.flatMap_map]
  have distinctG : ((substFn ρ f).blocks.val.flatMap verifierBlockDefinitions).Nodup := by
    rw [defsEq]; exact distinct
  have inRangeG : ∀ v ∈ (substFn ρ f).blocks.val.flatMap verifierBlockDefinitions,
      v.val < (substFn ρ f).val_types.val.length := by
    rw [defsEq]; exact inRange
  obtain ⟨defs', hcol', complete'⟩ := collect_defs_complete
    (FullPassSound.Gvn.verifier_definition_nodes_fit runG fitsG) (collect_defs_segments runG rowsG)
    distinctG inRangeG
  have sound' := collect_defs_sound _ G' defs' hcol'
  have walks : ∀ n path, SegmentWalk G' n path → SegmentWalk G n path :=
    fun _ _ hw => segmentWalk_of_edges (fun a b he => by
      rw [segmentEdge_congr hss hsl] at he; exact he) hw
  exact ⟨G', defs', runG, hcol', sound',
    subst_uses runF runG rows rowsG hbase hall sound' distinctG complete' walks
      (dom G defs runF hcol)⟩

/-- **Substitution in place preserves `VerifiedFacts`** (and the row budget): the output of a
successful `opt.rewrite.apply_subst f aliases` (frame and `RewrittenBlocks` of its resolved
table `aliases`), when the table keeps value types and every replacement is preceded wherever
the replaced value is. -/
theorem subst_preserves {f fs : ssa.SsaFunction} {aliases : Slice ssa.ValId}
    (h : VerifiedFacts f) (rows : RowsFit f.blocks.val)
    (frame : { fs with blocks := f.blocks } = f)
    (rewritten : RewrittenBlocks aliases f.blocks fs.blocks)
    (types : ∀ v w : ssa.ValId, aliases.val[v.val]? = some w →
      f.val_types.val[w.val]? = f.val_types.val[v.val]?)
    (dom : ∀ G defs, ssa.verify.build_segments f = ok G → ssa.verify.collect_defs f G = ok (some defs) →
      ∀ (v w : ssa.ValId) node pos, aliases.val[v.val]? = some w → Precedes f G defs v node pos →
        Precedes f G defs w node pos) :
    VerifiedFacts fs ∧ RowsFit fs.blocks.val := by
  obtain rfl := subst_fn_eq frame rewritten
  refine substFn_preserves h rows (fun v hv => ?_) (fun G defs runF hcol v node pos hp => ?_)
  · unfold replacementId
    cases ha : aliases.val[v.val]? with
    | none => exact ⟨hv, rfl⟩
    | some w =>
      have e := (types v w ha).trans (List.getElem?_eq_getElem hv)
      obtain ⟨hw, hwe⟩ := List.getElem?_eq_some_iff.mp e
      exact ⟨hw, hwe⟩
  · unfold replacementId
    cases ha : aliases.val[v.val]? with
    | none => exact hp
    | some w => exact dom G defs runF hcol v w node pos ha hp

end BeamcProofs.Opt.Preserve
