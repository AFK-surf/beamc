import BeamcProofs.Opt.Preserve.DceUses
import BeamcProofs.Opt.Preserve.DceTermUses
import BeamcProofs.Opt.Preserve.CollectDefs
import BeamcProofs.Opt.Preserve.Facts
import BeamcProofs.Opt.FullPassSound.Dce.Selection
/-
  DCE preserves `VerifiedFacts`.

  The segment graph keeps its skeleton, so every entry walk of the output's graph is one of
  the input's and path dominance carries over. The new definition table is the verifier's
  own `collect_defs` on the output, which succeeds because the output's definitions are a
  sublist of the input's. Every use stays preceded by its definition (`dce_all_uses`):
  instruction uses by `dce_instr_uses`, terminator uses here. A terminator's segment node is the block base plus the number of
  edges in the block; DCE removes no edge, so the node is unchanged.
-/

namespace BeamcProofs.Opt.Preserve

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcCore.Opt.InterfProofs (bmem)
open BeamcProofs.Ssa
open BeamcProofs.Opt.FullPassSound.Dce
open BeamcProofs.Opt.FullPassSound.Gvn (verifierBlockDefinitions instructionCount)

theorem sub_usize_some (x y : Std.Usize) (h : y.val ≤ x.val) :
    ∃ z, x - y = ok z ∧ z.val = x.val - y.val := by
  have : (x - y) ⦃ z => z.val = x.val - y.val ⦄ := by step; scalar_tac
  exact (spec_iff_ok _ _).1 this

/-- `term_node` succeeds on a block of a function whose segments were built. -/
theorem term_node_ok {f : ssa.SsaFunction} {G : ssa.verify.SegGraph}
    (run : ssa.verify.build_segments f = ok G) (rows : RowsFit f.blocks.val)
    (b : Std.Usize) (hb : b.val < f.blocks.val.length) :
    ∃ n, ssa.verify.term_node G f.blocks.val[b.val] b = ok n ∧
      n.val = blockBase f b.val +
        segOffset f.blocks.val[b.val].instrs.val f.blocks.val[b.val].instrs.val.length := by
  have sound := build_segments_sound (so_instr_sum_lt rows) run
  suffices h : ∃ n, ssa.verify.term_node G f.blocks.val[b.val] b = ok n by
    obtain ⟨n, hn⟩ := h
    exact ⟨n, hn, sound.term_node_val b hb n hn⟩
  obtain ⟨base, hbase, hsegs⟩ :=
    collect_defs_segments run rows b f.blocks.val[b.val] (so_index_usize_ok f.blocks b hb)
  have hbase' : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) G.base b =
      ok base := by
    rw [alloc.vec.Vec.index_slice_index]; exact hbase
  unfold ssa.verify.term_node
  dsimp only
  split
  · exact ⟨_, hbase'⟩
  · rename_i hne0
    have hlenPos : 0 < f.blocks.val[b.val].instrs.val.length := by
      have : f.blocks.val[b.val].instrs.val.length ≠ 0 := by
        intro hz; apply hne0; exact UScalar.eq_of_val_eq hz
      omega
    obtain ⟨idx, hidx, hidxv⟩ := sub_usize_some (alloc.vec.Vec.len f.blocks.val[b.val].instrs)
      1#usize (by simp; omega)
    simp only [alloc.vec.Vec.len_val] at hidxv
    have hidxLt : idx.val < f.blocks.val[b.val].instrs.val.length := by
      simp at hidxv; omega
    have hins := so_index_usize_ok f.blocks.val[b.val].instrs idx hidxLt
    obtain ⟨seg, hseg, hfit, hfit1⟩ := hsegs idx _ hins
    have hins' : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SsaInstr)
        f.blocks.val[b.val].instrs idx = ok f.blocks.val[b.val].instrs.val[idx.val] := by
      rw [alloc.vec.Vec.index_slice_index]; exact hins
    rw [hidx, bind_ok, hins', bind_ok, instr_edge_eq, bind_ok]
    cases hedge : edgeOf f.blocks.val[b.val].instrs.val[idx.val] with
    | none =>
      obtain ⟨z, hz, _⟩ := add_u32_some base seg hfit
      exact ⟨z, by simp [hbase', hseg, hz]⟩
    | some t =>
      have e1 := hfit1 t (by rw [instr_edge_eq, hedge])
      obtain ⟨z, hz, hzv⟩ := add_u32_some base seg hfit
      obtain ⟨w, hw, _⟩ := add_u32_some z 1#u32 (by simp; omega)
      exact ⟨w, by simp [hbase', hseg, hz, hw]⟩

/-- Distinct definitions bound every block's parameter count. -/
theorem params_width {f : ssa.SsaFunction}
    (distinct : (f.blocks.val.flatMap verifierBlockDefinitions).Nodup)
    {block : ssa.SsaBlock} (member : block ∈ f.blocks.val) :
    block.params.val.length ≤ 2 ^ 32 := by
  obtain ⟨before, after, layout⟩ := List.append_of_mem member
  have params : block.params.val.Nodup := by
    rw [layout, List.flatMap_append, List.flatMap_cons] at distinct
    have here := (List.nodup_append.mp (List.nodup_append.mp distinct).2.1).1
    exact (List.nodup_append.mp (show (verifierBlockDefinitions block).Nodup from here)).1
  let toFin (value : ssa.ValId) : Fin (2 ^ 32) := ⟨value.val, value.bv.isLt⟩
  have injective : Function.Injective toFin := by
    intro a b equal
    apply UScalar.eq_of_val_eq
    exact congrArg Fin.val equal
  have distinctFin := params.map injective
  have cardinal := Finset.card_le_univ (s := (block.params.val.map toFin).toFinset)
  rw [List.toFinset_card_of_nodup distinctFin, List.length_map, Fintype.card_fin] at cardinal
  exact cardinal

/-- Every terminator use stays checked after DCE. -/
theorem dce_term_uses_ok {f g : ssa.SsaFunction} (sel : Selection f g)
    (locations : ProductionDefinitions f sel.defs)
    (fit : f.blocks.val.length ≤ 2 ^ 32)
    (supported : ∀ block ∈ f.blocks.val, noSwitch block.term)
    (edges : ∀ b (hb : b < f.blocks.val.length), BeamcProofs.Ssa.TermOK f f.blocks.val[b].term)
    (width : ∀ block ∈ f.blocks.val, block.params.val.length ≤ 2 ^ 32)
    {G G' : ssa.verify.SegGraph} (runF : ssa.verify.build_segments f = ok G)
    (runG : ssa.verify.build_segments g = ok G')
    (rowsF : RowsFit f.blocks.val) (rowsG : RowsFit g.blocks.val) (baseEq : G'.base = G.base)
    (walks : ∀ n path, SegmentWalk G' n path → SegmentWalk G n path)
    {defs : ssa.verify.Defs} (hall : UsesPrecede f G defs)
    {defs' : ssa.verify.Defs}
    (sound' : DefTableSound defs' (SsaDefSite g G'))
    (nodup' : (g.blocks.val.flatMap verifierBlockDefinitions).Nodup)
    (complete' : ∀ x ∈ g.blocks.val.flatMap verifierBlockDefinitions,
      ∃ node, defs'.node.val[x.val]? = some node ∧ node ≠ ssa.verify.NONE)
    (bU : Std.Usize) (hbg : bU.val < g.blocks.val.length) :
    TermPrecedes g G' defs' bU g.blocks.val[bU.val] := by
  obtain ⟨hlen, _⟩ := dce_skeleton sel fit supported
  have hbf : bU.val < f.blocks.val.length := hlen ▸ hbg
  obtain ⟨uses, node, huses, hnode, hcheck⟩ := (hall bU hbf).1
  obtain ⟨uses', hu', hmem⟩ :=
    dce_term_uses sel locations fit supported edges width hbf hbg ⟨uses, huses⟩
  have specF := build_segments_sound (so_instr_sum_lt rowsF) runF
  have specG := build_segments_sound (so_instr_sum_lt rowsG) runG
  obtain ⟨n', hn', hn'v⟩ := term_node_ok runG rowsG bU hbg
  have hnv := specF.term_node_val bU hbf node hnode
  set P := keepP f.val_types.deref sel.live
  set l := f.blocks.val[bU.val].instrs.val
  have hg := dce_instrs sel bU.val hbf hbg
  rw [required_eq_filter] at hg
  have hsegfull : segOffset g.blocks.val[bU.val].instrs.val g.blocks.val[bU.val].instrs.val.length =
      segOffset l l.length := by
    rw [hg]; exact segOffset_filter_full P l (fun x _ hx => keepP_edge_none hx)
  have hbb : blockBase g bU.val = blockBase f bU.val := by
    have e1 := specG.base_val bU.val hbg
    have e2 := specF.base_val bU.val hbf
    simp only [baseEq] at e1
    rw [← e1, ← e2]
  have hnn : n' = node := UScalar.eq_of_val_eq (by rw [hn'v, hnv, hbb, hsegfull])
  subst hnn
  refine ⟨uses', n', hu', hn', fun v hv => ?_⟩
  obtain ⟨⟨uses2, huses2, hvmem⟩, live⟩ := hmem v hv
  rw [huses] at huses2
  obtain rfl := Result.ok_injective huses2
  refine precedes_transfer sound' nodup' complete' walks (hcheck v hvmem)
    (fun lc n p hdef hsite => ?_)
  obtain ⟨l', p', hd', hs', hblk, hrel⟩ :=
    dce_def_image sel fit supported runF runG rowsF rowsG baseEq live hdef hsite
  refine ⟨l', p', hd', hs', fun hn hlt => ?_⟩
  have hlenG := rows_instr_lt rowsG hbg
  have hcv : (UScalar.hcast .I64 (alloc.vec.Vec.len g.blocks.val[bU.val].instrs) : Std.I64).val =
      (g.blocks.val[bU.val].instrs.val.length : Int) := by
    rw [i64_cast_val _ (by simpa using hlenG)]; simp
  rw [hcv]
  rcases hrel with ⟨rfl, hp1⟩ | ⟨jd, jd', hb2, hl, hl', hpv, hp'v, hkey⟩
  · rw [hp1]; omega
  · rw [hp'v]
    have hsame : lc.block = bU.val := by
      obtain ⟨b2U, d2U, _, hjd2, base2, seg2, hb2U, hd2U, hbase2, hseg2, hpos2⟩ := by
        rw [hl] at hsite; exact hsite
      rcases hpos2 with ⟨_, hn2, _⟩ | ⟨_, _, _, _, _, hp2⟩
      · have v1 := add_u32_val hn2
        have bv2 := specF.base_val b2U.val (by rw [hb2U]; exact hb2)
        have sv2 := specF.seg_of_val b2U d2U (by rw [hb2U]; exact hb2)
          (by simp only [hb2U, hd2U]; exact hjd2) _ hseg2
        obtain ⟨_, e2⟩ := index_usize_getElem hbase2
        subst e2
        rw [hn] at v1
        have heq : blockBase f b2U.val +
            segOffset (f.blocks.val[b2U.val]'(by rw [hb2U]; exact hb2)).instrs.val d2U.val =
            blockBase f bU.val + segOffset l l.length := by
          rw [← bv2, ← sv2, ← hnv]; omega
        have := node_same_block (List.getElem?_eq_getElem _) (List.getElem?_eq_getElem hbf)
          (Nat.le_of_lt (by simp only [hb2U, hd2U]; exact hjd2)) (le_refl _) heq
        rw [← hb2U]; exact this
      · exfalso; rw [hp2] at hpv; simp at hpv
    rw [hl'] at hd'
    obtain ⟨_, hjd'g, _⟩ := hd'
    simp only [hsame] at hjd'g
    exact_mod_cast hjd'g

/-- DCE keeps every use checked against the new definition table. -/
theorem dce_all_uses {f g : ssa.SsaFunction} (sel : Selection f g)
    (locations : ProductionDefinitions f sel.defs)
    (fit : f.blocks.val.length ≤ 2 ^ 32)
    (supported : ∀ block ∈ f.blocks.val, noSwitch block.term)
    (edges : ∀ b (hb : b < f.blocks.val.length), BeamcProofs.Ssa.TermOK f f.blocks.val[b].term)
    (width : ∀ block ∈ f.blocks.val, block.params.val.length ≤ 2 ^ 32)
    {G G' : ssa.verify.SegGraph} (runF : ssa.verify.build_segments f = ok G)
    (runG : ssa.verify.build_segments g = ok G')
    (rowsF : RowsFit f.blocks.val) (rowsG : RowsFit g.blocks.val) (baseEq : G'.base = G.base)
    (walks : ∀ n path, SegmentWalk G' n path → SegmentWalk G n path)
    {defs : ssa.verify.Defs} (hall : UsesPrecede f G defs)
    {defs' : ssa.verify.Defs}
    (sound' : DefTableSound defs' (SsaDefSite g G'))
    (nodup' : (g.blocks.val.flatMap verifierBlockDefinitions).Nodup)
    (complete' : ∀ x ∈ g.blocks.val.flatMap verifierBlockDefinitions,
      ∃ node, defs'.node.val[x.val]? = some node ∧ node ≠ ssa.verify.NONE) :
    UsesPrecede g G' defs' :=
  fun b hb => ⟨dce_term_uses_ok sel locations fit supported edges width runF runG rowsF rowsG
      baseEq walks hall sound' nodup' complete' b hb,
    fun i hi => dce_instr_uses sel locations fit supported runF runG rowsF rowsG baseEq walks hall
      sound' nodup' complete' b i hb hi⟩

theorem sublist_flatMap {α β : Type} (F : α → List β) {l1 l2 : List α} (h : l1.Sublist l2) :
    (l1.flatMap F).Sublist (l2.flatMap F) := by
  induction h with
  | slnil => simp
  | cons a _ ih => simp only [List.flatMap_cons]; exact ih.trans (List.sublist_append_right _ _)
  | cons_cons a _ ih => simp only [List.flatMap_cons]; exact List.Sublist.append (List.Sublist.refl _) ih

theorem flatMap_sublist_pointwise {α β : Type} (F : α → List β) :
    ∀ (l1 l2 : List α), l1.length = l2.length →
      (∀ i (h1 : i < l1.length) (h2 : i < l2.length), (F l1[i]).Sublist (F l2[i])) →
      (l1.flatMap F).Sublist (l2.flatMap F)
  | [], [], _, _ => by simp
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | a :: xs, b :: ys, h, hp => by
    simp only [List.flatMap_cons]
    exact List.Sublist.append (hp 0 (Nat.succ_pos _) (Nat.succ_pos _))
      (flatMap_sublist_pointwise F xs ys (by simpa using h)
        (fun i h1 h2 => hp (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2)))

theorem sum_le_pointwise {α : Type} (F H : α → Nat) :
    ∀ (l1 l2 : List α), l1.length = l2.length →
      (∀ i (h1 : i < l1.length) (h2 : i < l2.length), F l1[i] ≤ H l2[i]) →
      (l1.map F).sum ≤ (l2.map H).sum
  | [], [], _, _ => by simp
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | a :: xs, b :: ys, h, hp => by
    simp only [List.map_cons, List.sum_cons]
    have h0 : F a ≤ H b := hp 0 (Nat.succ_pos _) (Nat.succ_pos _)
    have := sum_le_pointwise F H xs ys (by simpa using h)
      (fun i h1 h2 => hp (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2))
    omega

/-- DCE's output definitions are a sublist of its input's. -/
theorem dce_defs_sublist {f g : ssa.SsaFunction} (sel : Selection f g)
    (fit : f.blocks.val.length ≤ 2 ^ 32)
    (supported : ∀ block ∈ f.blocks.val, noSwitch block.term) :
    (g.blocks.val.flatMap verifierBlockDefinitions).Sublist
      (f.blocks.val.flatMap verifierBlockDefinitions) := by
  obtain ⟨hlen, _⟩ := dce_skeleton sel fit supported
  refine flatMap_sublist_pointwise _ _ _ hlen (fun i hg hf => ?_)
  unfold verifierBlockDefinitions
  rw [dce_params sel i hf hg, dce_instrs sel i hf hg, required_eq_filter]
  apply List.Sublist.append
  · split
    · exact List.Sublist.refl _
    · exact List.filter_sublist
  · exact sublist_flatMap _ List.filter_sublist

/-- DCE keeps the row budget. -/
theorem dce_rows {f g : ssa.SsaFunction} (sel : Selection f g)
    (fit : f.blocks.val.length ≤ 2 ^ 32)
    (supported : ∀ block ∈ f.blocks.val, noSwitch block.term)
    (rows : RowsFit f.blocks.val) : RowsFit g.blocks.val := by
  obtain ⟨hlen, _⟩ := dce_skeleton sel fit supported
  unfold RowsFit at rows ⊢
  refine Nat.lt_of_le_of_lt (sum_le_pointwise _ _ _ _ hlen (fun i hg hf => ?_)) rows
  rw [dce_instrs sel i hf hg, required_eq_filter]
  have := List.length_filter_le (keepP f.val_types.deref sel.live) f.blocks.val[i].instrs.val
  omega

/-- A switch-free terminator has at most two targets. -/
theorem noSwitch_targets_small {t : ssa.SsaTerm} (hs : noSwitch t) :
    (termTargets t).length ≤ Usize.max := by
  have hu : (2 : Nat) ≤ Usize.max := by scalar_tac
  cases t <;> simp only [noSwitch, termTargets, List.length_cons, List.length_nil] at hs ⊢ <;> omega

/-- **DCE preserves `VerifiedFacts`** (on switch-free functions within the row budget). -/
theorem dce_preserves {f g : ssa.SsaFunction} (h : VerifiedFacts f)
    (rows : RowsFit f.blocks.val)
    (supported : ∀ block ∈ f.blocks.val, noSwitch block.term)
    (run : opt.rewrite.dce f = ok g) : VerifiedFacts g := by
  obtain ⟨h0, _⟩ := h.struct.1
  obtain ⟨sel⟩ := production_selection (List.getElem?_eq_getElem h0) run
  have fit : f.blocks.val.length ≤ 2 ^ 32 := le_of_lt h.blocks
  obtain ⟨hlen, hsk⟩ := dce_skeleton sel fit supported
  obtain ⟨G, defs, runF, hcol, _, hall⟩ := h.dom
  have rowsG := dce_rows sel fit supported rows
  obtain ⟨G', runG, hb, hss, hsl, _, _⟩ := build_segments_skeleton runF hlen hsk rows rowsG
    (fun i hv => noSwitch_targets_small (supported _ (List.getElem_mem hv)))
  have fitsF : instructionCount f.blocks.val < 2 ^ 32 := so_instr_sum_lt rows
  have fitsG : instructionCount g.blocks.val < 2 ^ 32 := so_instr_sum_lt rowsG
  obtain ⟨distinct, inRange⟩ :=
    FullPassSound.Gvn.collect_defs_layout (FullPassSound.Gvn.verifier_definition_nodes_fit runF fitsF) hcol
  have sub := dce_defs_sublist sel fit supported
  have distinctG := sub.nodup distinct
  have inRangeG : ∀ v ∈ g.blocks.val.flatMap verifierBlockDefinitions,
      v.val < g.val_types.val.length := by
    intro v hv
    rw [(dce_header_fields sel).1]
    exact inRange v (sub.subset hv)
  obtain ⟨defs', hcol', complete'⟩ := collect_defs_complete
    (FullPassSound.Gvn.verifier_definition_nodes_fit runG fitsG) (collect_defs_segments runG rowsG)
    distinctG inRangeG
  have sound' := collect_defs_sound g G' defs' hcol'
  have locations := production_definitions distinct inRange sel.definitions
  refine ⟨dce_struct sel fit supported h.struct, by rw [hlen]; exact h.blocks, ?_, ?_⟩
  · obtain ⟨pos, hp⟩ := h.reds
    exact ⟨pos, dce_reds sel fit supported hp⟩
  · have walks : ∀ n path, SegmentWalk G' n path → SegmentWalk G n path :=
      fun _ _ hw => segmentWalk_of_edges (fun a b he => by
        rw [segmentEdge_congr hss hsl] at he; exact he) hw
    exact ⟨G', defs', runG, hcol', sound',
      dce_all_uses sel locations fit supported (fun b hb => (h.struct.2 b hb).1)
        (fun _ hm => params_width distinct hm) runF runG rows rowsG hb walks hall sound'
        distinctG complete'⟩

end BeamcProofs.Opt.Preserve
