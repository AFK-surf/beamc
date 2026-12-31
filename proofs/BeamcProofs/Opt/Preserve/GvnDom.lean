import BeamcProofs.Opt.Preserve.GvnScan
import BeamcProofs.Opt.Preserve.PruneUses
import BeamcProofs.Opt.Preserve.MergeDom
/-
  GVN's representatives precede what they replace.

  The production availability test reads the optimizer's own segment graph (`opt.cfg.build_seg`)
  and dominator intervals. Its edges include every edge of the verifier's segment graph
  (`verifier_edge_successor`), so its dominance is path dominance in the verifier's graph
  (`pathDom_of_dominates`). An alias row `v ↦ w` of the scan has `w`'s definition available at
  `v`'s defining instruction `X` (`AliasEvidence`); since `v` is defined at `X`'s segment or at
  the segment right after it (entered only from `X`'s), `w`'s definition lies on every walk
  that `v`'s does, and earlier in a shared segment. The row of `X` is listed by `cfg::rpo`, so
  its block is reachable, which rules out the cyclic cases.
-/

namespace BeamcProofs.Opt.Preserve

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Ssa
open BeamcProofs.Opt.FullPassSound.Gvn (DefinesAt EntryOrigin verifierBlockDefinitions
  verifierDestinations segmentCount sideExitCount SegmentSuccessor SegmentEdgesFit)

/-! ### Segment numbering -/

theorem segEdge_sum_eq (l : List ssa.SsaInstr) : (l.map segEdgeCount).sum = sideExitCount l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    cases h : edgeOf x <;>
      simp [segEdgeCount, sideExitCount, List.filter_cons, h, ih] at ih ⊢ <;> omega

theorem segOffset_eq (l : List ssa.SsaInstr) (k : Nat) : segOffset l k = sideExitCount (l.take k) :=
  segEdge_sum_eq _

theorem blockBase_eq (f : ssa.SsaFunction) (b : Nat) :
    blockBase f b = segmentCount (f.blocks.val.take b) := by
  unfold blockBase segmentCount
  congr 1
  apply List.map_congr_left
  intro blk _
  simp [blockSegCount, segOffset_eq, List.take_of_length_le (le_refl _)]

theorem segOffset_le (l : List ssa.SsaInstr) (k : Nat) : segOffset l k ≤ k := by
  rw [segOffset_eq]
  have h1 : sideExitCount (l.take k) ≤ (l.take k).length := List.length_filter_le _ _
  have h2 := List.length_take_le k l
  omega

theorem blockBase_le_rows (f : ssa.SsaFunction) :
    ∀ b, b ≤ f.blocks.val.length →
      blockBase f b ≤ ((f.blocks.val.take b).map fun blk => blk.instrs.val.length + 1).sum
  | 0, _ => by simp [blockBase_zero]
  | b + 1, hb => by
    have hb' : b < f.blocks.val.length := by omega
    rw [blockBase_succ hb', take_succ_sum _ _ hb']
    have ih := blockBase_le_rows f b (by omega)
    have := segOffset_le f.blocks.val[b].instrs.val f.blocks.val[b].instrs.val.length
    unfold blockSegCount
    omega

/-- Every segment of a function within the row budget is a `U32`. -/
theorem node_lt {f : ssa.SsaFunction} (rows : RowsFit f.blocks.val) {b : Nat}
    (hb : b < f.blocks.val.length) {x : Nat}
    (hx : x ≤ segOffset f.blocks.val[b].instrs.val f.blocks.val[b].instrs.val.length) :
    blockBase f b + x < 2 ^ 32 := by
  have h1 := blockBase_le_rows f (b + 1) (by omega)
  rw [blockBase_succ hb] at h1
  unfold blockSegCount at h1
  have h2 : ((f.blocks.val.take (b + 1)).map fun blk => blk.instrs.val.length + 1).sum ≤
      (f.blocks.val.map fun blk => blk.instrs.val.length + 1).sum :=
    ((List.take_sublist _ _).map _).sum_le_sum (fun _ _ => Nat.zero_le _)
  unfold RowsFit at rows
  omega

theorem gvn_segOffset_cons_succ (x : ssa.SsaInstr) (l : List ssa.SsaInstr) (k : Nat) :
    segOffset (x :: l) (k + 1) = segEdgeCount x + segOffset l k := by
  simp [segOffset]

/-- The `k`-th edge-carrying instruction of a block. -/
theorem exists_edge_at : ∀ (l : List ssa.SsaInstr) (s : Nat), s < segOffset l l.length →
    ∃ k, ∃ hk : k < l.length, ∃ t, edgeOf (l[k]'hk) = some t ∧ segOffset l k = s
  | [], s, h => by simp [segOffset] at h
  | x :: l, s, h => by
    rw [List.length_cons, gvn_segOffset_cons_succ] at h
    cases hx : edgeOf x with
    | some t =>
      cases s with
      | zero => exact ⟨0, by simp, t, by simpa using hx, by simp [segOffset]⟩
      | succ s =>
        have h' : s < segOffset l l.length := by simp [segEdgeCount, hx] at h; omega
        obtain ⟨k, hk, t', ht', hks⟩ := exists_edge_at l s h'
        refine ⟨k + 1, by simp; omega, t', by simpa using ht', ?_⟩
        rw [gvn_segOffset_cons_succ, hks]; simp [segEdgeCount, hx]; omega
    | none =>
      have h' : s < segOffset l l.length := by simpa [segEdgeCount, hx] using h
      obtain ⟨k, hk, t', ht', hks⟩ := exists_edge_at l s h'
      refine ⟨k + 1, by simp; omega, t', by simpa using ht', ?_⟩
      rw [gvn_segOffset_cons_succ, hks]; simp [segEdgeCount, hx]

theorem layout_at {α : Type} (l : List α) {i : Nat} (hi : i < l.length) :
    l = l.take i ++ l[i] :: l.drop (i + 1) := by
  simp

/-! ### The optimizer's graph contains the verifier's -/

theorem u32_of_lt {n : Nat} (h : n < 2 ^ 32) : ∃ x : Std.U32, x.val = n :=
  ⟨UScalar.ofNatCore n (by simpa using h), UScalar.ofNatCore_val_eq _⟩

private theorem block_start {f : ssa.SsaFunction} {graph : opt.cfg.SegCfg}
    (built : opt.cfg.build_seg f = ok graph) {t : Nat} (ht : t < f.blocks.val.length) :
    ∃ segment : Std.U32, graph.seg_start.val[t]? = some segment ∧ segment.val = blockBase f t := by
  obtain ⟨segment, at_, v⟩ := FullPassSound.Gvn.production_block_entry_segment built (layout_at _ ht)
  rw [List.length_take_of_le (by omega)] at at_
  exact ⟨segment, at_, by rw [v, blockBase_eq]⟩

private theorem valid_target {f : ssa.SsaFunction} (hn : f.blocks.val.length < 2 ^ 32)
    {t : ssa.BlockId} (ht : t.val < f.blocks.val.length) : t < UScalar.cast .U32 f.blocks.len := by
  rw [UScalar.lt_equiv, cast_len_u32 f.blocks hn]
  exact ht

private theorem instr_segment {f : ssa.SsaFunction} {graph : opt.cfg.SegCfg}
    (built : opt.cfg.build_seg f = ok graph) (rows : RowsFit f.blocks.val)
    {b : Nat} (hb : b < f.blocks.val.length) {k : Nat} (hk : k < f.blocks.val[b].instrs.val.length) :
    ∃ start lo rel : Std.U32, graph.seg_start.val[b]? = some start ∧
      graph.ibase.val[b]? = some lo ∧
      graph.seg.val[lo.val + k]? = some rel ∧
      start.val + rel.val = blockBase f b + segOffset f.blocks.val[b].instrs.val k := by
  have fits : FullPassSound.Gvn.instructionCount (f.blocks.val.take b) < 2 ^ 32 := by
    have h := so_instr_sum_lt rows
    have : FullPassSound.Gvn.instructionCount (f.blocks.val.take b) ≤
        FullPassSound.Gvn.instructionCount f.blocks.val :=
      ((List.take_sublist _ _).map _).sum_le_sum (fun _ _ => Nat.zero_le _)
    exact Nat.lt_of_le_of_lt this h
  obtain ⟨start, lo, rel, startAt, loAt, relAt, sv, rv⟩ :=
    FullPassSound.Gvn.production_instruction_segment_read built (layout_at _ hb) hk fits
  rw [List.length_take_of_le (by omega)] at startAt loAt
  exact ⟨start, lo, rel, startAt, loAt, relAt, by rw [sv, rv, blockBase_eq, segOffset_eq]⟩

/-- Every verifier segment edge is an edge of the optimizer's segment graph. -/
theorem verifier_edge_successor {f : ssa.SsaFunction} {graph : opt.cfg.SegCfg}
    {G : ssa.verify.SegGraph} (built : opt.cfg.build_seg f = ok graph)
    (run : ssa.verify.build_segments f = ok G) (rows : RowsFit f.blocks.val)
    (hn : f.blocks.val.length < 2 ^ 32) {a b : Nat} (he : SegmentEdge G a b) :
    ∃ a' b' : Std.U32, a'.val = a ∧ b'.val = b ∧ SegmentSuccessor f graph a' b' := by
  obtain ⟨b0, hb0, cases⟩ := segment_edge_cases run rows he
  have blocks := layout_at f.blocks.val hb0
  rcases cases with ⟨s, hs, rfl, rfl⟩ | ⟨k, hk, t, het, ht, rfl, rfl⟩ | ⟨t, ht, htn, rfl, rfl⟩
  · obtain ⟨k, hk, t, het, rfl⟩ := exists_edge_at _ s hs
    obtain ⟨start, lo, rel, startAt, loAt, relAt, sv⟩ := instr_segment built rows hb0 hk
    have hnl := node_lt rows hb0 (show segOffset f.blocks.val[b0].instrs.val k + 1 ≤
      segOffset f.blocks.val[b0].instrs.val f.blocks.val[b0].instrs.val.length by omega)
    obtain ⟨nxt, nv⟩ := u32_of_lt (n := blockBase f b0 + segOffset f.blocks.val[b0].instrs.val k + 1)
      (by omega)
    obtain ⟨tag, tv⟩ := u32_of_lt (n := start.val + rel.val) (by rw [sv]; omega)
    refine ⟨tag, nxt, by rw [tv, sv], nv, ?_⟩
    refine FullPassSound.Gvn.source_success_segment_edge blocks (layout_at _ hk) het ?_
      (by rw [List.length_take_of_le (by omega)]; exact startAt)
      (by rw [List.length_take_of_le (by omega)]; exact loAt)
      (by rw [List.length_take_of_le (by omega)]; exact relAt) tv (by rw [nv, tv, sv])
    rw [tv, sv, blockBase_eq, segOffset_eq]
  · obtain ⟨start, lo, rel, startAt, loAt, relAt, sv⟩ := instr_segment built rows hb0 hk
    obtain ⟨tag, tv⟩ := u32_of_lt (n := start.val + rel.val)
      (by rw [sv]; exact node_lt rows hb0 (segOffset_mono (Nat.le_of_lt hk)))
    obtain ⟨seg, segAt, segv⟩ := block_start built ht
    refine ⟨tag, seg, by rw [tv, sv], segv, ?_⟩
    refine FullPassSound.Gvn.source_failure_segment_edge blocks (layout_at _ hk) het ?_
      (valid_target hn ht) segAt
    rw [tv, sv, blockBase_eq, segOffset_eq]
  · obtain ⟨src, srcv⟩ := u32_of_lt (n := blockBase f b0 +
      segOffset f.blocks.val[b0].instrs.val f.blocks.val[b0].instrs.val.length)
      (node_lt rows hb0 (le_refl _))
    obtain ⟨seg, segAt, sv⟩ := block_start built htn
    refine ⟨src, seg, srcv, sv, ?_⟩
    refine FullPassSound.Gvn.source_terminator_segment_edge blocks ?_ ht (valid_target hn htn) segAt
    rw [srcv, blockBase_eq, segOffset_eq, List.take_of_length_le (le_refl _)]

theorem zero_mem_walk {G : ssa.verify.SegGraph} {n : Nat} {path : List Nat}
    (hw : SegmentWalk G n path) : 0 ∈ path := by
  induction hw with
  | entry => simp
  | next _ _ ih => exact List.mem_cons_of_mem _ ih

/-- A positive production dominance test is path dominance in the verifier's graph. -/
theorem pathDom_of_dominates {f : ssa.SsaFunction} {graph : opt.cfg.SegCfg}
    {G : ssa.verify.SegGraph} (built : opt.cfg.build_seg f = ok graph)
    (fits : SegmentEdgesFit f graph)
    (run : ssa.verify.build_segments f = ok G) (rows : RowsFit f.blocks.val)
    (hn : f.blocks.val.length < 2 ^ 32) {d u : Std.U32}
    (checked : graph.dominates (UScalar.cast .Usize d) (UScalar.cast .Usize u) = ok true) :
    PathDom G d.val u.val := by
  have hsegFit : FullPassSound.Gvn.instructionCount f.blocks.val < 2 ^ 32 := by
    have hle : ∀ l : List ssa.SsaBlock,
        FullPassSound.Gvn.instructionCount l ≤ (l.map fun blk => blk.instrs.val.length + 1).sum := by
      intro l; induction l with
      | nil => simp [FullPassSound.Gvn.instructionCount]
      | cons _ _ ih => simp [FullPassSound.Gvn.instructionCount] at ih ⊢; omega
    exact lt_of_le_of_lt (hle f.blocks.val) rows
  rcases FullPassSound.Gvn.production_checked_source_dominates_bounded built hsegFit fits checked with
    zero | avoid
  · subst zero
    intro path hw
    simpa using zero_mem_walk hw
  · intro path hw
    by_contra hd
    -- a walk avoiding `d` is a production path avoiding `d`
    have lift : ∀ n p, SegmentWalk G n p → d.val ∉ p →
        ∃ n' : Std.U32, n'.val = n ∧ Relation.ReflTransGen
          (fun source target => SegmentSuccessor f graph source target ∧ target ≠ d) 0#u32 n' := by
      intro n p hw' hd'
      induction hw' with
      | entry => exact ⟨0#u32, rfl, .refl⟩
      | @next src p dst hp he ih =>
        obtain ⟨src', srcv, reach⟩ := ih (fun h => hd' (List.mem_cons_of_mem _ h))
        obtain ⟨a', b', av, bv, succ⟩ := verifier_edge_successor built run rows hn he
        have : a' = src' := UScalar.eq_of_val_eq (av.trans srcv.symm)
        subst this
        refine ⟨b', bv, reach.tail ⟨succ, fun e => hd' ?_⟩⟩
        rw [← e, bv]; exact List.mem_cons_self
    obtain ⟨n', nv, reach⟩ := lift _ _ hw hd
    have : n' = u := UScalar.eq_of_val_eq nv
    subst this
    exact avoid reach

/-! ### Reachability of the scanned rows -/

private theorem pair_sublist {α : Type} {a b : α} :
    ∀ {l : List α}, [a, b].Sublist l → ∃ i j : Nat, i < j ∧ l[i]? = some a ∧ l[j]? = some b
  | [], h => by simp at h
  | y :: l, h => by
    rcases List.sublist_cons_iff.mp h with h' | ⟨r, hr, h'⟩
    · obtain ⟨i, j, hij, hi, hj⟩ := pair_sublist h'
      exact ⟨i + 1, j + 1, by omega, by simpa using hi, by simpa using hj⟩
    · cases hr
      obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp (List.singleton_sublist.mp h')
      exact ⟨0, j + 1, by omega, rfl, by simpa using hj⟩

/-- Every block listed by `cfg::rpo` is reachable in the block graph. -/
theorem rpo_reaches {f : ssa.SsaFunction} {order : alloc.vec.Vec Std.U32}
    {succs : alloc.vec.Vec (alloc.vec.Vec Std.U32)}
    (rpo : opt.cfg.rpo f = ok order) (built : opt.cfg.all_succs f = ok succs) :
    ∀ x ∈ order.val, Extracted.Reaches succs x.val := by
  obtain ⟨root, discovered⟩ := FullPassSound.Gvn.production_block_rpo_discovery rpo built
  have nodup := FullPassSound.Gvn.production_block_rpo_nodup rpo
  have len := FullPassSound.Gvn.production_block_rpo_length rpo built
  have byIndex : ∀ (k : Nat) (x : Std.U32), order.val[k]? = some x → Extracted.Reaches succs x.val := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro x hx
      by_cases zero : x = 0#u32
      · subst zero
        have : 0 < order.val.length := by
          have := (List.getElem?_eq_some_iff.mp hx).1; omega
        exact .entry (by omega)
      · obtain ⟨pred, ⟨row, rowAt, member⟩, sub⟩ := discovered x (List.mem_of_getElem? hx) zero
        obtain ⟨i, j, hij, hi, hj⟩ := pair_sublist sub
        have hjk : j = k := by
          obtain ⟨hj1, hj2⟩ := List.getElem?_eq_some_iff.mp hj
          obtain ⟨hk1, hk2⟩ := List.getElem?_eq_some_iff.mp hx
          exact (List.Nodup.getElem_inj_iff nodup).mp (hj2.trans hk2.symm)
        subst hjk
        exact .next (by simpa only [deref_val] using rowAt) member (ih i hij pred hi)
  intro x hx
  obtain ⟨k, hk⟩ := List.getElem?_of_mem hx
  exact byIndex k x hk

/-- The start of every block listed by `cfg::rpo` is reachable in the verifier's graph. -/
theorem rpo_reachable {f : ssa.SsaFunction} {order : alloc.vec.Vec Std.U32}
    {G : ssa.verify.SegGraph} (rpo : opt.cfg.rpo f = ok order)
    (run : ssa.verify.build_segments f = ok G) (rows : RowsFit f.blocks.val)
    (hn : f.blocks.val.length < 2 ^ 32) :
    ∀ x ∈ order.val, Reachable G (blockBase f x.val) := by
  have rpo' := rpo
  simp only [opt.cfg.rpo, alloc.vec.Vec.deref_mut, lift, bind_ok, bind_eq_ok] at rpo'
  obtain ⟨succs, graphRun, _⟩ := rpo'
  intro x hx
  have reach := rpo_reaches rpo graphRun x hx
  have hlt := reaches_lt_of graphRun hn reach
  have specG := build_segments_sound (so_instr_sum_lt rows) run
  simpa using walk_of_reaches (identRel graphRun hn) graphRun hn specG reach x.val ⟨rfl, hlt⟩ 0
    (Nat.zero_le _)

/-! ### One alias row -/

theorem instr_side_exit_eq (ins : ssa.SsaInstr) : opt.ir.instr_side_exit ins = ok (edgeOf ins) := by
  cases ins <;> rfl

theorem definedAt_of_definesAt {f : ssa.SsaFunction} {r c : Nat} {v : ssa.ValId}
    (h : DefinesAt f r c v) : DefinedAt f v.val (.instr r c) := by
  obtain ⟨blk, ins, hb, hi, hv⟩ := h
  obtain ⟨hb', eb⟩ := List.getElem?_eq_some_iff.mp hb
  subst eb
  obtain ⟨hi', ei⟩ := List.getElem?_eq_some_iff.mp hi
  subst ei
  exact ⟨hb', hi', v, hv, rfl⟩

/-- The table row of a value defined by an instruction: its site. -/
theorem defined_row {f : ssa.SsaFunction} (rows : RowsFit f.blocks.val) {G : ssa.verify.SegGraph}
    {defs : ssa.verify.Defs} (run : ssa.verify.build_segments f = ok G)
    (hcol : ssa.verify.collect_defs f G = ok (some defs)) {w : ssa.ValId} {r c : Nat}
    (hd : DefinedAt f w.val (.instr r c)) :
    ∃ (hv : w.val < defs.node.val.length) (hp : w.val < defs.pos.val.length),
      SsaDefSite f G w.val defs.node.val[w.val] defs.pos.val[w.val] := by
  have fits : FullPassSound.Gvn.instructionCount f.blocks.val < 2 ^ 32 := so_instr_sum_lt rows
  obtain ⟨distinct, inRange⟩ := FullPassSound.Gvn.collect_defs_layout
    (FullPassSound.Gvn.verifier_definition_nodes_fit run fits) hcol
  obtain ⟨defs', hcol', complete⟩ := collect_defs_complete
    (FullPassSound.Gvn.verifier_definition_nodes_fit run fits) (collect_defs_segments run rows)
    distinct inRange
  cases Option.some.inj (Result.ok_injective (hcol.symm.trans hcol'))
  obtain ⟨_, x, hx, xv⟩ := definedAt_block hd
  have hxw : x = w := valId_ext xv
  subst hxw
  obtain ⟨node, nodeAt, nodeNe⟩ := complete x (List.mem_flatMap.mpr ⟨_, List.getElem_mem _, hx⟩)
  have sound := collect_defs_sound f G defs hcol
  have hv : x.val < defs.node.val.length := (List.getElem?_eq_some_iff.mp nodeAt).1
  have hp : x.val < defs.pos.val.length := by rw [← sound.1]; exact hv
  refine ⟨hv, hp, ?_⟩
  have e := (List.getElem?_eq_some_iff.mp nodeAt).2
  exact sound.2 x.val _ _ (List.getElem?_eq_getElem hv) (List.getElem?_eq_getElem hp)
    (by rw [e]; exact nodeNe)

/-- **Representative dominance.** An alias row `v ↦ w` with its evidence, where `v` is defined
by instruction `c` of a reachable block `r`: wherever `v` precedes a use, so does `w`. -/
theorem evidence_precedes {f : ssa.SsaFunction} (h : VerifiedFacts f) (rows : RowsFit f.blocks.val)
    {graph : opt.cfg.SegCfg} (built : opt.cfg.build_seg f = ok graph)
    (fits : SegmentEdgesFit f graph) {G : ssa.verify.SegGraph} {defs : ssa.verify.Defs}
    (run : ssa.verify.build_segments f = ok G) (hcol : ssa.verify.collect_defs f G = ok (some defs))
    {v w : ssa.ValId} {r c : Nat} (hd : DefinesAt f r c v) (hev : AliasEvidence f graph v w r c)
    (reach : Reachable G (blockBase f r)) {node : Std.U32} {pos : Std.I64}
    (hv : Precedes f G defs v node pos) : Precedes f G defs w node pos := by
  have spec := build_segments_sound (so_instr_sum_lt rows) run
  have hn := h.blocks
  have fitsI : FullPassSound.Gvn.instructionCount f.blocks.val < 2 ^ 32 := so_instr_sum_lt rows
  obtain ⟨distinct, _⟩ := FullPassSound.Gvn.collect_defs_layout
    (FullPassSound.Gvn.verifier_definition_nodes_fit run fitsI) hcol
  -- the definition of `v`
  obtain ⟨hvn, hvp, siteV, walksV, posV⟩ := hv
  obtain ⟨lv, dlv, slv⟩ := site_loc siteV
  cases definedAt_unique distinct dlv (definedAt_of_definesAt hd)
  obtain ⟨hr, hc, nodeV, posVv⟩ := site_instr_vals spec rows slv
  -- the evidence
  obtain ⟨e, rfl, origin, _, rU, cU, hrU, hcU, avail⟩ := hev
  have hiF : ∀ blk ∈ f.blocks.val, blk.instrs.val.length < 2 ^ 32 := by
    intro blk hblk
    obtain ⟨b, hb, rfl⟩ := List.getElem_of_mem hblk
    exact rows_instr_lt rows hb
  have dw := definedAt_of_definesAt (entry_defines origin hn hiF)
  obtain ⟨hwn, hwp, siteW⟩ := defined_row rows run hcol dw
  obtain ⟨lw, dlw, slw⟩ := site_loc siteW
  cases definedAt_unique distinct dlw dw
  obtain ⟨heb, hei, nodeW, posWv⟩ := site_instr_vals spec rows slw
  -- the availability test, in segment numbers
  obtain ⟨blockE, insE, failure, tag, dseg, useg, useAt, blockAt, insAt, failAt,
    instrSegAt, dsegAt, cases⟩ :=
    FullPassSound.Gvn.production_instruction_availability avail
  have blockE_eq : blockE = f.blocks.val[e.block.val] := by
    have := vec_lookup blockAt
    rw [cast_usize, List.getElem?_eq_getElem heb] at this
    exact (Option.some.inj this).symm
  subst blockE_eq
  have insE_eq : insE = f.blocks.val[e.block.val].instrs.val[e.idx.val] := by
    have := vec_lookup insAt
    rw [cast_usize, List.getElem?_eq_getElem hei] at this
    exact (Option.some.inj this).symm
  subst insE_eq
  have failEq : failure = edgeOf f.blocks.val[e.block.val].instrs.val[e.idx.val] :=
    Result.ok_injective (failAt.symm.trans (instr_side_exit_eq _))
  subst failEq
  obtain ⟨start, lo, rel, startAt, loAt, relAt, tagv⟩ := instr_segment built rows heb hei
  simp only [opt.cfg.SegCfg.instr_seg, lift, bind_ok, bind_eq_ok] at instrSegAt
  obtain ⟨start', startRead, base, baseAt, offset, offsetAt, rel', relRead, absAt⟩ := instrSegAt
  have startEq : start' = start := by
    have := vec_lookup startRead
    rw [cast_usize] at this
    exact Option.some.inj (this.symm.trans startAt)
  subst startEq
  have baseEq : base = lo := by
    have := vec_lookup baseAt
    rw [cast_usize] at this
    exact Option.some.inj (this.symm.trans loAt)
  subst baseEq
  have offv := add_u32_val offsetAt
  have relEq : rel' = rel := by
    have := vec_lookup relRead
    rw [cast_usize, offv] at this
    exact Option.some.inj (this.symm.trans relAt)
  subst relEq
  have tagv : tag.val = blockBase f e.block.val + segOffset f.blocks.val[e.block.val].instrs.val e.idx.val := by
    rw [add_u32_val absAt, tagv]
  have dsegv : dseg.val = (defs.node.val[e.val.val]'hwn).val := by
    rw [nodeW]
    cases hedge : edgeOf f.blocks.val[e.block.val].instrs.val[e.idx.val] with
    | none =>
      simp only [hedge, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at dsegAt
      cases Result.ok_injective dsegAt
      simp [segEdgeCount, hedge, tagv]
    | some t =>
      simp only [hedge, Option.isSome_some, ↓reduceIte] at dsegAt
      rw [add_u32_val dsegAt]
      simp [segEdgeCount, hedge, tagv]
  -- the use point of `v`'s instruction
  have hrlt : r < 2 ^ 32 := by omega
  have hclt : c < 2 ^ 32 := by have := rows_instr_lt rows hr; omega
  have rUv : (UScalar.cast .U32 rU).val = r := by rw [cast_u32_val (by omega)]; exact hrU
  have cUv : (UScalar.cast .U32 cU).val = c := by rw [cast_u32_val (by omega)]; exact hcU
  have usegv : useg.val = blockBase f r + segOffset f.blocks.val[r].instrs.val c := by
    have offsetsFit : FullPassSound.Gvn.instructionCount (f.blocks.val.take r) +
        f.blocks.val[r].instrs.val.length < 2 ^ 32 := by
      have h1 : FullPassSound.Gvn.instructionCount (f.blocks.val.take (r + 1)) ≤
          FullPassSound.Gvn.instructionCount f.blocks.val :=
        ((List.take_sublist _ _).map _).sum_le_sum (fun _ _ => Nat.zero_le _)
      unfold FullPassSound.Gvn.instructionCount at h1 fitsI ⊢
      rw [take_succ_sum _ _ hr] at h1
      omega
    have point := FullPassSound.Gvn.production_point_segment built (layout_at _ hr)
      (by rw [rUv, List.length_take_of_le (by omega)]) (by rw [cUv]; exact hc) offsetsFit useAt
    rw [cUv] at point
    rw [FullPassSound.Gvn.segmentNumbers_get hc] at point
    rw [← Option.some.inj point, blockBase_eq, segOffset_eq]
  -- graph facts
  set P := blockBase f r + segOffset f.blocks.val[r].instrs.val c with hP
  have reachP : Reachable G P :=
    reach_intra spec hr reach _ (segOffset_mono (by omega))
  have domPV : PathDom G P (defs.node.val[v.val]'hvn).val := by
    rw [nodeV]
    cases hx : edgeOf f.blocks.val[r].instrs.val[c] with
    | none => simpa [segEdgeCount, hx] using PathDom.refl G P
    | some t =>
      have hstep : segOffset f.blocks.val[r].instrs.val (c + 1) =
          segOffset f.blocks.val[r].instrs.val c + 1 := by
        rw [segOffset_succ hc]; simp [segEdgeCount, hx]
      have hlt : segOffset f.blocks.val[r].instrs.val c <
          segOffset f.blocks.val[r].instrs.val f.blocks.val[r].instrs.val.length := by
        have := segOffset_mono (instrs := f.blocks.val[r].instrs.val)
          (show c + 1 ≤ f.blocks.val[r].instrs.val.length by omega)
        omega
      have inM := (seg_edge_facts run rows).intoMid r hr _ hlt
      simpa [segEdgeCount, hx] using PathDom.pred_self (by omega) inM
  have domWP : PathDom G (defs.node.val[e.val.val]'hwn).val P := by
    rw [← dsegv, ← usegv]
    rcases cases with ⟨same, _, _⟩ | ⟨_, dom⟩
    · rw [same]; exact PathDom.refl G _
    · exact pathDom_of_dominates built fits run rows hn dom
  have domVnode : PathDom G (defs.node.val[v.val]'hvn).val node.val := walksV
  refine ⟨hwn, hwp, siteW, domWP.trans (domPV.trans domVnode), fun same => ?_⟩
  -- the definition of `w` is in the use's segment
  have nodeEq : (defs.node.val[e.val.val]'hwn).val = node.val := by rw [same]
  rcases cases with ⟨segSame, blockSame, order⟩ | ⟨segNe, _⟩
  · have dwP : (defs.node.val[e.val.val]'hwn).val = P := by rw [← dsegv, segSame, usegv]
    cases hx : edgeOf f.blocks.val[r].instrs.val[c] with
    | none =>
      have dvP : (defs.node.val[v.val]'hvn).val = P := by
        rw [nodeV]; simp [segEdgeCount, hx]
      have vSame : defs.node.val[v.val]'hvn = node := UScalar.eq_of_val_eq (by rw [dvP, ← dwP, nodeEq])
      have hpv := posV vSame
      rw [posVv] at hpv
      simp only [hx, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hpv
      rw [posWv]
      cases hy : edgeOf f.blocks.val[e.block.val].instrs.val[e.idx.val] with
      | some t => simp; omega
      | none =>
        simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
        rcases order with side | earlier
        · simp [hy] at side
        · have : e.idx.val < c := by
            have := UScalar.lt_equiv e.idx (UScalar.cast .U32 cU)
            rw [← cUv]; exact this.mp earlier
          omega
    | some t =>
      exfalso
      have dvP : (defs.node.val[v.val]'hvn).val = P + 1 := by
        rw [nodeV]; simp [segEdgeCount, hx]
      have back : PathDom G (P + 1) P := by
        rw [← dvP, dwP.symm.trans nodeEq]; exact domVnode
      exact PathDom.antisymm (by omega) back (dvP ▸ domPV) reachP
  · exfalso
    have reachW : Reachable G (defs.node.val[e.val.val]'hwn).val := by
      obtain ⟨path, hw⟩ := reachP
      obtain ⟨r', _, hr'⟩ := walk_suffix hw (domWP path hw)
      exact ⟨r', hr'⟩
    have dWV : PathDom G (defs.node.val[e.val.val]'hwn).val (defs.node.val[v.val]'hvn).val :=
      domWP.trans domPV
    have dVW : PathDom G (defs.node.val[v.val]'hvn).val (defs.node.val[e.val.val]'hwn).val := by
      rw [nodeEq]; exact domVnode
    by_cases same' : (defs.node.val[v.val]'hvn).val = (defs.node.val[e.val.val]'hwn).val
    · -- then `v` is defined right after `X`, and that segment dominates `P`
      have wNeP : (defs.node.val[e.val.val]'hwn).val ≠ P := by
        intro eq
        apply segNe
        apply UScalar.eq_of_val_eq
        rw [dsegv, eq, usegv]
      cases hx : edgeOf f.blocks.val[r].instrs.val[c] with
      | none =>
        apply wNeP
        rw [← same', nodeV]; simp [segEdgeCount, hx]
      | some t =>
        have dvP : (defs.node.val[v.val]'hvn).val = P + 1 := by
          rw [nodeV]; simp [segEdgeCount, hx]
        have back : PathDom G (P + 1) P := by rw [← dvP, same']; exact domWP
        exact PathDom.antisymm (by omega) back (dvP ▸ domPV) reachP
    · exact PathDom.antisymm same' dVW dWV reachW

end BeamcProofs.Opt.Preserve
