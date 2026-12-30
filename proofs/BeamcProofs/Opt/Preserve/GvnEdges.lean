import BeamcProofs.Opt.Preserve.Facts
import BeamcProofs.Opt.Preserve.PruneUses
import BeamcProofs.Opt.FullPassSound.Gvn.Successors
/-
  The optimizer's segment edge buffer fits `u32` (`SegmentEdgesFit`).

  `opt::cfg::build_seg` fills one deduplicated successor row per segment: a split row holds the
  success continuation and, for an in-range target, the failure block's segment; a terminator
  row holds the segments of the in-range terminator targets. A duplicate-free row is no longer
  than its candidate list, so the buffer is no longer than the verifier's edge list
  (`slistCount`), which `build_segments` keeps below `2 ^ 32`.
-/

namespace BeamcProofs.Opt.Preserve

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Ssa
open BeamcProofs.Opt.FullPassSound.Gvn (SegmentEdgesFit succRowRecords succSplitDestination succFailureRows
  succTerminatorRow succFunctionRows succTargetSegment production_function_successors production_dedup_new)

/-! ### Counting duplicate-free rows -/

theorem nodup_len_le {α : Type} [DecidableEq α] {l S : List α} (nd : l.Nodup)
    (sub : ∀ x ∈ l, x ∈ S) : l.length ≤ S.length :=
  (List.subperm_of_subset nd sub).length_le

/-- The solution of a predicate with at most one, as a list. -/
noncomputable def oneOf {α : Type} (P : α → Prop) : List α := by
  classical exact if h : ∃ x, P x then [h.choose] else []

theorem mem_oneOf {α : Type} {P : α → Prop} (uniq : ∀ x y, P x → P y → x = y) {x : α}
    (hx : P x) : x ∈ oneOf P := by
  classical
  unfold oneOf
  rw [dif_pos ⟨x, hx⟩]
  exact List.mem_singleton.mpr (uniq _ _ hx (⟨x, hx⟩ : ∃ x, P x).choose_spec)

theorem oneOf_len {α : Type} (P : α → Prop) : (oneOf P).length ≤ 1 := by
  classical
  unfold oneOf
  split <;> simp

theorem oneOf_empty {α : Type} {P : α → Prop} (h : ¬ ∃ x, P x) : oneOf P = [] := by
  classical
  unfold oneOf
  rw [dif_neg h]

theorem forall₂_split {α β : Type} {R : α → β → Prop} :
    ∀ {l : List α} (a b : List β), List.Forall₂ R l (a ++ b) →
      ∃ l1 l2, l = l1 ++ l2 ∧ List.Forall₂ R l1 a ∧ List.Forall₂ R l2 b
  | l, [], b, h => ⟨[], l, rfl, .nil, h⟩
  | _, x :: a, b, h => by
    cases h with
    | cons hr ht =>
      obtain ⟨l1, l2, rfl, h1, h2⟩ := forall₂_split a b ht
      exact ⟨_ :: l1, l2, rfl, .cons hr h1, h2⟩

/-! ### One row -/

/-- A split row: the continuation, and the failure target's segment when it is in range. -/
theorem split_row_le {starts offsets tags : alloc.vec.Vec Std.U32} {blocks : Std.U32}
    {r pc : Nat} {t : ssa.BlockId} {row : List Std.U32}
    (rec : succRowRecords row (succSplitDestination starts offsets tags blocks r pc t)) :
    row.length ≤ edgeCost blocks.val t := by
  have uP : ∀ x y : Std.U32,
      (∃ base source, offsets.val[r]? = some base ∧ tags.val[base.val + pc]? = some source ∧
        x.val = source.val + 1) →
      (∃ base source, offsets.val[r]? = some base ∧ tags.val[base.val + pc]? = some source ∧
        y.val = source.val + 1) → x = y := by
    rintro x y ⟨b1, s1, hb1, hs1, e1⟩ ⟨b2, s2, hb2, hs2, e2⟩
    rw [hb1] at hb2
    cases Option.some.inj hb2
    rw [hs1] at hs2
    cases Option.some.inj hs2
    exact UScalar.eq_of_val_eq (e1.trans e2.symm)
  have uQ : ∀ x y : Std.U32, succTargetSegment starts.slice blocks t x →
      succTargetSegment starts.slice blocks t y → x = y := by
    rintro x y ⟨_, h1⟩ ⟨_, h2⟩
    exact Option.some.inj (h1.symm.trans h2)
  have sub : ∀ x ∈ row, x ∈ oneOf (fun x : Std.U32 => ∃ base source, offsets.val[r]? = some base ∧
      tags.val[base.val + pc]? = some source ∧ x.val = source.val + 1) ++
      oneOf (succTargetSegment starts.slice blocks t) := by
    intro x hx
    have hx' := (rec.2 x).mp hx
    unfold succSplitDestination at hx'
    rcases hx' with hp | hq
    · exact List.mem_append_left _ (mem_oneOf uP hp)
    · exact List.mem_append_right _ (mem_oneOf uQ hq)
  have hle := nodup_len_le rec.1 sub
  rw [List.length_append] at hle
  have h1 := oneOf_len (fun x : Std.U32 => ∃ base source, offsets.val[r]? = some base ∧
      tags.val[base.val + pc]? = some source ∧ x.val = source.val + 1)
  unfold edgeCost
  split
  · have := oneOf_len (succTargetSegment starts.slice blocks t)
    omega
  · rename_i hlt
    rw [oneOf_empty (P := succTargetSegment starts.slice blocks t)
      (fun ⟨_, hx⟩ => hlt (show t.val < blocks.val from hx.1))] at hle
    simp only [List.length_nil] at hle
    omega

theorem filterMap_term_le (starts : Slice Std.U32) (blocks : Std.U32) :
    ∀ l : List ssa.BlockId,
      (l.filterMap (fun t => if t.val < blocks.val then starts.val[t.val]? else none)).length ≤
        (l.map (termCost blocks.val)).sum
  | [] => by simp
  | t :: l => by
    have ih := filterMap_term_le starts blocks l
    by_cases ht : t.val < blocks.val
    · cases hs : starts.val[t.val]? <;> simp [List.filterMap_cons, ht, hs, termCost] <;> omega
    · simp [List.filterMap_cons, ht, termCost]
      omega

/-- A terminator row: the segments of the in-range targets. -/
theorem term_row_le {starts : Slice Std.U32} {blocks : Std.U32} {term : ssa.SsaTerm}
    {row : List Std.U32} (rec : succRowRecords row (succTerminatorRow starts blocks term)) :
    row.length ≤ ((termTargets term).map (termCost blocks.val)).sum := by
  refine Nat.le_trans (nodup_len_le rec.1 (fun x hx => ?_)) (filterMap_term_le starts blocks _)
  obtain ⟨t, ht, hlt, hs⟩ := (rec.2 x).mp hx
  have hlt' : t.val < blocks.val := hlt
  exact List.mem_filterMap.mpr ⟨t, ht, by simp [hlt', hs]⟩

/-! ### All rows -/

theorem failure_rows_le {starts offsets tags : alloc.vec.Vec Std.U32} {blocks : Std.U32} {r : Nat} :
    ∀ (instrs : List ssa.SsaInstr) (pc : Nat) (rows : List (List Std.U32)),
      List.Forall₂ succRowRecords rows (succFailureRows starts offsets tags blocks r pc instrs) →
      rows.flatten.length ≤ ((instrs.filterMap edgeOf).map (edgeCost blocks.val)).sum
  | [], _, rows, h => by
    simp only [succFailureRows] at h
    cases h
    simp
  | i :: instrs, pc, rows, h => by
    have ih := failure_rows_le (starts := starts) (offsets := offsets) (tags := tags)
      (blocks := blocks) (r := r) instrs (pc + 1)
    simp only [succFailureRows] at h
    cases he : edgeOf i with
    | none =>
      rw [he] at h
      simpa [List.filterMap_cons, he] using ih rows h
    | some t =>
      rw [he] at h
      cases h with
      | cons hr ht =>
        have := split_row_le hr
        have := ih _ ht
        simp only [List.flatten_cons, List.length_append, List.filterMap_cons, he, List.map_cons,
          List.sum_cons]
        omega

theorem function_rows_le {starts offsets tags : alloc.vec.Vec Std.U32} {blocks : Std.U32} :
    ∀ (blks : List ssa.SsaBlock) (r : Nat) (rows : List (List Std.U32)),
      List.Forall₂ succRowRecords rows (succFunctionRows starts offsets tags blocks r blks) →
      rows.flatten.length ≤ (blks.map (blockCount blocks.val)).sum
  | [], _, rows, h => by
    simp only [succFunctionRows] at h
    cases h
    simp
  | blk :: blks, r, rows, h => by
    simp only [succFunctionRows] at h
    obtain ⟨l1, l2, rfl, h1, h2⟩ := forall₂_split _ _ h
    cases h2 with
    | cons hr ht =>
      have a := failure_rows_le blk.instrs.val 0 l1 h1
      have b := term_row_le hr
      have c := function_rows_le (starts := starts) (offsets := offsets) (tags := tags)
        (blocks := blocks) blks (r + 1) _ ht
      simp only [List.flatten_append, List.flatten_cons, List.length_append, List.map_cons,
        List.sum_cons, blockCount]
      omega

/-- **The optimizer's segment edge buffer fits `u32`** on any function with the verifier's facts
and the row budget. -/
theorem segment_edges_fit {f : ssa.SsaFunction} (h : VerifiedFacts f) (rows : RowsFit f.blocks.val)
    (graph : opt.cfg.SegCfg) : SegmentEdgesFit f graph := by
  intro capacity dedup starts edges _ fresh run
  obtain ⟨G, _, runF, _⟩ := h.dom
  have hsl : slistCount f.blocks.val < 2 ^ 32 := by
    rw [← build_segments_slist_count runF]; exact build_segments_slist_lt runF
  obtain ⟨completed, contents, _, records⟩ := production_function_successors (production_dedup_new fresh) run
  have hbv : (UScalar.cast .U32 f.blocks.len : Std.U32).val = f.blocks.val.length := by
    have := h.blocks
    simp [UScalar.cast_val_eq]
    omega
  have bound := function_rows_le _ _ _ records
  rw [hbv] at bound
  have hlen : edges.val.length = completed.flatten.length := by
    rw [contents]
    simp [alloc.vec.Vec.new, alloc.vec.Vec.val, alloc.vec.Vec.from, Slice.from_val]
  have hdrop : f.blocks.val.drop (0#usize : Std.Usize).val = f.blocks.val := by simp
  rw [hdrop] at bound
  rw [slistCount_eq] at hsl
  omega

end BeamcProofs.Opt.Preserve
