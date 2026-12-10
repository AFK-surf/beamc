import BeamcProofs.Opt.Preserve.EmitShape
import BeamcProofs.Opt.Preserve.MergeWalks
/-
  Emitting instructions: walks of the output lift to walks of the input.

  Source position `i` of block `b` lies in input segment `blockBase f b + segOffset l i` and in
  output segment `blockBase g b + eOff b i`, `eOff` counting the edges kept by the expansions
  before `i` (`EmPre`). Fresh definitions carry no edge, so they stay in their source segment; a
  replacement that drops its source's edge merges the two input segments around it, and the
  merged pieces are linked by that edge's fall-through (`EmLink`), the only edge into the later
  piece. Every output edge is the image of an input edge, so `walk_lift` applies.
-/

namespace BeamcProofs.Opt.Preserve

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Ssa

/-- The output segment offset of source position `i` of block `b`. -/
def eOff (ex : Nat → Nat → Expansion) (b i : Nat) : Nat :=
  edgeTotal (emitList (fun j => (ex b j).out) i)

/-- Input segment `x` is a piece of output segment `n'`. -/
def EmPre (f g : ssa.SsaFunction) (ex : Nat → Nat → Expansion) (n' x : Nat) : Prop :=
  ∃ b, ∃ hb : b < f.blocks.val.length, ∃ i, i ≤ f.blocks.val[b].instrs.val.length ∧
    x = blockBase f b + segOffset f.blocks.val[b].instrs.val i ∧
    n' = blockBase g b + eOff ex b i

/-- The fall-through of an edge-carrying source instruction whose expansion keeps no edge. -/
def EmLink (f : ssa.SsaFunction) (ex : Nat → Nat → Expansion) (x y : Nat) : Prop :=
  ∃ b, ∃ hb : b < f.blocks.val.length, ∃ i, ∃ hi : i < f.blocks.val[b].instrs.val.length,
    edgeTotal (ex b i).out = 0 ∧ (edgeOf f.blocks.val[b].instrs.val[i]).isSome ∧
    x = blockBase f b + segOffset f.blocks.val[b].instrs.val i ∧ y = x + 1

theorem eOff_zero (ex : Nat → Nat → Expansion) (b : Nat) : eOff ex b 0 = 0 := by
  simp [eOff, emitList, edgeTotal, segOffset]

theorem eOff_succ (ex : Nat → Nat → Expansion) (b i : Nat) :
    eOff ex b (i + 1) = eOff ex b i + edgeTotal (ex b i).out := by
  unfold eOff; rw [emitList_succ, edgeTotal_append]

theorem eOff_mono (ex : Nat → Nat → Expansion) (b : Nat) {i j : Nat} (h : i ≤ j) :
    eOff ex b i ≤ eOff ex b j := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [eOff_succ]; omega

namespace Emission

variable {f g : ssa.SsaFunction} {ex : Nat → Nat → Expansion} (d : Emission f g ex)
include d

theorem eOff_sub {b : Nat} (hb : b < f.blocks.val.length) {i j : Nat} (hij : i ≤ j)
    (hj : j ≤ f.blocks.val[b].instrs.val.length) :
    eOff ex b j - eOff ex b i ≤
      segOffset f.blocks.val[b].instrs.val j - segOffset f.blocks.val[b].instrs.val i := by
  induction hij with
  | refl => omega
  | @step m hle ih =>
    have hm : m < f.blocks.val[b].instrs.val.length := by omega
    rw [eOff_succ, segOffset_succ hm]
    have := ih (by omega)
    have := d.edgeTotal_out hb hm
    have := eOff_mono ex b hle
    have := segOffset_mono (instrs := f.blocks.val[b].instrs.val) hle
    omega

theorem eOff_congr {b : Nat} (hb : b < f.blocks.val.length) {i j : Nat}
    (hi : i ≤ f.blocks.val[b].instrs.val.length) (hj : j ≤ f.blocks.val[b].instrs.val.length)
    (h : segOffset f.blocks.val[b].instrs.val i = segOffset f.blocks.val[b].instrs.val j) :
    eOff ex b i = eOff ex b j := by
  rcases le_total i j with hij | hij
  · have := d.eOff_sub hb hij hj; have := eOff_mono ex b hij; omega
  · have := d.eOff_sub hb hij hi; have := eOff_mono ex b hij; omega

/-- The output offset at the start of the expansion of `i`. -/
theorem seg_start {b : Nat} (hb : b < f.blocks.val.length) {i : Nat}
    (hi : i ≤ f.blocks.val[b].instrs.val.length) :
    segOffset (g.blocks.val[b]'(d.lenG hb)).instrs.val
      (emitList (fun j => (ex b j).out) i).length = eOff ex b i := by
  rw [d.instrs' hb]
  obtain ⟨rest, hr⟩ := emitList_prefix (fun j => (ex b j).out) _ hi
  rw [hr, segOffset_concat_left _ _ (Nat.le_refl _)]
  rfl

/-- The output offset inside the expansion of `i`. -/
theorem seg_inside {b : Nat} (hb : b < f.blocks.val.length) {i : Nat}
    (hi : i < f.blocks.val[b].instrs.val.length) {r : Nat} (hr : r ≤ ((ex b i).out).length) :
    segOffset (g.blocks.val[b]'(d.lenG hb)).instrs.val
      ((emitList (fun j => (ex b j).out) i).length + r) = eOff ex b i + segOffset (ex b i).out r := by
  rw [d.instrs' hb]
  obtain ⟨rest, hrest⟩ := emitList_split (fun j => (ex b j).out) hi
  rw [hrest, segOffset_concat_left _ _ (by simp; omega), segOffset_concat]
  rfl

theorem seg_end {b : Nat} (hb : b < f.blocks.val.length) :
    segOffset (g.blocks.val[b]'(d.lenG hb)).instrs.val (g.blocks.val[b]'(d.lenG hb)).instrs.val.length =
      eOff ex b f.blocks.val[b].instrs.val.length := by
  rw [d.instrs' hb]; rfl

theorem eOff_le {b : Nat} (hb : b < f.blocks.val.length) {i : Nat}
    (hi : i ≤ f.blocks.val[b].instrs.val.length) :
    eOff ex b i ≤ segOffset (g.blocks.val[b]'(d.lenG hb)).instrs.val
      (g.blocks.val[b]'(d.lenG hb)).instrs.val.length := by
  rw [d.seg_end hb]; exact eOff_mono ex b hi

/-- An input segment is a piece of one output segment. -/
theorem pre_fun {a a' x : Nat} (ha : EmPre f g ex a x) (ha' : EmPre f g ex a' x) : a = a' := by
  obtain ⟨b, hb, i, hi, hx, rfl⟩ := ha
  obtain ⟨b', hb', i', hi', hx', rfl⟩ := ha'
  have hbb : b = b' := block_of_node hb hb' (segOffset_mono hi) (segOffset_mono hi') (hx.symm.trans hx')
  subst hbb
  have hs : segOffset f.blocks.val[b].instrs.val i = segOffset f.blocks.val[b].instrs.val i' := by omega
  rw [d.eOff_congr hb hi hi' hs]

theorem chain_rtg {b : Nat} (hb : b < f.blocks.val.length) (i : Nat) :
    ∀ k, i + k ≤ f.blocks.val[b].instrs.val.length → eOff ex b i = eOff ex b (i + k) →
      Relation.ReflTransGen (EmLink f ex)
        (blockBase f b + segOffset f.blocks.val[b].instrs.val i)
        (blockBase f b + segOffset f.blocks.val[b].instrs.val (i + k))
  | 0, _, _ => .refl
  | k + 1, hk, he => by
    have hm : i + k < f.blocks.val[b].instrs.val.length := by omega
    have e1 := eOff_succ ex b (i + k)
    have m1 := eOff_mono ex b (show i ≤ i + k by omega)
    have hk' : eOff ex b i = eOff ex b (i + k) := by
      rw [← Nat.add_assoc] at he; omega
    have r := chain_rtg hb i k (by omega) hk'
    have hle := d.edgeTotal_out hb hm
    rw [← Nat.add_assoc, segOffset_succ hm]
    by_cases hed : (edgeOf f.blocks.val[b].instrs.val[i + k]).isSome
    · have hc : segEdgeCount f.blocks.val[b].instrs.val[i + k] = 1 := by simp [segEdgeCount, hed]
      have h0 : edgeTotal (ex b (i + k)).out = 0 := by rw [← Nat.add_assoc] at he; omega
      rw [hc]
      exact r.tail ⟨b, hb, i + k, hm, h0, hed, rfl, rfl⟩
    · have hc : segEdgeCount f.blocks.val[b].instrs.val[i + k] = 0 := by simp [segEdgeCount, hed]
      rw [hc, Nat.add_zero]
      exact r

theorem pre_links {n' x y : Nat} (hx : EmPre f g ex n' x) (hy : EmPre f g ex n' y) :
    Relation.ReflTransGen (EmLink f ex) x y ∨ Relation.ReflTransGen (EmLink f ex) y x := by
  obtain ⟨b, hb, i, hi, rfl, rfl⟩ := hx
  obtain ⟨b', hb', j, hj, rfl, hn⟩ := hy
  have hbb : b = b' := block_of_node (f := g) (d.lenG hb) (d.lenG hb') (d.eOff_le hb hi)
    (d.eOff_le hb' hj) hn
  subst hbb
  have hg : eOff ex b i = eOff ex b j := by omega
  rcases le_total i j with h | h
  · left
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    exact d.chain_rtg hb i k hj hg
  · right
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    exact d.chain_rtg hb j k hi hg.symm

theorem link_edge {G : ssa.verify.SegGraph} (specF : BuildSegmentsSpec f G) {x y : Nat}
    (h : EmLink f ex x y) : SegmentEdge G x y := by
  obtain ⟨b, hb, i, hi, _, hed, rfl, rfl⟩ := h
  have hs := segOffset_succ hi
  have hc : segEdgeCount f.blocks.val[b].instrs.val[i] = 1 := by simp [segEdgeCount, hed]
  have hle := segOffset_mono (instrs := f.blocks.val[b].instrs.val)
    (show i + 1 ≤ f.blocks.val[b].instrs.val.length by omega)
  exact specF.intra_edge b hb _ (by omega)

theorem link_unique {G : ssa.verify.SegGraph} (runF : ssa.verify.build_segments f = ok G)
    (rowsF : RowsFit f.blocks.val) {x y : Nat} (h : EmLink f ex x y) :
    y ≠ 0 ∧ ∀ src, SegmentEdge G src y → src = x := by
  obtain ⟨b, hb, i, hi, _, hed, rfl, rfl⟩ := h
  have hs := segOffset_succ hi
  have hc : segEdgeCount f.blocks.val[b].instrs.val[i] = 1 := by simp [segEdgeCount, hed]
  have hle := segOffset_mono (instrs := f.blocks.val[b].instrs.val)
    (show i + 1 ≤ f.blocks.val[b].instrs.val.length by omega)
  exact ⟨by omega, fun src he => segment_edge_into_mid runF rowsF hb (by omega) he rfl⟩

theorem link_pre {x y : Nat} (h : EmLink f ex x y) {n' : Nat} (hx : EmPre f g ex n' x) :
    EmPre f g ex n' y := by
  obtain ⟨b, hb, i, hi, h0, hed, rfl, rfl⟩ := h
  obtain ⟨b', hb', i', hi', hx, rfl⟩ := hx
  have hbb : b' = b := block_of_node hb' hb (segOffset_mono hi')
    (segOffset_mono (instrs := f.blocks.val[b].instrs.val) hi.le) hx.symm
  subst hbb
  have hc : segEdgeCount f.blocks.val[b'].instrs.val[i] = 1 := by simp [segEdgeCount, hed]
  refine ⟨b', hb', i + 1, hi, by rw [segOffset_succ hi, hc]; omega, ?_⟩
  have e1 := eOff_succ ex b' i
  rw [h0, Nat.add_zero] at e1
  have hs : segOffset f.blocks.val[b'].instrs.val i' = segOffset f.blocks.val[b'].instrs.val i := by
    omega
  have := d.eOff_congr hb' hi' hi.le hs
  omega

theorem pre_entry (h0 : 0 < f.blocks.val.length) : EmPre f g ex 0 0 :=
  ⟨0, h0, 0, Nat.zero_le _, by simp [blockBase_zero, segOffset_zero],
    by simp [blockBase_zero, eOff_zero]⟩

/-- Every output edge is the image of an input edge. -/
theorem edge_lift {G G' : ssa.verify.SegGraph} (specF : BuildSegmentsSpec f G)
    (runG : ssa.verify.build_segments g = ok G') (rowsG : RowsFit g.blocks.val) {a' b' : Nat}
    (he : SegmentEdge G' a' b') :
    ∃ x y, EmPre f g ex a' x ∧ EmPre f g ex b' y ∧ SegmentEdge G x y := by
  obtain ⟨b, hbg, ⟨s, hs, ha, hb'⟩ | ⟨k, hk, t, het, ht, ha, hb'⟩ | ⟨t, htm, ht, ha, hb'⟩⟩ :=
    segment_edge_cases runG rowsG he
  · -- a fall-through after a kept edge
    have hbf : b < f.blocks.val.length := d.length ▸ hbg
    obtain ⟨k, hk, hks, hsome⟩ := segOffset_exists_edge (Nat.le_refl _) hs
    obtain ⟨i, hi, r, hr, rfl, hat⟩ := d.out_at hbf hk
    rw [hat] at hsome
    rcases d.out_cases hbf hi hr with ⟨hn, _⟩ | ⟨hrf, hrep⟩
    · rw [hn] at hsome; cases hsome
    have hsrc : (edgeOf f.blocks.val[b].instrs.val[i]).isSome := by
      rcases d.replEdge b hbf i hi _ hrep with e | e
      · rw [← e]; exact hsome
      · rw [e] at hsome; cases hsome
    have hc : segEdgeCount f.blocks.val[b].instrs.val[i] = 1 := by simp [segEdgeCount, hsrc]
    have hstep := segOffset_succ hi
    have hle := segOffset_mono (instrs := f.blocks.val[b].instrs.val)
      (show i + 1 ≤ f.blocks.val[b].instrs.val.length by omega)
    have hgs := d.seg_inside hbf hi hr.le
    have hfs := d.fresh_seg hbf hi hr
    rw [hfs, Nat.add_zero] at hgs
    -- the next expansion starts right after the replacement
    have hone : ((ex b i).repl.toList).length = 1 := by
      cases hh : (ex b i).repl with
      | none => rw [hh] at hrep; cases hrep
      | some x => rfl
    have hlen : ((ex b i).out).length = r + 1 := by
      unfold Expansion.out; rw [List.length_append, hone]; omega
    have hnext := d.seg_start hbf (i := i + 1) hi
    rw [emitList_length_succ, hlen, ← Nat.add_assoc, segOffset_succ hk] at hnext
    have hg1 : segEdgeCount ((g.blocks.val[b]'hbg).instrs.val[
        (emitList (fun j => (ex b j).out) i).length + r]'hk) = 1 := by
      rw [hat]; simp [segEdgeCount, hsome]
    refine ⟨blockBase f b + segOffset f.blocks.val[b].instrs.val i,
      blockBase f b + segOffset f.blocks.val[b].instrs.val (i + 1),
      ⟨b, hbf, i, hi.le, rfl, by omega⟩, ⟨b, hbf, i + 1, hi, rfl, by omega⟩, ?_⟩
    · rw [hstep, hc]
      exact specF.intra_edge b hbf _ (by omega)
  · -- the exception edge of a kept edge
    have hbf : b < f.blocks.val.length := d.length ▸ hbg
    obtain ⟨i, hi, r, hr, rfl, hat⟩ := d.out_at hbf hk
    rw [hat] at het
    rcases d.out_cases hbf hi hr with ⟨hn, _⟩ | ⟨hrf, hrep⟩
    · rw [hn] at het; cases het
    have het' : edgeOf f.blocks.val[b].instrs.val[i] = some t := by
      rcases d.replEdge b hbf i hi _ hrep with e | e
      · rw [← e]; exact het
      · rw [e] at het; cases het
    have htf : t.val < f.blocks.val.length := d.length ▸ ht
    have hgs := d.seg_inside hbf hi hr.le
    rw [d.fresh_seg hbf hi hr, Nat.add_zero] at hgs
    refine ⟨blockBase f b + segOffset f.blocks.val[b].instrs.val i, blockBase f t.val,
      ⟨b, hbf, i, hi.le, rfl, by omega⟩,
      ⟨t.val, htf, 0, Nat.zero_le _, by simp [segOffset_zero], by rw [hb', eOff_zero, Nat.add_zero]⟩,
      specF.fail_edge b hbf i hi t het' htf⟩
  · -- a terminator edge
    have hbf : b < f.blocks.val.length := d.length ▸ hbg
    have htf : t.val < f.blocks.val.length := d.length ▸ ht
    rw [d.term b hbf hbg] at htm
    refine ⟨blockBase f b + segOffset f.blocks.val[b].instrs.val f.blocks.val[b].instrs.val.length,
      blockBase f t.val,
      ⟨b, hbf, _, Nat.le_refl _, rfl, by rw [ha, d.seg_end hbf]⟩,
      ⟨t.val, htf, 0, Nat.zero_le _, by simp [segOffset_zero], by rw [hb', eOff_zero, Nat.add_zero]⟩,
      specF.term_edge b hbf t htm htf⟩

/-- **Walk lifting.** -/
theorem walk_lift' {G G' : ssa.verify.SegGraph} (h0 : 0 < f.blocks.val.length)
    (runF : ssa.verify.build_segments f = ok G) (runG : ssa.verify.build_segments g = ok G')
    (rowsF : RowsFit f.blocks.val) (rowsG : RowsFit g.blocks.val) {n' : Nat} {p' : List Nat}
    (hw : SegmentWalk G' n' p') :
    ∀ x, EmPre f g ex n' x → ∃ p, SegmentWalk G x p ∧ Covered (EmPre f g ex) p' p := by
  have specF := build_segments_sound (so_instr_sum_lt rowsF) runF
  exact walk_lift (d.pre_entry h0) (fun _ _ he => d.edge_lift specF runG rowsG he)
    (fun _ _ _ hx hy => d.pre_links hx hy) (fun h => d.link_edge specF h)
    (fun h => d.link_unique runF rowsF h) (fun h _ hx => d.link_pre h hx) hw

end Emission

end BeamcProofs.Opt.Preserve
