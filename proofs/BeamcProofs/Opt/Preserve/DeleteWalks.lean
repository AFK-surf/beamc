import BeamcProofs.Opt.Preserve.DeleteShape
import BeamcProofs.Opt.Preserve.MergeWalks
/-
  Deleting instructions: walks of the output lift to walks of the input.

  Position `i` of block `b` lies in input segment `blockBase f b + segOffset l i` and in output
  segment `blockBase g b + gOff b i`, the image offset counting only kept edges (`DelPre`).
  Deleting an edge-carrying instruction merges the two input segments around it into one
  output segment; the merged pieces are linked by the deleted instruction's fall-through edge,
  the only edge into the later piece (`DelLink`). Every output edge is the image of an input
  edge, so `walk_lift` applies.
-/

namespace BeamcProofs.Opt.Preserve

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Ssa
open BeamcProofs.Opt.FullPassSound.Compaction (compact position position_next compact_length)

/-- The output segment offset of input position `i` of block `b`. -/
def gOff (f : ssa.SsaFunction) (keep : Nat → Nat → Bool) (b : Nat) (hb : b < f.blocks.val.length)
    (i : Nat) : Nat :=
  segOffset (compact (keep b) f.blocks.val[b].instrs.val) (position (keep b) i)

/-- Input segment `x` is a piece of output segment `n'`. -/
def DelPre (f g : ssa.SsaFunction) (keep : Nat → Nat → Bool) (n' x : Nat) : Prop :=
  ∃ b, ∃ hb : b < f.blocks.val.length, ∃ i, i ≤ f.blocks.val[b].instrs.val.length ∧
    x = blockBase f b + segOffset f.blocks.val[b].instrs.val i ∧
    n' = blockBase g b + gOff f keep b hb i

/-- The fall-through edge of a deleted edge-carrying instruction. -/
def DelLink (f : ssa.SsaFunction) (keep : Nat → Nat → Bool) (x y : Nat) : Prop :=
  ∃ b, ∃ hb : b < f.blocks.val.length, ∃ i, ∃ hi : i < f.blocks.val[b].instrs.val.length,
    keep b i = false ∧ (edgeOf f.blocks.val[b].instrs.val[i]).isSome ∧
    x = blockBase f b + segOffset f.blocks.val[b].instrs.val i ∧ y = x + 1

theorem gOff_succ {f : ssa.SsaFunction} {keep : Nat → Nat → Bool} {b : Nat}
    (hb : b < f.blocks.val.length) {i : Nat} (hi : i < f.blocks.val[b].instrs.val.length) :
    gOff f keep b hb (i + 1) =
      gOff f keep b hb i + (if keep b i then segEdgeCount f.blocks.val[b].instrs.val[i] else 0) :=
  segOffset_compact_succ _ _ hi

theorem gOff_mono {f : ssa.SsaFunction} {keep : Nat → Nat → Bool} {b : Nat}
    (hb : b < f.blocks.val.length) {i j : Nat} (hij : i ≤ j) :
    gOff f keep b hb i ≤ gOff f keep b hb j :=
  segOffset_compact_mono _ _ hij

theorem gOff_congr {f : ssa.SsaFunction} {keep : Nat → Nat → Bool} {b : Nat}
    (hb : b < f.blocks.val.length) {i j : Nat} (hi : i ≤ f.blocks.val[b].instrs.val.length)
    (hj : j ≤ f.blocks.val[b].instrs.val.length)
    (h : segOffset f.blocks.val[b].instrs.val i = segOffset f.blocks.val[b].instrs.val j) :
    gOff f keep b hb i = gOff f keep b hb j := by
  rcases le_total i j with hij | hij
  · exact segOffset_compact_congr _ _ hij hj h
  · exact (segOffset_compact_congr _ _ hij hi h.symm).symm

theorem gOff_zero {f : ssa.SsaFunction} {keep : Nat → Nat → Bool} {b : Nat}
    (hb : b < f.blocks.val.length) : gOff f keep b hb 0 = 0 := by
  simp [gOff, BeamcProofs.Opt.FullPassSound.Compaction.position, segOffset_zero]

namespace Deletion

variable {f g : ssa.SsaFunction} {keep : Nat → Nat → Bool} (d : Deletion f g keep)
include d

theorem gOff_le {b : Nat} (hb : b < f.blocks.val.length) {i : Nat}
    (hi : i ≤ f.blocks.val[b].instrs.val.length) :
    gOff f keep b hb i ≤ segOffset (g.blocks.val[b]'(d.lenG hb)).instrs.val
      (g.blocks.val[b]'(d.lenG hb)).instrs.val.length := by
  unfold gOff
  rw [d.instrs' hb, compact_length]
  exact segOffset_mono (BeamcProofs.Opt.FullPassSound.Compaction.position_mono _ hi)

theorem gOff_end {b : Nat} (hb : b < f.blocks.val.length) :
    gOff f keep b hb f.blocks.val[b].instrs.val.length =
      segOffset (g.blocks.val[b]'(d.lenG hb)).instrs.val
        (g.blocks.val[b]'(d.lenG hb)).instrs.val.length := by
  unfold gOff
  rw [d.instrs' hb, compact_length]

/-- An input segment is a piece of one output segment. -/
theorem pre_fun {a a' x : Nat} (ha : DelPre f g keep a x) (ha' : DelPre f g keep a' x) : a = a' := by
  obtain ⟨b, hb, i, hi, hx, rfl⟩ := ha
  obtain ⟨b', hb', i', hi', hx', rfl⟩ := ha'
  have hbb : b = b' := block_of_node hb hb' (segOffset_mono hi) (segOffset_mono hi') (hx.symm.trans hx')
  subst hbb
  have hs : segOffset f.blocks.val[b].instrs.val i = segOffset f.blocks.val[b].instrs.val i' := by omega
  rw [gOff_congr hb hi hi' hs]

/-- Positions of one block whose images share an output segment are linked by deleted
fall-through edges. -/
theorem chain_rtg {b : Nat} (hb : b < f.blocks.val.length) (i : Nat) :
    ∀ k, i + k ≤ f.blocks.val[b].instrs.val.length → gOff f keep b hb i = gOff f keep b hb (i + k) →
      Relation.ReflTransGen (DelLink f keep)
        (blockBase f b + segOffset f.blocks.val[b].instrs.val i)
        (blockBase f b + segOffset f.blocks.val[b].instrs.val (i + k))
  | 0, _, _ => .refl
  | k + 1, hk, he => by
    have hm : i + k < f.blocks.val[b].instrs.val.length := by omega
    have e1 := gOff_succ (keep := keep) hb hm
    have m1 := gOff_mono (keep := keep) hb (show i ≤ i + k by omega)
    have m2 := gOff_mono (keep := keep) hb (show i + k ≤ i + k + 1 by omega)
    have hk' : gOff f keep b hb i = gOff f keep b hb (i + k) := by
      rw [← Nat.add_assoc] at he; omega
    have r := chain_rtg hb i k (by omega) hk'
    rw [← Nat.add_assoc, segOffset_succ hm]
    by_cases hed : (edgeOf f.blocks.val[b].instrs.val[i + k]).isSome
    · have hc : segEdgeCount f.blocks.val[b].instrs.val[i + k] = 1 := by simp [segEdgeCount, hed]
      cases hkp : keep b (i + k)
      · rw [hc]
        exact r.tail ⟨b, hb, i + k, hm, hkp, hed, rfl, rfl⟩
      · rw [← Nat.add_assoc] at he
        rw [e1, hkp, if_pos rfl, hc] at he
        omega
    · have hc : segEdgeCount f.blocks.val[b].instrs.val[i + k] = 0 := by simp [segEdgeCount, hed]
      rw [hc, Nat.add_zero]
      exact r

/-- Pieces of one output segment are linked. -/
theorem pre_links {n' x y : Nat} (hx : DelPre f g keep n' x) (hy : DelPre f g keep n' y) :
    Relation.ReflTransGen (DelLink f keep) x y ∨ Relation.ReflTransGen (DelLink f keep) y x := by
  obtain ⟨b, hb, i, hi, rfl, rfl⟩ := hx
  obtain ⟨b', hb', j, hj, rfl, hn⟩ := hy
  have hbb : b = b' := block_of_node (f := g) (d.lenG hb) (d.lenG hb') (d.gOff_le hb hi)
    (d.gOff_le hb' hj) hn
  subst hbb
  have hg : gOff f keep b hb i = gOff f keep b hb j := by omega
  rcases le_total i j with h | h
  · left
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    exact d.chain_rtg hb i k hj hg
  · right
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    exact d.chain_rtg hb j k hi hg.symm

theorem link_edge {G : ssa.verify.SegGraph} (specF : BuildSegmentsSpec f G) {x y : Nat}
    (h : DelLink f keep x y) : SegmentEdge G x y := by
  obtain ⟨b, hb, i, hi, _, hed, rfl, rfl⟩ := h
  have hs := segOffset_succ hi
  have hc : segEdgeCount f.blocks.val[b].instrs.val[i] = 1 := by simp [segEdgeCount, hed]
  have hle := segOffset_mono (instrs := f.blocks.val[b].instrs.val) (show i + 1 ≤ f.blocks.val[b].instrs.val.length by omega)
  exact specF.intra_edge b hb _ (by omega)

theorem link_unique {G : ssa.verify.SegGraph} (runF : ssa.verify.build_segments f = ok G)
    (rowsF : RowsFit f.blocks.val) {x y : Nat} (h : DelLink f keep x y) :
    y ≠ 0 ∧ ∀ src, SegmentEdge G src y → src = x := by
  obtain ⟨b, hb, i, hi, _, hed, rfl, rfl⟩ := h
  have hs := segOffset_succ hi
  have hc : segEdgeCount f.blocks.val[b].instrs.val[i] = 1 := by simp [segEdgeCount, hed]
  have hle := segOffset_mono (instrs := f.blocks.val[b].instrs.val) (show i + 1 ≤ f.blocks.val[b].instrs.val.length by omega)
  exact ⟨by omega, fun src he => segment_edge_into_mid runF rowsF hb (by omega) he rfl⟩

theorem link_pre {x y : Nat} (h : DelLink f keep x y) {n' : Nat} (hx : DelPre f g keep n' x) :
    DelPre f g keep n' y := by
  obtain ⟨b, hb, i, hi, hk, hed, rfl, rfl⟩ := h
  obtain ⟨b', hb', i', hi', hx, rfl⟩ := hx
  have hbb : b' = b := block_of_node hb' hb (segOffset_mono hi')
    (segOffset_mono (instrs := f.blocks.val[b].instrs.val) hi.le) hx.symm
  subst hbb
  have hc : segEdgeCount f.blocks.val[b'].instrs.val[i] = 1 := by simp [segEdgeCount, hed]
  refine ⟨b', hb', i + 1, hi, by rw [segOffset_succ hi, hc]; omega, ?_⟩
  have e1 := gOff_succ (keep := keep) hb' hi
  rw [hk] at e1
  simp only [Bool.false_eq_true, ite_false, Nat.add_zero] at e1
  have hs : segOffset f.blocks.val[b'].instrs.val i' = segOffset f.blocks.val[b'].instrs.val i := by
    omega
  rw [e1, gOff_congr hb' hi' hi.le hs]

/-- The entry is a piece of the entry. -/
theorem pre_entry (h0 : 0 < f.blocks.val.length) : DelPre f g keep 0 0 :=
  ⟨0, h0, 0, Nat.zero_le _, by simp [blockBase_zero, segOffset_zero],
    by simp [blockBase_zero, gOff_zero]⟩

/-- Every output edge is the image of an input edge. -/
theorem edge_lift {G G' : ssa.verify.SegGraph} (specF : BuildSegmentsSpec f G)
    (runG : ssa.verify.build_segments g = ok G') (rowsG : RowsFit g.blocks.val) {a' b' : Nat}
    (he : SegmentEdge G' a' b') :
    ∃ x y, DelPre f g keep a' x ∧ DelPre f g keep b' y ∧ SegmentEdge G x y := by
  obtain ⟨b, hbg, ⟨s, hs, ha, hb'⟩ | ⟨k, hk, t, het, ht, ha, hb'⟩ | ⟨t, htm, ht, ha, hb'⟩⟩ :=
    segment_edge_cases runG rowsG he
  · -- a fall-through after a kept edge-carrying instruction
    have hbf : b < f.blocks.val.length := d.length ▸ hbg
    have hgl := d.instrs' hbf
    rw [hgl] at hs
    obtain ⟨k, hk, hks, hsome⟩ := segOffset_exists_edge (Nat.le_refl _) hs
    obtain ⟨i, hi, hp, hpos, hat⟩ := compact_preimage' (keep b) f.blocks.val[b].instrs.val hk
    rw [hat] at hsome
    have hc : segEdgeCount f.blocks.val[b].instrs.val[i] = 1 := by simp [segEdgeCount, hsome]
    have hstep := segOffset_succ hi
    have hle := segOffset_mono (instrs := f.blocks.val[b].instrs.val) (show i + 1 ≤ f.blocks.val[b].instrs.val.length by omega)
    have g1 := gOff_succ (keep := keep) hbf hi
    rw [hp, if_pos rfl, hc] at g1
    have g0 : gOff f keep b hbf i = s := by unfold gOff; rw [hpos, hks]
    refine ⟨blockBase f b + segOffset f.blocks.val[b].instrs.val i,
      blockBase f b + segOffset f.blocks.val[b].instrs.val (i + 1),
      ⟨b, hbf, i, hi.le, rfl, by rw [ha, g0]⟩,
      ⟨b, hbf, i + 1, hi, rfl, by rw [hb', ha, g1, g0]; omega⟩, ?_⟩
    rw [hstep, hc]
    exact specF.intra_edge b hbf _ (by omega)
  · -- the exception edge of a kept instruction
    have hbf : b < f.blocks.val.length := d.length ▸ hbg
    have hgl := d.instrs' hbf
    have hk' : k < (compact (keep b) f.blocks.val[b].instrs.val).length := by
      rw [← hgl]; exact hk
    obtain ⟨i, hi, hp, hpos, hat⟩ := compact_preimage' (keep b) f.blocks.val[b].instrs.val hk'
    have hgk : (g.blocks.val[b]'hbg).instrs.val[k]'hk = f.blocks.val[b].instrs.val[i] := by
      rw [← hat]; exact List.getElem_of_eq hgl hk
    rw [hgk] at het
    have htf : t.val < f.blocks.val.length := d.length ▸ ht
    refine ⟨blockBase f b + segOffset f.blocks.val[b].instrs.val i, blockBase f t.val,
      ⟨b, hbf, i, hi.le, rfl, ?_⟩, ⟨t.val, htf, 0, Nat.zero_le _, by simp [segOffset_zero], ?_⟩,
      specF.fail_edge b hbf i hi t het htf⟩
    · rw [ha]; unfold gOff; rw [hpos, ← hgl]
    · rw [hb', gOff_zero, Nat.add_zero]
  · -- a terminator edge
    have hbf : b < f.blocks.val.length := d.length ▸ hbg
    have htf : t.val < f.blocks.val.length := d.length ▸ ht
    rw [d.term b hbf hbg] at htm
    refine ⟨blockBase f b + segOffset f.blocks.val[b].instrs.val f.blocks.val[b].instrs.val.length,
      blockBase f t.val,
      ⟨b, hbf, _, Nat.le_refl _, rfl, by rw [ha, d.gOff_end hbf]⟩,
      ⟨t.val, htf, 0, Nat.zero_le _, by simp [segOffset_zero], by rw [hb', gOff_zero, Nat.add_zero]⟩,
      specF.term_edge b hbf t htm htf⟩

/-- **Walk lifting.** Every output walk to `n'` lifts to an input walk to any piece of `n'`,
through pieces of segments of the output walk. -/
theorem walk_lift' {G G' : ssa.verify.SegGraph} (h0 : 0 < f.blocks.val.length)
    (runF : ssa.verify.build_segments f = ok G) (runG : ssa.verify.build_segments g = ok G')
    (rowsF : RowsFit f.blocks.val) {n' : Nat} {p' : List Nat} (hw : SegmentWalk G' n' p') :
    ∀ x, DelPre f g keep n' x → ∃ p, SegmentWalk G x p ∧ Covered (DelPre f g keep) p' p := by
  have specF := build_segments_sound (so_instr_sum_lt rowsF) runF
  exact walk_lift (d.pre_entry h0) (fun _ _ he => d.edge_lift specF runG (d.rows rowsF) he)
    (fun _ _ _ hx hy => d.pre_links hx hy) (fun h => d.link_edge specF h)
    (fun h => d.link_unique runF rowsF h) (fun h _ hx => d.link_pre h hx) hw

end Deletion

end BeamcProofs.Opt.Preserve
