import BeamcProofs.Opt.Preserve.InstrsOnly
import BeamcProofs.Opt.Preserve.PruneUses
import BeamcProofs.Opt.Preserve.DceFacts
import BeamcProofs.Opt.FullPassSound.Layout
/-
  Deleting instructions: the shape of the output.

  `g` is `f` with the instructions `keep b i = false` of every block `b` deleted
  (`Compaction.compact`); ids, parameters, terminators and the header are kept. Deleted
  instructions may carry a side exit, so the segment numbering of a block shrinks: a kept
  position `i` of block `b` sits at `Compaction.position (keep b) i` in `g`, and its segment
  offset counts only the kept edge-carrying instructions before it.
-/

namespace BeamcProofs.Opt.Preserve

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Ssa
open BeamcProofs.Opt.FullPassSound.Gvn (verifierBlockDefinitions verifierDestinations)

/-! ### Compaction arithmetic -/

section Compact

open BeamcProofs.Opt.FullPassSound.Compaction (compact position position_next compact_length)

variable {α : Type}

theorem compact_nil (p : Nat → Bool) : compact p ([] : List α) = [] := rfl

theorem compact_append (p : Nat → Bool) :
    ∀ (a b : List α), compact p (a ++ b) = compact p a ++ compact (fun j => p (j + a.length)) b
  | [], b => by simp [compact]
  | x :: a, b => by
    have ih := compact_append (fun i => p (i + 1)) a b
    have e : (fun j => p (j + a.length + 1)) = (fun j => p (j + (a.length + 1))) := by
      funext j; congr 1
    simp only [List.cons_append, compact, ih, List.length_cons]
    split <;> simp [e]

theorem compact_take (p : Nat → Bool) :
    ∀ (l : List α) (i : Nat), compact p (l.take i) = (compact p l).take (position p i)
  | [], i => by simp [compact]
  | x :: l, 0 => by simp [compact, position]
  | x :: l, i + 1 => by
    have ih := compact_take (fun j => p (j + 1)) l i
    simp only [List.take_succ_cons, compact, position]
    split
    · simp [ih, Nat.add_comm]
    · simp [ih]

theorem compact_sublist (p : Nat → Bool) : ∀ (l : List α), (compact p l).Sublist l
  | [] => List.Sublist.slnil
  | x :: l => by
    have ih := compact_sublist (fun j => p (j + 1)) l
    simp only [compact]
    split
    · exact ih.cons_cons x
    · exact ih.cons x

theorem position_le (p : Nat → Bool) : ∀ i, position p i ≤ i
  | 0 => Nat.le_refl _
  | i + 1 => by
    rw [position_next]
    have := position_le p i
    split <;> omega

theorem position_lt_of_keep (p : Nat → Bool) {i j : Nat} (hi : p i = true) (hij : i < j) :
    position p i < position p j := by
  have h1 := BeamcProofs.Opt.FullPassSound.Compaction.position_mono p (show i + 1 ≤ j by omega)
  rw [position_next, hi] at h1
  simp at h1
  omega

theorem position_inj (p : Nat → Bool) {i j : Nat} (hi : p i = true) (hj : p j = true)
    (h : position p i = position p j) : i = j := by
  rcases Nat.lt_trichotomy i j with lt | eq | gt
  · exact absurd h (Nat.ne_of_lt (position_lt_of_keep p hi lt))
  · exact eq
  · exact absurd h.symm (Nat.ne_of_lt (position_lt_of_keep p hj gt))

/-- The compacted list read at the image of a kept index. -/
theorem compact_getElem (p : Nat → Bool) (l : List α) {i : Nat} (hi : i < l.length) (hp : p i = true) :
    ∃ h : position p i < (compact p l).length, (compact p l)[position p i] = l[i] := by
  have e := BeamcProofs.Opt.FullPassSound.Compaction.compact_lookup p l i hp
  rw [List.getElem?_eq_getElem hi] at e
  obtain ⟨h, he⟩ := List.getElem?_eq_some_iff.mp e
  exact ⟨h, he⟩

/-- Every compacted index is the image of a kept index. -/
theorem compact_preimage' (p : Nat → Bool) (l : List α) {k : Nat} (hk : k < (compact p l).length) :
    ∃ i, ∃ hi : i < l.length, p i = true ∧ position p i = k ∧ (compact p l)[k] = l[i] := by
  obtain ⟨i, hp, hpos, hat⟩ :=
    BeamcProofs.Opt.FullPassSound.Compaction.compact_preimage p l k (List.getElem?_eq_getElem hk)
  obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hat
  exact ⟨i, hi, hp, hpos, he.symm⟩

end Compact

open BeamcProofs.Opt.FullPassSound.Compaction (compact position position_next compact_length)

/-- The segment offset of the image of position `i`: the kept edge-carrying instructions before
it. -/
theorem segOffset_compact (p : Nat → Bool) (l : List ssa.SsaInstr) (i : Nat) :
    segOffset (compact p l) (position p i) = ((compact p (l.take i)).map segEdgeCount).sum := by
  unfold segOffset
  rw [compact_take]

theorem segOffset_compact_succ (p : Nat → Bool) (l : List ssa.SsaInstr) {i : Nat} (hi : i < l.length) :
    segOffset (compact p l) (position p (i + 1)) =
      segOffset (compact p l) (position p i) + (if p i then segEdgeCount l[i] else 0) := by
  rw [segOffset_compact, segOffset_compact, List.take_add_one, List.getElem?_eq_getElem hi,
    Option.toList_some, compact_append]
  have hlen : (l.take i).length = i := List.length_take_of_le (by omega)
  rw [hlen]
  simp only [compact, Nat.zero_add, List.map_append, List.sum_append]
  split <;> simp

/-- Deleting only edge-free instructions between `i` and `j` keeps the image offset. -/
theorem segOffset_compact_mono (p : Nat → Bool) (l : List ssa.SsaInstr) {i j : Nat} (hij : i ≤ j) :
    segOffset (compact p l) (position p i) ≤ segOffset (compact p l) (position p j) :=
  segOffset_mono (BeamcProofs.Opt.FullPassSound.Compaction.position_mono p hij)

/-- The image offset grows no faster than the source offset. -/
theorem segOffset_compact_sub (p : Nat → Bool) (l : List ssa.SsaInstr) {i j : Nat} (hij : i ≤ j)
    (hj : j ≤ l.length) :
    segOffset (compact p l) (position p j) - segOffset (compact p l) (position p i) ≤
      segOffset l j - segOffset l i := by
  induction hij with
  | refl => omega
  | @step m hle ih =>
    have hm : m < l.length := by omega
    rw [segOffset_compact_succ p l hm, segOffset_succ hm]
    have := ih (by omega)
    have := segOffset_compact_mono p l hle
    have := segOffset_mono (instrs := l) hle
    split <;> omega

/-- Equal source offsets give equal image offsets. -/
theorem segOffset_compact_congr (p : Nat → Bool) (l : List ssa.SsaInstr) {i j : Nat} (hij : i ≤ j)
    (hj : j ≤ l.length) (h : segOffset l i = segOffset l j) :
    segOffset (compact p l) (position p i) = segOffset (compact p l) (position p j) := by
  have := segOffset_compact_sub p l hij hj
  have := segOffset_compact_mono p l hij
  omega

theorem segOffset_compact_full (p : Nat → Bool) (l : List ssa.SsaInstr) :
    segOffset (compact p l) (compact p l).length = segOffset (compact p l) (position p l.length) := by
  rw [compact_length]

/-- Instructions at kept positions keep their segment offset's image. -/
theorem segOffset_compact_le (p : Nat → Bool) (l : List ssa.SsaInstr) (i : Nat) (hi : i ≤ l.length) :
    segOffset (compact p l) (position p i) ≤ segOffset l i := by
  have := segOffset_compact_sub p l (Nat.zero_le i) hi
  simp [BeamcProofs.Opt.FullPassSound.Compaction.position, segOffset_zero] at this
  exact this

/-! ### Deletions -/

/-- `g` is `f` with the instructions `keep b i = false` deleted. -/
structure Deletion (f g : ssa.SsaFunction) (keep : Nat → Nat → Bool) : Prop extends InstrsOnly f g where
  instrs : ∀ b (hf : b < f.blocks.val.length) (hg : b < g.blocks.val.length),
    g.blocks.val[b].instrs.val = compact (keep b) f.blocks.val[b].instrs.val

namespace Deletion

variable {f g : ssa.SsaFunction} {keep : Nat → Nat → Bool} (d : Deletion f g keep)
include d

theorem lenG {b : Nat} (hb : b < f.blocks.val.length) : b < g.blocks.val.length := d.length ▸ hb

theorem instrs' {b : Nat} (hb : b < f.blocks.val.length) :
    (g.blocks.val[b]'(d.lenG hb)).instrs.val = compact (keep b) f.blocks.val[b].instrs.val :=
  d.instrs b hb _

theorem instr_len {b : Nat} (hb : b < f.blocks.val.length) :
    (g.blocks.val[b]'(d.lenG hb)).instrs.val.length = position (keep b) f.blocks.val[b].instrs.val.length := by
  rw [d.instrs' hb, compact_length]

theorem struct (hs : StructOK f) : StructOK g :=
  d.toInstrsOnly.struct hs (fun b hf hg ins hins => by
    rw [d.instrs b hf hg] at hins
    exact (compact_sublist _ _).subset hins)

theorem rows (rows : RowsFit f.blocks.val) : RowsFit g.blocks.val := by
  unfold RowsFit at rows ⊢
  refine Nat.lt_of_le_of_lt (sum_le_pointwise _ _ _ _ d.length (fun i hg hf => ?_)) rows
  rw [d.instrs i hf hg]
  have := (compact_sublist (keep i) f.blocks.val[i].instrs.val).length_le
  omega

theorem defs_sublist :
    (g.blocks.val.flatMap verifierBlockDefinitions).Sublist
      (f.blocks.val.flatMap verifierBlockDefinitions) := by
  refine flatMap_sublist_pointwise _ _ _ d.length (fun i hg hf => ?_)
  unfold verifierBlockDefinitions
  rw [d.params i hf hg, d.instrs i hf hg]
  exact List.Sublist.append (List.Sublist.refl _) (sublist_flatMap _ (compact_sublist _ _))

theorem blockSegCount_le {b : Nat} (hb : b < f.blocks.val.length) :
    blockSegCount (g.blocks.val[b]'(d.lenG hb)) ≤ blockSegCount f.blocks.val[b] := by
  unfold blockSegCount
  rw [d.instr_len hb, d.instrs' hb]
  have := segOffset_compact_le (keep b) f.blocks.val[b].instrs.val _ (Nat.le_refl _)
  omega

theorem blockBase_le : ∀ b, b ≤ f.blocks.val.length → blockBase g b ≤ blockBase f b
  | 0, _ => by simp [blockBase_zero]
  | b + 1, hb => by
    have hbf : b < f.blocks.val.length := by omega
    rw [blockBase_succ hbf, blockBase_succ (d.lenG hbf)]
    have := blockBase_le b (by omega)
    have := d.blockSegCount_le hbf
    omega

theorem slist_le : slistCount g.blocks.val ≤ slistCount f.blocks.val := by
  rw [slistCount_eq, slistCount_eq, d.length]
  refine sum_le_pointwise _ _ _ _ d.length (fun i hg hf => ?_)
  unfold blockCount
  rw [d.term i hf hg, d.instrs i hf hg]
  have := sublist_sum_le
    (((compact_sublist (keep i) f.blocks.val[i].instrs.val).filterMap edgeOf).map
      (edgeCost f.blocks.val.length))
  omega

/-- The output's segment graph exists. -/
theorem build_segments {G : ssa.verify.SegGraph} (runF : ssa.verify.build_segments f = ok G)
    (rows : RowsFit f.blocks.val) : ∃ G', ssa.verify.build_segments g = ok G' := by
  obtain ⟨hnb1, htot1⟩ := build_segments_run_bounds runF rows
  have hslF : slistCount f.blocks.val < 2 ^ 32 := by
    rw [← build_segments_slist_count runF]; exact build_segments_slist_lt runF
  have small := build_segments_small runF
  have hle := d.blockBase_le f.blocks.val.length (Nat.le_refl _)
  exact build_segments_exists (d.rows rows) (by rw [d.length]; exact hnb1)
    (by rw [d.length]; omega)
    (fun j hj => by
      have hjf : j < f.blocks.val.length := d.length ▸ hj
      rw [d.term j hjf hj]; exact small j hjf)
    (lt_of_le_of_lt d.slist_le hslF)

end Deletion

/-! ### Reduction certificate -/

/-- Deleting instructions, none of them a charging `RedsCheck`, keeps the uncharged successors
of a block within the old ones. -/
theorem uncharged_compact {blk blk' : ssa.SsaBlock} {s : List Std.U32} (p : Nat → Bool)
    (instrs : blk'.instrs.val = compact p blk.instrs.val)
    (term : termTargets blk'.term = termTargets blk.term)
    (keepCharge : ∀ i (hi : i < blk.instrs.val.length), IsCharge blk.instrs.val[i] → p i = true)
    (h : UnchargedComplete blk s) : UnchargedComplete blk' s := by
  obtain ⟨first, hfirst, hcharge, hedges, hterm⟩ := h
  set l := blk.instrs.val with hl
  have hlen : blk'.instrs.val.length = position p l.length := by rw [instrs, compact_length]
  refine ⟨position p first, ?_, ?_, ?_, ?_⟩
  · rw [hlen]; exact BeamcProofs.Opt.FullPassSound.Compaction.position_mono p hfirst
  · intro hr
    by_cases hlt : first < l.length
    · have hp := keepCharge first hlt (hcharge hlt)
      obtain ⟨h, he⟩ := compact_getElem p l hlt hp
      rw [List.getElem_of_eq instrs hr, he]
      exact hcharge hlt
    · have : first = l.length := by omega
      rw [this, ← hlen] at hr
      exact absurd hr (Nat.lt_irrefl _)
  · intro j hj hle t ht
    have hj' : j < (compact p l).length := by rw [← instrs]; exact hj
    obtain ⟨i, hi, hp, hpos, hat⟩ := compact_preimage' p l hj'
    rw [List.getElem_of_eq instrs hj, hat] at ht
    have hif : i ≤ first := by
      by_cases hlt : first < l.length
      · have hpf := keepCharge first hlt (hcharge hlt)
        exact (BeamcProofs.Opt.FullPassSound.Compaction.jump_direction p first i hpf).mp (hpos ▸ hle)
      · omega
    exact hedges i hi hif t ht
  · intro heq t ht
    rw [term] at ht
    apply hterm _ t ht
    by_contra hne
    have hlt : first < l.length := by omega
    have hp := keepCharge first hlt (hcharge hlt)
    have := position_lt_of_keep p hp hlt
    omega

theorem Deletion.reds {f g : ssa.SsaFunction} {keep : Nat → Nat → Bool} (d : Deletion f g keep)
    (keepCharge : ∀ b (hb : b < f.blocks.val.length) i (hi : i < f.blocks.val[b].instrs.val.length),
      IsCharge f.blocks.val[b].instrs.val[i] → keep b i = true)
    {pos : List Std.U32} (h : PosCert f pos) : PosCert g pos := by
  intro b hb
  have hbf : b < f.blocks.val.length := d.length ▸ hb
  obtain ⟨hp, hmax, s, hs, hlt⟩ := h b hbf
  refine ⟨hp, hmax, s, ?_, fun t ht htb => ?_⟩
  · exact uncharged_compact (keep b) (d.instrs b hbf hb)
      (by rw [d.term b hbf hb]) (keepCharge b hbf) hs
  · exact hlt t ht (d.length ▸ htb)

end BeamcProofs.Opt.Preserve
