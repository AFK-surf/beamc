import BeamcProofs.Opt.Preserve.ScheduleShape
import BeamcProofs.Opt.Preserve.InstrsOnly
import BeamcProofs.Opt.Preserve.CollectDefs
/-
  The non-dominance facts of one scheduler swap: the block list, the frame (`InstrsOnly`),
  the row budget, the reduction ranking, the segment skeleton and the definition list.
-/

namespace BeamcProofs.Opt.Preserve

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Ssa
open BeamcProofs.Opt.FullPassSound.Gvn (verifierDestinations verifierBlockDefinitions)

theorem swap_list {l l' : List ssa.SsaInstr} {j : Nat} (inside : j + 1 < l.length)
    (length' : l'.length = l.length)
    (at' : ∀ i, i < l'.length → l'[i]? = l[swapIdx j i]?) :
    l' = l.take j ++ (l[j + 1] :: l[j] :: l.drop (j + 2)) := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < l'.length
  · rw [at' i hi]
    unfold swapIdx
    rcases Nat.lt_trichotomy i j with h | h | h
    · rw [if_neg (by omega), if_neg (by omega), List.getElem?_append_left (by rw [List.length_take]; omega),
        List.getElem?_take_of_lt h]
    · subst h
      rw [if_pos rfl, List.getElem?_append_right (by rw [List.length_take]; omega), List.length_take,
        show i - min i l.length = 0 by omega, List.getElem?_eq_getElem inside]
      rfl
    · by_cases h2 : i = j + 1
      · subst h2
        rw [if_neg (by omega), if_pos rfl, List.getElem?_append_right (by rw [List.length_take]; omega),
          List.length_take, show j + 1 - min j l.length = 1 by omega,
          List.getElem?_eq_getElem (by omega : j < l.length)]
        rfl
      · rw [if_neg (by omega), if_neg h2, List.getElem?_append_right (by rw [List.length_take]; omega),
          List.length_take, show i - min j l.length = (i - j - 2) + 1 + 1 by omega]
        simp only [List.getElem?_cons_succ, List.getElem?_drop]
        congr 1; omega
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none]
    simp; omega

theorem swap_split {l : List ssa.SsaInstr} {j : Nat} (inside : j + 1 < l.length) :
    l = l.take j ++ (l[j] :: l[j + 1] :: l.drop (j + 2)) := by
  conv_lhs => rw [← List.take_append_drop j l]
  rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega)]

theorem swap_perm {l l' : List ssa.SsaInstr} {j : Nat} (inside : j + 1 < l.length)
    (length' : l'.length = l.length)
    (at' : ∀ i, i < l'.length → l'[i]? = l[swapIdx j i]?) : l'.Perm l := by
  rw [swap_list inside length' at']
  conv_rhs => rw [swap_split inside]
  exact List.Perm.append_left _ (List.Perm.swap _ _ _)

theorem swap_map {β : Type} (φ : ssa.SsaInstr → β) {l l' : List ssa.SsaInstr} {j : Nat}
    (inside : j + 1 < l.length) (length' : l'.length = l.length)
    (at' : ∀ i, i < l'.length → l'[i]? = l[swapIdx j i]?)
    (same : φ (l[j]'(by omega)) = φ l[j + 1]) : l'.map φ = l.map φ := by
  rw [swap_list inside length' at']
  conv_rhs => rw [swap_split inside]
  simp only [List.map_append, List.map_cons, same]

/-- The blocks after a swap. -/
theorem SwapFacts.blocks_eq {f g : ssa.SsaFunction} {row : Nat} {blk blk' : ssa.SsaBlock}
    (blockAt : f.blocks.val[row]? = some blk)
    (others : ∀ b, b ≠ row → g.blocks.val[b]? = f.blocks.val[b]?)
    (at' : g.blocks.val[row]? = some blk') :
    g.blocks.val = f.blocks.val.set row blk' := by
  have hrow := (List.getElem?_eq_some_iff.mp blockAt).1
  apply List.ext_getElem?
  intro b
  by_cases hb : b = row
  · subst hb; rw [at', List.getElem?_set_self hrow]
  · rw [others b hb, List.getElem?_set_ne (Ne.symm hb)]


theorem perm_flatMap {α β : Type} (F : α → List β) {l1 l2 : List α} (h : l1.Perm l2) :
    (l1.flatMap F).Perm (l2.flatMap F) := by
  induction h with
  | nil => simp
  | cons x _ ih => simpa only [List.flatMap_cons] using ih.append_left (F x)
  | swap x y l =>
    simp only [List.flatMap_cons]
    rw [← List.append_assoc, ← List.append_assoc]
    exact List.Perm.append_right _ List.perm_append_comm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem flatMap_set_perm {α β : Type} (F : α → List β) :
    ∀ (l : List α) (i : Nat) (x : α) (hi : i < l.length), (F x).Perm (F l[i]) →
      ((l.set i x).flatMap F).Perm (l.flatMap F)
  | [], _, _, hi, _ => by simp at hi
  | a :: xs, 0, x, _, h => by
    simp only [List.set_cons_zero, List.flatMap_cons]
    exact h.append_right _
  | a :: xs, i + 1, x, hi, h => by
    simp only [List.set_cons_succ, List.flatMap_cons]
    exact (flatMap_set_perm F xs i x (by simpa using hi) h).append_left (F a)

theorem getElem_of_getElem?_eq {l l' : List ssa.SsaInstr} {i k : Nat} (hi : i < l'.length)
    (hk : k < l.length) (h : l'[i]? = l[k]?) : l'[i] = l[k] := by
  rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hk] at h
  exact Option.some.inj h

/-- The non-dominance facts after one swap. -/
theorem swap_basic {f g : ssa.SsaFunction} (sw : SwapFacts f g) (h : VerifiedFacts f)
    (rows : RowsFit f.blocks.val) :
    InstrsOnly f g ∧ StructOK g ∧ g.blocks.val.length < 2 ^ 32 ∧ (∃ pos, PosCert g pos) ∧
      RowsFit g.blocks.val ∧
      (∀ i (hv : i < f.blocks.val.length) (hw : i < g.blocks.val.length),
        blockSkeleton g.blocks.val[i] = blockSkeleton f.blocks.val[i]) ∧
      (g.blocks.val.flatMap verifierBlockDefinitions).Perm
        (f.blocks.val.flatMap verifierBlockDefinitions) := by
  obtain ⟨row, j, blk, l', leftDst, rightDst, lL, rL, lR, rR, exit, blockAt, inside, arithL,
    arithR, _, _, _, length', at', others, ⟨blk', hblk', hid, hpar, hterm, hins⟩, hlen, header⟩ := sw
  have heq := SwapFacts.blocks_eq blockAt others hblk'
  have hrow := (List.getElem?_eq_some_iff.mp blockAt).1
  have hblk : f.blocks.val[row] = blk := (List.getElem?_eq_some_iff.mp blockAt).2
  have hget : ∀ b (hf : b < f.blocks.val.length) (hg : b < g.blocks.val.length),
      g.blocks.val[b] = if row = b then blk' else f.blocks.val[b] := by
    intro b hf hg
    rw [List.getElem_of_eq heq hg, List.getElem_set]
  have hperm : l'.Perm blk.instrs.val := swap_perm inside length' at'
  have io : InstrsOnly f g := by
    refine ⟨header, hlen, fun b hf hg => ?_, fun b hf hg => ?_, fun b hf hg => ?_⟩ <;>
    · rw [hget b hf hg]
      split
      · rename_i e; subst e; rw [hblk]; first | exact hid | exact hpar | exact hterm
      · rfl
  have eL : edgeOf (blk.instrs.val[j]'(by omega)) = exit := arithL.edge
  have eR : edgeOf blk.instrs.val[j + 1] = exit := arithR.edge
  refine ⟨io, io.struct h.struct fun b hf hg ins hmem => ?_, by rw [hlen]; exact h.blocks, ?_, ?_, ?_, ?_⟩
  · rw [hget b hf hg] at hmem
    split at hmem
    · rename_i e; subst e; rw [hblk]; rw [hins] at hmem; exact hperm.subset hmem
    · exact hmem
  · obtain ⟨pos, hp⟩ := h.reds
    refine ⟨pos, fun b hb => ?_⟩
    have hbf : b < f.blocks.val.length := hlen ▸ hb
    obtain ⟨hpl, hne, s, hs, hlt⟩ := hp b hbf
    refine ⟨hpl, hne, s, ?_, fun t ht tin => hlt t ht (hlen ▸ tin)⟩
    rw [hget b hbf hb]
    split
    · rename_i e; subst e
      rw [hblk] at hs
      obtain ⟨first, hfirst, hcharge, hedges, htermT⟩ := hs
      have nL := arithL.not_charge
      have nR := arithR.not_charge
      have hlen' : blk'.instrs.val.length = blk.instrs.val.length := by rw [hins, length']
      have hat : ∀ i (hi : i < blk'.instrs.val.length),
          blk'.instrs.val[i] = blk.instrs.val[swapIdx j i]'(swapIdx_lt inside (hlen' ▸ hi)) := by
        intro i hi
        have hi' : i < l'.length := by rw [← hins]; exact hi
        have := getElem_of_getElem?_eq hi' (swapIdx_lt inside (hlen' ▸ hi)) (at' i hi')
        rw [← this]; simp only [hins]
      have notj : first ≠ j := by
        intro e; subst e
        exact nL (hcharge (by omega))
      have notj1 : first ≠ j + 1 := by
        intro e; subst e
        exact nR (hcharge inside)
      refine ⟨first, by omega, fun hr => ?_, fun j' hj' hle t ht => ?_, fun he => ?_⟩
      · rw [hat first hr]
        have : swapIdx j first = first := by unfold swapIdx; rw [if_neg notj, if_neg notj1]
        simp only [this]
        exact hcharge (by omega)
      · rw [hat j' hj'] at ht
        refine hedges _ (swapIdx_lt inside (hlen' ▸ hj')) ?_ t ht
        unfold swapIdx; split_ifs <;> omega
      · rw [hterm]; exact htermT (by omega)
    · exact hs
  · unfold RowsFit at rows ⊢
    rw [heq, List.map_set]
    have : (blk'.instrs.val.length + 1) = (f.blocks.val[row].instrs.val.length + 1) := by
      rw [hins, length', hblk]
    rw [this, show (f.blocks.val[row].instrs.val.length + 1) =
      (f.blocks.val.map fun blk => blk.instrs.val.length + 1)[row]'(by simpa using hrow) by simp,
      List.set_getElem_self]
    exact rows
  · intro i hv hw
    rw [hget i hv hw]
    split
    · rename_i e; subst e
      rw [hblk]
      unfold blockSkeleton
      rw [hterm, hins, swap_list inside length' at']
      conv_rhs => rw [swap_split inside]
      simp only [List.filterMap_append, List.filterMap_cons, eL, eR]
    · rfl
  · rw [heq]
    refine flatMap_set_perm _ _ _ _ hrow ?_
    rw [hblk]
    unfold verifierBlockDefinitions
    rw [hpar, hins]
    exact List.Perm.append_left _ (perm_flatMap _ hperm)

end BeamcProofs.Opt.Preserve
