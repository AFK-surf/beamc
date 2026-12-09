import BeamcProofs.Ssa.VerifyReds
/-
  Facts that survive deleting instructions from a block.

  A pass that only deletes instructions (and keeps every edge-carrying instruction and every
  charging `RedsCheck`) keeps the block's uncharged successors.
-/

namespace BeamcProofs.Opt.Preserve

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Ssa

theorem filter_take_getElem {α : Type} (p : α → Bool) (l : List α) (k : Nat) (hk : k < l.length)
    (hp : p l[k] = true) :
    ∃ h : ((l.take k).filter p).length < (l.filter p).length,
      (l.filter p)[((l.take k).filter p).length] = l[k] := by
  have split : l = l.take k ++ l[k] :: l.drop (k + 1) := by
    conv_lhs => rw [← List.take_append_drop k l]
    rw [List.drop_eq_getElem_cons hk]
  have hf : l.filter p = (l.take k).filter p ++ l[k] :: (l.drop (k + 1)).filter p := by
    conv_lhs => rw [split]
    rw [List.filter_append, List.filter_cons, if_pos hp]
  refine ⟨by rw [hf]; simp, ?_⟩
  simp only [hf]
  rw [List.getElem_append_right (by simp)]
  simp

theorem IsCharge.edge_none {ins : ssa.SsaInstr} (h : IsCharge ins) : edgeOf ins = none := by
  obtain ⟨c, rfl, _⟩ := h; rfl

/-- Deleting instructions that carry no edge and do not charge reductions keeps the uncharged
successors of a block. -/
theorem uncharged_filter {blk blk' : ssa.SsaBlock} {s : List Std.U32} (p : ssa.SsaInstr → Bool)
    (instrs : blk'.instrs.val = blk.instrs.val.filter p)
    (term : termTargets blk'.term = termTargets blk.term)
    (keep : ∀ ins ∈ blk.instrs.val, ((edgeOf ins).isSome ∨ IsCharge ins) → p ins = true)
    (h : UnchargedComplete blk s) : UnchargedComplete blk' s := by
  obtain ⟨first, hfirst, hcharge, hedges, hterm⟩ := h
  set l := blk.instrs.val with hl
  refine ⟨((l.take first).filter p).length, ?_, ?_, ?_, ?_⟩
  · rw [instrs]
    exact List.Sublist.length_le ((List.take_sublist _ _).filter p)
  · intro hr
    rw [List.getElem_of_eq instrs hr]
    by_cases hlt : first < l.length
    · have hc := hcharge hlt
      obtain ⟨_, he⟩ := filter_take_getElem p l first hlt (keep _ (List.getElem_mem _) (.inr hc))
      rw [he]; exact hc
    · have : first = l.length := by omega
      subst this
      have hr' := hr
      rw [instrs, List.take_length] at hr'
      exact absurd hr' (Nat.lt_irrefl _)
  · intro j hj hle t ht
    rw [List.getElem_of_eq instrs] at ht
    have hj' : j < (l.filter p).length := by rw [← instrs]; exact hj
    have hx : (l.filter p)[j] ∈ l.filter p := List.getElem_mem _
    by_cases hlt : j < ((l.take first).filter p).length
    · -- an element of the filtered prefix: an original instruction before `first`
      have heq : (l.filter p)[j] = ((l.take first).filter p)[j] := by
        have : (l.take first).filter p ++ (l.drop first).filter p = l.filter p := by
          rw [← List.filter_append, List.take_append_drop]
        simp only [← this]
        rw [List.getElem_append_left hlt]
      rw [heq] at ht
      have hm : ((l.take first).filter p)[j] ∈ l.take first :=
        (List.mem_filter.mp (List.getElem_mem _)).1
      obtain ⟨i, hi, hiv⟩ := List.getElem_of_mem hm
      have hi1 : i < l.length := by simp at hi; omega
      have hi2 : i ≤ first := by simp at hi; omega
      rw [List.getElem_take] at hiv
      exact hedges i hi1 hi2 t (by rw [hiv]; exact ht)
    · -- `j` is exactly the charging instruction, which carries no edge
      have hjeq : j = ((l.take first).filter p).length := by omega
      by_cases hlt2 : first < l.length
      · obtain ⟨_, he⟩ := filter_take_getElem p l first hlt2
          (keep _ (List.getElem_mem _) (.inr (hcharge hlt2)))
        subst hjeq
        rw [he, IsCharge.edge_none (hcharge hlt2)] at ht
        cases ht
      · have : first = l.length := by omega
        subst this
        rw [List.take_length] at hjeq
        omega
  · intro heq t ht
    rw [term] at ht
    apply hterm _ t ht
    by_contra hne
    have hlt : first < l.length := by omega
    obtain ⟨hb, _⟩ := filter_take_getElem p l first hlt
      (keep _ (List.getElem_mem _) (.inr (hcharge hlt)))
    rw [instrs] at heq
    omega

end BeamcProofs.Opt.Preserve
