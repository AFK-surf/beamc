import BeamcProofs.Opt.Preserve.MergeRows
/-
  Offsets along a merge chain.

  The segments of a row are those of its chain blocks, back to back: segment `s` of chain block
  `c` sits at row offset `chainOffset E l c + s`, where `E c` is `c`'s last segment offset. Two
  chain positions that land on the same row offset are equal or the end of one block and the
  start of a later one, with only empty-edged blocks in between; such positions are linked by
  the chain's `Jump` edges.
-/

namespace BeamcProofs.Opt.Preserve

open BeamcProofs.Opt.Extracted.MergeBlocksEntry (chainOffset)

/-- `c` is directly followed by `d` in `l`. -/
def Consec (l : List Nat) (c d : Nat) : Prop := ∃ pre post, l = pre ++ c :: d :: post

theorem consec_cons {l : List Nat} {c d : Nat} (a : Nat) (h : Consec l c d) : Consec (a :: l) c d := by
  obtain ⟨pre, post, rfl⟩ := h
  exact ⟨a :: pre, post, rfl⟩

theorem consec_head (a b : Nat) (l : List Nat) : Consec (a :: b :: l) a b := ⟨[], l, rfl⟩

theorem chainOffset_head (w : Nat → Nat) (a : Nat) (l : List Nat) : chainOffset w (a :: l) a = 0 := by
  simp [chainOffset]

theorem chainOffset_cons_ne (w : Nat → Nat) {a c : Nat} (l : List Nat) (h : a ≠ c) :
    chainOffset w (a :: l) c = w a + chainOffset w l c := by
  simp [chainOffset, h]

section Links

variable {α : Type} (N : Nat → Nat → α) (Mr : α → α → Prop) (E : Nat → Nat)

/-- From the end of the head, links reach the start of any later block at offset zero. -/
theorem head_links : ∀ (rest : List Nat) (a : Nat), (a :: rest).Nodup →
    (∀ c d, Consec (a :: rest) c d → Mr (N c (E c)) (N d 0)) →
    ∀ c, c ∈ rest → chainOffset E rest c = 0 → Relation.ReflTransGen Mr (N a (E a)) (N c 0)
  | [], _, _, _, c, hc, _ => by cases hc
  | b :: rest', a, hnd, links, c, hc, hz => by
    have step : Mr (N a (E a)) (N b 0) := links a b (consec_head a b rest')
    by_cases hbc : b = c
    · subst hbc; exact .single step
    · rw [chainOffset_cons_ne E rest' hbc] at hz
      have hc' : c ∈ rest' := by
        rcases List.mem_cons.mp hc with h | h
        · exact absurd h.symm hbc
        · exact h
      have ih := head_links rest' b (List.nodup_cons.mp hnd).2
        (fun c d h => links c d (consec_cons a h)) c hc' (by omega)
      have hb : N b (E b) = N b 0 := by rw [show E b = 0 by omega]
      rw [hb] at ih
      exact Relation.ReflTransGen.head step ih

/-- Positions of a chain that land on the same row offset are linked. -/
theorem chain_links : ∀ (l : List Nat), l.Nodup →
    (∀ c d, Consec l c d → Mr (N c (E c)) (N d 0)) →
    ∀ c1 c2 s1 s2, c1 ∈ l → c2 ∈ l → s1 ≤ E c1 → s2 ≤ E c2 →
      chainOffset E l c1 + s1 = chainOffset E l c2 + s2 →
      Relation.ReflTransGen Mr (N c1 s1) (N c2 s2) ∨ Relation.ReflTransGen Mr (N c2 s2) (N c1 s1)
  | [], _, _, _, _, _, _, h1, _, _, _, _ => by cases h1
  | a :: rest, hnd, links, c1, c2, s1, s2, h1, h2, hs1, hs2, he => by
    have hnd' := (List.nodup_cons.mp hnd)
    have links' : ∀ c d, Consec rest c d → Mr (N c (E c)) (N d 0) :=
      fun c d h => links c d (consec_cons a h)
    by_cases e1 : a = c1 <;> by_cases e2 : a = c2
    · subst e1; subst e2
      rw [chainOffset_head] at he
      have : s1 = s2 := by omega
      subst this; exact .inl .refl
    · subst e1
      have h2' : c2 ∈ rest := by
        rcases List.mem_cons.mp h2 with h | h
        · exact absurd h.symm e2
        · exact h
      rw [chainOffset_head, chainOffset_cons_ne E rest e2] at he
      have hz : chainOffset E rest c2 = 0 := by omega
      have hs1' : s1 = E a := by omega
      have hs2' : s2 = 0 := by omega
      subst hs1' hs2'
      exact .inl (head_links N Mr E rest a hnd links c2 h2' hz)
    · subst e2
      have h1' : c1 ∈ rest := by
        rcases List.mem_cons.mp h1 with h | h
        · exact absurd h.symm e1
        · exact h
      rw [chainOffset_head, chainOffset_cons_ne E rest e1] at he
      have hz : chainOffset E rest c1 = 0 := by omega
      have hs2' : s2 = E a := by omega
      have hs1' : s1 = 0 := by omega
      subst hs1' hs2'
      exact .inr (head_links N Mr E rest a hnd links c1 h1' hz)
    · have h1' : c1 ∈ rest := by
        rcases List.mem_cons.mp h1 with h | h
        · exact absurd h.symm e1
        · exact h
      have h2' : c2 ∈ rest := by
        rcases List.mem_cons.mp h2 with h | h
        · exact absurd h.symm e2
        · exact h
      rw [chainOffset_cons_ne E rest e1, chainOffset_cons_ne E rest e2] at he
      exact chain_links rest hnd'.2 links' c1 c2 s1 s2 h1' h2' hs1 hs2 (by omega)

end Links

/-- Two distinct chain blocks landing on the same row offset: the first ends there, the second
starts there, every instruction of the first comes before every instruction of the second, and
links lead from the first to the second. -/
theorem chain_order {α : Type} (N : Nat → Nat → α) (Mr : α → α → Prop) (W E : Nat → Nat) :
    ∀ (l : List Nat), l.Nodup →
    (∀ c d, Consec l c d → Mr (N c (E c)) (N d 0)) →
    ∀ c1 c2 s1 s2, c1 ∈ l → c2 ∈ l → c1 ≠ c2 → s1 ≤ E c1 → s2 ≤ E c2 →
      chainOffset E l c1 + s1 = chainOffset E l c2 + s2 →
      (chainOffset W l c1 + W c1 ≤ chainOffset W l c2 ∧ s1 = E c1 ∧ s2 = 0 ∧
          Relation.ReflTransGen Mr (N c1 s1) (N c2 s2)) ∨
      (chainOffset W l c2 + W c2 ≤ chainOffset W l c1 ∧ s2 = E c2 ∧ s1 = 0 ∧
          Relation.ReflTransGen Mr (N c2 s2) (N c1 s1))
  | [], _, _, _, _, _, _, h1, _, _, _, _, _ => by cases h1
  | a :: rest, hnd, links, c1, c2, s1, s2, h1, h2, hne, hs1, hs2, he => by
    have hnd' := (List.nodup_cons.mp hnd)
    have links' : ∀ c d, Consec rest c d → Mr (N c (E c)) (N d 0) :=
      fun c d h => links c d (consec_cons a h)
    by_cases e1 : a = c1 <;> by_cases e2 : a = c2
    · exact absurd (e1.symm.trans e2) hne
    · subst e1
      have h2' : c2 ∈ rest := by
        rcases List.mem_cons.mp h2 with h | h
        · exact absurd h.symm e2
        · exact h
      rw [chainOffset_head, chainOffset_cons_ne E rest e2] at he
      have hz : chainOffset E rest c2 = 0 := by omega
      have hs1' : s1 = E a := by omega
      have hs2' : s2 = 0 := by omega
      subst hs1' hs2'
      left
      rw [chainOffset_head, chainOffset_cons_ne W rest e2]
      exact ⟨by omega, rfl, rfl, head_links N Mr E rest a hnd links c2 h2' hz⟩
    · subst e2
      have h1' : c1 ∈ rest := by
        rcases List.mem_cons.mp h1 with h | h
        · exact absurd h.symm e1
        · exact h
      rw [chainOffset_head, chainOffset_cons_ne E rest e1] at he
      have hz : chainOffset E rest c1 = 0 := by omega
      have hs2' : s2 = E a := by omega
      have hs1' : s1 = 0 := by omega
      subst hs1' hs2'
      right
      rw [chainOffset_head, chainOffset_cons_ne W rest e1]
      exact ⟨by omega, rfl, rfl, head_links N Mr E rest a hnd links c1 h1' hz⟩
    · have h1' : c1 ∈ rest := by
        rcases List.mem_cons.mp h1 with h | h
        · exact absurd h.symm e1
        · exact h
      have h2' : c2 ∈ rest := by
        rcases List.mem_cons.mp h2 with h | h
        · exact absurd h.symm e2
        · exact h
      rw [chainOffset_cons_ne E rest e1, chainOffset_cons_ne E rest e2] at he
      rw [chainOffset_cons_ne W rest e1, chainOffset_cons_ne W rest e2]
      rcases chain_order N Mr W E rest hnd'.2 links' c1 c2 s1 s2 h1' h2' hne hs1 hs2 (by omega) with
        ⟨o, x, y, z⟩ | ⟨o, x, y, z⟩
      · exact .inl ⟨by omega, x, y, z⟩
      · exact .inr ⟨by omega, x, y, z⟩

/-- The last block of a chain ends at the end of the concatenation. -/
theorem chainOffset_last (w : Nat → Nat) : ∀ (l : List Nat) (L : Nat), l.Nodup →
    l.getLast? = some L → chainOffset w l L + w L = (l.map w).sum
  | [], _, _, h => by simp at h
  | [a], L, _, h => by
    simp at h; subst h; simp [chainOffset]
  | a :: b :: rest, L, hnd, h => by
    have hL : (b :: rest).getLast? = some L := by simpa using h
    have hmem : L ∈ b :: rest := List.mem_of_getLast? hL
    have hne : a ≠ L := fun e => (List.nodup_cons.mp hnd).1 (e ▸ hmem)
    rw [chainOffset_cons_ne w _ hne, List.map_cons, List.sum_cons]
    have := chainOffset_last w (b :: rest) L (List.nodup_cons.mp hnd).2 hL
    omega

/-- A chain block's instructions lie within the concatenation. -/
theorem chainOffset_le (w : Nat → Nat) : ∀ (l : List Nat) (c : Nat), c ∈ l →
    chainOffset w l c + w c ≤ (l.map w).sum
  | [], _, h => by cases h
  | a :: rest, c, h => by
    by_cases e : a = c
    · subst e; simp [chainOffset]
    · rw [chainOffset_cons_ne w _ e, List.map_cons, List.sum_cons]
      have h' : c ∈ rest := by
        rcases List.mem_cons.mp h with h | h
        · exact absurd h.symm e
        · exact h
      have := chainOffset_le w rest c h'
      omega

end BeamcProofs.Opt.Preserve
