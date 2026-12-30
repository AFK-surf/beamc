import BeamcProofs.Opt.Preserve.MergeDom
import BeamcProofs.Opt.Extracted.MergeBlocksMotion
/-
  The rows of a `merge_blocks` splice, block by block.

  A live row `r` concatenates the instructions of its chain `r = c₀, …, cₘ`; instruction `j` of
  the row is instruction `k` of some chain block `c`, at `j = chainOffset w l c + k`, and its
  segment offset is the number of edge-carrying instructions in the chain blocks before `c`
  plus `c`'s own offset. An absorbed row is empty. No side exit and no terminator of a chain's
  last block enters an absorbed row.
-/

namespace BeamcProofs.Opt.Preserve

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Ssa
open BeamcProofs.Opt.Extracted.MergeBlocksPreds (sideExit exitTargets armTargets blockTargets
  armTargets_jump)
open BeamcProofs.Opt.Extracted.MergeBlocksEntry (Spliced ChainLink sourceInstrs chainOffset
  chainOffset_next predecessor_in_chain)

/-! ### Offsets in a concatenation -/

theorem segOffset_append_left {A B : List ssa.SsaInstr} {k : Nat} (hk : k ≤ A.length) :
    segOffset (A ++ B) k = segOffset A k := by
  unfold segOffset
  rw [List.take_append, Nat.sub_eq_zero_of_le hk]
  simp

theorem segOffset_append (A B : List ssa.SsaInstr) (k : Nat) :
    segOffset (A ++ B) (A.length + k) = segOffset A A.length + segOffset B k := by
  unfold segOffset
  rw [List.take_append, List.take_of_length_le (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
    List.map_append, List.sum_append, List.take_length]

/-- Instruction `j` of a concatenated chain is instruction `k` of one chain block. -/
theorem flatMap_index_decomp (S : Nat → List ssa.SsaInstr) :
    ∀ (l : List Nat), l.Nodup → ∀ j, j < (l.flatMap S).length →
      ∃ c ∈ l, ∃ k < (S c).length, j = chainOffset (fun d => (S d).length) l c + k ∧
        (l.flatMap S)[j]? = (S c)[k]?
  | [], _, j, hj => by simp at hj
  | d :: rest, hnd, j, hj => by
    rw [List.flatMap_cons] at hj ⊢
    by_cases hjd : j < (S d).length
    · exact ⟨d, List.mem_cons_self .., j, hjd, by simp [chainOffset],
        by rw [List.getElem?_append_left hjd]⟩
    · obtain ⟨hdn, hnd'⟩ := List.nodup_cons.mp hnd
      simp only [List.length_append] at hj
      obtain ⟨c, hc, k, hk, hj', hget⟩ := flatMap_index_decomp S rest hnd' (j - (S d).length) (by omega)
      have hcd : d ≠ c := fun e => hdn (e ▸ hc)
      refine ⟨c, List.mem_cons_of_mem _ hc, k, hk, ?_, ?_⟩
      · simp only [chainOffset, hcd, ite_false]; omega
      · rw [List.getElem?_append_right (by omega)]; exact hget

/-- The segment offset of instruction `k` of chain block `c` inside the concatenated chain. -/
theorem flatMap_segOffset_at (S : Nat → List ssa.SsaInstr) :
    ∀ (l : List Nat) (c k : Nat), c ∈ l → k ≤ (S c).length →
      segOffset (l.flatMap S) (chainOffset (fun d => (S d).length) l c + k) =
        chainOffset (fun d => segOffset (S d) (S d).length) l c + segOffset (S c) k
  | [], _, _, h, _ => by cases h
  | d :: rest, c, k, member, hk => by
    rw [List.flatMap_cons]
    by_cases same : d = c
    · subst same
      simp only [chainOffset, ite_true, Nat.zero_add]
      exact segOffset_append_left hk
    · have inRest : c ∈ rest := by
        rcases List.mem_cons.mp member with h | h
        · exact (same h.symm).elim
        · exact h
      simp only [chainOffset, same, ite_false]
      rw [Nat.add_assoc, segOffset_append, flatMap_segOffset_at S rest c k inRest hk]
      omega

/-- Consecutive chain blocks: the edge count before `d` is the count before `c` plus `c`'s. -/
theorem chainSegOffset_next (S : Nat → List ssa.SsaInstr) (pre post : List Nat) (c d : Nat)
    (distinct : (pre ++ c :: d :: post).Nodup) :
    chainOffset (fun x => segOffset (S x) (S x).length) (pre ++ c :: d :: post) d =
      chainOffset (fun x => segOffset (S x) (S x).length) (pre ++ c :: d :: post) c +
        segOffset (S c) (S c).length :=
  chainOffset_next _ pre c d post distinct

/-! ### Rows of a splice -/

theorem sourceInstrs_at {fs : ssa.SsaFunction} {c : Nat} (hc : c < fs.blocks.val.length) :
    sourceInstrs fs c = (fs.blocks.val[c]'hc).instrs.val := by
  simp [sourceInstrs, List.getElem?_eq_getElem hc]

/-- A row is either absorbed (empty, no parameters, `Unreachable`) or the concatenation of its
live chain, ending in the chain's last terminator. -/
theorem spliced_row {fs : ssa.SsaFunction} {preds : alloc.vec.Vec U32}
    {rows : alloc.vec.Vec ssa.SsaBlock} {chains : Nat → List Nat}
    (held : Spliced fs preds rows chains) {r : Nat} (hr : r < rows.val.length) :
    (chains r = [] ∧ (rows.val[r]'hr).params.val = [] ∧ (rows.val[r]'hr).term = .Unreachable ∧
        (rows.val[r]'hr).instrs.val = []) ∨
    ∃ (rest : List Nat) (L : Nat) (hL : L < fs.blocks.val.length) (hr' : r < fs.blocks.val.length),
      chains r = r :: rest ∧ (r :: rest).getLast? = some L ∧
      (rows.val[r]'hr).term = (fs.blocks.val[L]'hL).term ∧
      (rows.val[r]'hr).params = (fs.blocks.val[r]'hr').params ∧
      (rows.val[r]'hr).instrs.val = (r :: rest).flatMap (sourceInstrs fs) := by
  have atRow := List.getElem?_eq_getElem hr
  have hin := held.instrs r _ atRow
  rcases held.shape r _ atRow with ⟨empty, ep, et⟩ |
    ⟨rest, L, lastBlk, blk, chain, last, atL, term, atR, params, _⟩
  · exact .inl ⟨empty, ep, et, by rw [hin, empty]; rfl⟩
  · obtain ⟨hL, eL⟩ := List.getElem?_eq_some_iff.mp atL
    obtain ⟨hr', eR⟩ := List.getElem?_eq_some_iff.mp atR
    exact .inr ⟨rest, L, hL, hr', chain, last, by rw [term, eL], by rw [params, eR],
      by rw [hin, chain]⟩

theorem edgeOf_eq_sideExit (ins : ssa.SsaInstr) : edgeOf ins = sideExit ins := by
  cases ins <;> rfl

/-- No side exit enters an absorbed row. -/
theorem exit_target_kept {fs : ssa.SsaFunction} {chains : Nat → List Nat}
    (incoming : AbsorbedIncoming fs chains) {x : Nat} (hx : x < fs.blocks.val.length) {k : Nat}
    (hk : k < (fs.blocks.val[x]'hx).instrs.val.length) {t : ssa.BlockId}
    (he : edgeOf ((fs.blocks.val[x]'hx).instrs.val[k]'hk) = some t)
    (ht : t.val < fs.blocks.val.length) : chains t.val ≠ [] := by
  intro gone
  obtain ⟨_, p, blkP, _, _, atP, _, _, others, noExit⟩ := incoming t.val ht gone
  have exit : t.val ∈ exitTargets (fs.blocks.val[x]'hx) := by
    unfold exitTargets
    refine List.mem_filterMap.mpr ⟨_, List.getElem_mem hk, ?_⟩
    rw [← edgeOf_eq_sideExit, he]
    rfl
  by_cases same : x = p
  · subst same
    have := (List.getElem?_eq_some_iff.mp atP).2
    rw [this] at exit
    exact noExit exit
  · exact others x _ (List.getElem?_eq_getElem hx) same (List.mem_append_left _ exit)

/-- In a duplicate-free list, the last element is followed by nothing. -/
theorem last_not_followed {l l₁ l₂ : List Nat} {o c : Nat}
    (distinct : l.Nodup) (split : l = l₁ ++ o :: c :: l₂) (last : l.getLast? = some o) : False := by
  subst split
  have lastTail : (l₁ ++ o :: c :: l₂).getLast? = (c :: l₂).getLast? := by
    rw [show l₁ ++ o :: c :: l₂ = (l₁ ++ [o]) ++ (c :: l₂) by simp,
      List.getLast?_append_of_ne_nil _ (by simp)]
  rw [lastTail] at last
  have inTail : o ∈ c :: l₂ := List.mem_of_getLast? last
  have parts := List.nodup_append.mp (show (l₁ ++ [o] ++ c :: l₂).Nodup by simpa using distinct)
  exact parts.2.2 o (by simp) o inTail rfl

/-- The terminator of a chain's last block enters no absorbed row: that row's only entry is the
`Jump` of its chain predecessor, which is followed in its chain. -/
theorem last_target_kept {fs : ssa.SsaFunction} {preds : alloc.vec.Vec U32}
    {rows : alloc.vec.Vec ssa.SsaBlock} {chains : Nat → List Nat}
    (held : Spliced fs preds rows chains) (incoming : AbsorbedIncoming fs chains)
    (armsOk : ∀ blk ∈ fs.blocks.val, ∃ arms, opt.ir.term_arms blk.term (alloc.vec.Vec.new _) = ok arms)
    {r : Nat} {rest : List Nat} {L : Nat} (chain : chains r = r :: rest)
    (last : (r :: rest).getLast? = some L) (hL : L < fs.blocks.val.length) {t : ssa.BlockId}
    (htm : t ∈ termTargets (fs.blocks.val[L]'hL).term) (ht : t.val < fs.blocks.val.length) :
    chains t.val ≠ [] := by
  intro gone
  obtain ⟨_, p, blkP, _, _, atP, _, _, others, _⟩ := incoming t.val ht gone
  -- the chain predecessor of `t`
  obtain ⟨r', member'⟩ := held.cover t.val ht
  have hr' := (held.inside r' t.val member').1
  have hrows : r' < rows.val.length := by rw [held.length]; exact hr'
  rcases spliced_row held hrows with ⟨empty, _⟩ | ⟨rest', _, _, _, chain', _⟩
  · rw [empty] at member'; cases member'
  have notHead : t.val ≠ r' := by
    intro e; rw [e] at gone; rw [gone] at chain'; cases chain'
  have inRest : t.val ∈ rest' := by
    rw [chain'] at member'
    rcases List.mem_cons.mp member' with h | h
    · exact (notHead h).elim
    · exact h
  have linked := held.links r'
  rw [chain'] at linked
  obtain ⟨l₁, q, l₂, split, ⟨blkQ, target', args', atQ, jumpQ, namedQ, _, _⟩⟩ :=
    predecessor_in_chain linked inRest
  have hqp : q = p := by
    by_contra hne
    apply others q blkQ atQ hne
    apply List.mem_append_right
    rw [jumpQ, armTargets_jump, namedQ]
    exact List.mem_singleton_self _
  have hLp : L = p := by
    by_contra hne
    apply others L _ (List.getElem?_eq_getElem hL) hne
    apply List.mem_append_right
    obtain ⟨arms, hrun⟩ := armsOk _ (List.getElem_mem hL)
    exact termTarget_arm hrun htm
  subst hqp
  subst hLp
  have inR : L ∈ chains r := by rw [chain]; exact List.mem_of_getLast? last
  have inR' : L ∈ chains r' := by rw [chain', split]; simp
  cases held.unique L r r' inR inR'
  have distinct := held.distinct r
  rw [chain'] at distinct
  rw [chain] at chain'
  have lastR : (r :: rest').getLast? = some L := by
    have := List.cons.inj chain'
    rw [← this.2]; exact last
  exact last_not_followed distinct split lastR

end BeamcProofs.Opt.Preserve
