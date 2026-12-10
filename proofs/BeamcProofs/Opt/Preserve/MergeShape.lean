import BeamcProofs.Opt.Preserve.MergeRows
import BeamcProofs.Opt.Preserve.PruneUses
/-
  The structural facts of a `merge_blocks` splice: the output keeps the header, every edge
  enters a kept row with that row's own parameters, the reduction ranking, the row budget, and
  `build_segments` still succeeds.

  Reductions: a live row's early-exit list concatenates its chain blocks' lists up to the first
  block holding a charge. A charge-free chain block ends in an uncharged `Jump` to the next one,
  so ranks increase along the chain (`chain_uc`).
-/

namespace BeamcProofs.Opt.Preserve

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Ssa
open BeamcProofs.Opt.Extracted
open BeamcProofs.Opt.Extracted.MergeBlocksEntry (Spliced ChainLink sourceInstrs width)

/-! ### Sums over the rows -/

theorem sum_by_index' {α : Type} (items : List α) (g : α → Nat) :
    (items.map g).sum =
      ((List.range items.length).map (fun r => ((items[r]?).map g).getD 0)).sum := by
  induction items with
  | nil => simp
  | cons item rest ih =>
    simp only [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map, List.sum_cons, ih,
      List.getElem?_cons_zero, Option.map_some, Option.getD_some, Function.comp_def,
      List.getElem?_cons_succ]

theorem sum_map_le {l : List Nat} {F G : Nat → Nat} (h : ∀ x ∈ l, F x ≤ G x) :
    (l.map F).sum ≤ (l.map G).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    have := h a (List.mem_cons_self ..)
    have := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    omega

theorem sum_add_const (l : List Nat) (F : Nat → Nat) (K : Nat) :
    (l.map (fun r => F r + K)).sum = (l.map F).sum + l.length * K := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; ring

theorem sum_flatMap' (l : List Nat) (chains : Nat → List Nat) (Φ : Nat → Nat) :
    ((l.flatMap chains).map Φ).sum = (l.map (fun r => ((chains r).map Φ).sum)).sum := by
  induction l with
  | nil => rfl
  | cons r rest ih => simp only [List.flatMap_cons, List.map_append, List.sum_append, ih,
      List.map_cons, List.sum_cons]

/-- A row quantity bounded by its chain's sum (plus `K`) sums to at most the blocks' sum. -/
theorem rows_sum_le {fs : ssa.SsaFunction} {preds : alloc.vec.Vec U32}
    {rows : alloc.vec.Vec ssa.SsaBlock} {chains : Nat → List Nat}
    (held : Spliced fs preds rows chains) (F : ssa.SsaBlock → Nat) (Φ : Nat → Nat) (K : Nat)
    (hF : ∀ r (hr : r < rows.val.length), F (rows.val[r]'hr) ≤ ((chains r).map Φ).sum + K) :
    (rows.val.map F).sum ≤
      ((List.range fs.blocks.val.length).map Φ).sum + fs.blocks.val.length * K := by
  rw [sum_by_index', held.length]
  calc ((List.range fs.blocks.val.length).map (fun r => ((rows.val[r]?).map F).getD 0)).sum
      ≤ ((List.range fs.blocks.val.length).map (fun r => ((chains r).map Φ).sum + K)).sum := by
        apply sum_map_le
        intro r hr
        have hr' : r < rows.val.length := by rw [held.length]; exact List.mem_range.mp hr
        simp only [List.getElem?_eq_getElem hr', Option.map_some, Option.getD_some]
        exact hF r hr'
    _ = _ := by
        rw [sum_add_const, List.length_range, ← sum_flatMap', (held.perm.map Φ).sum_eq]

/-! ### Reductions along a chain -/

/-- `UnchargedComplete` of a straight-line instruction list ending in `term`. -/
def ChainUC (instrs : List ssa.SsaInstr) (term : ssa.SsaTerm) (s : List Std.U32) : Prop :=
  ∃ first : Nat, first ≤ instrs.length ∧
    (∀ hr : first < instrs.length, IsCharge instrs[first]) ∧
    (∀ j (hj : j < instrs.length), j ≤ first → ∀ t, edgeOf instrs[j] = some t → t ∈ s) ∧
    (first = instrs.length → ∀ t ∈ termTargets term, t ∈ s)

theorem getD_val {pos : List Std.U32} {i : Nat} (h : i < pos.length) :
    (pos.getD i 0#u32).val = (pos[i]'h).val := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

theorem chain_cons_cons {R : Nat → Nat → Prop} {a b : Nat} {l : List Nat}
    (h : List.IsChain R (a :: b :: l)) : R a b ∧ List.IsChain R (b :: l) := by
  cases h with
  | cons_cons hr ht => exact ⟨hr, ht⟩

/-- A chain's concatenated code has an early-exit list whose targets outrank its head. -/
theorem chain_uc {fs : ssa.SsaFunction} {preds : alloc.vec.Vec U32} {pos : List Std.U32}
    (hp : PosCert fs pos) :
    ∀ (l : List Nat) (c L : Nat) (hL : L < fs.blocks.val.length),
      List.IsChain (ChainLink fs preds) (c :: l) → (∀ d ∈ c :: l, d < fs.blocks.val.length) →
      (c :: l).getLast? = some L →
      ∃ s, ChainUC ((c :: l).flatMap (sourceInstrs fs)) (fs.blocks.val[L]'hL).term s ∧
        ∀ t ∈ s, t.val < fs.blocks.val.length →
          (pos.getD c 0#u32).val < (pos.getD t.val 0#u32).val := by
  intro l
  induction l with
  | nil =>
    intro c L hL _ inside last
    simp only [List.getLast?_singleton, Option.some.injEq] at last
    subst last
    obtain ⟨hpc, _, s, huc, hord⟩ := hp c hL
    refine ⟨s, ?_, fun t ht htn => ?_⟩
    · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, sourceInstrs_at hL]
      exact huc
    · obtain ⟨htp, hlt⟩ := hord t ht htn
      rw [getD_val hpc, getD_val htp]; exact hlt
  | cons d rest ih =>
    intro c L hL chain inside last
    obtain ⟨link, chain'⟩ := chain_cons_cons chain
    have hc := inside c (List.mem_cons_self ..)
    have hd := inside d (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    obtain ⟨s', uc', ord'⟩ := ih d L hL chain' (fun x hx => inside x (List.mem_cons_of_mem _ hx))
      (by rw [List.getLast?_cons_cons] at last; exact last)
    obtain ⟨hpc, _, s, ⟨first, hfirst, hcharge, hedges, hterm⟩, hord⟩ := hp c hc
    obtain ⟨blk, target, args, atC, jump, named, _, _⟩ := link
    have hblk : fs.blocks.val[c]'hc = blk := (List.getElem?_eq_some_iff.mp atC).2
    have hflat : (c :: d :: rest).flatMap (sourceInstrs fs) =
        (fs.blocks.val[c]'hc).instrs.val ++ (d :: rest).flatMap (sourceInstrs fs) := by
      rw [List.flatMap_cons, sourceInstrs_at hc]
    rw [hflat]
    by_cases hf : first < (fs.blocks.val[c]'hc).instrs.val.length
    · refine ⟨s, ⟨first, by simp; omega, fun hr => ?_, fun j hj hjf t he => ?_,
        fun heq => by simp at heq; omega⟩, fun t ht htn => ?_⟩
      · rw [List.getElem_append_left hf]; exact hcharge hf
      · have hjc : j < (fs.blocks.val[c]'hc).instrs.val.length := by omega
        rw [List.getElem_append_left hjc] at he
        exact hedges j hjc hjf t he
      · obtain ⟨htp, hlt⟩ := hord t ht htn
        rw [getD_val hpc, getD_val htp]; exact hlt
    · have hfeq : first = (fs.blocks.val[c]'hc).instrs.val.length := by omega
      have htarget : target ∈ s := hterm hfeq target (by rw [hblk, jump]; simp [termTargets])
      have hcd : (pos.getD c 0#u32).val < (pos.getD d 0#u32).val := by
        obtain ⟨htp, hlt⟩ := hord target htarget (by rw [named]; exact hd)
        rw [getD_val hpc, ← named, getD_val htp]; exact hlt
      obtain ⟨first', hfirst', hcharge', hedges', hterm'⟩ := uc'
      refine ⟨s ++ s', ⟨(fs.blocks.val[c]'hc).instrs.val.length + first',
        by rw [List.length_append]; omega,
        fun hr => ?_, fun j hj hjf t he => ?_, fun heq t ht => ?_⟩, fun t ht htn => ?_⟩
      · rw [List.getElem_append_right (by omega)]
        simp only [Nat.add_sub_cancel_left]
        exact hcharge' (by rw [List.length_append] at hr; omega)
      · by_cases hjc : j < (fs.blocks.val[c]'hc).instrs.val.length
        · rw [List.getElem_append_left hjc] at he
          exact List.mem_append_left _ (hedges j hjc (by omega) t he)
        · rw [List.getElem_append_right (by omega)] at he
          exact List.mem_append_right _
            (hedges' _ (by rw [List.length_append] at hj; omega) (by omega) t he)
      · exact List.mem_append_right _ (hterm' (by rw [List.length_append] at heq; omega) t ht)
      · rcases List.mem_append.mp ht with ht | ht
        · obtain ⟨htp, hlt⟩ := hord t ht htn
          rw [getD_val hpc, getD_val htp]; exact hlt
        · have := ord' t ht htn
          omega

/-! ### Edges into kept rows -/

section Splice

variable {fs g : ssa.SsaFunction} {preds : alloc.vec.Vec U32} {chains : Nat → List Nat}

theorem edgeOK_kept (held : Spliced fs preds g.blocks chains) (hvt : g.val_types = fs.val_types)
    {t : ssa.BlockId} {args : List ssa.ValId} (live : chains t.val ≠ []) (h : EdgeOK fs t args) :
    EdgeOK g t args := by
  obtain ⟨ht, hlen, hty⟩ := h
  have hg : t.val < g.blocks.val.length := by rw [held.length]; exact ht
  have hpar : (g.blocks.val[t.val]'hg).params = (fs.blocks.val[t.val]'ht).params := by
    rcases spliced_row held hg with ⟨empty, _⟩ | ⟨_, _, _, _, _, _, _, params, _⟩
    · exact (live empty).elim
    · exact params
  refine ⟨hg, by rw [hpar]; exact hlen, fun k hk hk' => ?_⟩
  have hk'' : k < (fs.blocks.val[t.val]'ht).params.val.length := by
    have := hpar; rw [this] at hk'; exact hk'
  obtain ⟨ha, hp, he⟩ := hty k hk hk''
  have e1 : (g.blocks.val[t.val]'hg).params.val[k]'hk' =
      (fs.blocks.val[t.val]'ht).params.val[k]'hk'' := by
    simp only [hpar]
  refine ⟨by rw [hvt]; exact ha, by rw [e1, hvt]; exact hp, ?_⟩
  simp only [e1, hvt]
  exact he

theorem termOK_kept (held : Spliced fs preds g.blocks chains) (hvt : g.val_types = fs.val_types)
    {T : ssa.SsaTerm} (h : TermOK fs T) (live : ∀ y ∈ termTargets T, chains y.val ≠ []) :
    TermOK g T := by
  cases T with
  | Jump d args => exact edgeOK_kept held hvt (live d (by simp [termTargets])) h
  | Branch c a aa b ba =>
    obtain ⟨⟨hc, hcb⟩, ea, eb⟩ := h
    exact ⟨⟨by rw [hvt]; exact hc, by simp only [hvt]; exact hcb⟩,
      edgeOK_kept held hvt (live a (by simp [termTargets])) ea,
      edgeOK_kept held hvt (live b (by simp [termTargets])) eb⟩
  | Switch v k cases d da =>
    obtain ⟨hcs, hd⟩ := h
    refine ⟨fun c hc => edgeOK_kept held hvt (live c.target ?_) (hcs c hc),
      edgeOK_kept held hvt (live d (by simp [termTargets])) hd⟩
    simp only [termTargets, List.mem_append, List.mem_map]
    exact .inl ⟨c, hc, rfl⟩
  | _ => exact h

theorem excOK_kept (held : Spliced fs preds g.blocks chains) {ins : ssa.SsaInstr}
    (h : ExcOK fs ins) : ExcOK g ins := by
  intro t he
  obtain ⟨ht, hp⟩ := h t he
  have hg : t.val < g.blocks.val.length := by rw [held.length]; exact ht
  refine ⟨hg, ?_⟩
  rcases spliced_row held hg with ⟨_, ep, _⟩ | ⟨_, _, _, _, _, _, _, params, _⟩
  · exact ep
  · rw [params]; exact hp

/-! ### The facts -/

theorem splice_struct (held : Spliced fs preds g.blocks chains) (hs : StructOK fs)
    (header : g = { fs with blocks := g.blocks })
    (ids : ∀ r (hr : r < g.blocks.val.length) (hr' : r < fs.blocks.val.length),
      g.blocks.val[r].id = fs.blocks.val[r].id)
    (incoming : AbsorbedIncoming fs chains)
    (armsOk : ∀ blk ∈ fs.blocks.val, ∃ arms, opt.ir.term_arms blk.term (alloc.vec.Vec.new _) = ok arms) :
    StructOK g := by
  have hvt : g.val_types = fs.val_types := by
    have := congrArg ssa.SsaFunction.val_types header; exact this
  have hpt : g.param_types = fs.param_types := by
    have := congrArg ssa.SsaFunction.param_types header; exact this
  have har : g.arity = fs.arity := by
    have := congrArg ssa.SsaFunction.arity header; exact this
  obtain ⟨⟨h0, hids, hpar, hptl, hty⟩, hblocks⟩ := hs
  have hg0 : 0 < g.blocks.val.length := by rw [held.length]; exact h0
  have hpar0 : (g.blocks.val[0]'hg0).params = (fs.blocks.val[0]'h0).params := by
    rcases spliced_row held hg0 with ⟨empty, _⟩ | ⟨_, _, _, _, _, _, _, params, _⟩
    · exact absurd rfl (incoming 0 h0 empty).1
    · exact params
  refine ⟨⟨hg0, fun b hb => ?_, ?_, ?_, ?_⟩, fun b hb => ⟨?_, fun i hi => ?_⟩⟩
  · have hbf : b < fs.blocks.val.length := by rw [← held.length]; exact hb
    rw [ids b hb hbf]; exact hids b hbf
  · rw [hpar0, har]; exact hpar
  · rw [hpt, har]; exact hptl
  · intro k hk hk'
    have hk1 : k < (fs.blocks.val[0]'h0).params.val.length := by
      have := hpar0; rw [this] at hk; exact hk
    have hk2 : k < fs.param_types.val.length := by rw [← hpt]; exact hk'
    obtain ⟨hv, he⟩ := hty k hk1 hk2
    have e1 : (g.blocks.val[0]'hg0).params.val[k]'hk = (fs.blocks.val[0]'h0).params.val[k]'hk1 := by
      simp only [hpar0]
    refine ⟨by rw [e1, hvt]; exact hv, ?_⟩
    simp only [e1, hvt, hpt]
    exact he
  · rcases spliced_row held hb with ⟨_, _, et, _⟩ | ⟨rest, L, hL, _, chain, last, term, _, _⟩
    · rw [et]; trivial
    · rw [term]
      exact termOK_kept held hvt (hblocks L hL).1 (fun y hy =>
        last_target_kept held incoming armsOk chain last hL hy (termTargets_lt (hblocks L hL).1 hy))
  · rcases spliced_row held hb with ⟨_, _, _, ei⟩ | ⟨rest, L, hL, _, chain, last, _, _, hinstr⟩
    · have := hi; simp only [ei, List.length_nil] at this; omega
    · have hmem : (g.blocks.val[b]'hb).instrs.val[i] ∈ (b :: rest).flatMap (sourceInstrs fs) := by
        rw [← hinstr]; exact List.getElem_mem hi
      obtain ⟨c, hc, hins⟩ := List.mem_flatMap.mp hmem
      have hcn := (held.inside b c (by rw [chain]; exact hc)).2
      rw [sourceInstrs_at hcn] at hins
      obtain ⟨k, hk, hk'⟩ := List.getElem_of_mem hins
      rw [← hk']
      exact excOK_kept held ((hblocks c hcn).2 k hk)

theorem splice_posCert (held : Spliced fs preds g.blocks chains) {pos : List Std.U32}
    (hp : PosCert fs pos) : PosCert g pos := by
  intro b hb
  have hbf : b < fs.blocks.val.length := by rw [← held.length]; exact hb
  obtain ⟨hpb, hne, _⟩ := hp b hbf
  refine ⟨hpb, hne, ?_⟩
  rcases spliced_row held hb with ⟨_, _, et, ei⟩ | ⟨rest, L, hL, _, chain, last, term, _, hinstr⟩
  · refine ⟨[], ⟨0, Nat.zero_le _, fun hr => ?_, fun j hj => ?_, fun _ t ht => ?_⟩,
      fun t ht => by simp at ht⟩
    · have := hr; simp only [ei, List.length_nil] at this; omega
    · have := hj; simp only [ei, List.length_nil] at this; omega
    · rw [et] at ht; simp [termTargets] at ht
  · have linked := held.links b
    rw [chain] at linked
    obtain ⟨s, uc, ord⟩ := chain_uc hp rest b L hL linked
      (fun d hd => (held.inside b d (by rw [chain]; exact hd)).2) last
    refine ⟨s, ?_, fun t ht htn => ?_⟩
    · show ChainUC (g.blocks.val[b]'hb).instrs.val (g.blocks.val[b]'hb).term s
      rw [hinstr, term]; exact uc
    · have htf : t.val < fs.blocks.val.length := by rw [← held.length]; exact htn
      obtain ⟨htp, _⟩ := hp t.val htf
      refine ⟨htp, ?_⟩
      have := ord t ht htf
      rw [getD_val hpb, getD_val htp] at this
      exact this

/-! ### Segment counts -/

def edgeCnt (fs : ssa.SsaFunction) (c : Nat) : Nat := ((sourceInstrs fs c).filterMap edgeOf).length

def termCnt (fs : ssa.SsaFunction) (c : Nat) : Nat :=
  ((fs.blocks.val[c]?).map (fun b => (termTargets b.term).length)).getD 0

theorem row_edges (l : List Nat) (fs : ssa.SsaFunction) :
    ((l.flatMap (sourceInstrs fs)).filterMap edgeOf).length = (l.map (edgeCnt fs)).sum := by
  rw [List.filterMap_flatMap, List.length_flatMap]
  rfl

theorem two_sum_le (l : List Nat) (E T : Nat → Nat) :
    2 * (l.map E).sum ≤ (l.map (fun c => 2 * E c + T c)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons]; omega

theorem chain_sum_le {l : List Nat} {L : Nat} (hL : L ∈ l) (E T : Nat → Nat) :
    2 * (l.map E).sum + T L ≤ (l.map (fun c => 2 * E c + T c)).sum := by
  induction l with
  | nil => cases hL
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hL with rfl | hL'
    · have := two_sum_le l E T; omega
    · have := ih hL'; omega

theorem splice_segs_le (held : Spliced fs preds g.blocks chains) :
    blockBase g g.blocks.val.length ≤ blockBase fs fs.blocks.val.length := by
  rw [← segBase_eq_blockBase, ← segBase_eq_blockBase]
  unfold segBase
  rw [List.take_length, List.take_length]
  have hrows := rows_sum_le held segCount (edgeCnt fs) 1 (fun r hr => by
    rcases spliced_row held hr with ⟨empty, _, _, ei⟩ | ⟨rest, L, hL, _, chain, last, _, _, hinstr⟩
    · simp [segCount, ei, empty]
    · rw [segCount, hinstr, row_edges, chain])
  refine le_trans hrows (le_of_eq ?_)
  have : (List.range fs.blocks.val.length).map (fun c => edgeCnt fs c + 1) =
      (List.range fs.blocks.val.length).map
        (fun i => (fs.blocks.val[i]?.map segCount).getD 0) := by
    apply List.map_congr_left
    intro c hc
    have hc' := List.mem_range.mp hc
    simp only [List.getElem?_eq_getElem hc', Option.map_some, Option.getD_some, segCount, edgeCnt,
      sourceInstrs_at hc']
  rw [range_map_getD] at this
  rw [← this, sum_add_const, List.length_range, Nat.mul_one]

theorem splice_slist_le (held : Spliced fs preds g.blocks chains) (hs : StructOK fs)
    (hsg : StructOK g) : slistCount g.blocks.val ≤ slistCount fs.blocks.val := by
  rw [slistCount_eq, slistCount_eq]
  have hrows := rows_sum_le held (blockCount g.blocks.val.length)
    (fun c => 2 * edgeCnt fs c + termCnt fs c) 0 (fun r hr => by
      rw [blockCount_struct hsg hr, Nat.add_zero]
      rcases spliced_row held hr with ⟨empty, _, et, ei⟩ | ⟨rest, L, hL, _, chain, last, term, _, hinstr⟩
      · simp [ei, et, termTargets, empty]
      · rw [hinstr, row_edges, term, chain]
        have hT : (termTargets (fs.blocks.val[L]'hL).term).length = termCnt fs L := by
          simp [termCnt, List.getElem?_eq_getElem hL]
        rw [hT]
        exact chain_sum_le (List.mem_of_getLast? last) _ _)
  refine le_trans hrows (le_of_eq ?_)
  have : (List.range fs.blocks.val.length).map (fun c => 2 * edgeCnt fs c + termCnt fs c) =
      (List.range fs.blocks.val.length).map
        (fun i => (fs.blocks.val[i]?.map (blockCount fs.blocks.val.length)).getD 0) := by
    apply List.map_congr_left
    intro c hc
    have hc' := List.mem_range.mp hc
    simp only [List.getElem?_eq_getElem hc', Option.map_some, Option.getD_some,
      blockCount_struct hs hc', edgeCnt, termCnt, sourceInstrs_at hc']
  rw [range_map_getD] at this
  rw [← this, Nat.mul_zero, Nat.add_zero]

theorem flatMap_sublist_of {α β : Type} {F G : α → List β} :
    ∀ (l : List α), (∀ c ∈ l, (F c).Sublist (G c)) → (l.flatMap F).Sublist (l.flatMap G)
  | [], _ => by simp
  | a :: l, h => by
    simp only [List.flatMap_cons]
    exact List.Sublist.append (h a (List.mem_cons_self ..))
      (flatMap_sublist_of l (fun c hc => h c (List.mem_cons_of_mem _ hc)))

theorem flatMap_flatMap' {α β γ : Type} (F : α → List β) (G : β → List γ) :
    ∀ (l : List α), (l.flatMap F).flatMap G = l.flatMap (fun a => (F a).flatMap G)
  | [] => rfl
  | a :: l => by simp only [List.flatMap_cons, List.flatMap_append, flatMap_flatMap' F G l]

/-- **The output defines a sub-multiset of the substituted source's definitions**: a live row
keeps its head's parameters and every chain block's destinations; absorbed parameters go. -/
theorem splice_defs_subperm (held : Spliced fs preds g.blocks chains) :
    (g.blocks.val.flatMap FullPassSound.Gvn.verifierBlockDefinitions).Subperm
      (fs.blocks.val.flatMap FullPassSound.Gvn.verifierBlockDefinitions) := by
  let V := FullPassSound.Gvn.verifierBlockDefinitions
  let Vf : Nat → List ssa.ValId := fun c => (fs.blocks.val[c]?.map V).getD []
  let Vg : Nat → List ssa.ValId := fun r => (g.blocks.val[r]?.map V).getD []
  have hn := held.length
  have eg : g.blocks.val.flatMap V = (List.range fs.blocks.val.length).flatMap Vg := by
    apply flatMap_congr_map
    rw [← hn, range_map_getD]
  have ef : fs.blocks.val.flatMap V = (List.range fs.blocks.val.length).flatMap Vf := by
    apply flatMap_congr_map
    rw [range_map_getD]
  have hrow : ∀ r ∈ List.range fs.blocks.val.length, (Vg r).Sublist ((chains r).flatMap Vf) := by
    intro r hr
    have hr' : r < g.blocks.val.length := by rw [hn]; exact List.mem_range.mp hr
    simp only [Vg, List.getElem?_eq_getElem hr', Option.map_some, Option.getD_some, V,
      FullPassSound.Gvn.verifierBlockDefinitions]
    rcases spliced_row held hr' with ⟨_, ep, _, ei⟩ | ⟨rest, L, hL, hrf, chain, last, _, params, hinstr⟩
    · rw [ep, ei]; simp
    · rw [params, hinstr, chain, flatMap_flatMap', List.flatMap_cons, List.flatMap_cons]
      have hVr : Vf r = (fs.blocks.val[r]'hrf).params.val ++
          (fs.blocks.val[r]'hrf).instrs.val.flatMap FullPassSound.Gvn.verifierDestinations := by
        simp [Vf, V, List.getElem?_eq_getElem hrf, FullPassSound.Gvn.verifierBlockDefinitions]
      rw [hVr, sourceInstrs_at hrf, List.append_assoc]
      refine List.Sublist.append (List.Sublist.refl _)
        (List.Sublist.append (List.Sublist.refl _) (flatMap_sublist_of rest (fun c hc => ?_)))
      have hcn := (held.inside r c (by rw [chain]; exact List.mem_cons_of_mem _ hc)).2
      simp only [Vf, V, List.getElem?_eq_getElem hcn, Option.map_some, Option.getD_some,
        FullPassSound.Gvn.verifierBlockDefinitions, sourceInstrs_at hcn]
      exact List.sublist_append_right _ _
  rw [eg, ef]
  have sub := flatMap_sublist_of _ hrow
  rw [← flatMap_flatMap'] at sub
  exact sub.subperm.trans (perm_flatMap Vf held.perm).subperm

end Splice

/-- **The structural half of a `merge_blocks` splice.** -/
theorem splice_shape {fs g : ssa.SsaFunction} {preds : alloc.vec.Vec U32} {chains : Nat → List Nat}
    (h : VerifiedFacts fs) (rows : RowsFit fs.blocks.val)
    (held : MergeBlocksEntry.Spliced fs preds g.blocks chains)
    (header : g = { fs with blocks := g.blocks })
    (ids : ∀ r (hr : r < g.blocks.val.length) (hr' : r < fs.blocks.val.length),
      g.blocks.val[r].id = fs.blocks.val[r].id)
    (incoming : AbsorbedIncoming fs chains)
    (armsOk : ∀ blk ∈ fs.blocks.val, ∃ arms, opt.ir.term_arms blk.term (alloc.vec.Vec.new _) = ok arms) :
    StructOK g ∧ g.blocks.val.length < 2 ^ 32 ∧ (∃ pos, PosCert g pos) ∧ RowsFit g.blocks.val ∧
      ∃ G', ssa.verify.build_segments g = ok G' := by
  have hlen := held.length
  have structG := splice_struct held h.struct header ids incoming armsOk
  have rowsG : RowsFit g.blocks.val := by
    unfold RowsFit
    have := held.width_eq
    unfold width at this
    rw [this]; exact rows
  obtain ⟨pos, hp⟩ := h.reds
  obtain ⟨G, _, runF, _⟩ := h.dom
  obtain ⟨hnb1, htot1⟩ := build_segments_run_bounds runF rows
  have hslF : slistCount fs.blocks.val < 2 ^ 32 := by
    rw [← build_segments_slist_count runF]; exact build_segments_slist_lt runF
  have small := build_segments_small runF
  refine ⟨structG, by rw [hlen]; exact h.blocks, ⟨pos, splice_posCert held hp⟩, rowsG, ?_⟩
  refine build_segments_exists rowsG (by rw [hlen]; exact hnb1)
    (by have := splice_segs_le held; omega) (fun r hr => ?_)
    (lt_of_le_of_lt (splice_slist_le held h.struct structG) hslF)
  rcases spliced_row held hr with ⟨_, _, et, _⟩ | ⟨rest, L, hL, _, _, _, term, _, _⟩
  · rw [et]; simp [termTargets]
  · rw [term]; exact small L hL

end BeamcProofs.Opt.Preserve
