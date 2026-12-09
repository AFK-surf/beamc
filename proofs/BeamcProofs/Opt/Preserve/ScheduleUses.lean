import BeamcProofs.Opt.Preserve.ScheduleDom
import BeamcProofs.Opt.Preserve.DceFacts
/-
  Every use stays preceded by its definition after one scheduler swap.
-/

namespace BeamcProofs.Opt.Preserve

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Ssa
open BeamcProofs.Opt.FullPassSound.Gvn (verifierDestinations verifierBlockDefinitions)

/-- A swap of the instructions at `j, j + 1` of block `r`, as a relation on positions. -/
structure SwapSetting (f g : ssa.SsaFunction) (r j : Nat) (blk : ssa.SsaBlock)
    (leftDst rightDst : ssa.ValId) (exit : Option ssa.BlockId) : Prop where
  blockAt : f.blocks.val[r]? = some blk
  inside : j + 1 < blk.instrs.val.length
  eL : edgeOf (blk.instrs.val[j]'(by omega)) = exit
  eR : edgeOf blk.instrs.val[j + 1] = exit
  dL : verifierDestinations (blk.instrs.val[j]'(by omega)) = [leftDst]
  dR : verifierDestinations blk.instrs.val[j + 1] = [rightDst]
  len : g.blocks.val.length = f.blocks.val.length
  params : ∀ b (hf : b < f.blocks.val.length) (hg : b < g.blocks.val.length),
    g.blocks.val[b].params = f.blocks.val[b].params
  other : ∀ b (hf : b < f.blocks.val.length) (hg : b < g.blocks.val.length), b ≠ r →
    g.blocks.val[b].instrs.val = f.blocks.val[b].instrs.val
  rowLen : ∀ hg : r < g.blocks.val.length, g.blocks.val[r].instrs.val.length = blk.instrs.val.length
  rowAt : ∀ (hg : r < g.blocks.val.length) i, i < blk.instrs.val.length →
    g.blocks.val[r].instrs.val[i]? = blk.instrs.val[swapIdx j i]?
  term : ∀ b (hf : b < f.blocks.val.length) (hg : b < g.blocks.val.length),
    g.blocks.val[b].term = f.blocks.val[b].term
  usesL : ∀ u, ssa.verify.instr_uses (blk.instrs.val[j]'(by omega)) (alloc.vec.Vec.new _) = ok u →
    rightDst ∉ u.val
  usesR : ∀ u, ssa.verify.instr_uses blk.instrs.val[j + 1] (alloc.vec.Vec.new _) = ok u →
    leftDst ∉ u.val

namespace SwapSetting

variable {f g : ssa.SsaFunction} {r j : Nat} {blk : ssa.SsaBlock} {leftDst rightDst : ssa.ValId}
  {exit : Option ssa.BlockId}

/-- The index in `f` of the instruction at `i` of block `b` in `g`. -/
def back (r j b i : Nat) : Nat := if b = r then swapIdx j i else i

theorem hrow (sw : SwapSetting f g r j blk leftDst rightDst exit) : r < f.blocks.val.length :=
  (List.getElem?_eq_some_iff.mp sw.blockAt).1

theorem blk_eq (sw : SwapSetting f g r j blk leftDst rightDst exit) :
    f.blocks.val[r]'sw.hrow = blk :=
  (List.getElem?_eq_some_iff.mp sw.blockAt).2

theorem instr_len (sw : SwapSetting f g r j blk leftDst rightDst exit) (b : Nat)
    (hf : b < f.blocks.val.length) (hg : b < g.blocks.val.length) :
    g.blocks.val[b].instrs.val.length = f.blocks.val[b].instrs.val.length := by
  by_cases e : b = r
  · subst e; rw [sw.rowLen hg, sw.blk_eq]
  · rw [sw.other b hf hg e]

theorem back_lt (sw : SwapSetting f g r j blk leftDst rightDst exit) {b i : Nat}
    (hf : b < f.blocks.val.length) (hi : i < f.blocks.val[b].instrs.val.length) :
    back r j b i < f.blocks.val[b].instrs.val.length := by
  unfold back
  split
  · rename_i e; subst e
    have := sw.inside; rw [sw.blk_eq] at hi ⊢; exact swapIdx_lt this hi
  · exact hi

theorem instr_at (sw : SwapSetting f g r j blk leftDst rightDst exit) (b : Nat)
    (hf : b < f.blocks.val.length) (hg : b < g.blocks.val.length) (i : Nat)
    (hi : i < g.blocks.val[b].instrs.val.length) :
    g.blocks.val[b].instrs.val[i] =
      f.blocks.val[b].instrs.val[back r j b i]'(sw.back_lt hf (sw.instr_len b hf hg ▸ hi)) := by
  have hi' := sw.instr_len b hf hg ▸ hi
  by_cases e : b = r
  · subst e
    have h1 := sw.rowAt hg i (by rw [← sw.blk_eq]; exact hi')
    have h2 := sw.back_lt hf hi'
    rw [List.getElem?_eq_getElem hi] at h1
    have : back b j b i = swapIdx j i := by simp [back]
    simp only [this] at h2 ⊢
    have h3 : blk.instrs.val[swapIdx j i]? = some (f.blocks.val[b].instrs.val[swapIdx j i]'h2) := by
      rw [← sw.blk_eq]; exact List.getElem?_eq_getElem h2
    rw [h3] at h1
    exact Option.some.inj h1
  · have : back r j b i = i := by simp [back, e]
    simp only [this]
    exact List.getElem_of_eq (sw.other b hf hg e) hi

/-- Every block keeps its segment offsets. -/
theorem segOffset_eq (sw : SwapSetting f g r j blk leftDst rightDst exit) (b : Nat)
    (hf : b < f.blocks.val.length) (hg : b < g.blocks.val.length) (k : Nat) :
    segOffset g.blocks.val[b].instrs.val k = segOffset f.blocks.val[b].instrs.val k := by
  unfold segOffset
  rw [List.map_take, List.map_take]
  by_cases e : b = r
  · subst e
    have hm : g.blocks.val[b].instrs.val.map segEdgeCount = blk.instrs.val.map segEdgeCount := by
      refine swap_map segEdgeCount sw.inside (sw.rowLen hg) (fun i hi => ?_) ?_
      · exact sw.rowAt hg i (by rw [← sw.rowLen hg]; exact hi)
      · simp only [segEdgeCount, sw.eL, sw.eR]
    rw [hm, sw.blk_eq]
  · rw [sw.other b hf hg e]

/-- Every block keeps its base segment. -/
theorem blockBase_eq (sw : SwapSetting f g r j blk leftDst rightDst exit) (b : Nat) :
    blockBase g b = blockBase f b := by
  unfold blockBase
  rw [List.map_take, List.map_take]
  congr 2
  apply List.ext_getElem (by simp [sw.len])
  intro i h1 h2
  simp only [List.getElem_map, blockSegCount]
  have hf : i < f.blocks.val.length := by simpa using h2
  have hg : i < g.blocks.val.length := by simpa using h1
  rw [sw.segOffset_eq i hf hg, sw.instr_len i hf hg]

end SwapSetting


theorem locOffset_instr {f : ssa.SsaFunction} {b k : Nat} (hb : b < f.blocks.val.length) :
    locOffset f (.instr b k) = segOffset f.blocks.val[b].instrs.val (k + 1) := by
  simp [locOffset, List.getElem?_eq_getElem hb]

theorem swapIdx_swapIdx (j i : Nat) : swapIdx j (swapIdx j i) = i := by
  unfold swapIdx; split_ifs <;> omega

theorem back_back (r j b i : Nat) : SwapSetting.back r j b (SwapSetting.back r j b i) = i := by
  unfold SwapSetting.back; split
  · exact swapIdx_swapIdx j i
  · rfl

/-- Where a definition of `f` lands in `g`. -/
def mapLoc (r j : Nat) : DefLoc → DefLoc
  | .param b => .param b
  | .instr b k => .instr b (SwapSetting.back r j b k)

theorem mapLoc_block (r j : Nat) (l : DefLoc) : (mapLoc r j l).block = l.block := by
  cases l <;> rfl

/-- The edge counts at the swap. -/
theorem seg_steps {l : List ssa.SsaInstr} {j : Nat} (inside : j + 1 < l.length) :
    segOffset l (j + 1) = segOffset l j + segEdgeCount (l[j]'(by omega)) ∧
    segOffset l (j + 2) = segOffset l j + segEdgeCount (l[j]'(by omega)) +
      segEdgeCount l[j + 1] :=
  ⟨segOffset_succ (by omega), by rw [segOffset_succ inside, segOffset_succ (by omega)]⟩

theorem segEdgeCount_le (ins : ssa.SsaInstr) : segEdgeCount ins ≤ 1 := by
  unfold segEdgeCount; split <;> omega

/-- With an edge at `j` and at `j + 1`, only position `j + 1` has offset `segOffset j + 1`. -/
theorem seg_index_mid {l : List ssa.SsaInstr} {j k : Nat} (inside : j + 1 < l.length)
    (cL : segEdgeCount (l[j]'(by omega)) = 1) (cR : segEdgeCount l[j + 1] = 1)
    (h : segOffset l k = segOffset l j + 1) : k = j + 1 := by
  obtain ⟨s1, s2⟩ := seg_steps inside
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have := segOffset_mono (instrs := l) (show k ≤ j by omega); omega
  · have := segOffset_mono (instrs := l) (show j + 2 ≤ k by omega); omega

/-- With an edge at `j`, offset `segOffset j` is only reached at positions up to `j`. -/
theorem seg_index_le {l : List ssa.SsaInstr} {j k : Nat} (inside : j + 1 < l.length)
    (cL : segEdgeCount (l[j]'(by omega)) = 1) (h : segOffset l k = segOffset l j) : k ≤ j := by
  obtain ⟨s1, _⟩ := seg_steps inside
  by_contra hgt
  have := segOffset_mono (instrs := l) (show j + 1 ≤ k by omega); omega

namespace SwapSetting

variable {f g : ssa.SsaFunction} {r j : Nat} {blk : ssa.SsaBlock} {leftDst rightDst : ssa.ValId}
  {exit : Option ssa.BlockId}

theorem defined_map (sw : SwapSetting f g r j blk leftDst rightDst exit) {v : Nat} {l : DefLoc}
    (h : DefinedAt f v l) : DefinedAt g v (mapLoc r j l) := by
  cases l with
  | param b =>
    obtain ⟨hb, x, hx, e⟩ := h
    have hg : b < g.blocks.val.length := sw.len ▸ hb
    exact ⟨hg, x, by rw [sw.params b hb hg]; exact hx, e⟩
  | instr b k =>
    obtain ⟨hb, hk, x, hx, e⟩ := h
    have hg : b < g.blocks.val.length := sw.len ▸ hb
    have hi : back r j b k < g.blocks.val[b].instrs.val.length := by
      rw [sw.instr_len b hb hg]; exact sw.back_lt hb hk
    refine ⟨hg, hi, x, ?_, e⟩
    rw [sw.instr_at b hb hg _ hi]
    simp only [back_back]
    exact hx

theorem locOffset_map (sw : SwapSetting f g r j blk leftDst rightDst exit) {b k : Nat}
    (hb : b < f.blocks.val.length) :
    locOffset g (mapLoc r j (.instr b k)) =
      segOffset f.blocks.val[b].instrs.val (back r j b k + 1) := by
  have hg : b < g.blocks.val.length := sw.len ▸ hb
  simp only [mapLoc, locOffset, List.getElem?_eq_getElem hg, Option.map_some, Option.getD_some]
  exact sw.segOffset_eq b hb hg _

end SwapSetting


/-- A segment node of block `b0` equal to one of block `r` (both within their blocks) is in
block `r`. -/
theorem node_block {f : ssa.SsaFunction} {r b0 k0 k : Nat} {blk : ssa.SsaBlock}
    (blockAt : f.blocks.val[r]? = some blk) (hb0 : b0 < f.blocks.val.length)
    (hk0 : k0 ≤ f.blocks.val[b0].instrs.val.length) (hk : k ≤ blk.instrs.val.length)
    (h : blockBase f b0 + segOffset f.blocks.val[b0].instrs.val k0 =
      blockBase f r + segOffset blk.instrs.val k) : b0 = r :=
  node_same_block (List.getElem?_eq_getElem hb0) blockAt hk0 hk h

namespace SwapSetting

variable {f g : ssa.SsaFunction} {r j : Nat} {blk : ssa.SsaBlock} {leftDst rightDst : ssa.ValId}
  {exit : Option ssa.BlockId}

theorem back_ne (sw : SwapSetting f g r j blk leftDst rightDst exit) {b k : Nat}
    (h : ¬ (b = r ∧ k = j)) (h' : ¬ (b = r ∧ k = j + 1)) : back r j b k = k := by
  unfold back swapIdx; split_ifs <;> omega

/-- The definition of a value, before and after the swap, as segment numbers. -/
theorem def_vals (sw : SwapSetting f g r j blk leftDst rightDst exit)
    {G G' : ssa.verify.SegGraph} (specF : BuildSegmentsSpec f G) (specG : BuildSegmentsSpec g G')
    (rowsF : RowsFit f.blocks.val) (rowsG : RowsFit g.blocks.val) {v : Nat} {l : DefLoc}
    {nf ng : Std.U32} {pf pg : Std.I64} (hd : DefinedAt f v l) (hsf : SiteAt f G l nf pf)
    (hsg : SiteAt g G' (mapLoc r j l) ng pg) :
    ∃ b0 k0, ∃ hb0 : b0 < f.blocks.val.length, k0 ≤ f.blocks.val[b0].instrs.val.length ∧
      nf.val = blockBase f b0 + segOffset f.blocks.val[b0].instrs.val k0 ∧
      ((l = .param b0 ∧ k0 = 0 ∧ ng.val = nf.val ∧ pf.val = -1 ∧ pg.val = -1) ∨
       (∃ i, ∃ hi : i < f.blocks.val[b0].instrs.val.length, l = .instr b0 i ∧ k0 = i + 1 ∧
         ng.val = blockBase f b0 + segOffset f.blocks.val[b0].instrs.val (back r j b0 i) +
           segEdgeCount f.blocks.val[b0].instrs.val[i] ∧
         pf.val = (if (edgeOf f.blocks.val[b0].instrs.val[i]).isSome then -1 else (i : Int)) ∧
         pg.val = (if (edgeOf f.blocks.val[b0].instrs.val[i]).isSome then -1
           else (back r j b0 i : Int)))) := by
  cases l with
  | param b0 =>
    obtain ⟨hb0, _⟩ := hd
    have hg : b0 < g.blocks.val.length := sw.len ▸ hb0
    obtain ⟨n1, p1⟩ := site_param_vals specF hsf hb0
    obtain ⟨n2, p2⟩ := site_param_vals specG hsg hg
    refine ⟨b0, 0, hb0, Nat.zero_le _, by rw [n1, segOffset_zero]; rfl, .inl ⟨rfl, rfl, ?_, p1, p2⟩⟩
    rw [n2, n1, sw.blockBase_eq]
  | instr b0 i =>
    obtain ⟨hb0, hi, n1, p1⟩ := site_instr_vals specF rowsF hsf
    obtain ⟨hg, hi', n2, p2⟩ := site_instr_vals specG rowsG hsg
    have eins := sw.instr_at b0 hb0 hg _ hi'
    simp only [back_back] at eins
    refine ⟨b0, i + 1, hb0, hi, by rw [n1, segOffset_succ hi]; omega, .inr ⟨i, hi, rfl, rfl, ?_, p1, ?_⟩⟩
    · rw [n2, sw.blockBase_eq, sw.segOffset_eq b0 hb0 hg, eins]
    · rw [p2, eins]

end SwapSetting



end BeamcProofs.Opt.Preserve
