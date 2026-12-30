import BeamcProofs.Opt.FullPassSound.Gvn.VerifierDefinitions
/-
  A value defined once has one definition site.

  If the verifier's enumeration of definitions (block parameters, then instruction
  destinations, block by block) has no duplicates, two `SsaDefSite` witnesses for the same
  value name the same segment node and position.
-/

namespace BeamcProofs.Opt.Preserve

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Ssa
open BeamcProofs.Opt.FullPassSound.Gvn (verifierBlockDefinitions verifierDestinations
  verifierDestinations_eq)

theorem index_usize_getElem {α : Type} {v : alloc.vec.Vec α} {i : Std.Usize} {x : α}
    (h : alloc.vec.Vec.index_usize v i = ok x) : ∃ hi : i.val < v.val.length, x = v.val[i.val] := by
  have h' : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok x := by
    rw [alloc.vec.Vec.index_slice_index]; exact h
  exact vidx_ok _ _ _ h'

/-- Where a value is defined: a parameter of block `b`, or a destination of instruction `i`
of block `b`. -/
inductive DefLoc where
  | param (b : Nat)
  | instr (b i : Nat)
deriving DecidableEq

def DefLoc.block : DefLoc → Nat
  | .param b | .instr b _ => b

def DefinedAt (f : ssa.SsaFunction) (v : Nat) : DefLoc → Prop
  | .param b => ∃ hb : b < f.blocks.val.length, ∃ x ∈ f.blocks.val[b].params.val, x.val = v
  | .instr b i => ∃ (hb : b < f.blocks.val.length) (hi : i < f.blocks.val[b].instrs.val.length),
      ∃ x ∈ verifierDestinations f.blocks.val[b].instrs.val[i], x.val = v

theorem definedAt_block {f : ssa.SsaFunction} {v : Nat} {l : DefLoc} (h : DefinedAt f v l) :
    ∃ hb : l.block < f.blocks.val.length,
      ∃ x ∈ verifierBlockDefinitions f.blocks.val[l.block], x.val = v := by
  cases l with
  | param b =>
    obtain ⟨hb, x, hx, rfl⟩ := h
    exact ⟨hb, x, List.mem_append_left _ hx, rfl⟩
  | instr b i =>
    obtain ⟨hb, hi, x, hx, rfl⟩ := h
    exact ⟨hb, x, List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, List.getElem_mem hi, hx⟩), rfl⟩

theorem valId_ext {x y : ssa.ValId} (e : x.val = y.val) : x = y :=
  UScalar.eq_of_val_eq (show (x : Std.U32).val = (y : Std.U32).val from e)

/-- Under a duplicate-free enumeration, a value is defined at one location. -/
theorem definedAt_unique {f : ssa.SsaFunction}
    (nodup : (f.blocks.val.flatMap verifierBlockDefinitions).Nodup) {v : Nat} {l1 l2 : DefLoc}
    (h1 : DefinedAt f v l1) (h2 : DefinedAt f v l2) : l1 = l2 := by
  obtain ⟨hb1, x1, hx1, e1⟩ := definedAt_block h1
  obtain ⟨hb2, x2, hx2, e2⟩ := definedAt_block h2
  have hx : x1 = x2 := valId_ext (e1.trans e2.symm)
  subst hx
  rw [List.nodup_flatMap] at nodup
  obtain ⟨inner, pw⟩ := nodup
  have hblock : l1.block = l2.block := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with lt | gt
    · exact (List.pairwise_iff_getElem.mp pw _ _ hb1 hb2 lt) hx1 hx2
    · exact (List.pairwise_iff_getElem.mp pw _ _ hb2 hb1 gt) hx2 hx1
  have hn := inner _ (List.getElem_mem hb1)
  unfold verifierBlockDefinitions at hn
  rw [List.nodup_append] at hn
  obtain ⟨_, hflat, hdisj⟩ := hn
  rw [List.nodup_flatMap] at hflat
  obtain ⟨_, ipw⟩ := hflat
  cases l1 with
  | param b1 =>
    cases l2 with
    | param b2 => simp only [DefLoc.block] at hblock; rw [hblock]
    | instr b2 i2 =>
      simp only [DefLoc.block] at hblock
      subst hblock
      obtain ⟨_, y1, hy1, ey1⟩ := h1
      obtain ⟨_, hi2, y2, hy2, ey2⟩ := h2
      have := valId_ext (ey1.trans ey2.symm)
      subst this
      exact (hdisj y1 hy1 y1 (List.mem_flatMap.mpr ⟨_, List.getElem_mem hi2, hy2⟩) rfl).elim
  | instr b1 i1 =>
    cases l2 with
    | param b2 =>
      simp only [DefLoc.block] at hblock
      subst hblock
      obtain ⟨_, hi1, y1, hy1, ey1⟩ := h1
      obtain ⟨_, y2, hy2, ey2⟩ := h2
      have := valId_ext (ey1.trans ey2.symm)
      subst this
      exact (hdisj y1 hy2 y1 (List.mem_flatMap.mpr ⟨_, List.getElem_mem hi1, hy1⟩) rfl).elim
    | instr b2 i2 =>
      simp only [DefLoc.block] at hblock
      subst hblock
      obtain ⟨_, hi1, y1, hy1, ey1⟩ := h1
      obtain ⟨_, hi2, y2, hy2, ey2⟩ := h2
      have := valId_ext (ey1.trans ey2.symm)
      subst this
      by_contra hne
      have hne' : i1 ≠ i2 := fun e => hne (by rw [e])
      rcases Nat.lt_or_gt_of_ne hne' with lt | gt
      · exact (List.pairwise_iff_getElem.mp ipw _ _ hi1 hi2 lt) hy1 hy2
      · exact (List.pairwise_iff_getElem.mp ipw _ _ hi2 hi1 gt) hy2 hy1

/-- The node and position the verifier gives a definition at a location. -/
def SiteAt (f : ssa.SsaFunction) (g : ssa.verify.SegGraph) : DefLoc → Std.U32 → Std.I64 → Prop
  | .param b, node, pos => ∃ bU : Std.Usize, bU.val = b ∧
      alloc.vec.Vec.index_usize g.base bU = ok node ∧ pos = (-1)#i64
  | .instr b i, node, pos => ∃ (bU iU : Std.Usize) (hb : b < f.blocks.val.length)
      (hi : i < f.blocks.val[b].instrs.val.length) (base segment : Std.U32),
      bU.val = b ∧ iU.val = i ∧ alloc.vec.Vec.index_usize g.base bU = ok base ∧
      ssa.verify.SegGraph.seg_of g bU iU = ok segment ∧
      DefinitionPosition f.blocks.val[b].instrs.val[i] iU base segment node pos

theorem siteAt_det {f : ssa.SsaFunction} {g : ssa.verify.SegGraph} {l : DefLoc}
    {n1 n2 : Std.U32} {p1 p2 : Std.I64} (h1 : SiteAt f g l n1 p1) (h2 : SiteAt f g l n2 p2) :
    n1 = n2 ∧ p1 = p2 := by
  cases l with
  | param b =>
    obtain ⟨b1, e1, r1, q1⟩ := h1
    obtain ⟨b2, e2, r2, q2⟩ := h2
    have : b1 = b2 := UScalar.eq_of_val_eq (e1.trans e2.symm)
    subst this
    exact ⟨Result.ok_injective (r1.symm.trans r2), q1.trans q2.symm⟩
  | instr b i =>
    obtain ⟨b1, i1, _, _, base1, seg1, eb1, ei1, rb1, rs1, d1⟩ := h1
    obtain ⟨b2, i2, _, _, base2, seg2, eb2, ei2, rb2, rs2, d2⟩ := h2
    have hb : b1 = b2 := UScalar.eq_of_val_eq (eb1.trans eb2.symm)
    have hi : i1 = i2 := UScalar.eq_of_val_eq (ei1.trans ei2.symm)
    subst hb hi
    have := Result.ok_injective (rb1.symm.trans rb2); subst this
    have := Result.ok_injective (rs1.symm.trans rs2); subst this
    rcases d1 with ⟨e1, n1e, q1⟩ | ⟨t1, c1, e1, c1e, n1e, q1⟩ <;>
      rcases d2 with ⟨e2, n2e, q2⟩ | ⟨t2, c2, e2, c2e, n2e, q2⟩
    · exact ⟨Result.ok_injective (n1e.symm.trans n2e), q1.trans q2.symm⟩
    · cases Result.ok_injective (e1.symm.trans e2)
    · cases Result.ok_injective (e1.symm.trans e2)
    · have := Result.ok_injective (c1e.symm.trans c2e); subst this
      exact ⟨Result.ok_injective (n1e.symm.trans n2e), q1.trans q2.symm⟩

theorem site_loc {f : ssa.SsaFunction} {g : ssa.verify.SegGraph} {v : Nat} {node : Std.U32}
    {pos : Std.I64} (h : SsaDefSite f g v node pos) :
    ∃ l, DefinedAt f v l ∧ SiteAt f g l node pos := by
  cases h with
  | parameter b blk hblock hbase hval hpos =>
    obtain ⟨hb, rfl⟩ := index_usize_getElem hblock
    exact ⟨.param b.val, ⟨hb, hval⟩, b, rfl, hbase, hpos⟩
  | destination b i blk ins base segment values hblock hinstr hbase hsegment hdefs hval hpos =>
    obtain ⟨hb, rfl⟩ := index_usize_getElem hblock
    obtain ⟨hi, rfl⟩ := index_usize_getElem hinstr
    refine ⟨.instr b.val i.val, ⟨hb, hi, ?_⟩, b, i, hb, hi, base, segment, rfl, rfl, hbase,
      hsegment, hpos⟩
    rw [verifierDestinations_eq hdefs]; exact hval

/-- Two definition-table rows for the same value agree under a duplicate-free enumeration. -/
theorem def_site_unique {f : ssa.SsaFunction} {g : ssa.verify.SegGraph}
    (nodup : (f.blocks.val.flatMap verifierBlockDefinitions).Nodup) {v : Nat}
    {n1 n2 : Std.U32} {p1 p2 : Std.I64}
    (h1 : SsaDefSite f g v n1 p1) (h2 : SsaDefSite f g v n2 p2) : n1 = n2 ∧ p1 = p2 := by
  obtain ⟨l1, d1, s1⟩ := site_loc h1
  obtain ⟨l2, d2, s2⟩ := site_loc h2
  cases definedAt_unique nodup d1 d2
  exact siteAt_det s1 s2

end BeamcProofs.Opt.Preserve
