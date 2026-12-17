/-
L1 (stage 101, Route B): the chain sites of the split program, at program PCs.

Each split site of block `b` of `g`, placed at `base` in its module, is a chain of `T` (the
translation of the program with `g`) starting at `blockPc g base b + k`; the same PCs of `U` (the
program with `u`) hold `u`'s padding with the wide row in place.
-/
import BeamcProofs.Sim.SsaToMach.LowerRtSplitWideRowsAt
import BeamcProofs.Sim.SsaToMach.LowerRtSplitWideStep

namespace BeamcProofs.Sim.SsaToMach.LowerRtSplitWide.Chains

open Aeneas Aeneas.Std Result BeamcCore.Opt BeamcCore.LowerRt
open BeamcProofs.Spec BeamcProofs.Spec.FullSsa
open BeamcProofs.Opt.Extracted.CoreToFullSsa
open BeamcProofs.Opt.Extracted.CoreToFullSsa.Internal
open BeamcProofs.Opt.Extracted.Pipeline (replaceFunction)
open Outer Pad Rows3 Congr Twin Sites LinkCongr ProgramLevel Dispatch Step Chain RowsAt

variable {p : ssa.SsaProgram} {slot : Usize} {f g u : ssa.SsaFunction}

/-- The sites of block `b`. -/
noncomputable def _root_.BeamcProofs.Sim.SsaToMach.LowerRtSplitWide.ProgramLevel.Setup.sitesAt (s : Setup p slot f g u) (b : Nat) : List Site :=
  if h : b < f.blocks.val.length ∧ b < g.blocks.val.length ∧ b < u.blocks.val.length then
    Classical.choose (s.blocks b h.1 h.2.1 h.2.2).2.2
  else []

theorem _root_.BeamcProofs.Sim.SsaToMach.LowerRtSplitWide.ProgramLevel.Setup.tri (s : Setup p slot f g u) {b : Nat} (h1 : b < f.blocks.val.length)
    (h2 : b < g.blocks.val.length) (h3 : b < u.blocks.val.length) :
    Tri g.val_types.val (s.T b) f.blocks.val[b].instrs.val g.blocks.val[b].instrs.val
      u.blocks.val[b].instrs.val (s.T (b + 1)) (s.sitesAt b) := by
  have h : b < f.blocks.val.length ∧ b < g.blocks.val.length ∧ b < u.blocks.val.length := ⟨h1, h2, h3⟩
  unfold ProgramLevel.Setup.sitesAt
  rw [dif_pos h]
  exact Classical.choose_spec (s.blocks b h.1 h.2.1 h.2.2).2.2

theorem _root_.BeamcProofs.Sim.SsaToMach.LowerRtSplitWide.ProgramLevel.Setup.T_mono (s : Setup p slot f g u) : ∀ b, b ≤ f.blocks.val.length → s.T 0 ≤ s.T b
  | 0, _ => Nat.le_refl _
  | b + 1, hb => by
    have ih := s.T_mono b (by omega)
    have h1 : b < f.blocks.val.length := by omega
    have h2 : b < g.blocks.val.length := by rw [s.glen]; exact h1
    have h3 : b < u.blocks.val.length := by rw [s.ulen]; exact h2
    have := (s.tri h1 h2 h3).t0_le
    omega

/-- The facts of `f`'s instructions the split needs: every value is below `f`'s value count, and a
`Prim`'s destinations are distinct and not among its operands. -/
def FFacts (f : ssa.SsaFunction) : Prop :=
  ∀ (b : Nat) (blk : ssa.SsaBlock), f.blocks.val[b]? = some blk → ∀ i ∈ blk.instrs.val,
    (∀ v ∈ instrDests i ++ instrOperands i, v.val < f.val_types.val.length) ∧
    ((∃ dsts op args fail, i = .Prim dsts op args fail) → OrigFacts i f.val_types.val.length)

/-- A split site's instruction is a `Prim`, so `FFacts` covers it. -/
theorem FFacts.prim {f : ssa.SsaFunction} (ff : FFacts f) {b : Nat} {blk : ssa.SsaBlock}
    (hblk : f.blocks.val[b]? = some blk) {i : ssa.SsaInstr} (hi : i ∈ blk.instrs.val)
    {chunk : Slice ssa.SsaInstr} {n0 : Usize} {types : Slice ssa.ValType}
    (ok : lower_rt.split_chunks_ok i chunk n0 types = ok true) : OrigFacts i f.val_types.val.length := by
  obtain ⟨dsts, op, args, fail, he, -, -⟩ := split_chunks_shape ok
  exact (ff b blk hblk i hi).2 ⟨dsts, op, args, fail, he⟩

theorem OrigFacts.mono {i : ssa.SsaInstr} {n n' : Nat} (h : OrigFacts i n) (le : n ≤ n') : OrigFacts i n' :=
  ⟨fun v hv => Nat.lt_of_lt_of_le (h.below v hv) le, h.dstsNodup, h.notDst⟩

theorem g_mem (s : Setup p slot f g u) : g ∈ (replaceFunction p slot g).functions.val := by
  have lt := (List.getElem?_eq_some_iff.mp s.atSlot).1
  simp only [replaceFunction, alloc.vec.Vec.set_val_eq]
  exact List.mem_iff_getElem.mpr ⟨slot.val, by simpa using lt, by simp⟩

theorem u_mem (s : Setup p slot f g u) : u ∈ (replaceFunction p slot u).functions.val := by
  have lt := (List.getElem?_eq_some_iff.mp s.atSlot).1
  simp only [replaceFunction, alloc.vec.Vec.set_val_eq]
  exact List.mem_iff_getElem.mpr ⟨slot.val, by simpa using lt, by simp⟩

theorem deref_val {α : Type} (v : alloc.vec.Vec α) : (alloc.vec.Vec.deref v).val = v.val := by
  simp [alloc.vec.Vec.deref]

theorem mapM_get {α β : Type} {g : α → Option β} {xs : List α} {ys : List β}
    (h : xs.mapM g = some ys) (i : Nat) (hi : i < xs.length) :
    ∃ hj : i < ys.length, g xs[i] = some ys[i] := by
  have r := List.mapM_eq_some_iff_forall₂.mp h
  have len := r.length_eq
  refine ⟨by omega, ?_⟩
  exact (List.forall₂_iff_get.mp r).2 i hi (by omega)

section
variable (s : Setup p slot f g u) {external : FullMachine.Exports} {TT UU : FullSsa.Program}

/-- **Each site has its chain** (under the translation of `g` at `base`). -/
theorem site_chainOut (hT : program (funIndex := none) (replaceFunction p slot g) external = some TT) (ff : FFacts f)
    {base : Nat} (placed : ModuleFunctionAt (replaceFunction p slot g) g base)
    {eb : ssa.SsaBlock} (heb : g.blocks.val.head? = some eb) {b : Nat} (hb : b < f.blocks.val.length)
    {site : Site} (hs : site ∈ s.sitesAt b) {World : Type} (runtime : Runtime World) :
    Nonempty (ChainOut runtime g.mod_atom.val g base eb.params.val (programLink (funIndex := none) (replaceFunction p slot g))
      site.n0.val site.i (alloc.vec.Vec.deref site.chunk).val) := by
  have hg : b < g.blocks.val.length := by rw [s.glen]; exact hb
  have hu : b < u.blocks.val.length := by rw [s.ulen]; exact hg
  have tri := s.tri hb hg hu
  have sok := tri.sites_ok site hs
  have facts : OrigFacts site.i site.n0.val := by
    have f0 := ff.prim (List.getElem?_eq_getElem hb) sok.orig sok.ok
    refine Chains.OrigFacts.mono f0 ?_
    have := s.T_mono b (Nat.le_of_lt hb)
    have := sok.n0
    rw [s.T0] at *
    omega
  obtain ⟨dsts, op, args, fail, hi, notBif, rowsShape⟩ := split_chunks_shape sok.ok
  have c0 : 0 < site.chunk.val.length := sok.pos
  obtain ⟨rd, op', ra, hrow, notBif'⟩ := rowsShape (site.chunk.val[0]'c0)
    (by rw [deref_val]; exact List.getElem_mem c0)
  have at0 := sok.newAt 0 c0
  obtain ⟨x, hx, -⟩ := row_at hT (g_mem s) placed heb (List.getElem?_eq_getElem hg) (by
    rw [show site.k + 0 = site.k by omega] at at0
    exact at0)
  rw [hrow] at hx
  obtain ⟨fb, hfb⟩ := continuation_of_instr notBif' hx
  refine chainOut_of sok.ok facts ?_ runtime g.mod_atom.val
  intro fl hfl
  rw [hi] at hfl
  simp [instrFailBlock] at hfl
  subst hfl
  exact ⟨fb, hfb⟩

/-- The chain of a site. -/
noncomputable def siteChain {World : Type} {runtime : Runtime World} {base : Nat} {eb : ssa.SsaBlock}
    {site : Site} {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable} (b : Nat)
    (co : ChainOut runtime g.mod_atom.val g base eb.params.val (programLink (replaceFunction p slot g) funIndex)
      site.n0.val site.i (alloc.vec.Vec.deref site.chunk).val) : ChainSite :=
  ⟨g.mod_atom.val, blockPc g base b + site.k, co.prows, wideAt site.i (alloc.vec.Vec.deref site.chunk).val.length,
    co.wide, co.fresh⟩

/-- **The chains of the split program.** -/
def chainsOf (hT : program (funIndex := none) (replaceFunction p slot g) external = some TT) (ff : FFacts f)
    {World : Type} (runtime : Runtime World) (c : ChainSite) : Prop :=
  ∃ (base : Nat) (placed : ModuleFunctionAt (replaceFunction p slot g) g base)
    (placedU : ModuleFunctionAt (replaceFunction p slot u) u base)
    (eb : ssa.SsaBlock) (heb : g.blocks.val.head? = some eb) (b : Nat) (hb : b < f.blocks.val.length)
    (site : Site) (hs : site ∈ s.sitesAt b),
    c = siteChain b (Classical.choice (site_chainOut s hT ff placed heb hb hs runtime))

end

theorem padOf_getElem (i : ssa.SsaInstr) {n j : Nat} (hn : 0 < n) (hj : j < n) :
    (padOf i n)[j]? = some (if j = wideAt i n then i else hc) := by
  have w := wideAt_lt i hn
  unfold padOf
  by_cases e : j = wideAt i n
  · subst e
    rw [List.getElem?_append_left (by simp), List.getElem?_append_right (by simp)]
    simp
  · rw [if_neg e]
    by_cases lt : j < wideAt i n
    · rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by simp; omega)]
      simp [lt]
    · rw [List.getElem?_append_right (by simp; omega)]
      simp only [List.length_append, List.length_replicate, List.length_singleton]
      rw [List.getElem?_replicate]
      simp; omega

theorem _root_.BeamcProofs.Sim.SsaToMach.LowerRtSplitWide.ProgramLevel.Setup.uHead (s : Setup p slot f g u) {eb : ssa.SsaBlock} (heb : g.blocks.val.head? = some eb) :
    ∃ ebU : ssa.SsaBlock, u.blocks.val.head? = some ebU ∧ ebU.params = eb.params := by
  have g0 : 0 < g.blocks.val.length := by
    cases h : g.blocks.val with
    | nil => rw [h] at heb; cases heb
    | cons _ _ => simp
  have u0 : 0 < u.blocks.val.length := by rw [s.ulen]; exact g0
  have f0 : 0 < f.blocks.val.length := by rw [← s.glen]; exact g0
  obtain ⟨-, ⟨-, hp, -⟩, -⟩ := s.blocks 0 f0 g0 u0
  refine ⟨u.blocks.val[0], by rw [List.head?_eq_getElem?]; exact List.getElem?_eq_getElem u0, ?_⟩
  rw [hp]
  rw [List.head?_eq_getElem?, List.getElem?_eq_getElem g0] at heb
  rw [Option.some.inj heb]

theorem _root_.BeamcProofs.Sim.SsaToMach.LowerRtSplitWide.ProgramLevel.Setup.typesAgree (s : Setup p slot f g u) : TypesAgree g u f.val_types.val.length := by
  intro x hx
  have hu : u.val_types = f.val_types := by rw [s.uShape]
  obtain ⟨-, -, -, -, -, -, pre⟩ := s.g_header
  obtain ⟨t, ht⟩ := pre
  rw [hu, ← ht, List.getElem?_append_left hx]

section
variable (s : Setup p slot f g u) {external : FullMachine.Exports} {TT UU : FullSsa.Program}

/-- **`T` holds the chain rows.** -/
theorem chain_tRow (hT : program (funIndex := none) (replaceFunction p slot g) external = some TT) (ff : FFacts f)
    {World : Type} {runtime : Runtime World} {c : ChainSite} (hc : chainsOf s hT ff runtime c) :
    ∀ i (h : i < c.rows.length), (TT.blocks c.m)[c.a + i]? = some (.prim c.rows[i]) := by
  obtain ⟨base, placed, placedU, eb, heb, b, hb, site, hs, rfl⟩ := hc
  intro i hi
  generalize hco : Classical.choice (site_chainOut s hT ff placed heb hb hs runtime) = co at hi ⊢
  simp only [siteChain] at hi ⊢
  have hg : b < g.blocks.val.length := by rw [s.glen]; exact hb
  have hu : b < u.blocks.val.length := by rw [s.ulen]; exact hg
  have sok := (s.tri hb hg hu).sites_ok site hs
  have l2 : (alloc.vec.Vec.deref site.chunk).val.length = site.chunk.val.length := by rw [deref_val]
  have il : i < site.chunk.val.length := by have := co.length; omega
  have at_ := sok.newAt i il
  obtain ⟨x, hx, hT'⟩ := row_at hT (g_mem s) placed heb (List.getElem?_eq_getElem hg) at_
  obtain ⟨hj, hmap⟩ := mapM_get co.translated i (by rw [deref_val]; exact il)
  have e : (alloc.vec.Vec.deref site.chunk).val[i]'(by rw [deref_val]; exact il) = site.chunk.val[i]'il := by
    simp [deref_val]
  rw [e, hx] at hmap
  rw [Nat.add_assoc, hT', hmap]
  simp

/-- **`U` holds the padding with the wide row in place.** -/
theorem chain_uRow (hT : program (funIndex := none) (replaceFunction p slot g) external = some TT)
    (hU : program (funIndex := none) (replaceFunction p slot u) external = some UU) (ff : FFacts f)
    {World : Type} {runtime : Runtime World} {c : ChainSite} (hc : chainsOf s hT ff runtime c) :
    ∀ i < c.rows.length, (UU.blocks c.m)[c.a + i]? = some (.prim (c.uRow i)) := by
  obtain ⟨base, placed, placedU, eb, heb, b, hb, site, hs, rfl⟩ := hc
  intro i hi
  generalize hco : Classical.choice (site_chainOut s hT ff placed heb hb hs runtime) = co at hi ⊢
  simp only [siteChain] at hi ⊢
  have hg : b < g.blocks.val.length := by rw [s.glen]; exact hb
  have hu : b < u.blocks.val.length := by rw [s.ulen]; exact hg
  have sok := (s.tri hb hg hu).sites_ok site hs
  have l2 : (alloc.vec.Vec.deref site.chunk).val.length = site.chunk.val.length := by rw [deref_val]
  have il : i < site.chunk.val.length := by have := co.length; omega
  have pos : 0 < site.len := sok.pos
  have at_ := sok.padAt i il
  rw [padOf_getElem site.i pos il] at at_
  have hlen : site.len = (alloc.vec.Vec.deref site.chunk).val.length := by simp only [Site.len]; rw [l2]
  rw [hlen] at at_
  obtain ⟨ebU, hebU, hpar⟩ := s.uHead heb
  have umod : u.mod_atom = g.mod_atom := s.twinFns.mod
  obtain ⟨y, hy, hU'⟩ := row_at hU (u_mem s) placedU hebU (List.getElem?_eq_getElem hu) at_
  rw [umod, s.sameLayout.blockPc base b] at hU'
  rw [Nat.add_assoc, hU']
  congr 1
  simp only [ChainSite.uRow]
  by_cases e : i = wideAt site.i (alloc.vec.Vec.deref site.chunk).val.length
  · rw [if_pos e] at hy ⊢
    rw [hpar] at hy
    have f0 := ff.prim (List.getElem?_eq_getElem hb) sok.orig sok.ok
    rw [instr_congr s.sameLayout s.typesAgree base eb.params.val _ site.i f0.below,
      instr_link_congr s.twinProgs.link, co.wideTranslated] at hy
    exact (Option.some.inj hy).symm
  · rw [if_neg e] at hy ⊢
    simp [Pad.hc, instr] at hy
    rw [← hy]; rfl
end

end BeamcProofs.Sim.SsaToMach.LowerRtSplitWide.Chains
