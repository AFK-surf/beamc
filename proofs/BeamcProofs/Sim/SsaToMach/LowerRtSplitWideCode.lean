/-
L1 (stage 101, Route B): `SplitCode` fields from the chain sites: tables, contracts, disjointness.
-/
import BeamcProofs.Sim.SsaToMach.LowerRtSplitWideChains
import BeamcProofs.Opt.Extracted.BsmReachableInvariants

namespace BeamcProofs.Sim.SsaToMach.LowerRtSplitWide.Code

open Aeneas Aeneas.Std Result BeamcCore.Opt BeamcCore.LowerRt
open BeamcProofs.Spec BeamcProofs.Spec.FullSsa
open BeamcProofs.Opt.Extracted.CoreToFullSsa
open BeamcProofs.Opt.Extracted.CoreToFullSsa.Internal
open BeamcProofs.Opt.Extracted.Pipeline (replaceFunction)
open Outer Pad Rows3 Congr Twin Sites LinkCongr ProgramLevel Dispatch Step Chain RowsAt Chains

open private placeFunctions from BeamcProofs.Opt.Extracted.CoreToFullSsa

variable {p : ssa.SsaProgram} {slot : Usize} {f g u : ssa.SsaFunction}

theorem exports_eq {g u : ssa.SsaFunction} {pg pu : ssa.SsaProgram} (t : TwinProgs g u pg pu)
    {external : FullMachine.Exports} {T U : FullSsa.Program}
    (hT : program (funIndex := none) pg external = some T) (hU : program (funIndex := none) pu external = some U) : T.exports = U.exports := by
  rw [program_eq_with] at hT hU
  rw [(programWith_tables hT).2.2, (programWith_tables hU).2.2]
  funext m n a
  rw [t.link.exportId]
  cases (programLink (funIndex := none) pg).exportId m n a with
  | none => rfl
  | some id => simp only [t.findEntry_eq]

theorem funs_eq {g u : ssa.SsaFunction} {pg pu : ssa.SsaProgram} (t : TwinProgs g u pg pu)
    {external : FullMachine.Exports} {T U : FullSsa.Program}
    (hT : program (funIndex := none) pg external = some T) (hU : program (funIndex := none) pu external = some U) : T.funs = U.funs := by
  rw [(program_tables hT).2, (program_tables hU).2, t.link.funs]

theorem placed_ge {f : ssa.SsaFunction} {base : Nat} :
    ∀ {fs : List ssa.SsaFunction} {start : Nat}, (f, base) ∈ placeFunctions fs start → start ≤ base
  | [], _, h => by simp [placeFunctions] at h
  | x :: xs, start, h => by
    simp only [placeFunctions, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨-, rfl⟩ | h
    · exact Nat.le_refl _
    · have := placed_ge h
      have mono := BeamcProofs.Opt.Extracted.CoreToFullSsa.blockPc_mono (f := x) (base := start)
        (Nat.zero_le x.blocks.val.length)
      have b0 : blockPc x start 0 = start := by simp [blockPc]
      omega

/-- **Placements that share a PC are the same placement.** -/
theorem placed_unique {a a' : ssa.SsaFunction} {base base' pc : Nat} :
    ∀ {fs : List ssa.SsaFunction} {start : Nat}, (a, base) ∈ placeFunctions fs start →
      (a', base') ∈ placeFunctions fs start →
      base ≤ pc → pc < blockPc a base a.blocks.val.length →
      base' ≤ pc → pc < blockPc a' base' a'.blocks.val.length → a = a' ∧ base = base'
  | [], _, h, _, _, _, _, _ => by simp [placeFunctions] at h
  | x :: xs, start, h, h', l, r, l', r' => by
    simp only [placeFunctions, List.mem_cons, Prod.mk.injEq] at h h'
    rcases h with ⟨rfl, rfl⟩ | h <;> rcases h' with ⟨rfl, rfl⟩ | h'
    · exact ⟨rfl, rfl⟩
    · have := placed_ge h'; omega
    · have := placed_ge h; omega
    · exact placed_unique h h' l r l' r'

theorem pairwise_cases {α : Type} {R : α → α → Prop} :
    ∀ {l : List α}, l.Pairwise R → ∀ {a b : α}, a ∈ l → b ∈ l → a = b ∨ R a b ∨ R b a
  | [], _, _, _, ha, _ => by cases ha
  | x :: xs, h, a, b, ha, hb => by
    rw [List.pairwise_cons] at h
    rcases List.mem_cons.mp ha with e1 | ha1 <;> rcases List.mem_cons.mp hb with e2 | hb1
    · exact .inl (e1.trans e2.symm)
    · subst e1; exact .inr (.inl (h.1 b hb1))
    · subst e2; exact .inr (.inr (h.1 a ha1))
    · exact pairwise_cases h.2 ha1 hb1

/-- A site's rows lie inside its block. -/
theorem site_fits (s : Setup p slot f g u) {b : Nat} (hb : b < f.blocks.val.length) {site : Site}
    (hs : site ∈ s.sitesAt b) :
    site.k + site.len ≤ (g.blocks.val[b]'(by rw [s.glen]; exact hb)).instrs.val.length ∧ 0 < site.len := by
  have hg : b < g.blocks.val.length := by rw [s.glen]; exact hb
  have hu : b < u.blocks.val.length := by rw [s.ulen]; exact hg
  have sok := (s.tri hb hg hu).sites_ok site hs
  exact ⟨sok.fits, sok.pos⟩

theorem chain_shape (s : Setup p slot f g u) {external : FullMachine.Exports} {TT : FullSsa.Program}
    (hT : program (funIndex := none) (replaceFunction p slot g) external = some TT) (ff : FFacts f)
    {World : Type} {runtime : Runtime World} {c : ChainSite} (hc : chainsOf s hT ff runtime c) :
    ∃ base b, ∃ (_ : b < f.blocks.val.length), ∃ site, site ∈ s.sitesAt b ∧
      (g, base) ∈ moduleLayout (replaceFunction p slot g) g.mod_atom.val ∧
      (u, base) ∈ moduleLayout (replaceFunction p slot u) u.mod_atom.val ∧
      c.m = g.mod_atom.val ∧ c.a = blockPc g base b + site.k ∧ c.rows.length = site.len := by
  obtain ⟨base, placed, placedU, eb, heb, b, hb, site, hs, rfl⟩ := hc
  refine ⟨base, b, hb, site, hs, placed, placedU, rfl, rfl, ?_⟩
  simp only [siteChain, Site.len]
  rw [(Classical.choice (site_chainOut s hT ff placed heb hb hs runtime)).length, Chains.deref_val]

/-- **Chains that share a point are the same chain.** -/
theorem chains_disjoint (s : Setup p slot f g u) {external : FullMachine.Exports} {TT : FullSsa.Program}
    (hT : program (funIndex := none) (replaceFunction p slot g) external = some TT) (ff : FFacts f)
    {World : Type} {runtime : Runtime World} {c c' : ChainSite}
    (hc : chainsOf s hT ff runtime c) (hc' : chainsOf s hT ff runtime c') (pt : FullMachine.Point)
    (r : c.InRange pt) (r' : c'.InRange pt) : c = c' := by
  obtain ⟨base, placed, placedU, eb, heb, b, hb, site, hs, rfl⟩ := hc
  obtain ⟨base', placed', placedU', eb', heb', b', hb', site', hs', rfl⟩ := hc'
  have len1 := (Classical.choice (site_chainOut s hT ff placed heb hb hs runtime)).length
  have len2 := (Classical.choice (site_chainOut s hT ff placed' heb' hb' hs' runtime)).length
  simp only [ChainSite.InRange, siteChain, Chains.deref_val] at r r' len1 len2
  obtain ⟨rm, rl, rh⟩ := r
  obtain ⟨rm', rl', rh'⟩ := r'
  have hg : b < g.blocks.val.length := by rw [s.glen]; exact hb
  have hg' : b' < g.blocks.val.length := by rw [s.glen]; exact hb'
  obtain ⟨fit, pos⟩ := site_fits s hb hs
  obtain ⟨fit', pos'⟩ := site_fits s hb' hs'
  simp only [Site.len] at fit fit' pos pos'
  -- the same placement
  have inside : ∀ {bb : Nat} (hbb : bb < g.blocks.val.length) {k : Nat}, k < (g.blocks.val[bb]).instrs.val.length →
      ∀ {bs : Nat}, bs ≤ blockPc g bs bb + k ∧ blockPc g bs bb + k < blockPc g bs g.blocks.val.length := by
    intro bb hbb k hk bs
    have b0 : blockPc g bs 0 = bs := by simp [blockPc]
    have m1 := BeamcProofs.Opt.Extracted.CoreToFullSsa.blockPc_mono (f := g) (base := bs) (Nat.zero_le bb)
    have m2 := BeamcProofs.Opt.Extracted.CoreToFullSsa.terminator_before_end (f := g) (base := bs)
      (List.getElem?_eq_getElem hbb)
    omega
  obtain ⟨i1a, i1b⟩ := @inside b hg (pt.pc - blockPc g base b) (by omega) base
  obtain ⟨i2a, i2b⟩ := @inside b' hg' (pt.pc - blockPc g base' b') (by omega) base'
  have e1 : blockPc g base b + (pt.pc - blockPc g base b) = pt.pc := by omega
  have e2 : blockPc g base' b' + (pt.pc - blockPc g base' b') = pt.pc := by omega
  rw [e1] at i1a i1b
  rw [e2] at i2a i2b
  have hpl : (g, base) ∈ placeFunctions ((replaceFunction p slot g).functions.val.filter
      fun f => f.mod_atom.val == g.mod_atom.val) 0 := placed
  have hpl' : (g, base') ∈ placeFunctions ((replaceFunction p slot g).functions.val.filter
      fun f => f.mod_atom.val == g.mod_atom.val) 0 := placed'
  obtain ⟨-, rfl⟩ := placed_unique hpl hpl' i1a i1b i2a i2b
  -- the same block and row
  obtain ⟨rfl, hrow⟩ := BeamcProofs.Opt.Extracted.Bsm.blockPc_row_inj (f := g) (base := base)
    (List.getElem?_eq_getElem hg) (show pt.pc - blockPc g base b ≤ _ by omega)
    (List.getElem?_eq_getElem hg') (show pt.pc - blockPc g base b' ≤ _ by omega) (by omega)
  -- the same site
  have hg2 : b < u.blocks.val.length := by rw [s.ulen]; exact hg
  have sorted := ((s.tri hb hg hg2).sites_sorted).1
  rcases pairwise_cases sorted hs hs' with rfl | lt | lt
  · have : eb = eb' := Option.some.inj (heb.symm.trans heb')
    subst this
    rfl
  · simp only [Site.len] at lt; omega
  · simp only [Site.len] at lt; omega

end BeamcProofs.Sim.SsaToMach.LowerRtSplitWide.Code
