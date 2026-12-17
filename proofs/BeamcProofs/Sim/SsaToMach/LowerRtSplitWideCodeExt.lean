/-
L1 Ext port: `SplitCodeExt` table fields from the chain sites under `programExt`: exports,
closures, disjointness.
-/
import BeamcProofs.Sim.SsaToMach.LowerRtSplitWideSharedExt

namespace BeamcProofs.Sim.SsaToMach.LowerRtSplitWide.CodeExt

open Aeneas Aeneas.Std Result BeamcCore.Opt BeamcCore.LowerRt
open BeamcProofs.Spec BeamcProofs.Spec.FullSsa
open BeamcProofs.Opt.Extracted.CoreToFullSsa
open BeamcProofs.Opt.Extracted.CoreToFullSsa.Internal
open BeamcProofs.Opt.Extracted.Pipeline (replaceFunction)
open Outer Pad Rows3 Congr Twin Sites LinkCongr ProgramLevel Dispatch Step Chain Chains Code

open private placeFunctions from BeamcProofs.Opt.Extracted.CoreToFullSsa

variable {p : ssa.SsaProgram} {slot : Usize} {f g u : ssa.SsaFunction}

theorem exports_eq {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable} {g u : ssa.SsaFunction} {pg pu : ssa.SsaProgram} (t : TwinProgs g u pg pu)
    {external : FullMachine.Exports} {T U : FullSsa.Program}
    (hT : programExt pg external funIndex = some T) (hU : programExt pu external funIndex = some U) : T.exports = U.exports := by
  rw [programExt_eq_with] at hT hU
  rw [(programWith_tables hT).2.2, (programWith_tables hU).2.2]
  funext m n a
  rw [t.link.exportId]
  cases (programLink pg funIndex).exportId m n a with
  | none => rfl
  | some id => simp only [t.findEntry_eq]

theorem funs_eq {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable} {g u : ssa.SsaFunction} {pg pu : ssa.SsaProgram} (t : TwinProgs g u pg pu)
    {external : FullMachine.Exports} {T U : FullSsa.Program}
    (hT : programExt pg external funIndex = some T) (hU : programExt pu external funIndex = some U) : T.funs = U.funs := by
  rw [programExt_eq_with] at hT hU
  rw [(programWith_tables hT).2.1, (programWith_tables hU).2.1, t.link.funs]

theorem chains_disjoint {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable} (s : Setup p slot f g u) {external : FullMachine.Exports} {TT : FullSsa.Program}
    (hT : programExt (replaceFunction p slot g) external funIndex = some TT) (ff : FFacts f)
    {World : Type} {runtime : Runtime World} {c c' : ChainSite}
    (hc : ChainsExt.chainsOf s hT ff runtime c) (hc' : ChainsExt.chainsOf s hT ff runtime c') (pt : FullMachine.Point)
    (r : c.InRange pt) (r' : c'.InRange pt) : c = c' := by
  obtain ⟨base, placed, placedU, eb, heb, b, hb, site, hs, rfl⟩ := hc
  obtain ⟨base', placed', placedU', eb', heb', b', hb', site', hs', rfl⟩ := hc'
  have len1 := (Classical.choice (ChainsExt.site_chainOut s hT ff placed heb hb hs runtime)).length
  have len2 := (Classical.choice (ChainsExt.site_chainOut s hT ff placed' heb' hb' hs' runtime)).length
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

end BeamcProofs.Sim.SsaToMach.LowerRtSplitWide.CodeExt
