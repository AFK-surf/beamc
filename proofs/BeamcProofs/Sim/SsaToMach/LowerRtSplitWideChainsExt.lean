/-
L1 Ext port: the chain sites of the split program under the full-form translation `programExt`.

A split site whose failure edge does not lead into a handler block (`NoHandlerFail`) keeps its
reference rows in `programExt`: the chunk rows of `T` and the padding with the wide row of `U` are
`.prim` rows, the same as under `program`.
-/
import BeamcProofs.Sim.SsaToMach.LowerRtSplitWideChains
import BeamcProofs.Sim.SsaToMach.LowerRtSplitWideRowsAtExt
import BeamcProofs.Sim.SsaToMach.LowerRtSplitWideHandlers

namespace BeamcProofs.Sim.SsaToMach.LowerRtSplitWide.ChainsExt

open Aeneas Aeneas.Std Result BeamcCore.Opt BeamcCore.LowerRt
open BeamcProofs.Spec BeamcProofs.Spec.FullSsa
open BeamcProofs.Opt.Extracted.CoreToFullSsa
open BeamcProofs.Opt.Extracted.CoreToFullSsa.Internal
open BeamcProofs.Opt.Extracted.Pipeline (replaceFunction)
open Outer Pad Rows3 Congr Twin Sites LinkCongr ProgramLevel Dispatch Step Chain Chains ExtCongr

variable {p : ssa.SsaProgram} {slot : Usize} {f g u : ssa.SsaFunction}

/-- **The certified split's premise**: no split site's failure edge leads into a handler block
(the Rust certified path splits only such sites). -/
def NoHandlerFail (s : Setup p slot f g u) : Prop :=
  ∀ b, ∀ site ∈ s.sitesAt b, (rawFailure site.i).bind (handlerAt g) = none

theorem exceptionTarget_none {h : ssa.SsaFunction} {e : Option ssa.BlockId}
    (n : e.bind (handlerAt h) = none) (base : Nat) : e.bind (exceptionTarget h base) = none := by
  cases e with
  | none => rfl
  | some e =>
    simp only [Option.bind_some] at n ⊢
    simp [exceptionTarget, n]

theorem callEdge_prim {rd ra : alloc.vec.Vec ssa.ValId} {op : ssa.PrimOp} {fl : Option ssa.BlockId}
    (h : ∀ a b c, op ≠ .Bif a b c) : callEdge (.Prim rd op ra fl) = none := by
  cases op
  case Bif a b c => exact absurd rfl (h a b c)
  all_goals cases fl <;> rfl

/-- A translated non-BIF primitive row of `instrExt` has a translated failure target. -/
theorem instrExt_cont_prim {ctx : ExtCtx} {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {link : Link} {resume : Option Edge} {rd ra : alloc.vec.Vec ssa.ValId} {op : ssa.PrimOp}
    {fl : Option ssa.BlockId} {x : Block} (notBif : ∀ a b c, op ≠ .Bif a b c)
    (h : instrExt ctx f base entry (.Prim rd op ra fl) link resume = some x) :
    ∃ fb, continuation f base fl = some fb := by
  cases hc : continuation f base fl with
  | some fb => exact ⟨fb, rfl⟩
  | none =>
    exfalso
    have hi : instr f base entry (.Prim rd op ra fl) link = none := by
      cases hi : instr f base entry (.Prim rd op ra fl) link with
      | none => rfl
      | some b =>
        obtain ⟨fb, h'⟩ := Sites.continuation_of_instr notBif hi
        rw [hc] at h'; cases h'
    cases fl with
    | none => cases hc
    | some e =>
      cases op
      case Bif a b c => exact notBif a b c rfl
      all_goals (try simp [instrExt, callEdge, hi, hc] at h)
      all_goals (try (rename_i t; cases t <;> simp at h))

section
variable (s : Setup p slot f g u) {external : FullMachine.Exports} {TT UU : FullSsa.Program}

/-- **Each site has its chain** (read through `programExt`). -/
theorem site_chainOut {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable} (hT : programExt (replaceFunction p slot g) external funIndex = some TT) (ff : FFacts f)
    {base : Nat} (placed : ModuleFunctionAt (replaceFunction p slot g) g base)
    {eb : ssa.SsaBlock} (heb : g.blocks.val.head? = some eb) {b : Nat} (hb : b < f.blocks.val.length)
    {site : Site} (hs : site ∈ s.sitesAt b) {World : Type} (runtime : Runtime World) :
    Nonempty (ChainOut runtime g.mod_atom.val g base eb.params.val (programLink (replaceFunction p slot g) funIndex)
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
  obtain ⟨x, hx, -⟩ := RowsAtExt.row_at hT (g_mem s) placed heb (List.getElem?_eq_getElem hg) (by
    rw [show site.k + 0 = site.k by omega] at at0
    exact at0)
  rw [hrow] at hx
  obtain ⟨fb, hfb⟩ := instrExt_cont_prim notBif' hx
  refine chainOut_of sok.ok facts ?_ runtime g.mod_atom.val
  intro fl hfl
  rw [hi] at hfl
  simp [instrFailBlock] at hfl
  subst hfl
  exact ⟨fb, hfb⟩

/-- **The chains of the split program** (full form). -/
def chainsOf {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable} (hT : programExt (replaceFunction p slot g) external funIndex = some TT) (ff : FFacts f)
    {World : Type} (runtime : Runtime World) (c : ChainSite) : Prop :=
  ∃ (base : Nat) (placed : ModuleFunctionAt (replaceFunction p slot g) g base)
    (placedU : ModuleFunctionAt (replaceFunction p slot u) u base)
    (eb : ssa.SsaBlock) (heb : g.blocks.val.head? = some eb) (b : Nat) (hb : b < f.blocks.val.length)
    (site : Site) (hs : site ∈ s.sitesAt b),
    c = siteChain b (Classical.choice (site_chainOut s hT ff placed heb hb hs runtime))

/-- **`T` holds the chain rows** (full form). -/
theorem chain_tRow {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable} (hT : programExt (replaceFunction p slot g) external funIndex = some TT) (ff : FFacts f)
    (nh : NoHandlerFail s)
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
  obtain ⟨x, hx, hT'⟩ := RowsAtExt.row_at hT (g_mem s) placed heb (List.getElem?_eq_getElem hg) at_
  obtain ⟨hj, hmap⟩ := mapM_get co.translated i (by rw [deref_val]; exact il)
  have e : (alloc.vec.Vec.deref site.chunk).val[i]'(by rw [deref_val]; exact il) = site.chunk.val[i]'il := by
    simp
  rw [e] at hmap
  obtain ⟨dsts, op, args, fail, hi', -, rowsShape⟩ := split_chunks_shape sok.ok
  obtain ⟨rd, op', ra, hrow, notBif'⟩ := rowsShape (site.chunk.val[i]'il)
    (by rw [deref_val]; exact List.getElem_mem il)
  have hpi : instr g base eb.params.val (site.chunk.val[i]'il) (programLink (replaceFunction p slot g) funIndex) =
      some (.prim co.prows[i]) := by
    rw [hmap]; simp
  have noH : (rawFailure (site.chunk.val[i]'il)).bind (exceptionTarget g base) = none := by
    rw [hrow]
    have n0 := nh b site hs
    rw [hi'] at n0
    exact exceptionTarget_none n0 base
  rw [hrow] at hx hpi noH
  rw [RowsAtExt.instrExt_prim (callEdge_prim notBif') hpi noH] at hx
  rw [Nat.add_assoc, hT', ← hx]

/-- **`U` holds the padding with the wide row in place** (full form). -/
theorem chain_uRow {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable} (hT : programExt (replaceFunction p slot g) external funIndex = some TT)
    (hU : programExt (replaceFunction p slot u) external funIndex = some UU) (ff : FFacts f)
    (nh : NoHandlerFail s)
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
  obtain ⟨y, hy, hU'⟩ := RowsAtExt.row_at hU (u_mem s) placedU hebU (List.getElem?_eq_getElem hu) at_
  rw [umod, s.sameLayout.blockPc base b] at hU'
  rw [Nat.add_assoc, hU']
  congr 1
  simp only [ChainSite.uRow]
  rw [hpar] at hy
  by_cases e : i = wideAt site.i (alloc.vec.Vec.deref site.chunk).val.length
  · rw [if_pos e] at hy ⊢
    have f0 := ff.prim (List.getElem?_eq_getElem hb) sok.orig sok.ok
    have hw : instr u base eb.params.val site.i (programLink (replaceFunction p slot u) funIndex) = some (.prim co.wide) := by
      rw [instr_congr s.sameLayout s.typesAgree base eb.params.val _ site.i f0.below,
        instr_link_congr s.twinProgs.link]
      exact co.wideTranslated
    obtain ⟨dsts, op, args, fail, hi', notBif, -⟩ := split_chunks_shape sok.ok
    have noH : (rawFailure site.i).bind (exceptionTarget u base) = none := by
      have n0 := exceptionTarget_none (nh b site hs) base
      cases hr : rawFailure site.i with
      | none => rfl
      | some e' =>
        rw [hr] at n0
        simp only [Option.bind_some] at n0 ⊢
        rw [exceptionTarget_congr s.sameLayout (Handlers.handler_same s)]
        exact n0
    rw [RowsAtExt.instrExt_prim (by rw [hi']; exact callEdge_prim notBif) hw noH] at hy
    exact (Option.some.inj hy).symm
  · rw [if_neg e] at hy ⊢
    simp [Pad.hc, instrExt, callEdge, instr, primitiveBlock, rawFailure] at hy
    rw [← hy]; rfl
end

end BeamcProofs.Sim.SsaToMach.LowerRtSplitWide.ChainsExt
