/-
L1 Ext port: outside the chains the full-form programs `T` and `U` hold the same rows.
-/
import BeamcProofs.Sim.SsaToMach.LowerRtSplitWideChainsExt
import BeamcProofs.Sim.SsaToMach.LowerRtSplitWideTwinExt
import BeamcProofs.Sim.SsaToMach.LowerRtSplitWideShared

namespace BeamcProofs.Sim.SsaToMach.LowerRtSplitWide.SharedExt

open Aeneas Aeneas.Std Result BeamcCore.Opt BeamcCore.LowerRt
open BeamcProofs.Spec BeamcProofs.Spec.FullSsa
open BeamcProofs.Opt.Extracted.CoreToFullSsa
open BeamcProofs.Opt.Extracted.CoreToFullSsa.Internal
open BeamcProofs.Opt.Extracted.Pipeline (replaceFunction)
open Outer Pad Rows3 Congr Twin Sites LinkCongr ProgramLevel Dispatch Step Chain Chains ExtCongr Code

open private placeFunctions from BeamcProofs.Opt.Extracted.CoreToFullSsa

variable {p : ssa.SsaProgram} {slot : Usize} {f g u : ssa.SsaFunction}

theorem head_of_functionExt {h : ssa.SsaFunction} {base : Nat} {ctx : ExtCtx} {link : Link}
    {arr : Array Block} (run : functionExt ctx h base link = some arr) :
    ∃ eb, h.blocks.val.head? = some eb := by
  unfold functionExt at run
  cases hh : h.blocks.val.head? with
  | none => simp [hh] at run
  | some eb => exact ⟨eb, rfl⟩


/-! ### A `-nifs` query's stub arguments survive the split -/

/-- The rows a split instruction is checked against are no `NifStart` rows, nor is the split
instruction. -/
theorem split_chunks_no_nif {ins : ssa.SsaInstr} {rows : Slice ssa.SsaInstr} {n0 : Usize}
    {types : Slice ssa.ValType} (h : lower_rt.split_chunks_ok ins rows n0 types = ok true) (d : List ssa.ValId) :
    isNifQuery d ins = false ∧ rows.val.any (isNifQuery d) = false := by
  obtain ⟨dsts, op, args, fail, rfl, kinds⟩ := Check.split_chunks_ok_cases h
  have notNif : op ≠ .NifStart := by
    rcases kinds with ⟨kind, hk, nz, -⟩ | ⟨size, idxs, inplace, rfl, -⟩ | ⟨rfl, -⟩
    · rcases Check.map_put_kind_ok hk with ⟨_, rfl⟩ | ⟨_, rfl⟩ | z
      · simp
      · simp
      · omega
    · simp
    · simp
  refine ⟨by cases op <;> simp_all [isNifQuery], ?_⟩
  rw [List.any_eq_false]
  intro r hr
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hr
  rcases kinds with ⟨kind, hk, nz, hc⟩ | ⟨size, idxs, inplace, rfl, hc⟩ | ⟨rfl, hc⟩
  · obtain ⟨_, _, _, _, ⟨P, _, _, each⟩, _, _⟩ := Check.map_put_chain_ok_spec hk nz hc
    obtain ⟨⟨rd, ra, hrow, -⟩, -⟩ := each j hj
    rw [hrow]; cases op <;> simp_all [isNifQuery]
  · obtain ⟨_, _, _, _, ⟨P, _, _, each⟩, _, _⟩ := Check.update_record_chain_ok_spec hc
    obtain ⟨rd, ri, ip, ra, hrow, -⟩ := each j hj
    rw [hrow]; simp [isNifQuery]
  · obtain ⟨odd, _, _, Q, _, lead, hL, lastRow, _, _, _, _⟩ := Check.map_get_chunks_ok_spec hc
    set L := rows.val.length / 2
    by_cases j1 : j < L
    · obtain ⟨⟨h1, h2, r1, -, -, -⟩, -⟩ := lead j j1
      obtain ⟨rd, ra, hrow, -⟩ := r1
      rw [hrow]; simp [isNifQuery]
    · by_cases j2 : j = L
      · subst j2
        obtain ⟨rd, ra, hrow, -⟩ := lastRow
        rw [hrow]; simp [isNifQuery]
      · obtain ⟨c, rfl⟩ : ∃ c, j = L + 1 + c := ⟨j - L - 1, by omega⟩
        obtain ⟨⟨h1, h2, -, r2, -, -⟩, -⟩ := lead c (by omega)
        obtain ⟨rd, ra, hrow, -⟩ := r2
        rw [hrow]; simp [isNifQuery]

/-- The padded rows hold the same `-nifs` queries as the split rows. -/
theorem tri_nif_pad {V : List ssa.ValType} {t0 t : Nat} {old new pad : List ssa.SsaInstr} {sites : List Site}
    (r : Tri V t0 old new pad t sites) (d : List ssa.ValId) :
    pad.any (isNifQuery d) = new.any (isNifQuery d) := by
  induction r with
  | nil => rfl
  | keep i _ ih => simp [List.any_append, ih]
  | split i chunk types n0 _ _ _ _ ok ih =>
    obtain ⟨notI, chunkNo⟩ := split_chunks_no_nif ok d
    have chunkNo' : chunk.val.any (isNifQuery d) = false := by simpa using chunkNo
    have padNo : (padOf i chunk.val.length).any (isNifQuery d) = false := by
      rw [List.any_eq_false]
      intro x hx
      simp only [padOf, List.mem_append, List.mem_replicate, List.mem_singleton] at hx
      rcases hx with (⟨_, rfl⟩ | rfl) | ⟨_, rfl⟩
      · simp [hc, isNifQuery]
      · simp [notI]
      · simp [hc, isNifQuery]
    rw [List.any_append, List.any_append, ih, chunkNo', padNo]

/-- **The twin keeps every `-nifs` query's stub arguments** (`nifArgs`): row by row the same
terminators and the same query rows. -/
theorem Setup.nifs_twin {p : ssa.SsaProgram} {slot : Usize} {f g u : ssa.SsaFunction}
    (s : Setup p slot f g u) : ∀ d, nifArgs u d = nifArgs g d :=
  nifArgs_congr s.ulen
    (fun d k h1 h2 => by
      obtain ⟨-, -, sites, r⟩ := s.blocks k (by rw [← s.glen]; exact h1) h1 h2
      exact tri_nif_pad r d)
    (fun k h1 h2 => by
      obtain ⟨-, ⟨-, -, hterm⟩, -⟩ := s.blocks k (by rw [← s.glen]; exact h1) h1 h2
      exact hterm)

/-- Same layout and the same terminator: the same resume edge. -/
theorem resumeAt_congr {f f' : ssa.SsaFunction} (s : SameLayout f f') (base : Nat) (entry : List ssa.ValId)
    {b b' : ssa.SsaBlock} (len : b'.instrs.val.length = b.instrs.val.length) (term : b'.term = b.term)
    (k : Nat) : resumeAt f' base entry b' k = resumeAt f base entry b k := by
  unfold resumeAt
  rw [len, term]
  split
  · cases b.term <;> simp only [resumeEdge, s.edge base entry]
  · rfl

/-- **Outside every chain, the full-form `T` and `U` agree.** -/
theorem shared {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable} (s : Setup p slot f g u) {external : FullMachine.Exports} {TT UU : FullSsa.Program}
    (hT : programExt (replaceFunction p slot g) external funIndex = some TT)
    (hU : programExt (replaceFunction p slot u) external funIndex = some UU) (ff : FFacts f)
    {World : Type} {runtime : Runtime World} (m pc : Nat)
    (notIn : ∀ c, ChainsExt.chainsOf s hT ff runtime c → ¬ c.InRange ⟨m, pc⟩) :
    (TT.blocks m)[pc]? = (UU.blocks m)[pc]? := by
  rcases TwinExt.blocks s.twinProgs rfl hT hU m pc with e | ⟨base, arrT, arrU, plT, plU, le, fT, fU, rT, rU⟩
  · exact e.symm
  have gm := Shared.mod_of_layout plT
  have plT' : ModuleFunctionAt (replaceFunction p slot g) g base := by
    unfold ModuleFunctionAt; rw [gm]; exact plT
  have plU' : ModuleFunctionAt (replaceFunction p slot u) u base := by
    unfold ModuleFunctionAt; rw [s.twinFns.mod, gm]; exact plU
  have sizeT := extMember_sized (replaceFunction p slot g) _ _ _ _ fT
  by_cases inside : pc - base < arrT.size
  · obtain ⟨eb, heb⟩ := head_of_functionExt fT
    obtain ⟨ebU, hebU, hpar⟩ := s.uHead heb
    obtain ⟨b, blk, k, hblk, hk, rfl⟩ := pc_decompose g base pc le (by omega)
    have hg : b < g.blocks.val.length := (List.getElem?_eq_some_iff.mp hblk).1
    have hb : b < f.blocks.val.length := by rw [← s.glen]; exact hg
    have hu : b < u.blocks.val.length := by rw [s.ulen]; exact hg
    have blkEq : blk = g.blocks.val[b] := (Option.some.inj ((List.getElem?_eq_getElem hg).symm.trans hblk)).symm
    subst blkEq
    have hblkU := List.getElem?_eq_getElem hu
    obtain ⟨-, ⟨-, -, hterm⟩, -⟩ := s.blocks b hb hg hu
    have rows := s.sameLayout.rows b hg hu
    have pcb := s.sameLayout.blockPc base b
    have umod : u.mod_atom = g.mod_atom := s.twinFns.mod
    subst gm
    rcases Nat.lt_or_eq_of_le hk with lt | rfl
    · rcases (s.tri hb hg hu).kept k lt with ⟨site, hs, l1, l2⟩ | ⟨i, hi, e1, e2⟩
      · exfalso
        apply notIn _ ⟨base, plT', plU', eb, heb, b, hb, site, hs, rfl⟩
        refine ⟨rfl, by simp [siteChain]; omega, ?_⟩
        have len := (Classical.choice (ChainsExt.site_chainOut s hT ff plT' heb hb hs runtime)).length
        simp only [siteChain, Chains.deref_val] at len ⊢
        simp only [Site.len] at l2
        omega
      · obtain ⟨x, hx, hTx⟩ := RowsAtExt.row_at hT (g_mem s) plT' heb hblk e1
        obtain ⟨y, hy, hUy⟩ := RowsAtExt.row_at hU (u_mem s) plU' hebU hblkU e2
        have f0 := ff b _ (List.getElem?_eq_getElem hb) i hi
        rw [hpar, TwinExt.ctx_eq s.twinProgs rfl, instrExt_link_congr s.twinProgs.link,
          resumeAt_congr s.sameLayout base eb.params.val rows hterm,
          instrExt_congr s.sameLayout s.typesAgree (Handlers.handler_same s) (Setup.nifs_twin s) _ base _ _ i _ f0.1, hx] at hy
        obtain rfl := Option.some.inj hy
        rw [umod, pcb] at hUy
        rw [hTx, hUy]
    · obtain ⟨x, hx, hTx⟩ := RowsAtExt.term_at hT (g_mem s) plT' heb hblk
      obtain ⟨y, hy, hUy⟩ := RowsAtExt.term_at hU (u_mem s) plU' hebU hblkU
      rw [hpar, hterm, rows, pcb, termBlockExt_link_congr s.twinProgs.link,
        termBlockExt_congr s.sameLayout, hx] at hy
      obtain rfl := Option.some.inj hy
      rw [umod, pcb, rows] at hUy
      rw [hTx, hUy]
  · have sizeU := extMember_sized (replaceFunction p slot g) _ _ _ _ fU
    rw [s.sameLayout.len, s.sameLayout.blockPc base] at sizeU
    rw [rT, rU, Array.getElem?_eq_none (by omega), Array.getElem?_eq_none (by omega)]

/-- **A chain's failure target is inside no chain.** -/
theorem fail_ok {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable} (s : Setup p slot f g u) {external : FullMachine.Exports} {TT : FullSsa.Program}
    (hT : programExt (replaceFunction p slot g) external funIndex = some TT) (ff : FFacts f)
    {World : Type} {runtime : Runtime World} (c : ChainSite) (tg : Nat)
    (hc : ChainsExt.chainsOf s hT ff runtime c) (hf : c.wide.failBlock = some tg) :
    ∀ c', ChainsExt.chainsOf s hT ff runtime c' → ¬ c'.Interior ⟨c.m, tg⟩ := by
  obtain ⟨base, placed, placedU, eb, heb, b, hb, site, hs, rfl⟩ := hc
  intro c' hc' hint
  obtain ⟨base', placed', placedU', eb', heb', b', hb', site', hs', rfl⟩ := hc'
  generalize hco : Classical.choice (ChainsExt.site_chainOut s hT ff placed heb hb hs runtime) = co at hf hint
  simp only [siteChain] at hf hint
  have hg : b < g.blocks.val.length := by rw [s.glen]; exact hb
  have hu : b < u.blocks.val.length := by rw [s.ulen]; exact hg
  have sok := (s.tri hb hg hu).sites_ok site hs
  obtain ⟨dsts, op, args, fail, hi, notBif, -⟩ := split_chunks_shape sok.ok
  have wt0 := co.wideTranslated
  have wt : instr g base eb.params.val (.Prim dsts op args fail) (programLink (replaceFunction p slot g) funIndex) =
      some (.prim co.wide) := by rw [← hi]; exact wt0
  have cont := Shared.instr_prim_fail notBif wt
  rw [hf] at cont
  obtain ⟨e1, e2⟩ := BeamcProofs.Sim.SsaToMach.StackMapCheck.Semantics.continuation_spec cont
  cases hfl : fail with
  | none => rw [hfl] at e1; cases e1
  | some tb =>
    rw [hfl] at e1
    simp only [Option.map_some, Option.some.injEq] at e1
    obtain ⟨tblk, htblk, -⟩ := e2 tb hfl
    have htb : tb.val < g.blocks.val.length := (List.getElem?_eq_some_iff.mp htblk).1
    obtain ⟨hm, lo, hi'⟩ := hint
    have len2 := (Classical.choice (ChainsExt.site_chainOut s hT ff placed' heb' hb' hs' runtime)).length
    simp only [siteChain, Chains.deref_val] at lo hi' len2
    have hg' : b' < g.blocks.val.length := by rw [s.glen]; exact hb'
    obtain ⟨fit', pos'⟩ := site_fits s hb' hs'
    simp only [Site.len] at fit' pos'
    have bz : ∀ bs, blockPc g bs 0 = bs := fun bs => by simp [blockPc]
    have mT := BeamcProofs.Opt.Extracted.CoreToFullSsa.blockPc_mono (f := g) (base := base) (Nat.zero_le tb.val)
    have eT := BeamcProofs.Opt.Extracted.CoreToFullSsa.terminator_before_end (f := g) (base := base) htblk
    have mC := BeamcProofs.Opt.Extracted.CoreToFullSsa.blockPc_mono (f := g) (base := base') (Nat.zero_le b')
    have eC := BeamcProofs.Opt.Extracted.CoreToFullSsa.terminator_before_end (f := g) (base := base')
      (List.getElem?_eq_getElem hg')
    rw [bz] at mT mC
    have hpl : (g, base) ∈ placeFunctions ((replaceFunction p slot g).functions.val.filter
        fun f => f.mod_atom.val == g.mod_atom.val) 0 := placed
    have hpl' : (g, base') ∈ placeFunctions ((replaceFunction p slot g).functions.val.filter
        fun f => f.mod_atom.val == g.mod_atom.val) 0 := placed'
    subst e1
    obtain ⟨-, rfl⟩ := placed_unique hpl hpl' (pc := blockPc g base tb.val) (by omega) (by omega)
      (by omega) (by omega)
    obtain ⟨-, hrow⟩ := BeamcProofs.Opt.Extracted.Bsm.blockPc_row_inj (f := g) (base := base)
      htblk (Nat.zero_le _) (List.getElem?_eq_getElem hg')
      (show blockPc g base tb.val - blockPc g base b' ≤ _ by omega) (by omega)
    omega

end BeamcProofs.Sim.SsaToMach.LowerRtSplitWide.SharedExt
