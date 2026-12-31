/-
L1 (stage 101, Route B): outside the chains `T` and `U` hold the same rows; a chain's failure target
is a block start, never inside a chain.
-/
import BeamcProofs.Sim.SsaToMach.LowerRtSplitWideCode
import BeamcProofs.Sim.SsaToMach.StackMapCheck.Semantics

namespace BeamcProofs.Sim.SsaToMach.LowerRtSplitWide.Shared

open Aeneas Aeneas.Std Result BeamcCore.Opt BeamcCore.LowerRt
open BeamcProofs.Spec BeamcProofs.Spec.FullSsa
open BeamcProofs.Opt.Extracted.CoreToFullSsa
open BeamcProofs.Opt.Extracted.CoreToFullSsa.Internal
open BeamcProofs.Opt.Extracted.Pipeline (replaceFunction)
open Outer Pad Rows3 Congr Twin Sites LinkCongr ProgramLevel Dispatch Step Chain RowsAt Chains Code

open private placeFunctions from BeamcProofs.Opt.Extracted.CoreToFullSsa

variable {p : ssa.SsaProgram} {slot : Usize} {f g u : ssa.SsaFunction}

theorem head_of_function {h : ssa.SsaFunction} {base : Nat} {le : ssa.FuncId → Option Nat} {link : Link}
    {arr : Array Block} (run : function h base le link = some arr) :
    ∃ eb, h.blocks.val.head? = some eb := by
  unfold function at run
  cases hh : h.blocks.val.head? with
  | none => simp [hh] at run
  | some eb => exact ⟨eb, rfl⟩

theorem mod_of_layout {q : ssa.SsaProgram} {h : ssa.SsaFunction} {base m : Nat}
    (pl : (h, base) ∈ moduleLayout q m) : h.mod_atom.val = m := by
  have hp : (h, base) ∈ placeFunctions (q.functions.val.filter fun f => f.mod_atom.val == m) 0 := pl
  have := (List.mem_filter.mp (placed_mem hp)).2
  simpa using this

/-- **Outside every chain, `T` and `U` agree.** -/
theorem shared (s : Setup p slot f g u) {external : FullMachine.Exports} {TT UU : FullSsa.Program}
    (hT : program (funIndex := none) (replaceFunction p slot g) external = some TT)
    (hU : program (funIndex := none) (replaceFunction p slot u) external = some UU) (ff : FFacts f)
    {World : Type} {runtime : Runtime World} (m pc : Nat)
    (notIn : ∀ c, chainsOf s hT ff runtime c → ¬ c.InRange ⟨m, pc⟩) :
    (TT.blocks m)[pc]? = (UU.blocks m)[pc]? := by
  rcases s.twinProgs.blocks hT hU m pc with e | ⟨base, arrT, arrU, plT, plU, le, fT, fU, rT, rU⟩
  · exact e.symm
  have gm := mod_of_layout plT
  have plT' : ModuleFunctionAt (replaceFunction p slot g) g base := by
    unfold ModuleFunctionAt; rw [gm]; exact plT
  have plU' : ModuleFunctionAt (replaceFunction p slot u) u base := by
    unfold ModuleFunctionAt; rw [s.twinFns.mod, gm]; exact plU
  have sizeT := referenceMember_sized (replaceFunction p slot g) _ _ _ _ fT
  have sizeU := referenceMember_sized (replaceFunction p slot u) _ _ _ _ fU
  rw [s.sameLayout.len, s.sameLayout.blockPc base] at sizeU
  rw [rT, rU]
  by_cases inside : pc - base < arrT.size
  · obtain ⟨eb, heb⟩ := head_of_function fT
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
    have b0 := BeamcProofs.Opt.Extracted.CoreToFullSsa.blockPc_mono (f := g) (base := base) (Nat.zero_le b)
    have bz : blockPc g base 0 = base := by simp [blockPc]
    have off : blockPc g base b + k - base = blockPc g base b - base + k := by omega
    rcases Nat.lt_or_eq_of_le hk with lt | rfl
    · rcases (s.tri hb hg hu).kept k lt with ⟨site, hs, l1, l2⟩ | ⟨i, hi, e1, e2⟩
      · exfalso
        apply notIn _ ⟨base, plT', plU', eb, heb, b, hb, site, hs, rfl⟩
        refine ⟨gm.symm, by simp [siteChain]; omega, ?_⟩
        have len := (Classical.choice (site_chainOut s hT ff plT' heb hb hs runtime)).length
        simp only [siteChain, Chains.deref_val] at len ⊢
        simp only [Site.len] at l2
        omega
      · obtain ⟨x, hoff, hx, hat, -⟩ :=
          BeamcProofs.Opt.Extracted.TcoConcrete.TcoEnv.function_block_instr_at fT heb hblk e1
        obtain ⟨y, hoffU, hy, hatU, -⟩ :=
          BeamcProofs.Opt.Extracted.TcoConcrete.TcoEnv.function_block_instr_at fU hebU hblkU e2
        have f0 := ff b _ (List.getElem?_eq_getElem hb) i hi
        rw [hpar, instr_congr s.sameLayout s.typesAgree base eb.params.val _ i f0.1,
          instr_link_congr s.twinProgs.link, hx] at hy
        obtain rfl := Option.some.inj hy
        have offU : blockPc g base b - base + k = blockPc u base b - base + k := by rw [pcb]
        rw [off, Array.getElem?_eq_getElem hoff, hat, offU, Array.getElem?_eq_getElem hoffU, hatU]
    · obtain ⟨tm, hoff, htm, hat, -⟩ :=
        BeamcProofs.Opt.Extracted.TcoConcrete.TcoEnv.function_block_term_at fT heb hblk
      obtain ⟨tmU, hoffU, htmU, hatU, -⟩ :=
        BeamcProofs.Opt.Extracted.TcoConcrete.TcoEnv.function_block_term_at fU hebU hblkU
      rw [hpar, hterm, term_congr s.sameLayout, term_link_congr s.twinProgs.link, htm] at htmU
      obtain rfl := Option.some.inj htmU
      have offU : blockPc g base b - base + g.blocks.val[b].instrs.val.length =
          blockPc u base b - base + u.blocks.val[b].instrs.val.length := by rw [pcb, rows]
      rw [off, Array.getElem?_eq_getElem hoff, hat, offU, Array.getElem?_eq_getElem hoffU, hatU]
  · rw [Array.getElem?_eq_none (by omega), Array.getElem?_eq_none (by omega)]

theorem instr_prim' {h : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId} {link : Link}
    {rd ra : alloc.vec.Vec ssa.ValId} {op : ssa.PrimOp} {fail : Option ssa.BlockId} {p : Prim}
    {fb : Option Nat} (notBif : ∀ a b c, op ≠ .Bif a b c) (hp : prim op = some p)
    (exit : continuation h base fail = some fb) :
    instr h base entry (.Prim rd op ra fail) link =
      some (.prim ⟨resultRep h rd.val p, ra.val.map (operand entry), rd.val.map (BeamcProofs.Opt.Extracted.CoreToFullSsa.slot entry), fb⟩) := by
  cases op
  case Bif a b c => exact absurd rfl (notBif a b c)
  all_goals first
    | (simp only [instr, hp, exit, Option.bind_eq_bind, Option.pure_def, Option.bind_some]; done)
    | simp_all [instr, prim]

/-- A translated non-BIF primitive row fails to its translated failure target. -/
theorem instr_prim_fail {h : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId} {link : Link}
    {rd ra : alloc.vec.Vec ssa.ValId} {op : ssa.PrimOp} {fl : Option ssa.BlockId} {pb : PrimBlock}
    (notBif : ∀ a b c, op ≠ .Bif a b c) (run : instr h base entry (.Prim rd op ra fl) link = some (.prim pb)) :
    continuation h base fl = some pb.failBlock := by
  obtain ⟨fb, hfb⟩ := continuation_of_instr notBif run
  have hp : ∃ p, prim op = some p := by
    cases hq : prim op with
    | some q => exact ⟨q, rfl⟩
    | none =>
      exfalso
      cases op
      case Bif a b c => exact notBif a b c rfl
      all_goals simp_all [instr]
  obtain ⟨q, hq⟩ := hp
  have := instr_prim' (h := h) (base := base) (entry := entry) (link := link) (rd := rd) (ra := ra)
    (fail := fl) notBif hq hfb
  rw [this] at run
  simp only [Option.some.injEq, Block.prim.injEq] at run
  rw [hfb, ← run]

/-- **A chain's failure target is inside no chain.** -/
theorem fail_ok (s : Setup p slot f g u) {external : FullMachine.Exports} {TT : FullSsa.Program}
    (hT : program (funIndex := none) (replaceFunction p slot g) external = some TT) (ff : FFacts f)
    {World : Type} {runtime : Runtime World} (c : ChainSite) (tg : Nat)
    (hc : chainsOf s hT ff runtime c) (hf : c.wide.failBlock = some tg) :
    ∀ c', chainsOf s hT ff runtime c' → ¬ c'.Interior ⟨c.m, tg⟩ := by
  obtain ⟨base, placed, placedU, eb, heb, b, hb, site, hs, rfl⟩ := hc
  intro c' hc' hint
  obtain ⟨base', placed', placedU', eb', heb', b', hb', site', hs', rfl⟩ := hc'
  generalize hco : Classical.choice (site_chainOut s hT ff placed heb hb hs runtime) = co at hf hint
  simp only [siteChain] at hf hint
  have hg : b < g.blocks.val.length := by rw [s.glen]; exact hb
  have hu : b < u.blocks.val.length := by rw [s.ulen]; exact hg
  have sok := (s.tri hb hg hu).sites_ok site hs
  obtain ⟨dsts, op, args, fail, hi, notBif, -⟩ := split_chunks_shape sok.ok
  have wt0 := co.wideTranslated
  have wt : instr g base eb.params.val (.Prim dsts op args fail) (programLink (funIndex := none) (replaceFunction p slot g)) =
      some (.prim co.wide) := by rw [← hi]; exact wt0
  have cont := instr_prim_fail notBif wt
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
    have len2 := (Classical.choice (site_chainOut s hT ff placed' heb' hb' hs' runtime)).length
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

end BeamcProofs.Sim.SsaToMach.LowerRtSplitWide.Shared
