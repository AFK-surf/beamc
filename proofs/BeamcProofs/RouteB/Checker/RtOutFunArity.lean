import BeamcProofs.RouteB.Checker.BarTgtRun
import BeamcProofs.RouteB.Checker.PrimStep
import BeamcProofs.RouteB.Checker.RtOutExc
import BeamcProofs.RouteB.Checker.RtOutPrim
import BeamcProofs.RouteB.Checker.RtOutRun

/-!
# `IsFunctionArity` (`code = 2#u32`, `PrimResult::Query`) in `RouteB/Checker`

At a `CallRt .Prim` step whose descriptor names `IsFunctionArity` (`¬ NotFunArity cl`), the machine reads two term
arguments from `x0`/`x1`, returns `1` or `0` in `cret`, and the source evaluates
`TypeTest.check .functionArity [fv, av]` into a single `.Bool` destination.

This module provides:
* `funArity_bool_eq`: `TypeTest.check .functionArity [fv, av] = some (isFunArityBool fv av)` for any represented values;
* `funArity_of_not_notFunArity`: unpacks `¬ NotFunArity cl`;
* `prim_query_answer` / `prim_query_places`: `BarAnswer` and `OnlyPlaces (fun p => p = .reg cret)` from `PrimQueryStep`;
* `prim_query_tgt`: `BarTgtRun.barTgt_at_ty` specialized to `ty := .Bool`.
-/

namespace BeamcProofs.RouteB.Checker.RtOutFunArity

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.CertCheck
open BeamcProofs.CertCheck.BarPlace (Place)
open BeamcProofs.CertCheck.BarRetReg (OnlyPlaces callClobbers_onlyRets)
open BeamcProofs.CertCheck.CallMove (CallTgt restart)
open BeamcProofs.CertCheck.CutChecked
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.RetWord (pwOf wordAt)
open BeamcProofs.CertCheck.SegprodTrace
open BeamcProofs.Opt.Extracted.CoreToFullSsa (operand slot blockPc)
open BeamcProofs.Opt.FullPassSound.Gvn (verifierDestinations)
open BeamcProofs.RouteB.Checker.BarTgtRun (BarAnswer RetsOpen back_at barTgt_at_ty barrier_at)
open BeamcProofs.RouteB.Checker.CallClause (BarHere)
open BeamcProofs.RouteB.Checker.CallHomes (bar_at)
open BeamcProofs.RouteB.Checker.CallResume (NotFunArity seen_back)
open BeamcProofs.RouteB.Checker.Callee (homeCsr)
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.GcBifRun (BifStat)
open BeamcProofs.RouteB.Checker.GcRun (EpochOpens)
open BeamcProofs.RouteB.Checker.GuardPreRun (iter_args)
open BeamcProofs.RouteB.Checker.HeapMovesRun (MoveStat)
open BeamcProofs.RouteB.Checker.MachInv (wArena)
open BeamcProofs.RouteB.Checker.MacroBounds (AtFail not_bifRaised)
open BeamcProofs.RouteB.Checker.MidState (movePc)
open BeamcProofs.RouteB.Checker.PrimStep
open BeamcProofs.RouteB.Checker.RetSiteOf (CallOp)
open BeamcProofs.RouteB.Checker.RtOutExc (collects_prim)
open BeamcProofs.RouteB.Checker.RtOutRun (cast64_inj)
open BeamcProofs.RouteB.Checker.WalkStateAt (iter_grow good_of_event)
open BeamcProofs.RouteB.Checker.WholeStep
open BeamcProofs.RouteB.Checker.Walk (WState)
open BeamcProofs.Sim.F0.CertBridge (MfIn)
open BeamcProofs.Sim.MachEv (Arch heapView isFunArityBool xWord)
open BeamcProofs.Ssa (deref_val)
open BeamcProofs.SsaSym (Sigs)
open BeamcProofs.SsaSym.Ext (AtBarrier ProcKeep Quiet ResVia RowsAt step_at safeFrom_next)
open BeamcProofs.SsaSym.W (Reads WArena)
open BeamcProofs.Top (InLen)
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim

variable {World : Type}

/-! ## Pure correspondence -/

private theorem fullRepr_typeTestOperand {h : HeapView} {w : BitVec 64} {v : FullVal}
    (hv : FullRepr h w v) : v.typeTestOperand = true := by
  cases hv with
  | legacy hl _ =>
    obtain ⟨old, hr, rfl⟩ := hl
    generalize wordU w = u at hr
    cases hr <;> rfl
  | entity _ _ he => cases he <;> rfl
  | _ => rfl

/-- `TypeTest.check .functionArity` agrees with `MachEv.isFunArityBool` on all represented values:
`FullRepr` excludes non-term operands and legacy funs, and bounds local/export fun arities by `2^32`. -/
theorem funArity_bool_eq {h : HeapView} {wf wa : BitVec 64} {fv av : FullVal}
    (hf : FullRepr h wf fv) (ha : FullRepr h wa av) :
    TypeTest.check .functionArity [fv, av] = some (isFunArityBool fv av) := by
  have htf := fullRepr_typeTestOperand hf
  have hta := fullRepr_typeTestOperand ha
  cases hf with
  | @closure _ _ m index arity _ _ caps _ _ _ _ _ _ _ _ har _ _ _ _ _ _ =>
    cases av <;> try (simp only [TypeTest.check, htf, hta, Bool.and_self, ↓reduceIte, isFunArityBool]; rfl)
    rename_i n
    have h1 : TypeTest.check .functionArity [.fn (.local m index arity) caps, .int n] =
        some (n == (↑arity : Int)) := by
      simp only [TypeTest.check, htf, hta, Bool.and_self, ↓reduceIte]; rfl
    rw [h1]
    congr 1
    dsimp only [isFunArityBool]
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
    constructor <;> (intro h0; omega)
  | @exportFun _ m f arity _ _ _ _ _ _ _ har _ =>
    cases av <;> try (simp only [TypeTest.check, htf, hta, Bool.and_self, ↓reduceIte, isFunArityBool]; rfl)
    rename_i n
    have h1 : TypeTest.check .functionArity [.fn (.exported m f arity) [], .int n] =
        some (n == (↑arity : Int)) := by
      simp only [TypeTest.check, htf, hta, Bool.and_self, ↓reduceIte]; rfl
    rw [h1]
    congr 1
    dsimp only [isFunArityBool]
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
    constructor <;> (intro h0; omega)
  | entity _ _ he =>
    cases he <;> simp only [TypeTest.check, htf, hta, Bool.and_self, ↓reduceIte, isFunArityBool] <;> rfl
  | legacy hl _ =>
    obtain ⟨old, hr, rfl⟩ := hl
    generalize wordU wf = u at hr
    cases hr <;> simp only [FullVal.ofVal, TypeTest.check, htf, hta, Bool.and_self, ↓reduceIte, isFunArityBool] <;> rfl
  | _ =>
    simp only [TypeTest.check, htf, hta, Bool.and_self, ↓reduceIte, isFunArityBool] <;> rfl

/-- `¬ NotFunArity cl` unpacks to a `CallRt .Prim` call whose descriptor names `code = 2#u32`. -/
theorem funArity_of_not_notFunArity {mf : BeamcCore.Mach.mach.PhysMachFunction} {sigs : Slice (U32 × U32)}
    {atoms : Slice String} {cl : Call mf sigs atoms} (h : ¬ NotFunArity cl) :
    ∃ n0 r1 key, cl.op = .CallRt .Prim n0 ∧ cl.pB.ri.args.val[1]? = some r1 ∧
      mach_verify.segprod.prim_desc_before mf cl.pos r1 = ok (some (2#u32, key)) := by
  by_contra hno
  exact h fun n0 r1 key h1 h2 h3 => hno ⟨n0, r1, key, h1, h2, h3⟩

/-- `LaneRepr view .Bool` never holds on `theNonValue`. -/
theorem bool_not_theNonValue {view : HeapView} {v : FullVal} :
    ¬ LaneRepr view .Bool MachEv.theNonValue v := by
  rintro (⟨h, -⟩ | ⟨h, -⟩) <;> exact absurd h (by decide)

/-! ## Target's barrier answer and `BarTgt` at `ty := .Bool` -/

section Tgt
variable {P : WProg World} {mabi : MachEv.Abi} {row : MachEv.AbiRow} {sigs : Sigs} {R : WRun P mabi}
  {g c k0 i : Nat} {k : Nat × Nat} {π : Nat → Nat} {p : CPath} {eC : Nat → BitVec 64} {pin : EntryPin}
  {σs : State World} {pi ci : Usize} {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : U64}
  {t : List (Nat × Nat)} {y : WState} {psT ps' : certcheck_mach.path_check.P} {lits : certcheck_word.Lits}
  {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena} {st st2 : certcheck_mach.MState} {cur cur2 : certcheck_mach.Cursor}
  {step op : U32} {imm : alloc.vec.Vec U64} {args : alloc.vec.Vec U32}
  {cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms}

/-- An `IsFunctionArity` barrier step as `barTgt_at_ty` reads it. -/
theorem prim_query_answer (G : MoveStat P g) (hs : ci.val < (P.X g).segs.val.length) {j : Nat} {a : SymStep}
    (ha : ((P.X g).segs.val[ci.val]'hs).steps.val[j]? = some a) {n : U32} {immB : alloc.vec.Vec U64}
    {xs : alloc.vec.Vec U32} {ro : alloc.vec.Vec opt_verify.seg.Loc}
    (B : PrimQueryStep (P.W g) cl a n immB xs ro) : BarAnswer P g cl a 7#u32 immB xs ro := by
  obtain ⟨ar1, ar2, -, hcc, hcr, gA⟩ := B.writes
  have noNone : opt_verify.seg.Loc.Reg opt_verify.seg.NONE ∉ ro.val := by
    have h := BeamcProofs.CertCheck.SegprodGcInline.roots_ok_noNone
      (BeamcProofs.CertCheck.GcTgtWalk.step_tree_roots
        (BeamcProofs.CertCheck.SegCheckSound.check_segment_steps (G.chk ci hs) _ a ha).2 B.kind)
    rwa [deref_val] at h
  have noBsm : 7#u32 ≠ certcheck_mach.path_check.B_PRIM ∨ immB.val[0]? ≠ some (UScalar.cast .U64 BeamcCore.CertCheck.ssa.PRIM_BS_START_MATCH) := by
    right
    obtain ⟨r1, -, hdesc⟩ := B.desc
    obtain ⟨_, _, _, -, -, -, hpk, -⟩ := BeamcProofs.RouteB.E2.prim_desc_before_sound hdesc
    rw [prim_key_head hpk]
    intro heq; simp only [Option.some.injEq] at heq
    have := congrArg UScalar.val heq
    simp [BeamcCore.CertCheck.ssa.PRIM_BS_START_MATCH] at this
  exact ⟨B.kind, collects_prim, noBsm,
    ⟨cl.pB, _, a.writes, ar1, ar2, rfl, hcc, fun _ h => h⟩,
    ⟨cl.pB, ar2, cl.arA, hcr, gA⟩, noNone⟩

/-- The only place an `IsFunctionArity` barrier step writes a value is `cret`. -/
theorem prim_query_onlyPlaces {a : SymStep} {n : U32} {immB : alloc.vec.Vec U64}
    {xs : alloc.vec.Vec U32} {ro : alloc.vec.Vec opt_verify.seg.Loc}
    (B : PrimQueryStep (P.W g) cl a n immB xs ro) :
    OnlyPlaces (wArena ar) (fun q => q = .reg cl.pB.ri.cret.val) a.writes.val := by
  obtain ⟨ar1, ar2, -, hcc, -, -⟩ := B.writes
  have oR := callClobbers_onlyRets hcc
  intro w hw hv
  obtain ⟨r, hr, hl⟩ := oR w hw hv
  have hr' : r = UScalar.cast .U32 cl.pB.ri.cret := by
    simpa [Std.Array.make, Array.to_slice] using hr
  subst hr'
  exact ⟨.reg cl.pB.ri.cret.val, rfl, UScalar.cast .U32 cl.pB.ri.cret, by
    rw [hl], UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)⟩

/-- **The target's half at the return of an `IsFunctionArity` call** (`CallTgt`), using `barTgt_at_ty` at `ty := .Bool`. -/
theorem prim_query_tgt (R0 : Reads) (S : ProgStat P mabi row sigs) (r : RunStat R) (x86 : P.arch = Arch.x86)
    (hg : g < P.nfun) (G : MoveStat P g) (BF : BifStat P g) (hmf : MfIn P.arch.csrs P.prog g (P.W g).mf)
    (frame : P.prog.frameSize g = (P.W g).mf.frame_size.val) (epo : EpochOpens R) (pwo : RetsOpen R)
    (H : BarHere P g c k0 π i p eC pin σs (R.T.st k.1) pi ci ar0 w0 t y psT ps' lits ar ar2 st st2 cur cur2 step op imm
      args cl) {n0 : U32} (hcop : cl.op = .CallRt .Prim n0) (named : n0 ≠ opt_verify.seg.NONE) {a : SymStep}
    (ha : ((P.X g).segs.val[ci.val]'H.hs).steps.val[y.2.2.1.step.val]? = some a) {n : U32}
    {immB : alloc.vec.Vec U64} {xs : alloc.vec.Vec U32} {ro : alloc.vec.Vec opt_verify.seg.Loc}
    (B : PrimQueryStep (P.W g) cl a n immB xs ro) {kr : Nat} (hk : k.1 ≤ kr) (hin : InLen R.T.len kr)
    (trav : R.ATrav k0 (i + 1) (kr, 0)) {rowC : MachEv.AbiRow} (coll : rowC.collects = true)
    (cb : CallContract.CallBack P.arch mabi P.prog rowC (movePc (R.T.st k.1) cl.pos.val) (R.T.st kr))
    (hret : (R.T.st kr).m.regs P.arch.retReg = 0 ∨ (R.T.st kr).m.regs P.arch.retReg = 1)
    (cretEq : cl.pB.ri.cret.val = P.arch.retReg)
    (one : ∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar → ∀ q, bar.results.val = [q] →
      ∃ x, BeamcProofs.RouteB.Checker.MachInv.RegHolds st2 x q.val)
    (resTy : ∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar → ∀ q ∈ bar.results.val, ∀ u,
      ar.nodes.val[q.val]? = some (.Val u) → (P.X g).f.val_types.val[u.val]? = some .Bool)
    (nmd : ResNamed ar psT ps' step)
    (stOk : BeamcProofs.RouteB.Checker.BarTgtRun.BarStackOk P g cl.pos.val (R.T.st k.1)) :
    (CallTgt (P.X g) eC (homeCsr P.arch P.prog (R.T.st kr)) pin c (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g) σs
      (R.T.st k.1) (R.T.st kr) pi ci ar0 w0 ((P.X g).segs.val[ci.val]'H.hs) y psT ps' ar st cur step ar2 st2 cur2 ∧
    ∃ RR HH, P.pw g k0 pi = pwOf (P.X g) RR HH ci pi ∧
      HH (i + 1) = MachEv.heapView (P.X g).arch (P.X g).prog (R.T.st kr) ∧
      RR ar0 w0 (i + 1) = Reads.ofState (seen (P.X g) (P.W g) ci (R.T.st kr) (restart ar2 st2 cur2)).m) ∧
    seen (P.X g) (P.W g) ci (R.T.st kr) (restart ar2 st2 cur2) = R.T.st kr := by
  have BA := prim_query_answer G H.hs ha B
  have onlyR := prim_query_onlyPlaces (ar := ar) B
  have ops : CallOp cl.op := .inl ⟨.Prim, n0, hcop, .inr trivial⟩
  obtain ⟨pc, seenB⟩ := back_at S hg frame H ops (.inr ⟨_, hcop⟩) ha BA cb
  refine ⟨barTgt_at_ty R0 CutStepGlue.gcGrows S r x86 hg G BF hmf frame epo pwo H (.inr ⟨_, hcop⟩) named ha BA hk hin
    trav pc cb (cb.rootsMove coll) (by rw [seenB]) rfl rfl (ty := .Bool) onlyR
    (by rintro _ rfl; rfl)
    (by
      rintro _ rfl
      rw [cretEq]
      rcases hret with h0 | h1
      · exact .inr (.inr ⟨false, h0, nmd, fun bar hb q hq u hu _ => resTy bar hb q hq u hu⟩)
      · exact .inr (.inr ⟨true, h1, nmd, fun bar hb q hq u hu _ => resTy bar hb q hq u hu⟩))
    (fun _ _ => nmd)
    (fun bar hb q hq u hu => .inr (resTy bar hb q hq u hu))
    (BeamcProofs.CertCheck.NoFresh.noFresh_of_accepted_notMap R0 CutStepGlue.gcGrows H.path.2.2.1 H.path.2.1 H.tgt H.hpc
      H.hs ((S.fn g hg).fwd ci H.hs) H.iter H.event H.facts2 (by
        rintro ⟨_, h11⟩
        obtain ⟨_, hii, -, -⟩ := BeamcProofs.RouteB.Checker.GuardPreRun.iter_args H.iter ha B.kind
        obtain ⟨_, -, hdesc⟩ := B.desc
        obtain ⟨_, _, _, -, -, -, hpk, -⟩ := BeamcProofs.RouteB.E2.prim_desc_before_sound hdesc
        have h1 := BeamcProofs.RouteB.Checker.PrimStep.prim_key_head hpk
        rw [← hii, h11] at h1
        cases h1)) stOk, seenB⟩

end Tgt

/-! ## Source-side `IsFunctionArity` step and `CallBack` at `ty := .Bool` -/

section Source
variable {X : CutCtx World} {b k : Nat} {sb : BeamcCore.Opt.ssa.SsaBlock} {σ : State World}
  {ds args : alloc.vec.Vec BeamcCore.Opt.ssa.ValId} {d u0 u1 : BeamcCore.Opt.ssa.ValId}

/-- **`CallBack` at a row with one `.Bool` destination** that came back with a value. -/
theorem callBack_row_bool {A : WArena} {hv' : HeapView} {R' : Reads} {st2 : certcheck_mach.MState}
    {res : List Std.U32} {σ1 σ' : State World} (hb : X.f.blocks.val[b]? = some sb)
    (pc : σ1.frame.point.pc = blockPc X.f X.base b + k) {ins : BeamcCore.Opt.ssa.SsaInstr}
    (hk : sb.instrs.val[k]? = some ins) {dst : BeamcCore.Opt.ssa.ValId} (one : verifierDestinations ins = [dst])
    (notMapGet : ∀ ds pa t, ins ≠ .Prim ds .MapGetElements pa (some t))
    (ty : X.f.val_types.val[dst.val]? = some .Bool) {ret : BitVec 64}
    (held : ∀ r, res = [r] → ∀ q, BeamcProofs.RouteB.Checker.MachInv.RegHolds st2 q r.val → R'.reg q = ret)
    (land : SrcRet X.runtime X.code X.entry ins σ1 σ')
    (repr : ∃ v, σ'.frame.regs (slot X.entry dst) = some v ∧ LaneRepr hv' .Bool ret v) :
    BeamcProofs.CertCheck.CutWalk.CallBack X A hv' R' st2 res σ1 σ' := by
  have hlt := (List.getElem?_eq_some_iff.mp hk).1
  refine ⟨fun b' k' sb' ins key hb' hins _ pc' => ?_,
    fun b' k' sb' ins hb' hins pc' _ r hr q hq hnv => by
      obtain ⟨v, -, h2⟩ := repr
      rw [held r hr q hq] at hnv
      rw [hnv] at h2
      exact bool_not_theNonValue h2,
    (fun b' k' sb' ds pa t hb' hins pc' => by
      obtain ⟨rfl, rfl⟩ := BeamcProofs.CertCheck.CutWalk.pos_uniq hb hb' (Nat.le_of_lt hlt)
        (Nat.le_of_lt (List.getElem?_eq_some_iff.mp hins).1) (pc.symm.trans pc')
      exact notMapGet ds pa t (Option.some.inj (hk.symm.trans hins))),
    fun b' sb' hb' _ pc' => ?_⟩
  · obtain ⟨rfl, rfl⟩ := BeamcProofs.CertCheck.CutWalk.pos_uniq hb hb' (Nat.le_of_lt hlt)
      (Nat.le_of_lt (List.getElem?_eq_some_iff.mp hins).1) (pc.symm.trans pc')
    obtain rfl := Option.some.inj (hk.symm.trans hins)
    refine .inl ⟨land, fun d r hd hr q hq => ?_⟩
    obtain rfl : dst = d := by simpa using one.symm.trans hd
    obtain ⟨v, h1, h2⟩ := repr
    exact ⟨.Bool, v, ty, h1, by rw [held r hr q hq]; exact h2⟩
  · exfalso
    obtain ⟨rfl, h⟩ := BeamcProofs.CertCheck.CutWalk.pos_uniq hb hb' (Nat.le_of_lt hlt) (Nat.le_refl _)
      (pc.symm.trans pc')
    omega

/-- The source's code at an `IsFunctionArity` row. -/
theorem step_funArity (rows : RowsAt X.names X.code X.m X.f X.base X.entry X.link b)
    (hb : X.f.blocks.val[b]? = some sb) (md : σ.currentModule = X.m)
    (pc : σ.frame.point.pc = blockPc X.f X.base b + k)
    (hk : sb.instrs.val[k]? = some (.Prim ds .IsFunctionArity args none))
    (hd : ds.val = [d]) (hpa : args.val = [u0, u1])
    (hdt : X.f.val_types.val[d.val]? = some .Bool) :
    FullSsa.step X.runtime X.code σ = FullSsa.exec X.runtime X.code σ
      (.ext (.primitive (.test (.typeTest .functionArity) false)
        [operand X.entry u0, operand X.entry u1] [slot X.entry d] none)) := by
  obtain ⟨blk, rws, hb', hbe, hcode⟩ := rows
  obtain rfl : sb = blk := Option.some.inj (hb.symm.trans hb')
  obtain ⟨-, fwd, -⟩ := BeamcProofs.Opt.Extracted.CoreToFullSsa.blockExt_rows hbe
  obtain ⟨rw', hrw, lowered⟩ := fwd k _ hk
  have hl : BeamcProofs.Opt.Extracted.CoreToFullSsa.instrExt X.names X.f X.base X.entry
      (.Prim ds .IsFunctionArity args none) X.link
      (BeamcProofs.Opt.Extracted.CoreToFullSsa.resumeAt X.f X.base X.entry sb k) =
      some (.ext (.primitive (.test (.typeTest .functionArity) false)
        [operand X.entry u0, operand X.entry u1] [slot X.entry d] none)) := by
    simp [BeamcProofs.Opt.Extracted.CoreToFullSsa.instrExt,
      BeamcProofs.Opt.Extracted.CoreToFullSsa.callEdge,
      BeamcProofs.Opt.Extracted.CoreToFullSsa.instr,
      BeamcProofs.Opt.Extracted.CoreToFullSsa.prim,
      BeamcProofs.Opt.Extracted.CoreToFullSsa.testPrim,
      BeamcProofs.Opt.Extracted.CoreToFullSsa.boolRep,
      BeamcProofs.Opt.Extracted.CoreToFullSsa.primitiveBlock,
      BeamcProofs.Opt.Extracted.CoreToFullSsa.lowerPrimitive,
      BeamcProofs.Opt.Extracted.CoreToFullSsa.Internal.continuation, hd, hpa, hdt]
  rw [hl, Option.some.injEq] at lowered
  subst lowered
  exact step_at (by rw [md, pc]; exact hcode k _ hrw)

/-- Executing an `IsFunctionArity` row steps silently, writing `.bool bv` into `d`. -/
theorem funArity_lands {fv av : FullVal} {bv : Bool}
    (hs : FullSsa.step X.runtime X.code σ = FullSsa.exec X.runtime X.code σ
      (.ext (.primitive (.test (.typeTest .functionArity) false)
        [operand X.entry u0, operand X.entry u1] [slot X.entry d] none)))
    (safe : BeamcProofs.Top.SafeFrom (FullSsa.step X.runtime X.code) σ)
    (hu0 : σ.frame.regs (slot X.entry u0) = some fv)
    (hu1 : σ.frame.regs (slot X.entry u1) = some av)
    (hchk : TypeTest.check .functionArity [fv, av] = some bv)
    (hd : ds.val = [d]) :
    ∃ σ', FullSsa.step X.runtime X.code σ = .next [] σ' ∧
      SrcRet X.runtime X.code X.entry (.Prim ds .IsFunctionArity args none) σ σ' ∧
      ProcKeep σ σ' ∧ σ'.frame.regs (slot X.entry d) = some (.bool bv) := by
  have ex : FullSsa.exec X.runtime X.code σ
      (.ext (.primitive (.test (.typeTest .functionArity) false)
        [operand X.entry u0, operand X.entry u1] [slot X.entry d] none)) =
      .next [] (σ.advance.withRegs (σ.frame.regs.write (slot X.entry d) (.bool bv))) := by
    simp [FullSsa.exec, FullSsa.execExt, FullSsa.execExtPrimitive, operand, FullSsa.Operand.read, hu0, hu1,
      FullSsa.ExtPrim.eval, Prim.eval, hchk, FullSsa.bindResults]
    cases bv <;> rfl
  have hs' := hs.trans ex
  refine ⟨_, hs', ⟨rfl, rfl, fun h => ?_, fun d' hd' => ?_,
    safeFrom_next safe (BeamcProofs.Top.resumeStep_next hs'), (by intros; simp), (by intros; simp)⟩,
    ⟨rfl, rfl, rfl, rfl, id, fun _ => id⟩, ?_⟩
  · simp [verifierDestinations, hd] at h
  · obtain rfl : d = d' := by simpa [verifierDestinations, hd] using hd'
    exact ⟨_, rfl⟩
  · simp [State.withRegs, RegFile.write]

/-- At an `IsFunctionArity` row the frame holds no exception. -/
theorem free_funArity (rows : RowsAt X.names X.code X.m X.f X.base X.entry X.link b)
    (hb : X.f.blocks.val[b]? = some sb) (md : σ.currentModule = X.m)
    (pc : σ.frame.point.pc = blockPc X.f X.base b + k)
    (hk : sb.instrs.val[k]? = some (.Prim ds .IsFunctionArity args none))
    (hd : ds.val = [d]) (hpa : args.val = [u0, u1])
    (hdt : X.f.val_types.val[d.val]? = some .Bool)
    (pos : BeamcProofs.CertCheck.CaughtPos.CaughtPos X.code σ) : σ.frame.caught = none := by
  obtain ⟨row, r, h1, h2⟩ := BeamcProofs.CertCheck.CaughtPos.row_at rows hb hk
  have at_ : (X.code.blocks σ.currentModule)[σ.frame.point.pc]? = some row := by rw [md, pc]; exact h1
  have hl : BeamcProofs.Opt.Extracted.CoreToFullSsa.instrExt X.names X.f X.base X.entry
      (.Prim ds .IsFunctionArity args none) X.link r =
      some (.ext (.primitive (.test (.typeTest .functionArity) false)
        [operand X.entry u0, operand X.entry u1] [slot X.entry d] none)) := by
    simp [BeamcProofs.Opt.Extracted.CoreToFullSsa.instrExt,
      BeamcProofs.Opt.Extracted.CoreToFullSsa.callEdge,
      BeamcProofs.Opt.Extracted.CoreToFullSsa.instr,
      BeamcProofs.Opt.Extracted.CoreToFullSsa.prim,
      BeamcProofs.Opt.Extracted.CoreToFullSsa.testPrim,
      BeamcProofs.Opt.Extracted.CoreToFullSsa.boolRep,
      BeamcProofs.Opt.Extracted.CoreToFullSsa.primitiveBlock,
      BeamcProofs.Opt.Extracted.CoreToFullSsa.lowerPrimitive,
      BeamcProofs.Opt.Extracted.CoreToFullSsa.Internal.continuation, hd, hpa, hdt]
  obtain rfl := Option.some.inj (h2.symm.trans hl)
  exact pos.none_at_row at_ (by nofun) (by intro _ _ h; cases h) (by intro _ h; cases h)

end Source

/-! ## Pairing both sides at an `IsFunctionArity` call -/

section Pair

private theorem prim_admitted_ext_exit_none {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {f : BeamcCore.Opt.ssa.SsaFunction} {ds us : alloc.vec.Vec BeamcCore.Opt.ssa.ValId}
    {op : BeamcCore.Opt.ssa.PrimOp} {args : Slice U32} {s3 : BeamcCore.Opt.ssa_sym.ssa.InstrSym}
    (hop : op = .IsFunctionArity ∨ op = .HasMapFields ∨ (∃ sz idxs ip, op = .UpdateRecord sz idxs ip) ∨
      op = .MapGetElements ∨ op = .MapPutAssoc ∨ op = .MapPutExact ∨ op = .GetException ∨ op = .ReRaise ∨
      op = .NifStart)
    (h : BeamcCore.CertCheck.ssa_sym.ssa.instr_sym_ext ar f (.Prim ds op us none) args = ok (s3, ar')) :
    s3.exit = none := by
  have hbase : BeamcCore.CertCheck.ssa_sym.ssa.instr_sym ar f (.Prim ds op us none) args = ok (s3, ar') := by
    rcases hop with rfl | rfl | ⟨_, _, _, rfl⟩ | rfl | rfl | rfl | rfl | rfl | rfl <;>
      unfold BeamcCore.CertCheck.ssa_sym.ssa.instr_sym_ext at h <;>
      dsimp only at h <;>
      (try split at h) <;> (try split at h) <;>
      exact h
  have hother : ∀ {r : BeamcCore.Opt.ssa_sym.ssa.InstrSym},
      BeamcCore.CertCheck.ssa_sym.ssa.other BeamcCore.Opt.ssa_sym.ssa.Kind.Unsupported = ok r →
      (r, ar) = (s3, ar') → s3.exit = none := by
    intro r hr heq
    unfold BeamcCore.CertCheck.ssa_sym.ssa.other at hr
    cases Result.ok_injective hr
    cases heq
    rfl
  unfold BeamcCore.CertCheck.ssa_sym.ssa.instr_sym at hbase
  dsimp only [core.option.Option.is_some, Bool.false_eq_true, ↓reduceIte] at hbase
  split at hbase
  · obtain ⟨r, hr, hbase⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbase
    exact hother hr (Result.ok_injective hbase)
  · split at hbase
    · obtain ⟨r, hr, hbase⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbase
      exact hother hr (Result.ok_injective hbase)
    · obtain ⟨_, -, hbase⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbase
      obtain ⟨_, -, hbase⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbase
      obtain ⟨_, -, hbase⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbase
      split at hbase
      · obtain ⟨_, -, hbase⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbase
        split at hbase
        · obtain ⟨r, hr, hbase⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbase
          exact hother hr (Result.ok_injective hbase)
        · obtain ⟨_, -, hbase⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbase
          split at hbase
          · rcases hop with rfl | rfl | ⟨_, _, _, rfl⟩ | rfl | rfl | rfl | rfl | rfl | rfl <;>
              (obtain ⟨r, hr, hbase⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbase
               exact hother hr (Result.ok_injective hbase))
          · obtain ⟨r, hr, hbase⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbase
            exact hother hr (Result.ok_injective hbase)
      · obtain ⟨_, -, hbase⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbase
        split at hbase
        · rcases hop with rfl | rfl | ⟨_, _, _, rfl⟩ | rfl | rfl | rfl | rfl | rfl | rfl <;>
            (obtain ⟨r, hr, hbase⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbase
             exact hother hr (Result.ok_injective hbase))
        · obtain ⟨r, hr, hbase⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbase
          exact hother hr (Result.ok_injective hbase)

private theorem prim_admitted_path_exit_none {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {f : BeamcCore.Opt.ssa.SsaFunction} {ds us : alloc.vec.Vec BeamcCore.Opt.ssa.ValId}
    {op : BeamcCore.Opt.ssa.PrimOp} {args : Slice U32} {s3 : BeamcCore.Opt.ssa_sym.ssa.InstrSym}
    (hop : op = .IsFunctionArity ∨ op = .HasMapFields ∨ (∃ sz idxs ip, op = .UpdateRecord sz idxs ip) ∨
      op = .MapGetElements ∨ op = .MapPutAssoc ∨ op = .MapPutExact ∨ op = .GetException ∨ op = .ReRaise ∨
      op = .NifStart)
    (h : certcheck_mach.path_check.instr_sym ar f (.Prim ds op us none) args = ok (s3, ar')) :
    s3.exit = none := by
  unfold certcheck_mach.path_check.instr_sym at h
  obtain ⟨⟨ins1, o_d⟩, hpair, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  cases o_d with
  | some d =>
    obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    have hs3 : s3 = _ := congrArg Prod.fst (Result.ok_injective h.symm)
    rw [hs3]
  | none =>
    cases Result.ok_injective hpair
    obtain ⟨b1, _, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    cases b1 with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      exact prim_admitted_ext_exit_none hop h
    | true =>
      simp only [↓reduceIte] at h
      obtain ⟨b2, _, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      cases b2 with
      | true =>
        simp only [↓reduceIte] at h
        obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        have hs3 : s3 = _ := congrArg Prod.fst (Result.ok_injective h.symm)
        rw [hs3]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        exact prim_admitted_ext_exit_none hop h

private theorem prim_key_mge_code {op : BeamcCore.Opt.ssa.PrimOp} {code : U32}
    {key : alloc.vec.Vec U64} (hop : op = .MapGetElements)
    (hpk : encode.prim_key op = ok (code, key)) : code = 11#u32 := by
  subst hop
  have hk11 : ssa.PRIM_MAP_GET_ELEMENTS = 11#u32 := by simp [ssa.PRIM_MAP_GET_ELEMENTS]
  unfold encode.prim_key encode.serialize_prim at hpk
  simp only [ssa.prim_opcode, bind_ok, hk11] at hpk
  obtain ⟨_, -, hpk⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hpk
  obtain ⟨_, -, hpk⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hpk
  obtain ⟨_, -, hpk⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hpk
  exact (Prod.mk.inj (Result.ok_injective hpk)).1.symm
variable {P : WProg World} {mabi : MachEv.Abi} {row : MachEv.AbiRow} {sigs : Sigs} {g c k0 i : Nat} {π : Nat → Nat}
  {p : CPath} {eC : Nat → BitVec 64} {pin : EntryPin} {σs : State World} {σt : MachEv.State World} {pi ci : Usize}
  {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : U64} {t : List (Nat × Nat)} {y : WState}
  {psT ps' : certcheck_mach.path_check.P} {lits : certcheck_word.Lits} {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena}
  {st st2 : certcheck_mach.MState} {cur cur2 : certcheck_mach.Cursor} {step op : U32} {imm : alloc.vec.Vec U64}
  {args : alloc.vec.Vec U32} {cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms}

private theorem val_ty_is_bool_spec {f : BeamcCore.Opt.ssa.SsaFunction} {v : BeamcCore.Opt.ssa.ValId}
    (h : certcheck_mach.path_check.val_ty_is f v .Bool = ok true) :
    f.val_types.val[v.val]? = some .Bool := by
  unfold certcheck_mach.path_check.val_ty_is at h
  obtain ⟨i, hi, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  by_cases hlt : i < alloc.vec.Vec.len f.val_types
  swap
  · simp [hlt] at h
  simp only [hlt, ↓reduceIte] at h
  obtain ⟨vt, hvt, heq⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  have hi' : i.val = v.val := by
    have := congrArg UScalar.val (Result.ok_injective hi)
    exact (by simpa using this : v.val = i.val).symm
  have hlt' : v.val < f.val_types.val.length := by
    have : i.val < f.val_types.val.length := hlt
    omega
  have hget : f.val_types.val[v.val]? = some vt := by
    rw [List.getElem?_eq_getElem hlt']
    obtain ⟨_, h2⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hvt
    simp [← hi', h2]
  have hvt' : vt = .Bool := by
    unfold ssa.ValType.Insts.CoreCmpPartialEqValType.eq at heq
    cases vt <;> first | rfl | (
      simp [read_discriminant, BeamcCore.Opt.ssa.ValType.read_discriminant] at heq)
  rw [hget, hvt']

private theorem val_ty_is_term_spec {f : BeamcCore.Opt.ssa.SsaFunction} {v : BeamcCore.Opt.ssa.ValId}
    (h : certcheck_mach.path_check.val_ty_is f v .Term = ok true) :
    f.val_types.val[v.val]? = some .Term := by
  unfold certcheck_mach.path_check.val_ty_is at h
  obtain ⟨i, hi, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  by_cases hlt : i < alloc.vec.Vec.len f.val_types
  swap
  · simp [hlt] at h
  simp only [hlt, ↓reduceIte] at h
  obtain ⟨vt, hvt, heq⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  have hi' : i.val = v.val := by
    have := congrArg UScalar.val (Result.ok_injective hi)
    exact (by simpa using this : v.val = i.val).symm
  obtain ⟨hlt', hget⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hvt
  have hvt' : vt = .Term := by
    unfold ssa.ValType.Insts.CoreCmpPartialEqValType.eq at heq
    cases vt <;> first | rfl | (
      simp [read_discriminant, BeamcCore.Opt.ssa.ValType.read_discriminant] at heq)
  rw [show f.val_types.val[v.val]? = some f.val_types.val[i.val] by
    rw [← hi']; exact List.getElem?_eq_getElem hlt', ← hget, hvt']

private theorem fun_arity_bool_of_srcTail {ar1 ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {f : BeamcCore.Opt.ssa.SsaFunction} {px : BeamcCore.Opt.certfmt.PathExt}
    {ps ps' : certcheck_mach.path_check.P} {args : alloc.vec.Vec U32} {w w' : U64}
    {ds : alloc.vec.Vec BeamcCore.Opt.ssa.ValId} {d0 : BeamcCore.Opt.ssa.ValId}
    {us : alloc.vec.Vec BeamcCore.Opt.ssa.ValId} {u0 u1 : BeamcCore.Opt.ssa.ValId}
    (h : certcheck_mach.path_check.srcTail ar1 f px ps (.Prim ds .IsFunctionArity us none) args false w =
      ok (.Next, ar', ps', w'))
    (hpair : ps'.next_pair ≠ ps.next_pair)
    (hds : ds.val = [d0]) (hus : us.val = [u0, u1]) :
    f.val_types.val[d0.val]? = some .Bool ∧
      f.val_types.val[u0.val]? = some .Term ∧
      f.val_types.val[u1.val]? = some .Term := by
  have hbt_spec : certcheck_mach.path_check.barrier_prim_types_ok f (.Prim ds .IsFunctionArity us none) = ok true →
      f.val_types.val[d0.val]? = some .Bool ∧
        f.val_types.val[u0.val]? = some .Term ∧
        f.val_types.val[u1.val]? = some .Term := by
    intro hbt
    unfold certcheck_mach.path_check.barrier_prim_types_ok at hbt
    have hfun : certcheck_mach.path_check.fun_arity_types_ok f (.Prim ds .IsFunctionArity us none) = ok true := by
      simpa [bind_ok] using hbt
    unfold certcheck_mach.path_check.fun_arity_types_ok at hfun
    simp only at hfun
    split at hfun
    · split at hfun
      · obtain ⟨d', hd', hfun⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hfun
        obtain ⟨bt, hbt1, hfun⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hfun
        cases bt with
        | false => simp at hfun
        | true =>
          obtain ⟨_, hg0⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hd'
          have : d' = d0 := by
            have h0 := hg0.symm
            simp [hds] at h0
            exact h0.symm
          subst this
          obtain ⟨u0', hu0', hfun⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hfun
          obtain ⟨bt0, hbt0, hfun⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hfun
          cases bt0 with
          | false => simp at hfun
          | true =>
            obtain ⟨_, hgu0⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hu0'
            have : u0' = u0 := by
              have h0 := hgu0.symm
              simp [hus] at h0
              exact h0.symm
            subst this
            obtain ⟨u1', hu1', hfun⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hfun
            obtain ⟨_, hgu1⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hu1'
            have : u1' = u1 := by
              have h0 := hgu1.symm
              simp [hus] at h0
              exact h0.symm
            subst this
            exact ⟨val_ty_is_bool_spec hbt1, val_ty_is_term_spec hbt0, val_ty_is_term_spec hfun⟩
      · simp at hfun
    · simp at hfun
  have hcopy := h
  obtain ⟨-, s3, ar2', hsym, -, hbn⟩ := BeamcProofs.SsaSym.Ext.srcTail_barrier hcopy hpair
  unfold certcheck_mach.path_check.srcTail at h
  obtain ⟨b2, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  cases b2
  case true =>
    have e := Result.ok_injective (BeamcProofs.SsaSym.Ext.iteB_t rfl h)
    simp at e
  replace h := BeamcProofs.SsaSym.Ext.iteB_f rfl h
  obtain ⟨⟨s0, ar2⟩, hq, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  have : s0 = s3 ∧ ar2 = ar2' := by
    have := Result.ok_injective (hsym.symm.trans hq)
    cases this; exact ⟨rfl, rfl⟩
  obtain ⟨rfl, rfl⟩ := this
  cases hov : ar2.overflow
  case true =>
    have e := Result.ok_injective (BeamcProofs.SsaSym.Ext.iteB_t hov h)
    simp at e
  replace h := BeamcProofs.SsaSym.Ext.iteB_f hov h
  obtain ⟨k1, hk1, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  have hbe_of : ∀ {k : BeamcCore.Opt.ssa_sym.ssa.Kind} {be : Bool},
      ssa_sym.ssa.Kind.Insts.CoreCmpPartialEqKind.eq k .Effect = ok be →
      (k = .Raising → be = false) ∧ (k = .Effect → be = true) := by
    intro k be hbe
    unfold ssa_sym.ssa.Kind.Insts.CoreCmpPartialEqKind.eq at hbe
    have e := Result.ok_injective hbe.symm
    constructor
    · rintro rfl
      rw [e]
      exact decide_eq_false (fun h' => by
        have h'' := congrArg IScalar.val h'
        simp [read_discriminant, BeamcCore.Opt.ssa_sym.ssa.Kind.read_discriminant] at h'')
    · rintro rfl
      rw [e]
      exact decide_eq_true rfl
  have hnot_as : certcheck_mach.path_check.is_add_sub (.Prim ds .IsFunctionArity us none) = ok false := by
    unfold certcheck_mach.path_check.is_add_sub; rfl
  have hfa_true : certcheck_mach.path_check.is_fun_arity_prim (.Prim ds .IsFunctionArity us none) = ok true := by
    unfold certcheck_mach.path_check.is_fun_arity_prim
    have hd1 : ds.len = 1#usize := by apply UScalar.eq_of_val_eq; simp [alloc.vec.Vec.len, hds]
    have hu2 : us.len = 2#usize := by apply UScalar.eq_of_val_eq; simp [alloc.vec.Vec.len, hus]
    simp [hd1, hu2]
  cases k1 with
  | Pure =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    by_cases hne : (s0.defs.len != 1#usize) = true
    · rw [if_pos hne] at h
      exfalso; have e := Result.ok_injective h; simp at e
    · rw [if_neg hne] at h
      obtain ⟨b3, hb3, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      cases b3 with
      | false =>
        exact absurd (Result.ok_injective (hfa_true.symm.trans hb3)) (by decide)
      | true =>
        simp only [↓reduceIte] at h
        obtain ⟨b4, hb4, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        cases b4 with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          exfalso; have e := Result.ok_injective h; simp at e
        | true =>
          exact hbt_spec (by unfold certcheck_mach.path_check.barrier_prim_types_ok; simpa [bind_ok] using hb4)
  | Fallible =>
    exfalso
    unfold certcheck_mach.path_check.arith_kind at hk1
    obtain ⟨_, -, hk1⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hk1
    obtain ⟨be, hbe, hk1⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hk1
    rcases (hbn.elim (·.1) (·.1)) with h' | h'
    · rw [h'] at hbe hk1
      rw [(hbe_of hbe).1 rfl] at hk1
      simp only [Bool.false_eq_true, ↓reduceIte] at hk1
      obtain ⟨b1, -, hk1⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hk1
      cases b1 with
      | true => simp only [↓reduceIte] at hk1; cases Result.ok_injective hk1
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hk1
        rw [hnot_as] at hk1; simp at hk1
    · rw [h'] at hbe hk1
      rw [(hbe_of hbe).2 rfl] at hk1; simp only [↓reduceIte] at hk1
      obtain ⟨bf, hbf, hk1⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hk1
      cases bf with
      | false => exact absurd (Result.ok_injective (hfa_true.symm.trans hbf)) (by decide)
      | true =>
        simp only [↓reduceIte] at hk1
        split at hk1 <;> cases Result.ok_injective hk1
  | Raising =>
    obtain ⟨bt0, hbt0, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    cases bt0
    · have e := Result.ok_injective (BeamcProofs.SsaSym.Ext.iteB_f rfl h); simp at e
    exact hbt_spec hbt0
  | Effect =>
    simp only [↓reduceIte] at h
    obtain ⟨bt0, hbt0, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    cases bt0
    · have e := Result.ok_injective (BeamcProofs.SsaSym.Ext.iteB_f rfl h); simp at e
    exact hbt_spec hbt0
  | Marker =>
    exfalso
    unfold certcheck_mach.path_check.arith_kind at hk1
    obtain ⟨_, -, hk1⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hk1
    obtain ⟨be, hbe, hk1⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hk1
    rcases (hbn.elim (·.1) (·.1)) with h' | h'
    · rw [h'] at hbe hk1
      rw [(hbe_of hbe).1 rfl] at hk1
      simp only [Bool.false_eq_true, ↓reduceIte] at hk1
      obtain ⟨b1, -, hk1⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hk1
      cases b1 with
      | true => simp only [↓reduceIte] at hk1; cases Result.ok_injective hk1
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hk1
        rw [hnot_as] at hk1; simp at hk1
    · rw [h'] at hbe hk1
      rw [(hbe_of hbe).2 rfl] at hk1; simp only [↓reduceIte] at hk1
      obtain ⟨bf, hbf, hk1⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hk1
      cases bf with
      | false => exact absurd (Result.ok_injective (hfa_true.symm.trans hbf)) (by decide)
      | true =>
        simp only [↓reduceIte] at hk1
        split at hk1 <;> cases Result.ok_injective hk1
  | _ =>
    exfalso; have e := Result.ok_injective h; simp at e

private theorem fun_arity_bool_of_src_row {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {f : BeamcCore.Opt.ssa.SsaFunction} {px : BeamcCore.Opt.certfmt.PathExt}
    {ps ps' : certcheck_mach.path_check.P} {b k : Std.Usize} {w w' : Std.U64}
    {ds : alloc.vec.Vec BeamcCore.Opt.ssa.ValId} {d0 : BeamcCore.Opt.ssa.ValId}
    {us : alloc.vec.Vec BeamcCore.Opt.ssa.ValId} {u0 u1 : BeamcCore.Opt.ssa.ValId}
    (hrow : certcheck_mach.path_check.src_row ar f px ps b k false w = ok (.Next, ar', ps', w'))
    (hpair : ps'.next_pair ≠ ps.next_pair)
    {blk : BeamcCore.Opt.ssa.SsaBlock} (hbk : f.blocks.val[b.val]? = some blk)
    (hins : blk.instrs.val[k.val]? = some (.Prim ds .IsFunctionArity us none))
    (hds : ds.val = [d0]) (hus : us.val = [u0, u1]) :
    f.val_types.val[d0.val]? = some .Bool ∧
      f.val_types.val[u0.val]? = some .Term ∧
      f.val_types.val[u1.val]? = some .Term := by
  unfold certcheck_mach.path_check.src_row at hrow
  obtain ⟨blk', hbk', h1⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hrow
  obtain ⟨ins', hins', h2⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h1
  obtain ⟨uses, -, h3⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h2
  obtain ⟨⟨args, ar1⟩, -, h4⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h3
  cases hov : ar1.overflow
  case true =>
    have := BeamcProofs.SsaSym.Ext.iteB_t hov h4
    have := Result.ok_injective this; simp at this
  replace h4 := BeamcProofs.SsaSym.Ext.iteB_f hov h4
  obtain ⟨b1, -, h5⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h4
  cases hb1 : b1
  case true =>
    have := BeamcProofs.SsaSym.Ext.iteB_t hb1 h5
    have := Result.ok_injective this; simp at this
  replace h5 := BeamcProofs.SsaSym.Ext.iteB_f hb1 h5
  obtain ⟨lt1, hbkEq⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hbk'
  obtain ⟨lt2, hinsEq⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hins'
  have hbEq : blk' = blk := by
    have h0 := List.getElem?_eq_getElem lt1
    rw [← hbkEq] at h0
    exact Option.some.inj (h0.symm.trans hbk)
  subst hbEq
  have hiEq : ins' = .Prim ds .IsFunctionArity us none := by
    have h0 := List.getElem?_eq_getElem lt2
    rw [← hinsEq] at h0
    exact Option.some.inj (h0.symm.trans hins)
  subst hiEq
  exact fun_arity_bool_of_srcTail h5 hpair hds hus

/-- **Both sides at an `IsFunctionArity` call**: pairs the machine's `PrimQueryStep` with the source's
`.Prim [d0] .IsFunctionArity [u0, u1] none` row, using `BifVals.pair_at` (which has no `¬ IsFunArity` hypothesis). -/
theorem prim_query_core (R0 : Reads) (S : ProgStat P mabi row sigs) (hg : g < P.nfun)
    (hA : Accepted (P.X g) pi ci ar0 w0) (ht : TgtAt (P.X g) pi ci ar0 w0 i y psT lits)
    (hpc : pi.val < (P.X g).cert.cut.paths.val.length) (hs : ci.val < (P.X g).segs.val.length)
    (hi : BeamcProofs.RouteB.Checker.Walk.Iter (P.X g).segs.val[ci.val]
      (alloc.vec.Vec.deref (P.X g).cert.cut.paths.val[pi.val].g_arms) y (ar, st, cur, .Barrier step op imm args, false))
    (hte : certcheck_mach.path_check.tgt_event ar (P.X g).segs.val[ci.val] st psT cur (.Barrier step op imm args) =
      ok ((opt_verify.VALID, none), ar2, st2, ps', cur2))
    {cm : Usize → BeamcProofs.CertCheck.PendPin.PathCm} {ma : Usize → BeamcProofs.CertCheck.PendPin.PathMa}
    {pw : Usize → BeamcProofs.CertCheck.PendPin.PathRets}
    (hb : InvBody (P.X g) eC pin c cm ma pw (P.W g) σs σt pi ci ar0 w0 y psT)
    (seenA : seen (P.X g) (P.W g) ci σt y = σt) (fa : BeamcProofs.CertCheck.Walk.Facts ar)
    (nnv : BeamcProofs.CertCheck.Extend.NoNewVal (wArena y.1) (wArena ar))
    (hc : (P.W g).C ci y.2.2.1.step.val = some cl)
    {n0 : U32} (hcop : cl.op = .CallRt .Prim n0) {r1 : U8} {key : alloc.vec.Vec U64}
    (hr1 : cl.pB.ri.args.val[1]? = some r1)
    (hdesc : mach_verify.segprod.prim_desc_before (P.W g).mf cl.pos r1 = ok (some (2#u32, key)))
    (al8 : (σt.m.regs P.arch.heapReg).toNat % 8 = 0)
    (hnc : ∀ a, σt.proc.youngLo.toNat ≤ a → a + 8 ≤ (σt.m.regs P.arch.heapReg).toNat →
      ∀ y, a ≤ y → y < a + 8 → σt.proc.ctxAddrs y = false) :
    ∃ (a : SymStep) (n : U32) (xs : alloc.vec.Vec U32) (ro : alloc.vec.Vec opt_verify.seg.Loc)
      (σ1 : State World) (tr1 : Trace) (b k : Nat) (sb : BeamcCore.Opt.ssa.SsaBlock)
      (ds : alloc.vec.Vec BeamcCore.Opt.ssa.ValId) (d0 : BeamcCore.Opt.ssa.ValId)
      (us : alloc.vec.Vec BeamcCore.Opt.ssa.ValId) (u0 u1 : BeamcCore.Opt.ssa.ValId)
      (fv av : FullVal),
      ((P.X g).segs.val[ci.val]'hs).steps.val[y.2.2.1.step.val]? = some a ∧
      PrimQueryStep (P.W g) cl a n key xs ro ∧
      ResVia (Quiet (P.X g).f (P.X g).base (P.X g).m) (P.X g).runtime (P.X g).code σs tr1 σ1 ∧
      BeamcProofs.Opt.FullPassSound.eraseInternalEvents tr1 = [] ∧
      ProcKeep σs σ1 ∧
      BeamcProofs.Top.SafeFrom (FullSsa.step (P.X g).runtime (P.X g).code) σ1 ∧
      (P.X g).f.blocks.val[b]? = some sb ∧
      sb.instrs.val[k]? = some (.Prim ds .IsFunctionArity us none) ∧
      σ1.currentModule = (P.X g).m ∧
      σ1.frame.point.pc = blockPc (P.X g).f (P.X g).base b + k ∧
      ds.val = [d0] ∧ us.val = [u0, u1] ∧
      (P.X g).f.val_types.val[d0.val]? = some .Bool ∧
      σ1.frame.regs (slot (P.X g).entry u0) = some fv ∧
      σ1.frame.regs (slot (P.X g).entry u1) = some av ∧
      FullRepr (heapView P.arch P.prog σt) (xWord mabi σt 0) fv ∧
      FullRepr (heapView P.arch P.prog σt) (xWord mabi σt 1) av ∧
      (∀ tr, PathTrace (P.X g) pi ci tr → ar2.overflow = false →
        (∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar → ∀ q ∈ bar.results.val, ∀ u,
          ar.nodes.val[q.val]? = some (.Val u) → (P.X g).f.val_types.val[u.val]? = some .Bool) ∧
        ResNamed ar psT ps' step) := by
  have F := S.fn g hg
  obtain ⟨eA, eP, -⟩ := S.shared g hg
  obtain ⟨-, a, ha⟩ := barrier_at hi
  obtain ⟨n, xs, ro, B⟩ := prim_query_step (F.table.inv ci hs) (F.table.noErr ci hs) hc hcop ha hr1 hdesc
  obtain ⟨ar1, hxw, gr⟩ := B.words
  have hxl := (BeamcProofs.CertCheck.SegprodSound.xreg_words_writes hxw).1
  obtain ⟨hopE, hii, hres, nn⟩ := iter_args hi ha B.kind
  have hlen : args.val.length = 2 := by
    have h := (BeamcProofs.CertCheck.SameArgs.resolveAll_good R0 hres).1
    rw [deref_val] at h
    have : n.val = 2 := by rw [B.two]; rfl
    omega
  have pre := (F.grow i pi ci ar0 w0 y psT lits hA ht).trans (iter_grow hi (good_of_event hte)).1
  have hctx : pin.ctx = σt.proc.ctxAddr := by
    obtain ⟨_, _, _, -, -, ⟨h, -⟩, -⟩ := id hb
    exact h
  obtain ⟨Zn, vn, npin, coh, zin, ⟨-, -, -, -, mvi⟩, -, ⟨-, al⟩, src, -⟩ := hb
  replace src := srcPart_of_stop R0 ht hpc hs hi (.inr (.inr ⟨_, _, _, _, rfl⟩)) src
  rw [seenA] at coh
  have hy := BeamcProofs.RouteB.Checker.Walk.iter_running hi
  obtain ⟨_, _, arS0, psS0, wS0, fo, arE, psE, wE, hss, hwalk, hbad, -⟩ := src_walk_of_accepted hA
  obtain ⟨p1, p2, ⟨p1', p2'⟩, hnb0, ⟨res, hbar⟩, -⟩ :=
    barrier_epochs R0 CutStepGlue.gcGrows ht hy hss hpc hs hi hte
  have hlt := (List.getElem?_eq_some_iff.mp hbar).1
  obtain ⟨hpx, x', b', sb, bu, fr, z, σ1, tr1, Es, h1, h2, h5, hn, st1, er1, pk, at1,
      ⟨envT, hlit, hnames⟩, -, -, pairW⟩ :=
    BeamcProofs.CertCheck.BifVals.pair_at R0 CutStepGlue.gcGrows hA ht hpc hs hi hte coh zin mvi.1 al src fa nnv
      F.call.lk F.call.lf F.call.stat F.edge.heap (by rw [eA]; exact al8) (by rw [eA]; exact hnc) hres nn
      (argWord := fun j => xWord mabi σt j)
      (fun cohE e1 _ => BeamcProofs.CertCheck.SameArgs.resolver_words S.call.xr S.call.hoff hxw hres nn fa.1
        (gr.1.trans pre) (BeamcProofs.CertCheck.LiveWalk.ovf_of_grows gr F.room) fa.2.2.2.1 cohE (e1.trans hctx))
      hss
  have hStat := F.call.stat Es envT hlit hnames
  obtain ⟨-, p3, logZ, curZ⟩ := src_sync_facts hA hss
    (srcSync_row (hpc := hpc) (hpx := hpx) (b0 := cutBlock (P.X g) c) h1 h2) hnb0 (by omega)
  have hbz : z.2.1.bars.val[z.2.1.next_bar.val]? =
      some { step, op, imm, args, results := res, epoch := st.epoch } := by
    rw [show z.2.1.bars = psS0.bars from congrArg (·.1) logZ, curZ, hn]; exact hbar
  have resEq : ∀ tr, PathTrace (P.X g) pi ci tr → ar2.overflow = false →
      ∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar → bar.results = res := by
    intro tr ct no2 bar hbT
    obtain ⟨-, res1, r1, r2, -⟩ :=
      tgt_bar_pend R0 CutStepGlue.gcGrows ht hss hpc hs (F.fwd ci hs) ct hi hte no2 p2'
    rw [r2] at hbT; cases Option.some.inj hbT; rw [hbar] at r1
    exact (congrArg (·.results) (Option.some.inj r1)).symm
  have hprim_eq : certcheck_mach.path_check.B_PRIM = certcheck_mach.path_check.B_PRIM := rfl
  rcases h5 with ⟨z', hstep, hl, hq⟩ | ⟨hidx, arm, ts, a', q', w', hleft, hst, -⟩ | hrais
  · have r' : RowAt (P.X g).f (P.X g).cert.paths.val[pi.val]
        (P.X g).cert.cut.paths.val[pi.val] x' b' sb bu fr z' :=
      ⟨h2.going, h2.blk, h2.hbu, h2.hsb, h2.harm, h2.rows.tail hstep, hl⟩
    have fF := endFacts_sync hA hss
      (srcSync_row (hpc := hpc) (hpx := hpx) (b0 := cutBlock (P.X g) c) h1 r')
    have hleft := h2.left; have hsb := h2.hsb; have hbu := h2.hbu
    obtain ⟨arz, psz, wz, k, left⟩ := z
    simp only at hleft; subst hleft
    obtain ⟨-, -, takes, r, aS, ps1, w1, left1, st1', k1, -, hrow, hl1, -, hk1, rfl⟩ := blk_cont hstep
    simp only at hl; subst hl
    obtain rfl := row_left_none hl1
    cases takes with
    | true => exact absurd hrow BeamcProofs.SsaSym.Ext.src_row_taken_ne_next
    | false =>
    simp only at hq fF hbz logZ p3 at1 hn
    obtain ⟨blk, ins, uses, argsv, a1, hbk, hins, huses, hsy, -, -, -, s3, a2, hsym, nov2, hkind⟩ :=
      BeamcProofs.SsaSym.Ext.src_row_barrier hrow (fun e => by rw [e] at hq; omega)
        (fun b2 hb2 => by rw [hbz] at hb2; cases hb2; rw [hopE]; unfold certcheck_mach.path_check.B_CALL_APPLY; dsimp only; decide)
    rcases hkind with hbn | hbo
    swap
    · exfalso
      obtain ⟨_, keyS, psp, a3p, rr, w1p, handler, hkey, hpb, -, hexit, hbo_ok, -⟩ := hbo
      obtain ⟨bar, hb1, hbop, hbimm⟩ := BeamcProofs.CertCheck.CallVals.pair_barrier_op hpb
      rw [hbz] at hb1; cases hb1
      obtain ⟨ds, pop, us, fl, code', rfl, -, hpk, hfl, -⟩ := key_prim hkey (hbop.symm.trans hopE)
      obtain ⟨_, -, hdesc'⟩ := B.desc
      obtain ⟨_, _, _, -, -, -, hpk', -⟩ := BeamcProofs.RouteB.E2.prim_desc_before_sound hdesc'
      have ec : code' = 2#u32 := by
        have h1' := prim_key_head hpk
        have h2' := prim_key_head hpk'
        rw [← hbimm, hii, h2'] at h1'
        exact cast64_inj (Option.some.inj h1').symm
      have hpop : pop = .IsFunctionArity := (BeamcProofs.SsaSym.Ext.prim_key_admitted hpk).1 ec
      subst hpop
      have hfl_n : fl = none := hfl.elim id (fun ⟨h, _⟩ => by cases h)
      subst hfl_n
      have hex_none : s3.exit = none := prim_admitted_path_exit_none (.inl rfl) hsym
      rw [hex_none] at hexit
      unfold certcheck_mach.path_check.exit_block at hexit
      cases Result.ok_injective hexit
      unfold certcheck_mach.path_check.is_prim_branch_only at hbo_ok
      split at hbo_ok <;> simp at hbo_ok
    obtain ⟨hkind, keyS, psp, a3p, rr, w1p, psq, a3, hkey, hpb, -, hlenR, hexc, -, hbA, dst1⟩ := hbn
    rw [hbu, hsb] at hbk; cases hbk
    obtain ⟨bar, hb1, hbop, hbimm⟩ := BeamcProofs.CertCheck.CallVals.pair_barrier_op hpb
    rw [hbz] at hb1; cases hb1
    have hop5 : op = keyS.1 := hbop
    obtain ⟨ds, pop, us, fl, code', rfl, hkus, hpk, hfl, hcase⟩ := key_prim hkey (hop5.symm.trans hopE)
    obtain ⟨r1', -, hdesc'⟩ := B.desc
    obtain ⟨_, _, _, -, -, -, hpk', -⟩ := BeamcProofs.RouteB.E2.prim_desc_before_sound hdesc'
    have ec : code' = 2#u32 := by
      have h1' := prim_key_head hpk
      have h2' := prim_key_head hpk'
      rw [← hbimm, hii, h2'] at h1'
      exact cast64_inj (Option.some.inj h1').symm
    have hpop : pop = .IsFunctionArity := (BeamcProofs.SsaSym.Ext.prim_key_admitted hpk).1 ec
    subst hpop
    have hfl_n : fl = none := by
      rcases hfl with h | ⟨h, -⟩
      · exact h
      · cases h
    subst hfl_n
    have hdlen : ds.val.length = 1 := by
      rcases hcase with ⟨-, l⟩ | ⟨h, -⟩ | ⟨⟨_, _, _, h⟩, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
      · exact l
      all_goals cases h
    obtain ⟨d0, hds⟩ := List.length_eq_one_iff.mp hdlen
    have huslen : us.val.length = 2 := by
      obtain ⟨bar3, n3, hb3, hn3, hl3⟩ := BeamcProofs.CertCheck.BifVals.pair_barrier_len hpb
      rw [hbz] at hb3; cases hb3
      have hnz : n3 = 0#usize := by
        rw [← hop5, BeamcProofs.CertCheck.BifVals.spArgs_zero (by
          rw [hopE]; unfold BeamcProofs.CertCheck.BarrierRow.IsArith mach_verify.segprod.B_ADD mach_verify.segprod.B_SUB; decide)] at hn3
        exact (Result.ok_injective hn3).symm
      rw [hnz] at hl3
      have : args.val.length = keyS.2.2.val.length := by simpa using hl3
      rw [← hkus, ← this]; exact hlen
    obtain ⟨u0, u1, hus⟩ := List.length_eq_two.mp huslen
    have bd : (BeamcProofs.SsaSym.Ext.absArena aS).length < BeamcProofs.SsaSym.NONE := by
      simp only [BeamcProofs.SsaSym.Ext.absArena, List.length_map, BeamcProofs.SsaSym.NONE]
      have := fF.2.1; omega
    have nova : aS.overflow = false := fF.1.2.2.1
    have Fe : BeamcProofs.RouteB.Checker.ArenaFrame.Fr a3p aS := by
      have ha_eq : aS = a3 := hbA
      rw [ha_eq]
      exact BeamcProofs.RouteB.Checker.SrcFrame.gt_exc_next hexc
    have Fc : BeamcProofs.RouteB.Checker.ArenaFrame.Fr a2 aS :=
      (BeamcProofs.RouteB.Checker.SrcFrame.gt_pair_barrier _ hpb).trans Fe
    have bd2 : (BeamcProofs.SsaSym.Ext.absArena a2).length < BeamcProofs.SsaSym.NONE :=
      Nat.lt_of_le_of_lt (Fc.2 nova bd).length_le bd
    have Fz : BeamcProofs.RouteB.Checker.ArenaFrame.Fr arz a2 :=
      (BeamcProofs.RouteB.Checker.SrcFrame.gt_syms _ hsy).trans
        (BeamcProofs.RouteB.Checker.SrcFrame.gt_instr_sym _ hsym)
    have preA : ar.nodes.val <+: aS.nodes.val :=
      ((p1'.trans p2').trans p3).trans (BeamcProofs.SsaSym.Ext.ext_prefix ((Fz.trans Fc).2 nova bd))
    obtain ⟨hd0, -, -, -⟩ := BeamcProofs.SsaSym.Ext.bar_row_dests hsym nov2 bd2 hkind hkey
    have hres1 : rr = res := by
      obtain ⟨bar, hb1, e, -⟩ := pair_barrier_shape hpb
      rw [hbz] at hb1; cases hb1; exact e
    have hsb_u : (P.X g).f.blocks.val[bu.val]? = some sb := by rw [h2.hbu]; exact h2.hsb
    obtain ⟨hdty, hu0ty, hu1ty⟩ :=
      fun_arity_bool_of_src_row hrow (fun e => by rw [e] at hq; omega) hsb_u hins hds hus
    have hns := BeamcProofs.SsaSym.Ext.safeFrom_now at1.safe
    have hstep_fa := step_funArity ((S.fn g hg).edge.rows b' (List.getElem?_eq_some_iff.mp hsb).1)
      hsb at1.md at1.pc hins hds hus hdty
    obtain ⟨fv, hu0⟩ : ∃ fv, σ1.frame.regs (slot (P.X g).entry u0) = some fv := by
      cases h : σ1.frame.regs (slot (P.X g).entry u0) with
      | some v => exact ⟨v, rfl⟩
      | none =>
        exfalso; apply hns; rw [hstep_fa]
        simp [FullSsa.exec, FullSsa.execExt, FullSsa.execExtPrimitive, operand, FullSsa.Operand.read, h]
    obtain ⟨av, hu1⟩ : ∃ av, σ1.frame.regs (slot (P.X g).entry u1) = some av := by
      cases h : σ1.frame.regs (slot (P.X g).entry u1) with
      | some v => exact ⟨v, rfl⟩
      | none =>
        exfalso; apply hns; rw [hstep_fa]
        simp [FullSsa.exec, FullSsa.execExt, FullSsa.execExtPrimitive, operand, FullSsa.Operand.read, hu0, h]
    have hreads : (keyS.2.2.val.map (operand (P.X g).entry)).mapM (FullSsa.Operand.read σ1.frame.regs) =
        some [fv, av] := by
      rw [hkus, hus]
      simp [operand, FullSsa.Operand.read, hu0, hu1]
    have hdom := BeamcProofs.SsaSym.Ext.row_scoped hStat.pscope at1.reach hsb hins huses
    have hus_sub : ∀ u ∈ keyS.2.2.val, u ∈ BeamcProofs.SsaSym.Ext.symOperands (.Prim ds .IsFunctionArity us none) := by
      rw [hkus]; intro u hu
      simpa [BeamcProofs.SsaSym.Ext.symOperands, BeamcProofs.Opt.Extracted.CoreToFullSsa.instrOperands] using hu
    have hty_us : BeamcProofs.SsaSym.AllTy (P.X g).f keyS.2.2.val .Term := by
      rw [hkus, hus]
      intro u hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl
      · exact hu0ty
      · exact hu1ty
    have w0 := pairW.2 hpb Fe fF Fz (fun u hu => hdom u (hus_sub u hu)) hty_us hreads 0 u0 fv
      (by simp [hkus, hus]) rfl
    have w1 := pairW.2 hpb Fe fF Fz (fun u hu => hdom u (hus_sub u hu)) hty_us hreads 1 u1 av
      (by simp [hkus, hus]) rfl
    have hnr0 : ¬ BeamcProofs.SsaSym.Ext.RawId (P.X g).f u0 :=
      hStat.raw.row sb (List.mem_of_getElem? hsb) _ (List.mem_of_getElem? hins)
        (by intros; simp) u0 (by simp [BeamcProofs.SsaSym.Ext.symOperands, BeamcProofs.Opt.Extracted.CoreToFullSsa.instrOperands, hus])
    have hnr1 : ¬ BeamcProofs.SsaSym.Ext.RawId (P.X g).f u1 :=
      hStat.raw.row sb (List.mem_of_getElem? hsb) _ (List.mem_of_getElem? hins)
        (by intros; simp) u1 (by simp [BeamcProofs.SsaSym.Ext.symOperands, BeamcProofs.Opt.Extracted.CoreToFullSsa.instrOperands, hus])
    have hfv : FullRepr (heapView P.arch P.prog σt) (xWord mabi σt 0) fv := by
      obtain ⟨y0, heq0, -, hr0⟩ := w0
      rw [heq0 hnr0] at hr0
      rw [← eA, ← eP]; exact hr0
    have hav : FullRepr (heapView P.arch P.prog σt) (xWord mabi σt 1) av := by
      obtain ⟨y1, heq1, -, hr1'⟩ := w1
      rw [heq1 hnr1] at hr1'
      rw [← eA, ← eP]; exact hr1'
    have hres_len : res.val.length = 1 := by
      rw [← hres1, ← hlenR]
      have := congrArg List.length hd0
      simpa [verifierDestinations, hds] using this
    obtain ⟨cond, hcond⟩ := List.length_eq_one_iff.mp hres_len
    have hcond_node : aS.nodes.val[cond.val]? = some (.Val d0) := by
      have hds_map : s3.defs.val.map (·.1) = [d0] := by
        rw [hd0]; simp [verifierDestinations, hds]
      have hleaf := dst1 0 d0 cond (by simp [hds_map]) (by rw [hres1, hcond]; rfl)
      have ha_eq : aS = a3 := hbA
      rw [ha_eq] at nova bd ⊢
      exact BeamcProofs.RouteB.Checker.SrcFrame.node_exc_next hexc nova bd hleaf
    refine ⟨a, n, xs, ro, σ1, tr1, b', k.val, sb, ds, d0, us, u0, u1, fv, av, ha, B, st1, er1, pk, at1.safe,
      hsb, hins, at1.md, at1.pc, hds, hus, hdty, hu0, hu1, hfv, hav, fun tr ct no2 => ⟨?_, .inl ?_⟩⟩
    · intro bar hbT q hq u hu
      rw [resEq tr ct no2 bar hbT, hcond] at hq
      obtain rfl := List.mem_singleton.mp hq
      have h0' := hcond_node
      rw [BeamcProofs.CertCheck.AddSound.prefix_getElem? preA hu] at h0'
      have e : u = d0 := by
        have := Option.some.inj h0'
        injection this
      subst e; exact hdty
    · intro bar hbT q hq
      rw [resEq tr ct no2 bar hbT] at hq
      rw [hcond] at hq
      obtain rfl := List.mem_singleton.mp hq
      by_cases hlt : q.val < ar.nodes.val.length
      · have h0 := List.getElem?_eq_getElem hlt
        have h1' := BeamcProofs.CertCheck.AddSound.prefix_getElem? preA h0
        rw [hcond_node] at h1'
        exact ⟨_, h0.trans h1'.symm⟩
      · exfalso
        obtain ⟨vals, arf, res0, _, hvals, l1, hfin, hb2'⟩ :=
          BeamcProofs.CertCheck.RetWord.barrier_finish hte
        have hb2 : ps'.bars.val[psT.bars.val.length]? =
            some { step, op, imm, args, results := res0, epoch := st.epoch } := by
          rw [hb2']; simp
        obtain rfl : res0 = res := resEq tr ct no2 _ hb2
        obtain ⟨st1, hfb, -, -⟩ := hfin
        have gF := finishBarrier_grow CutStepGlue.gcGrows.2 hfb
        have no1 : arf.overflow = false := BeamcProofs.CertCheck.LiveWalk.ovf_of_grows gF no2
        have pre1 : arf.nodes.val <+: aS.nodes.val :=
          gF.1.trans ((p2'.trans p3).trans (BeamcProofs.SsaSym.Ext.ext_prefix ((Fz.trans Fc).2 nova bd)))
        rcases l1.2.2.2 q (by rw [hcond]; simp) with hv | hv
        · have resV : BeamcProofs.CertCheck.ResVal.ResVal psT ar := by
            have ht' := ht
            unfold TgtAt at ht'
            obtain ⟨_, _, _, w1, ar3', st0', stM', env', rd', ar4, br, bf, trs, sp, ar4s, st2s, ps0, al', -, -, hpr, -, hsm', -, -, hasp, hw⟩ := ht'
            obtain ⟨p4s, -, -, ⟨ws0, hps0⟩⟩ := BeamcProofs.CertCheck.CutWalk.apply_src_projs_fields hasp
            have no4 : ar4.overflow = false := by
              cases h0 : ar4.overflow
              · rfl
              · exfalso
                obtain ⟨-, o4s, -, -⟩ := BeamcProofs.CertCheck.CutWalk.apply_src_projs_fields hasp
                have := (walkRun_grow R0 CutStepGlue.gcGrows (barGrows CutStepGlue.gcGrows)
                  ((hw.iter hi).event hte) (.inl rfl)).2 (o4s h0)
                rw [no2] at this; cases this
            have rv4 : BeamcProofs.CertCheck.ResVal.ResVal ps0 ar4 :=
              BeamcProofs.CertCheck.PendFreeStart.resVal_start (ps := ps0) (by rw [hps0]; rfl) hpr no4
            exact BeamcProofs.CertCheck.ResVal.resVal_run R0 CutStepGlue.gcGrows (WalkRun.iter hw hi)
              (.inr fun _ h => by cases h) (rv4.mono p4s)
          rcases BeamcProofs.CertCheck.ResVal.valsVal_of hvals resV q hv with ⟨u, hu⟩ | ⟨j, hj⟩
          · exact absurd (List.getElem?_eq_some_iff.mp hu).1 hlt
          · exact absurd (List.getElem?_eq_some_iff.mp hj).1 hlt
        · obtain ⟨-, lt1⟩ := hv no1
          have h0 := List.getElem?_eq_getElem lt1
          have h1' := BeamcProofs.CertCheck.AddSound.prefix_getElem? pre1 h0
          rw [hcond_node] at h1'
          obtain ⟨k', hk'⟩ := l1.2.2.1 no1 q.val _ (by omega) h0
          rw [hk'] at h1'; cases h1'
  · -- TailCall cannot be `B_PRIM`
    exfalso
    have hsb_u : (P.X g).f.blocks.val[bu.val]? = some sb := by rw [h2.hbu]; exact h2.hsb
    rcases id hleft with ⟨m, fn, bargs, hterm⟩ | ⟨m, fn, bargs, hterm⟩ | ⟨fn, bargs, hterm⟩
    · obtain ⟨_, _, _, _, _, _, -, hpb, -, hkind⟩ := BeamcProofs.CertCheck.BifVals.term_bif_syms hst hsb_u hterm
      obtain ⟨bar, hb1, hbop, -⟩ := BeamcProofs.CertCheck.CallVals.pair_barrier_op hpb
      rw [hbz] at hb1; cases hb1
      rcases hkind with hopk | hopk
      · have h' : op = certcheck_mach.path_check.B_CALL_BIF := hbop.trans hopk
        rw [h'] at hopE
        unfold certcheck_mach.path_check.B_CALL_BIF at hopE
        exact absurd hopE (by decide)
      · have h' : op = certcheck_mach.path_check.B_TAIL_APPLY := hbop.trans hopk
        rw [h'] at hopE
        unfold certcheck_mach.path_check.B_TAIL_APPLY at hopE
        exact absurd hopE (by decide)
    · obtain ⟨-, _, _, _, _, _, _, _, -, -, -, hpb, -⟩ :=
        BeamcProofs.SsaSym.Ext.src_term_apply hst (fun _ h => by cases h) hsb_u hterm
      obtain ⟨bar, hb1, hbop, -⟩ := BeamcProofs.CertCheck.CallVals.pair_barrier_op hpb
      rw [hbz] at hb1; cases hb1
      have h' : op = certcheck_mach.path_check.B_TAIL_APPLY := hbop
      rw [h'] at hopE
      unfold certcheck_mach.path_check.B_TAIL_APPLY at hopE
      exact absurd hopE (by decide)
    · obtain ⟨-, _, _, _, _, _, _, _, -, -, -, hpb, -⟩ :=
        BeamcProofs.SsaSym.Ext.src_term_fun hst (fun _ h => by cases h) hsb_u hterm
      obtain ⟨bar, hb1, hbop, -⟩ := BeamcProofs.CertCheck.CallVals.pair_barrier_op hpb
      rw [hbz] at hb1; cases hb1
      have h' : op = certcheck_mach.path_check.B_TAIL_FUN := hbop
      rw [h'] at hopE
      unfold certcheck_mach.path_check.B_TAIL_FUN at hopE
      exact absurd hopE (by decide)
  · -- Raising (`CallBif` with handler edge) cannot be `B_PRIM`
    exfalso
    obtain ⟨t2, a2', ar2', ps2', w2', ins, uses, argsv, a1, -, -, hins, -, -, -, -, htk, -⟩ :=
      BeamcProofs.CertCheck.CutWalk.raisedAt_exc h2 hrais
    rcases htk with ⟨hheu, a2, s3, hsym', -, tk⟩ | ⟨_, _, _, _, _, b2, _, hb2, hop2, -, -, -⟩
    swap
    · rw [hbz] at hb2
      cases Option.some.inj hb2
      have h' : op = certcheck_mach.path_check.B_CALL_APPLY := hop2
      rw [h'] at hopE
      unfold certcheck_mach.path_check.B_CALL_APPLY at hopE
      exact absurd hopE (by decide)
    obtain ⟨key, rr, a3, ps3, w3, hkey, hpb⟩ : ∃ key r ar3 ps1 w1,
        certcheck_mach.path_check.barrier_key ins = ok (some key) ∧
        certcheck_mach.path_check.pair_barrier a2 (P.X g).f (P.X g).cert.paths.val[pi.val] z.2.1 key z.2.2.1 =
          ok (some r, ar3, ps1, w1) := by
      rcases tk with ⟨-, -, key, rr, a3, ps3, w3, -, hkey, hpb, -⟩ | ⟨-, -, key, rr, a3, ps3, w3, hkey, hpb, -⟩
      · exact ⟨key, rr, a3, ps3, w3, hkey, hpb⟩
      · exact ⟨key, rr, a3, ps3, w3, hkey, hpb⟩
    obtain ⟨bar, hb1, hbop, hbimm⟩ := BeamcProofs.CertCheck.CallVals.pair_barrier_op hpb
    rw [hbz] at hb1; cases hb1
    have hkop : key.1 ≠ 7#u32 := by
      rcases BeamcProofs.SsaSym.Ext.noCaught_of_unrelated (base := (P.X g).base) hheu with hnc | ⟨d, m, fn, xs, e, rfl⟩ | ⟨d, fn, xs, e, rfl⟩
      · cases ins with
        | Add =>
          simp only [certcheck_mach.path_check.barrier_key] at hkey
          obtain ⟨_, -, hkey⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hkey
          have e := congrArg (·.1) (Option.some.inj (Result.ok_injective hkey))
          rw [← e]; dsimp only; unfold certcheck_mach.path_check.B_ADD; decide
        | Sub =>
          simp only [certcheck_mach.path_check.barrier_key] at hkey
          obtain ⟨_, -, hkey⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hkey
          have e := congrArg (·.1) (Option.some.inj (Result.ok_injective hkey))
          rw [← e]; dsimp only; unfold certcheck_mach.path_check.B_SUB; decide
        | CallDirect =>
          simp only [certcheck_mach.path_check.barrier_key] at hkey
          obtain ⟨_, -, hkey⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hkey
          obtain ⟨_, -, hkey⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hkey
          obtain ⟨_, -, hkey⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hkey
          have e := congrArg (·.1) (Option.some.inj (Result.ok_injective hkey))
          rw [← e]; dsimp only; unfold certcheck_mach.path_check.B_CALL_DIRECT; decide
        | CallBif =>
          simp only [certcheck_mach.path_check.barrier_key] at hkey
          obtain ⟨_, -, hkey⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hkey
          obtain ⟨_, -, hkey⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hkey
          obtain ⟨_, -, hkey⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hkey
          have e := congrArg (·.1) (Option.some.inj (Result.ok_injective hkey))
          rw [← e]; dsimp only; unfold certcheck_mach.path_check.B_CALL_BIF; decide
        | CallApply =>
          simp only [certcheck_mach.path_check.barrier_key] at hkey
          obtain ⟨_, -, hkey⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hkey
          obtain ⟨_, -, hkey⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hkey
          obtain ⟨_, -, hkey⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hkey
          have e := congrArg (·.1) (Option.some.inj (Result.ok_injective hkey))
          rw [← e]; dsimp only; unfold certcheck_mach.path_check.B_CALL_APPLY; decide
        | Send =>
          simp only [certcheck_mach.path_check.barrier_key] at hkey
          obtain ⟨_, -, hkey⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hkey
          have e := congrArg (·.1) (Option.some.inj (Result.ok_injective hkey))
          rw [← e]; dsimp only; unfold certcheck_mach.path_check.B_SEND; decide
        | MakeFun =>
          simp only [certcheck_mach.path_check.barrier_key] at hkey
          obtain ⟨_, -, hkey⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hkey
          obtain ⟨_, -, hkey⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hkey
          obtain ⟨_, -, hkey⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hkey
          have e := congrArg (·.1) (Option.some.inj (Result.ok_injective hkey))
          rw [← e]; dsimp only; unfold certcheck_mach.path_check.B_MAKE_FUN; decide
        | CallFun =>
          simp only [certcheck_mach.path_check.barrier_key] at hkey
          obtain ⟨_, -, hkey⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hkey
          have e := congrArg (·.1) (Option.some.inj (Result.ok_injective hkey))
          rw [← e]; dsimp only; unfold certcheck_mach.path_check.B_CALL_FUN; decide
        | Prim ds op us fail1 =>
          have hkey0 := hkey
          simp only [certcheck_mach.path_check.barrier_key] at hkey
          obtain ⟨b1, hb1, hkey⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hkey
          cases b1 with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hkey
            exact absurd (Result.ok_injective hkey) (by simp)
          | true =>
            exfalso
            have hb10 := hb1
            cases fail1 with
            | some ef =>
              unfold certcheck_mach.path_check.prim_defs_ok at hb1
              obtain ⟨⟨code, _⟩, -, hb1⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb1
              obtain ⟨o, ho, hb1⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb1
              cases o with
              | none => exact absurd (Result.ok_injective hb1) (by decide)
              | some r =>
                have _h11 : code = 11#u32 := by
                  rcases (BeamcProofs.SsaSym.Ext.prim_row_ok ho r rfl).2.2 with
                    ⟨_, _, hbo⟩ | ⟨_, _, hbo⟩ | ⟨_, _, hbo⟩ | ⟨hc11, _, _⟩ | ⟨_, _, hbo⟩ | ⟨_, _, hbo⟩ | ⟨_, _, hbo⟩ | ⟨_, _, hbo⟩ | ⟨_, _, hbo⟩ <;>
                    try (simp [core.option.Option.is_some, hbo] at hb1)
                  exact hc11
                obtain ⟨_, _, _, _, code', hins_k, -, hpk, -, -⟩ := key_prim hkey0 (hbop.symm.trans hopE)
                cases hins_k
                obtain ⟨_, -, hdesc'⟩ := B.desc
                obtain ⟨_, _, _, -, -, -, hpk', -⟩ := BeamcProofs.RouteB.E2.prim_desc_before_sound hdesc'
                have hpop_mge : op = .MapGetElements := (BeamcProofs.SsaSym.Ext.prim_defs_ok_spec hb10).1 rfl
                have h11' := prim_key_mge_code hpop_mge hpk
                have h1' := prim_key_head hpk
                have h2' := prim_key_head hpk'
                rw [← hbimm, hii, h2', h11'] at h1'
                cases h1'
            | none =>
              unfold certcheck_mach.path_check.instr_sym at hsym'
              obtain ⟨⟨ins1, o_d⟩, hpair, hsym'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hsym'
              cases o_d with
              | some d =>
                obtain ⟨_, -, hsym'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hsym'
                have hs3 : s3 = _ := congrArg (·.1) (Result.ok_injective hsym'.symm)
                have hex := tk.elim (·.2.1) (·.2.1)
                rw [hs3] at hex
                cases hex
              | none =>
                have h1 := Result.ok_injective hpair
                cases h1
                simp only [core.option.Option.is_some] at hb1
                change certcheck_mach.path_check.prim_defs_ok (alloc.vec.Vec.deref ds) op (alloc.vec.Vec.deref us) false = ok true at hb1
                obtain ⟨b1', hb1', hsym'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hsym'
                cases Result.ok_injective (hb1.symm.trans hb1')
                simp only [↓reduceIte] at hsym'
                obtain ⟨b2, hb2, hsym'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hsym'
                cases b2 with
                | true =>
                  simp only [↓reduceIte] at hsym'
                  obtain ⟨_, -, hsym'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hsym'
                  have hs3 := congrArg Prod.fst (Result.ok_injective hsym'.symm)
                  dsimp only at hs3
                  have hex := tk.elim (·.2.1) (·.2.1)
                  rw [hs3] at hex
                  cases hex
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte] at hsym'
                  have hex := tk.elim (·.2.1) (·.2.1)
                  have hop7 : op = .IsFunctionArity ∨ op = .HasMapFields ∨
                      (∃ sz idxs ip, op = .UpdateRecord sz idxs ip) ∨ op = .MapGetElements ∨
                      op = .MapPutAssoc ∨ op = .MapPutExact ∨ op = .GetException ∨ op = .ReRaise ∨
                      op = .NifStart := by
                    rcases (BeamcProofs.SsaSym.Ext.prim_defs_ok_spec hb1).2 with
                      ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
                    · exact .inl h
                    · exact .inr (.inl h)
                    · exact .inr (.inr (.inl h))
                    · exact .inr (.inr (.inr (.inl h)))
                    · exact .inr (.inr (.inr (.inr (.inl h))))
                    · exact .inr (.inr (.inr (.inr (.inr (.inl h)))))
                    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl h))))))
                    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h)))))))
                    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr h)))))))
                  rw [prim_admitted_ext_exit_none hop7 hsym'] at hex
                  cases hex
        | _ =>
          simp only [certcheck_mach.path_check.barrier_key] at hkey
          all_goals try exact absurd (Result.ok_injective hkey) (by simp)
          all_goals (
            obtain ⟨_, -, hkey⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hkey
            have e := congrArg (·.1) (Option.some.inj (Result.ok_injective hkey))
            rw [← e]; dsimp only
            unfold certcheck_mach.path_check.B_MUL; decide)
      · simp only [certcheck_mach.path_check.barrier_key] at hkey
        obtain ⟨_, -, hkey⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hkey
        obtain ⟨_, -, hkey⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hkey
        obtain ⟨_, -, hkey⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hkey
        have e := congrArg (·.1) (Option.some.inj (Result.ok_injective hkey))
        rw [← e]; dsimp only; unfold certcheck_mach.path_check.B_CALL_BIF; decide
      · simp only [certcheck_mach.path_check.barrier_key] at hkey
        obtain ⟨_, -, hkey⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hkey
        obtain ⟨_, -, hkey⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hkey
        obtain ⟨_, -, hkey⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hkey
        have e := congrArg (·.1) (Option.some.inj (Result.ok_injective hkey))
        rw [← e]; dsimp only; unfold certcheck_mach.path_check.B_CALL_DIRECT; decide
    have h' : op = key.1 := hbop
    exact hkop (h'.symm.trans hopE)

/-- Thin `BarHere` wrapper around `prim_query_core`. -/
theorem prim_query_pair (R0 : Reads) (S : ProgStat P mabi row sigs) (hg : g < P.nfun)
    (H : BarHere P g c k0 π i p eC pin σs σt pi ci ar0 w0 t y psT ps' lits ar ar2 st st2 cur cur2 step op imm
      args cl)
    {n0 : U32} (hcop : cl.op = .CallRt .Prim n0) {r1 : U8} {key : alloc.vec.Vec U64}
    (hr1 : cl.pB.ri.args.val[1]? = some r1)
    (hdesc : mach_verify.segprod.prim_desc_before (P.W g).mf cl.pos r1 = ok (some (2#u32, key)))
    (al8 : (σt.m.regs P.arch.heapReg).toNat % 8 = 0)
    (hnc : ∀ a, σt.proc.youngLo.toNat ≤ a → a + 8 ≤ (σt.m.regs P.arch.heapReg).toNat →
      ∀ y, a ≤ y → y < a + 8 → σt.proc.ctxAddrs y = false) :
    ∃ (a : SymStep) (n : U32) (xs : alloc.vec.Vec U32) (ro : alloc.vec.Vec opt_verify.seg.Loc)
      (σ1 : State World) (tr1 : Trace) (b k : Nat) (sb : BeamcCore.Opt.ssa.SsaBlock)
      (ds : alloc.vec.Vec BeamcCore.Opt.ssa.ValId) (d0 : BeamcCore.Opt.ssa.ValId)
      (us : alloc.vec.Vec BeamcCore.Opt.ssa.ValId) (u0 u1 : BeamcCore.Opt.ssa.ValId)
      (fv av : FullVal),
      ((P.X g).segs.val[ci.val]'H.hs).steps.val[y.2.2.1.step.val]? = some a ∧
      PrimQueryStep (P.W g) cl a n key xs ro ∧
      ResVia (Quiet (P.X g).f (P.X g).base (P.X g).m) (P.X g).runtime (P.X g).code σs tr1 σ1 ∧
      BeamcProofs.Opt.FullPassSound.eraseInternalEvents tr1 = [] ∧
      ProcKeep σs σ1 ∧
      BeamcProofs.Top.SafeFrom (FullSsa.step (P.X g).runtime (P.X g).code) σ1 ∧
      (P.X g).f.blocks.val[b]? = some sb ∧
      sb.instrs.val[k]? = some (.Prim ds .IsFunctionArity us none) ∧
      σ1.currentModule = (P.X g).m ∧
      σ1.frame.point.pc = blockPc (P.X g).f (P.X g).base b + k ∧
      ds.val = [d0] ∧ us.val = [u0, u1] ∧
      (P.X g).f.val_types.val[d0.val]? = some .Bool ∧
      σ1.frame.regs (slot (P.X g).entry u0) = some fv ∧
      σ1.frame.regs (slot (P.X g).entry u1) = some av ∧
      FullRepr (heapView P.arch P.prog σt) (xWord mabi σt 0) fv ∧
      FullRepr (heapView P.arch P.prog σt) (xWord mabi σt 1) av ∧
      (∀ tr, PathTrace (P.X g) pi ci tr → ar2.overflow = false →
        (∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar → ∀ q ∈ bar.results.val, ∀ u,
          ar.nodes.val[q.val]? = some (.Val u) → (P.X g).f.val_types.val[u.val]? = some .Bool) ∧
        ResNamed ar psT ps' step) :=
  prim_query_core R0 S hg H.path.2.1 H.tgt H.hpc H.hs H.iter H.event H.body
    (by
      have F := S.fn g hg
      unfold seen
      rw [if_neg]
      rintro ⟨c2, hc2, t2, lt⟩
      rw [H.call] at hc2
      cases hc2
      obtain ⟨-, -, -, b, hb0, h⟩ :=
        BeamcProofs.CertCheck.SegprodTrace.tail_steps (F.table.inv ci H.hs) H.call ⟨t2.1, t2.2.1⟩
      obtain ⟨a1, ha1, plain⟩ := BeamcProofs.RouteB.Checker.CallHomes.stop_plain H.iter
      rw [ha1] at hb0
      cases hb0
      rcases h with ⟨h, -⟩ | ⟨-, h⟩ | ⟨-, h⟩
      · omega
      · rw [h] at plain; exact plain.elim
      · rw [h] at plain; exact plain.elim)
    H.facts H.noNew H.call hcop hr1 hdesc al8 hnc

/-- **`SrcPart` across a paired `IsFunctionArity` barrier** (`srcPart_barrier_row` specialized to `code = 2#u32`). -/
private theorem prim_query_srcPart (R0 : Reads) (S : ProgStat P mabi row sigs) (hg : g < P.nfun)
    (hA : Accepted (P.X g) pi ci ar0 w0) (ct : PathTrace (P.X g) pi ci tr) (hlt : i + 1 < tr.length)
    (ht : TgtAt (P.X g) pi ci ar0 w0 i y psT lits)
    (hpc : pi.val < (P.X g).cert.cut.paths.val.length) (hs : ci.val < (P.X g).segs.val.length)
    (hi : BeamcProofs.RouteB.Checker.Walk.Iter (P.X g).segs.val[ci.val]
      (alloc.vec.Vec.deref (P.X g).cert.cut.paths.val[pi.val].g_arms) y (ar, st, cur, .Barrier step op imm args, false))
    (hte : certcheck_mach.path_check.tgt_event ar (P.X g).segs.val[ci.val] st psT cur (.Barrier step op imm args) =
      ok ((opt_verify.VALID, none), ar2, st2, ps', cur2))
    {cm : Usize → BeamcProofs.CertCheck.PendPin.PathCm} {ma : Usize → BeamcProofs.CertCheck.PendPin.PathMa}
    {pw : Usize → BeamcProofs.CertCheck.PendPin.PathRets}
    {Zn : BeamcProofs.CertCheck.Region.Zones} {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × FullVal)}
    {npin fz mv : Nat → Option (BitVec 64)} {rv : Std.U32 → FullVal → Prop}
    (coh : BeamcProofs.CertCheck.Walk.CohAtP (CutEnvV (P.X g) eC pin (ma pi ar0 w0) Zn npin y psT) Zn
      (Reads.ofState (seen (P.X g) (P.W g) ci σt y).m) (heapView (P.X g).arch (P.X g).prog σt)
      (cm pi ar0 w0) (ma pi ar0 w0) vn npin psT.lits (y.1, y.2.1))
    (zin : BeamcProofs.CertCheck.ZonesIn.ZonesIn (P.X g).mabi σt Zn)
    (mvi : MovedInv (P.X g) pi ci ar0 w0 vn y.1 y.2.1.moved.val y.2.1.epoch npin
      (heapView (P.X g).arch (P.X g).prog σt) (ma pi ar0 w0))
    (al : BeamcProofs.CertCheck.Walk.AliveIn y.1 psT y.2.1.epoch)
    (hctx : pin.ctx = σt.proc.ctxAddr)
    (src : SrcPart (P.X g) c σs pi ci ar0 w0 psT vn (pw pi ar0 w0) y.2.1.epoch.val rv)
    (seenA : seen (P.X g) (P.W g) ci σt y = σt)
    (fa : BeamcProofs.CertCheck.Walk.Facts ar) (fa2 : BeamcProofs.CertCheck.Walk.Facts ar2)
    (nnv : BeamcProofs.CertCheck.Extend.NoNewVal (wArena y.1) (wArena ar))
    (hc : (P.W g).C ci y.2.2.1.step.val = some cl)
    {n0 : U32} (hcop : cl.op = .CallRt .Prim n0) {r1 : U8} {key : alloc.vec.Vec U64}
    (hr1 : cl.pB.ri.args.val[1]? = some r1)
    (hdesc : mach_verify.segprod.prim_desc_before (P.W g).mf cl.pos r1 = ok (some (2#u32, key)))
    (al8 : (σt.m.regs P.arch.heapReg).toNat % 8 = 0)
    (hnc : ∀ a, σt.proc.youngLo.toNat ≤ a → a + 8 ≤ (σt.m.regs P.arch.heapReg).toNat →
      ∀ y, a ≤ y → y < a + 8 → σt.proc.ctxAddrs y = false)
    (pfB : BeamcProofs.CertCheck.PendPin.PendFree psT psT.lits (ar, st))
    (ba : BeamcProofs.CertCheck.SubstState.Below (ar, st))
    {RR : BeamcCore.Opt.ssa_sym.sym.Arena → Std.U64 → Nat → Reads} {H : Nat → HeapView}
    {σs' : State World} {σt' : BeamcProofs.Sim.MachEv.State World}
    (pwE : pw pi = pwOf (P.X g) RR H ci pi)
    (hH : H (i + 1) = heapView (P.X g).arch (P.X g).prog σt')
    (hR : RR ar0 w0 (i + 1) = Reads.ofState (seen (P.X g) (P.W g) ci σt' (restart ar2 st2 cur2)).m)
    (pos : BeamcProofs.CertCheck.CaughtPos.CaughtPos P.code σs)
    (hword : ∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar → ∀ r, bar.results.val = [r] →
      ∀ q, BeamcProofs.RouteB.Checker.MachInv.RegHolds st2 q r.val →
        (RR ar0 w0 (i + 1)).reg q = σt'.m.regs P.arch.retReg)
    (hret_any : ∀ fv' av',
      FullRepr (heapView P.arch P.prog σt) (xWord mabi σt 0) fv' →
      FullRepr (heapView P.arch P.prog σt) (xWord mabi σt 1) av' →
      σt'.m.regs P.arch.retReg = if isFunArityBool fv' av' then 1 else 0)
    (sil_of : ∀ {σ1 σ0 : State World} {tr1 : Trace},
      ResVia (Quiet (P.X g).f (P.X g).base (P.X g).m) (P.X g).runtime (P.X g).code σs tr1 σ1 →
      BeamcProofs.Opt.FullPassSound.eraseInternalEvents tr1 = [] → ProcKeep σs σ1 →
      Quiet (P.X g).f (P.X g).base (P.X g).m σ1 →
      BeamcProofs.Top.resumeStep (FullSsa.step (P.X g).runtime (P.X g).code) σ1 = .next [] σ0 →
      ProcKeep σ1 σ0 → σ0.frame.caught = none → SilTo (P.X g) σs' σ0)
    (one : ∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar → ∀ r, bar.results.val = [r] →
      ∃ q, BeamcProofs.RouteB.Checker.MachInv.RegHolds st2 q r.val) :
    SrcPart (P.X g) c σs' pi ci ar0 w0 ps' (excVn psT ps' npin vn) (pw pi ar0 w0) st2.epoch.val
      (LeftWord (heapView (P.X g).arch (P.X g).prog σt')
        (barPin ps' npin fz st2 (Reads.ofState (seen (P.X g) (P.W g) ci σt' (restart ar2 st2 cur2)).m) mv)) := by
  intro arS0 psS0 wS0 hss
  have F := S.fn g hg
  obtain ⟨eA, eP, -, -, e5, -⟩ := S.shared g hg
  obtain ⟨-, a, ha⟩ := barrier_at hi
  obtain ⟨n, xs, ro, B⟩ := prim_query_step (F.table.inv ci hs) (F.table.noErr ci hs) hc hcop ha hr1 hdesc
  obtain ⟨ar1, hxw, gr⟩ := B.words
  obtain ⟨hopE, hii, hres, nn⟩ := iter_args hi ha B.kind
  have hctx : pin.ctx = σt.proc.ctxAddr := hctx
  rw [seenA] at coh
  have hy := BeamcProofs.RouteB.Checker.Walk.iter_running hi
  have pre := (F.grow i pi ci ar0 w0 y psT lits hA ht).trans (iter_grow hi (good_of_event hte)).1
  obtain ⟨p1, p2, ⟨p1', p2'⟩, hnb0, ⟨res, hbar⟩, -⟩ :=
    barrier_epochs R0 CutStepGlue.gcGrows ht hy hss hpc hs hi hte
  have hltB := (List.getElem?_eq_some_iff.mp hbar).1
  obtain ⟨hpx, x', b', sb, bu, fr, z, σ1, tr1, Es, h1, h2, h5, hn, st1, er1, pk, at1,
      ⟨envT, hlit, hnames⟩, ⟨link, vin⟩, noDead, pend, pairW⟩ :=
    BeamcProofs.CertCheck.BifVals.pair_at R0 CutStepGlue.gcGrows hA ht hpc hs hi hte coh zin mvi al src fa nnv
      F.call.lk F.call.lf F.call.stat F.edge.heap (by rw [eA]; exact al8) (by rw [eA]; exact hnc) hres nn
      (argWord := fun j => xWord mabi σt j)
      (fun cohE e1 _ => BeamcProofs.CertCheck.SameArgs.resolver_words S.call.xr S.call.hoff hxw hres nn fa.1
        (gr.1.trans pre) (BeamcProofs.CertCheck.LiveWalk.ovf_of_grows gr F.room) fa.2.2.2.1 cohE (e1.trans hctx))
      hss
  have hStat := F.call.stat Es envT hlit hnames
  obtain ⟨-, p3, logZ, curZ⟩ := src_sync_facts hA hss
    (srcSync_row (hpc := hpc) (hpx := hpx) (b0 := cutBlock (P.X g) c) h1 h2) hnb0 (by omega)
  have hbz : z.2.1.bars.val[z.2.1.next_bar.val]? =
      some { step, op, imm, args, results := res, epoch := st.epoch } := by
    rw [show z.2.1.bars = psS0.bars from congrArg (·.1) logZ, curZ, hn]; exact hbar
  have no2 : ar2.overflow = false := fa2.2.2.1
  have uq := BeamcProofs.CertCheck.CallMove.valUniq_next hA ct hlt ht hpc hs hi hte
  rcases h5 with ⟨z', hstep, hl, hq⟩ | ⟨hidx, arm, ts, a', q', w', hleft, hst, -⟩ | hrais
  · -- SSA row: must be `.Prim ds .IsFunctionArity us none`
    have r' : RowAt (P.X g).f (P.X g).cert.paths.val[pi.val]
        (P.X g).cert.cut.paths.val[pi.val] x' b' sb bu fr z' :=
      ⟨h2.going, h2.blk, h2.hbu, h2.hsb, h2.harm, h2.rows.tail hstep, hl⟩
    have fF := endFacts_sync hA hss
      (srcSync_row (hpc := hpc) (hpx := hpx) (b0 := cutBlock (P.X g) c) h1 r')
    have hleft := h2.left; have hsb := h2.hsb; have hbu := h2.hbu
    obtain ⟨arz, psz, wz, k, left⟩ := z
    simp only at hleft; subst hleft
    obtain ⟨-, -, takes, r, aS, ps1, w1, left1, st1', k1, -, hrow, hl1, -, hk1, rfl⟩ := blk_cont hstep
    simp only at hl; subst hl
    obtain rfl := row_left_none hl1
    cases takes with
    | true => exact absurd hrow BeamcProofs.SsaSym.Ext.src_row_taken_ne_next
    | false =>
    simp only at hq fF hbz logZ p3 at1 hn
    obtain ⟨blk, ins, uses, argsv, a1, hbk, hins, huses, hsy, -, -, -, s3, a2, hsym, nov2, hkind⟩ :=
      BeamcProofs.SsaSym.Ext.src_row_barrier hrow (fun e => by rw [e] at hq; omega)
        (fun b2 hb2 => by rw [hbz] at hb2; cases hb2; rw [hopE]; unfold certcheck_mach.path_check.B_CALL_APPLY; dsimp only; decide)
    rcases hkind with hbn | hbo
    swap
    · exfalso
      obtain ⟨_, keyS, psp, a3p, rr, w1p, handler, hkey, hpb, -, hexit, hbo_ok, -⟩ := hbo
      obtain ⟨bar, hb1, hbop, hbimm⟩ := BeamcProofs.CertCheck.CallVals.pair_barrier_op hpb
      rw [hbz] at hb1; cases hb1
      obtain ⟨ds, pop, us, fl, code', rfl, -, hpk, hfl, -⟩ := key_prim hkey (hbop.symm.trans hopE)
      obtain ⟨_, -, hdesc'⟩ := B.desc
      obtain ⟨_, _, _, -, -, -, hpk', -⟩ := BeamcProofs.RouteB.E2.prim_desc_before_sound hdesc'
      have ec : code' = 2#u32 := by
        have h1' := prim_key_head hpk
        have h2' := prim_key_head hpk'
        rw [← hbimm, hii, h2'] at h1'
        exact cast64_inj (Option.some.inj h1').symm
      have hpop : pop = .IsFunctionArity := (BeamcProofs.SsaSym.Ext.prim_key_admitted hpk).1 ec
      subst hpop
      have hfl_n : fl = none := hfl.elim id (fun ⟨h, _⟩ => by cases h)
      subst hfl_n
      have hex_none : s3.exit = none := prim_admitted_path_exit_none (.inl rfl) hsym
      rw [hex_none] at hexit
      unfold certcheck_mach.path_check.exit_block at hexit
      cases Result.ok_injective hexit
      unfold certcheck_mach.path_check.is_prim_branch_only at hbo_ok
      split at hbo_ok <;> simp at hbo_ok
    obtain ⟨hkind, keyS, psp, a3p, rr, w1p, psq, a3, hkey, hpb, -, hlenR, hexc, -, hbA, dst1⟩ := hbn
    rw [hbu, hsb] at hbk; cases hbk
    obtain ⟨bar, hb1, hbop, hbimm⟩ := BeamcProofs.CertCheck.CallVals.pair_barrier_op hpb
    rw [hbz] at hb1; cases hb1
    have hop5 : op = keyS.1 := hbop
    obtain ⟨ds, pop, us, fl, code', rfl, hkus, hpk, hfl, hcase⟩ := key_prim hkey (hop5.symm.trans hopE)
    obtain ⟨r1', -, hdesc'⟩ := B.desc
    obtain ⟨_, _, _, -, -, -, hpk', -⟩ := BeamcProofs.RouteB.E2.prim_desc_before_sound hdesc'
    have ec : code' = 2#u32 := by
      have h1' := prim_key_head hpk
      have h2' := prim_key_head hpk'
      rw [← hbimm, hii, h2'] at h1'
      exact cast64_inj (Option.some.inj h1').symm
    have hpop : pop = .IsFunctionArity := (BeamcProofs.SsaSym.Ext.prim_key_admitted hpk).1 ec
    subst hpop
    have hfl_n : fl = none := by
      rcases hfl with h | ⟨h, -⟩
      · exact h
      · cases h
    subst hfl_n
    have hdlen : ds.val.length = 1 := by
      rcases hcase with ⟨-, l⟩ | ⟨h, -⟩ | ⟨⟨_, _, _, h⟩, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
      · exact l
      all_goals cases h
    obtain ⟨d0, hds⟩ := List.length_eq_one_iff.mp hdlen
    have huslen : us.val.length = 2 := by
      obtain ⟨bar3, n3, hb3, hn3, hl3⟩ := BeamcProofs.CertCheck.BifVals.pair_barrier_len hpb
      rw [hbz] at hb3; cases hb3
      have hnz : n3 = 0#usize := by
        rw [← hop5, BeamcProofs.CertCheck.BifVals.spArgs_zero (by
          rw [hopE]; unfold BeamcProofs.CertCheck.BarrierRow.IsArith mach_verify.segprod.B_ADD mach_verify.segprod.B_SUB; decide)] at hn3
        exact (Result.ok_injective hn3).symm
      rw [hnz] at hl3
      have : args.val.length = keyS.2.2.val.length := by simpa using hl3
      rw [← hkus, ← this]
      have hxl := (BeamcProofs.CertCheck.SegprodSound.xreg_words_writes hxw).1
      have h := (BeamcProofs.CertCheck.SameArgs.resolveAll_good R0 hres).1
      rw [deref_val] at h
      have : n.val = 2 := by rw [B.two]; rfl
      omega
    obtain ⟨u0, u1, hus⟩ := List.length_eq_two.mp huslen
    have bd : (BeamcProofs.SsaSym.Ext.absArena aS).length < BeamcProofs.SsaSym.NONE := by
      simp only [BeamcProofs.SsaSym.Ext.absArena, List.length_map, BeamcProofs.SsaSym.NONE]
      have := fF.2.1; omega
    have nova : aS.overflow = false := fF.1.2.2.1
    have Fe : BeamcProofs.RouteB.Checker.ArenaFrame.Fr a3p aS := by
      have ha_eq : aS = a3 := hbA
      rw [ha_eq]
      exact BeamcProofs.RouteB.Checker.SrcFrame.gt_exc_next hexc
    have Fz : BeamcProofs.RouteB.Checker.ArenaFrame.Fr arz a2 :=
      (BeamcProofs.RouteB.Checker.SrcFrame.gt_syms _ hsy).trans
        (BeamcProofs.RouteB.Checker.SrcFrame.gt_instr_sym _ hsym)
    have hsb_u : (P.X g).f.blocks.val[bu.val]? = some sb := by rw [h2.hbu]; exact h2.hsb
    obtain ⟨hdty, hu0ty, hu1ty⟩ :=
      fun_arity_bool_of_src_row hrow (fun e => by rw [e] at hq; omega) hsb_u hins hds hus
    have hns := BeamcProofs.SsaSym.Ext.safeFrom_now at1.safe
    have hstep_fa := step_funArity (F.edge.rows b' (List.getElem?_eq_some_iff.mp hsb).1)
      hsb at1.md at1.pc hins hds hus hdty
    obtain ⟨fv, hu0⟩ : ∃ fv, σ1.frame.regs (slot (P.X g).entry u0) = some fv := by
      cases h : σ1.frame.regs (slot (P.X g).entry u0) with
      | some v => exact ⟨v, rfl⟩
      | none =>
        exfalso; apply hns; rw [hstep_fa]
        simp [FullSsa.exec, FullSsa.execExt, FullSsa.execExtPrimitive, operand, FullSsa.Operand.read, h]
    obtain ⟨av, hu1⟩ : ∃ av, σ1.frame.regs (slot (P.X g).entry u1) = some av := by
      cases h : σ1.frame.regs (slot (P.X g).entry u1) with
      | some v => exact ⟨v, rfl⟩
      | none =>
        exfalso; apply hns; rw [hstep_fa]
        simp [FullSsa.exec, FullSsa.execExt, FullSsa.execExtPrimitive, operand, FullSsa.Operand.read, hu0, h]
    have hreads : (keyS.2.2.val.map (operand (P.X g).entry)).mapM (FullSsa.Operand.read σ1.frame.regs) =
        some [fv, av] := by
      rw [hkus, hus]
      simp [operand, FullSsa.Operand.read, hu0, hu1]
    have hdom := BeamcProofs.SsaSym.Ext.row_scoped hStat.pscope at1.reach hsb hins huses
    have hus_sub : ∀ u ∈ keyS.2.2.val, u ∈ BeamcProofs.SsaSym.Ext.symOperands (.Prim ds .IsFunctionArity us none) := by
      rw [hkus]; intro u hu
      simpa [BeamcProofs.SsaSym.Ext.symOperands, BeamcProofs.Opt.Extracted.CoreToFullSsa.instrOperands] using hu
    have hty_us : BeamcProofs.SsaSym.AllTy (P.X g).f keyS.2.2.val .Term := by
      rw [hkus, hus]
      intro u hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl
      · exact hu0ty
      · exact hu1ty
    have word0 := pairW hpb Fe fF Fz (fun u hu => hdom u (hus_sub u hu)) hty_us hreads 0 u0 fv
      (by simp [hkus, hus]) rfl
    have word1 := pairW hpb Fe fF Fz (fun u hu => hdom u (hus_sub u hu)) hty_us hreads 1 u1 av
      (by simp [hkus, hus]) rfl
    have hnr0 : ¬ BeamcProofs.SsaSym.Ext.RawId (P.X g).f u0 :=
      hStat.raw.row sb (List.mem_of_getElem? hsb) _ (List.mem_of_getElem? hins)
        (by intros; simp) u0 (by simp [BeamcProofs.SsaSym.Ext.symOperands, BeamcProofs.Opt.Extracted.CoreToFullSsa.instrOperands, hus])
    have hnr1 : ¬ BeamcProofs.SsaSym.Ext.RawId (P.X g).f u1 :=
      hStat.raw.row sb (List.mem_of_getElem? hsb) _ (List.mem_of_getElem? hins)
        (by intros; simp) u1 (by simp [BeamcProofs.SsaSym.Ext.symOperands, BeamcProofs.Opt.Extracted.CoreToFullSsa.instrOperands, hus])
    have hfv : FullRepr (heapView P.arch P.prog σt) (xWord mabi σt 0) fv := by
      obtain ⟨y0, heq0, -, hr0⟩ := word0
      rw [heq0 hnr0] at hr0
      rw [← eA, ← eP]; exact hr0
    have hav : FullRepr (heapView P.arch P.prog σt) (xWord mabi σt 1) av := by
      obtain ⟨y1, heq1, -, hr1'⟩ := word1
      rw [heq1 hnr1] at hr1'
      rw [← eA, ← eP]; exact hr1'
    have hchk := funArity_bool_eq hfv hav
    obtain ⟨σ0, hs1, land1, pk1, val⟩ := funArity_lands (args := us) hstep_fa at1.safe hu0 hu1 hchk hds
    have free1 : σ1.frame.caught = none :=
      free_funArity (F.edge.rows b' (List.getElem?_eq_some_iff.mp hsb).1) hsb at1.md at1.pc hins hds hus hdty
        (by rw [e5]; exact BeamcProofs.RouteB.Checker.StackRun.pos_quiet S.shared hg F.edge.rows pos st1 pk)
    have free0 : σ0.frame.caught = none := by
      cases h : σ0.frame.caught with
      | none => rfl
      | some x => exact absurd (free1.symm.trans (pk1.caught x h)) (by simp)
    have q1 : Quiet (P.X g).f (P.X g).base (P.X g).m σ1 :=
      ⟨at1.md, b', sb, hsb, .inl ⟨k.val, .Prim ds .IsFunctionArity us none, hins, at1.pc, by
        unfold BeamcProofs.SsaSym.Ext.QuietRow
        exact ⟨.inr (.inr (by simp [BeamcProofs.SsaSym.Ext.funArityPrim, hds, hus])), by
          rintro ⟨_, _, _, _, h, hop⟩; cases h; rcases hop with h | h <;> cases h⟩⟩⟩
    have sil0 := sil_of st1 er1 pk q1 (BeamcProofs.Top.resumeStep_next hs1) pk1 free0
    have hret := hret_any fv av hfv hav
    rw [pwE] at pend
    have hS0 := srcPart_barrier_row (c := c) R0 CutStepGlue.gcGrows hA ht hpc hs (F.fwd ci hs) ct hi hte no2 hss
      hStat hnames (pw := pwOf (P.X g) RR H ci pi ar0 w0) (npin := npin) (hpx := hpx)
      sil0 h1 h2 hstep rfl hq hn at1 link vin noDead pend
      (fun ins' key' hins' hkey' _ => by
        obtain rfl := Option.some.inj (hins.symm.trans hins')
        refine .inl ⟨land1, fun d r hd hbar' hp hnp hv => ?_⟩
        obtain ⟨bar', hbar', hrEq⟩ := hbar'
        have hbarEq : ps'.bars.val[psT.bars.val.length]? = some bar' := hbar'
        exact BeamcProofs.CertCheck.RetWord.pwVal_at (H := H) (R := RR) hpc hs ht hi hte fa2 uq ba pfB hp hnp hv
          (one bar' hbarEq r hrEq)
          (fun q hq => by
            obtain rfl : d0 = d := by simpa [verifierDestinations, hds] using hd
            have hw := hword bar' hbarEq r hrEq q hq
            refine ⟨.Bool, .bool (isFunArityBool fv av), hdty, val, ?_⟩
            rw [hH, hw, hret]
            cases isFunArityBool fv av
            · exact .inl ⟨rfl, rfl⟩
            · exact .inr ⟨rfl, rfl⟩))
    rw [pwE]
    exact .inl hS0
  · -- Tail call barrier cannot be `B_PRIM`
    exfalso
    have hsb_u : (P.X g).f.blocks.val[bu.val]? = some sb := by rw [h2.hbu]; exact h2.hsb
    rcases id hleft with ⟨m, fn, bargs, hterm⟩ | ⟨m, fn, bargs, hterm⟩ | ⟨fn, bargs, hterm⟩
    · obtain ⟨_, _, _, _, _, hpb, -, -, hkind⟩ := BeamcProofs.SsaSym.Ext.src_term_bif hst hsb_u hterm
      obtain ⟨bar, hb1, hbop, -⟩ := BeamcProofs.CertCheck.CallVals.pair_barrier_op hpb
      rw [hbz] at hb1; cases hb1
      rcases hkind with ⟨hopk, -⟩ | ⟨hopk, -⟩
      · have hne := (hbop.trans hopk).symm.trans hopE
        simp [certcheck_mach.path_check.B_CALL_BIF] at hne
      · have hne := (hbop.trans hopk).symm.trans hopE
        simp [certcheck_mach.path_check.B_TAIL_APPLY] at hne
    · obtain ⟨-, _, _, _, _, _, _, _, -, -, -, hpb, -⟩ :=
        BeamcProofs.SsaSym.Ext.src_term_apply hst (fun _ h => by cases h) hsb_u hterm
      obtain ⟨bar, hb1, hbop, -⟩ := BeamcProofs.CertCheck.CallVals.pair_barrier_op hpb
      rw [hbz] at hb1; cases hb1
      have hne := hbop.symm.trans hopE
      simp [certcheck_mach.path_check.B_TAIL_APPLY] at hne
    · obtain ⟨-, _, _, _, _, _, _, _, -, -, -, hpb, -⟩ :=
        BeamcProofs.SsaSym.Ext.src_term_fun hst (fun _ h => by cases h) hsb_u hterm
      obtain ⟨bar, hb1, hbop, -⟩ := BeamcProofs.CertCheck.CallVals.pair_barrier_op hpb
      rw [hbz] at hb1; cases hb1
      have hne := hbop.symm.trans hopE
      simp [certcheck_mach.path_check.B_TAIL_FUN] at hne
  · -- Raised row cannot be `B_PRIM` (`IsFunctionArity` never raises)
    exfalso
    obtain ⟨_, _, _, _, _, ins, _, _, _, -, -, hins, -, -, -, -, htk, -⟩ :=
      BeamcProofs.CertCheck.CutWalk.raisedAt_exc h2 hrais
    rcases BeamcProofs.CertCheck.CutWalk.raised_call_exc hA hss
        (hpc := hpc) (hpx := hpx) h1 h2 hrais with
      ⟨d0, m0, fn0, xs0, t0, hins0⟩ | ⟨ds0, fn0, xs0, t0, hins0, -⟩ | ⟨ds0, pa0, t0, hins0⟩
    · obtain rfl := Option.some.inj (hins0.symm.trans hins)
      rcases htk with ⟨-, _, _, -, -, tk⟩ | ⟨_, _, _, _, _, b2, _, hb2, hop2, -, -, -⟩
      · rcases tk with ⟨-, -, keyS, _, _, _, _, _, hkey, hpb, -⟩ | ⟨-, -, keyS, _, _, _, _, hkey, hpb, -⟩
        all_goals (
          obtain ⟨bar, hb1, hbop, -⟩ := BeamcProofs.CertCheck.CallVals.pair_barrier_op hpb
          rw [hbz] at hb1; cases hb1
          have h1' : op = keyS.1 := hbop
          have hcb_op : keyS.1 = certcheck_mach.path_check.B_CALL_BIF := by
            unfold certcheck_mach.path_check.barrier_key at hkey
            obtain ⟨_, -, hkey⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hkey
            obtain ⟨_, -, hkey⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hkey
            obtain ⟨_, -, hkey⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hkey
            exact (congrArg (·.1) (Option.some.inj (Result.ok_injective hkey))).symm
          have hne := h1'.symm.trans hopE
          rw [hcb_op] at hne
          simp [certcheck_mach.path_check.B_CALL_BIF] at hne)
      · rw [hbz] at hb2; cases Option.some.inj hb2
        have hne := hop2.symm.trans hopE
        simp [certcheck_mach.path_check.B_CALL_APPLY] at hne
    · obtain rfl := Option.some.inj (hins0.symm.trans hins)
      rcases htk with ⟨-, _, _, -, -, tk⟩ | ⟨_, _, _, _, _, b2, _, hb2, hop2, -, -, -⟩
      · rcases tk with ⟨-, -, keyS, _, _, _, _, _, hkey, hpb, -⟩ | ⟨-, -, keyS, _, _, _, _, hkey, hpb, -⟩
        all_goals (
          obtain ⟨bar, hb1, hbop, -⟩ := BeamcProofs.CertCheck.CallVals.pair_barrier_op hpb
          rw [hbz] at hb1; cases hb1
          have h1' : op = keyS.1 := hbop
          have hcd_op : keyS.1 = certcheck_mach.path_check.B_CALL_DIRECT := by
            unfold certcheck_mach.path_check.barrier_key at hkey
            obtain ⟨_, -, hkey⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hkey
            obtain ⟨_, -, hkey⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hkey
            obtain ⟨_, -, hkey⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hkey
            exact (congrArg (·.1) (Option.some.inj (Result.ok_injective hkey))).symm
          have hne := h1'.symm.trans hopE
          rw [hcd_op] at hne
          simp [certcheck_mach.path_check.B_CALL_DIRECT] at hne)
      · rw [hbz] at hb2; cases Option.some.inj hb2
        have hne := hop2.symm.trans hopE
        simp [certcheck_mach.path_check.B_CALL_APPLY] at hne
    · obtain rfl := Option.some.inj (hins0.symm.trans hins)
      obtain ⟨r1', -, hdesc'⟩ := B.desc
      obtain ⟨_, _, _, -, -, -, hpk', -⟩ := BeamcProofs.RouteB.E2.prim_desc_before_sound hdesc'
      rcases htk with ⟨-, _, _, -, -, tk⟩ | ⟨_, _, _, _, _, b2, _, hb2, hop2, -, -, -⟩
      · rcases tk with ⟨-, -, keyS, _, _, _, _, _, hkey, hpb, -⟩ | ⟨-, -, keyS, _, _, _, _, hkey, hpb, -⟩
        all_goals (
          obtain ⟨bar, hb1, hbop, hbimm⟩ := BeamcProofs.CertCheck.CallVals.pair_barrier_op hpb
          rw [hbz] at hb1; cases hb1
          obtain ⟨_, _, _, _, code', hins_k, -, hpk, -, -⟩ := key_prim hkey (hbop.symm.trans hopE)
          cases hins_k
          have h11 : code' = 11#u32 := prim_key_mge_code rfl hpk
          have h1' := prim_key_head hpk
          have h2' := prim_key_head hpk'
          rw [← hbimm, hii, h2', h11] at h1'
          cases h1')
      · rw [hbz] at hb2; cases Option.some.inj hb2
        have hne := hop2.symm.trans hopE
        simp [certcheck_mach.path_check.B_CALL_APPLY] at hne

end Pair

/-! ## The call on the run (`StepFacts.funArity`) -/

section Run
open BeamcProofs.RouteB.Checker.BranchHopOf (cutLabels_of)
open BeamcProofs.RouteB.Checker.CallHomes (homes_bar)
open BeamcProofs.RouteB.Checker.GcRun (entry_inline row_run)
open BeamcProofs.RouteB.Checker.RtOutMakeFun (stack_makeFun)
open BeamcProofs.RouteB.Checker.RtOutRun (bar_here held_core)
open BeamcProofs.RouteB.Checker.RtcallArm (srcPlus_snoc)
open BeamcProofs.RouteB.Checker.RtcallClause (Landed RtAt landed_next)
open BeamcProofs.RouteB.Checker.RunGuard (CodeStatic)
open BeamcProofs.RouteB.Checker.StackRun (StackR pos_quiet)
open BeamcProofs.RouteB.Checker.StayRunsOf (atrav_next macro_at)
open BeamcProofs.RouteB.Checker.StoreRun (RunHere)
open BeamcProofs.Sim.F0.AbiWitness (abiReal)

variable {P : WProg World} {row : MachEv.AbiRow} {sigs : Sigs} {R : WRun P abiReal}

/-- `ArithStep.next_common` when every state in `G` has `caught = none` (no `nc` hypothesis needed on `s`). -/
private theorem next_common_free {P : State World → Prop} {runtime : Runtime World} {code : FullSsa.Program}
    {s : State World} (nh : s.frame.handlers = []) {G : State World → Prop}
    (hG : ∀ σ, G σ → ∃ tr, BeamcProofs.SsaSym.Ext.ResVia P runtime code s tr σ ∧
      BeamcProofs.Opt.FullPassSound.eraseInternalEvents tr = [] ∧ BeamcProofs.SsaSym.Ext.ProcKeep s σ)
    (hfree : ∀ σ, G σ → σ.frame.caught = none) (ne : ∃ σ, G σ) :
    ∃ σ, G σ ∧ ∀ σ', G σ' → ∃ tr, BeamcProofs.SsaSym.Ext.ResVia P runtime code σ tr σ' ∧
      BeamcProofs.Opt.FullPassSound.eraseInternalEvents tr = [] ∧ BeamcProofs.SsaSym.Ext.ProcKeep σ σ' := by
  classical
  have ex : ∃ n σ tr, G σ ∧ BeamcProofs.CertCheck.ArithStep.ResN P runtime code n s tr σ := by
    obtain ⟨σ, g⟩ := ne
    obtain ⟨tr, r, -⟩ := hG σ g
    obtain ⟨n, h⟩ := BeamcProofs.CertCheck.ArithStep.ResN.of_via r
    exact ⟨n, σ, tr, g, h⟩
  obtain ⟨σ, tr, g, r⟩ := Nat.find_spec ex
  refine ⟨σ, g, fun σ' g' => ?_⟩
  obtain ⟨tr', r', er', pk'⟩ := hG σ' g'
  obtain ⟨-, -, -, pk⟩ := hG σ g
  obtain ⟨m, h'⟩ := BeamcProofs.CertCheck.ArithStep.ResN.of_via r'
  obtain ⟨tr2, h2, rfl⟩ := r.through h' (Nat.find_min' ex ⟨σ', tr', g', h'⟩)
  rw [BeamcProofs.Opt.FullPassSound.eraseInternalEvents_append] at er'
  exact ⟨tr2, h2, (List.append_eq_nil_iff.mp er').2, pk'.world.trans pk.world.symm, pk'.mailbox.trans pk.mailbox.symm,
    pk'.pid.trans pk.pid.symm, pk'.stack.trans pk.stack.symm, fun _ => pk'.handlers nh,
    fun x h => absurd (hfree σ' g') (by rw [h]; nofun)⟩

/-- **What an `IsFunctionArity` call (`CallRt .Prim`, `code = 2#u32`) did** (`StepFacts.funArity`):
it returned `1` or `0` in `cret`, the source steps silently across `.Prim [d0] .IsFunctionArity [u0, u1] none`
writing `.bool (isFunArityBool fv av)` to `d0`, and both sides resume at `i + 1`. -/
theorem out_funArity (R0 : Reads) (S : ProgStat P abiReal row sigs) (r : RunStat R) (x86 : P.arch = Arch.x86)
    {g : Nat} (hg : g < P.nfun) (G : MoveStat P g) (B : BifStat P g) (hmf : MfIn P.arch.csrs P.prog g (P.W g).mf)
    (frame : P.prog.frameSize g = (P.W g).mf.frame_size.val) {dep : Nat → Nat → Bool}
    {fl : Nat → Nat → beamc_core.mach.Cond → Bool} (cs : CodeStatic P.prog P.tbl dep fl) (epo : EpochOpens R)
    (pwo : RetsOpen R) (PO : RtOutPrim.PrimOk P) {f0 : Nat} (init : MachEv.Init P.arch abiReal P.prog f0 (R.T.st 0))
    (here : ∀ m, InLen R.T.len m → (R.T.st m).outcome = .running → RunHere P dep (R.T.st m))
    {c k0 i : Nat} {k k' : Nat × Nat} {ev : List (semM P abiReal).Ev} (hop : R.T.hop R.B R.E k ev k')
    (trav : R.Trav g c k0 i k) {π : Nat → Nat} (ep : EmptyPos (P.X g) (P.W g) R.Cut c π i k)
    {eC : Nat → BitVec 64} {pin : EntryPin} {σs : State World}
    (hI : BeamcProofs.CertCheck.CutWalk.Inv (P.X g) eC pin (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g) c π i σs
      (R.T.st k.1))
    {p : CPath} (hp : p ∈ P.paths g) (hx : Extends p c π i) (hl : i + 1 < p.shape.len) (hk : P.kind g p i = .rtcall)
    (arm : OnArm (P.X g) eC pin c π i p (R.T.st k.1)) {ks : List (Kont World)}
    (stack : StackR P abiReal R row ks σs (R.T.st k.1))
    (ent : EntryCsr P abiReal eC ks (R.T.st k.1)) (pend : Pend P R ks k.1)
    {ci : Usize} {y : WState} {cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms}
    (A : RtAt P g pin (R.T.st k.1) ci y cl) (hnfa : ¬ NotFunArity cl) (he : k.2 = R.E k.1)
    (next_of : ∀ land : Landed R g k k', (¬ R.Cut k' ∧ (R.T.st k'.1).frames.length = (R.T.st k.1).frames.length ∧
      ¬ R.U k'.1) ∧ EmptyPos (P.X g) (P.W g) R.Cut c (push π i (p.choice i)) (i + 1) k')
    (ra : ∃ pi ar0 w0 t ch, RunAt (P.X g) c (push π i (p.choice i)) i pi ci ar0 w0 t ∧
      t[i]? = some (y.2.2.1.step.val, ch))
    (hsafe : BeamcProofs.Top.SafeFrom (FullSsa.step P.runtime P.code) σs) :
    ∃ σs' evs, (semW P abiReal R).erase evs = (semW P abiReal R).erase ev ∧ (semW P abiReal R).SrcPlus σs evs σs' ∧
      (wholeChecked P abiReal R (StackR P abiReal R row)).Contract (wc (.resume g c (chOf p (i + 1)))) σs' k' := by
  have F := S.fn g hg
  obtain ⟨eA, eP, -, e4, e5, eF⟩ := S.shared g hg
  have fk : (R.T.st k.1).func = g := A.pos.1.trans eF
  obtain ⟨hlt, hin', -, -⟩ := macro_at r hop he
  have hm := r.mem k.1 (hin'.le (Nat.le_of_lt hlt))
  have al8 := hm.al8
  have hnc : ∀ a, (R.T.st k.1).proc.youngLo.toNat ≤ a → a + 8 ≤ ((R.T.st k.1).m.regs P.arch.heapReg).toNat →
      ∀ y, a ≤ y → y < a + 8 → (R.T.st k.1).proc.ctxAddrs y = false :=
    fun a h1 h2 y hy1 hy2 => hm.sep.2.2.2.2.2 y (Nat.le_trans h1 hy1) (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hy2 h2) hm.sep.1)
  have br := r.branch S hg trav hop hI ⟨p, hp, hx⟩
  obtain ⟨n0, r1, key, hcop, hr1, hdesc⟩ := funArity_of_not_notFunArity hnfa
  have ops : CallOp cl.op := .inl ⟨.Prim, n0, hcop, .inr trivial⟩
  -- the row
  obtain ⟨coll, next, sem⟩ : (P.tbl.row (.rt .Prim)).collects = true ∧
      (P.tbl.row (.rt .Prim)).resumes = .next ∧ (P.tbl.row (.rt .Prim)).sem = .prim := by
    obtain ⟨thunkOf, unpack, exportOf, htbl⟩ := S.tbl
    rw [htbl]
    exact ⟨rfl, rfl, rfl⟩
  have hopP : P.prog.opAt g cl.pos.val = some (.CallRt .Prim n0) := by
    simp only [MachEv.Prog.opAt, F.table.code, Option.bind_eq_bind, Option.bind_some]
    exact cl.atOp.trans (congrArg some hcop)
  have hcal : P.tbl.calleeAt P.prog g cl.pos.val = some (.rt .Prim) := by
    simp [MachEv.AbiTable.calleeAt, hopP]
  obtain ⟨j, tr, hkj, hk', hinj, hsj, hcal', sat, hev⟩ := row_run S r hg hop he br A.pos A.call hcal
    (by rintro (h | h | h) <;> cases h)
  have hk0 : k' = (k'.1, 0) := by rw [hk']
  have hereS : RunHere P dep (movePc (R.T.st k.1) cl.pos.val) := by
    have h := here j (hinj.le (Nat.le_succ j)) (by rw [hsj]; exact stack.1.1)
    rwa [hsj] at h
  have cb := CallContract.rowSat_callBack sat next hereS.extra
  have hereE : RunHere P dep (R.T.st k'.1) := here k'.1 hin' cb.running
  -- both sides at the call
  obtain ⟨pi0, ci0, ar00, w00, t0, y0, psT0, ps0, lits0, arA, arB, stA, stB, curA, curB, step0, op0, imm0, args0, H⟩ :=
    bar_here S hg hp hx hl hk hI A ra
  obtain ⟨a, n, xs, ro, σ1, tr1, b', kb, sb, ds, d0, us, u0, u1, fv, av, ha, BS, run, er1, pk, safe1,
    hsb, hins, md, pc1, hds, hus, hdty, hu0, hu1, hfv, hav, resInfo⟩ :=
    prim_query_pair R0 S hg H hcop hr1 hdesc al8 hnc
  -- the machine's call: `primIsFunctionArity`
  have hri : cl.pB.ri = (P.W g).p0.ri := ((F.table.inv ci0 H.hs).lp _ _ H.call).2.ri
  have hr1_p0 : (P.W g).p0.ri.args.val[1]? = some r1 := by rw [← hri]; exact hr1
  have C := PO g hg ci0 _ cl H.call n0 hcop 2#u32 key r1 hr1_p0 hdesc
  have hprim : P.prog.primOf (P.arch.arg (movePc (R.T.st k.1) cl.pos.val).m 1).toNat =
      some MachEv.primIsFunctionArity := by
    obtain ⟨j0, hj0, str, main⟩ := C.desc
    obtain ⟨ms, lr, hm, henv⟩ := BeamcProofs.RouteB.E2.lineRun_of_init (σ := R.T.st) (ev := R.T.ev) (K := j)
      (fun q hq => R.T.step q (hinj.le (by omega))) init (by rw [hsj]; exact stack.1.1) (by rw [hsj]; exact fk)
      (S.facts g hg).code (congrArg (fun s => s.m.pc) hsj) hj0.le str
      (fun l h => by
        rw [cl.atOp, hcop] at h
        cases h)
      (cs.run.noPoll_at_of (op := cl.op) (by simp [MachEv.Prog.opAt, (S.facts g hg).code, cl.atOp]) (by rw [hcop]; simp))
    rw [hsj] at hm henv
    have d := main ms lr (by rw [← hm]; exact henv)
    rw [← hm] at d
    exact d
  obtain ⟨htr, fv', av', hfv', hav', hret⟩ : tr = [] ∧
      ∃ fv' av', FullRepr (heapView P.arch P.prog (movePc (R.T.st k.1) cl.pos.val))
          (MachEv.ctxWord abiReal (movePc (R.T.st k.1) cl.pos.val) (.xReg 0)) fv' ∧
        FullRepr (heapView P.arch P.prog (movePc (R.T.st k.1) cl.pos.val))
          (MachEv.ctxWord abiReal (movePc (R.T.st k.1) cl.pos.val) (.xReg 1)) av' ∧
        (R.T.st k'.1).m.regs P.arch.retReg = if isFunArityBool fv' av' then 1 else 0 := by
    have h := sat
    unfold MachEv.RowSat at h
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, w₁, h, -⟩ := h
    rw [sem] at h
    unfold MachEv.RowSem.holds at h
    obtain ⟨htr, -, ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, -, fv', av', hf', ha', hr'⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩⟩ := h
    · exact absurd (hprim.symm.trans h) (by simp [MachEv.primIsFunctionArity, MachEv.primGetException])
    · exact absurd (hprim.symm.trans h) (by simp [MachEv.primIsFunctionArity, MachEv.primReRaise])
    · exact ⟨htr, fv', av', hf', ha', hr'⟩
    · exact absurd (hprim.symm.trans h) (by simp [MachEv.primIsFunctionArity, MachEv.primHasMapFields])
    · exact absurd (hprim.symm.trans h) (by simp [MachEv.primIsFunctionArity, MachEv.primMapGetElements])
    · exact absurd (hprim.symm.trans h) (by simp [MachEv.primIsFunctionArity, MachEv.primMapPutAssoc])
    · exact absurd (hprim.symm.trans h) (by simp [MachEv.primIsFunctionArity, MachEv.primMapPutExact])
    · exact absurd (hprim.symm.trans h) (by simp [MachEv.primIsFunctionArity, MachEv.primUpdateRecord])
    · exact absurd (hprim.symm.trans h) (by simp [MachEv.primIsFunctionArity, MachEv.primNifStart])
  -- `FullRepr.functional` matches machine and source operands
  have hctx_move : (movePc (R.T.st k.1) cl.pos.val).proc.ctxAddr = (R.T.st k.1).proc.ctxAddr := rfl
  have hfv_eq : fv' = fv := FullRepr.functional hfv' hfv
  have hav_eq : av' = av := FullRepr.functional hav' hav
  rw [hfv_eq, hav_eq] at hret
  -- the source's step
  have hstep_fa := step_funArity (F.edge.rows b' (List.getElem?_eq_some_iff.mp hsb).1) hsb md pc1 hins hds hus hdty
  have hchk := funArity_bool_eq hfv hav
  obtain ⟨σ', hs1, land1, pk1, val⟩ := funArity_lands (args := us) hstep_fa safe1 hu0 hu1 hchk hds
  have free1 : σ1.frame.caught = none :=
    free_funArity (F.edge.rows b' (List.getElem?_eq_some_iff.mp hsb).1) hsb md pc1 hins hds hus hdty
      (by rw [e5]; exact pos_quiet S.shared hg F.edge.rows stack.2.2.2.2.2.pos run pk)
  have freeE : σ'.frame.caught = none := by
    cases h : σ'.frame.caught with
    | none => rfl
    | some x => exact absurd (free1.symm.trans (pk1.caught x h)) (by simp)
  have hret01 : (R.T.st k'.1).m.regs P.arch.retReg = 0 ∨ (R.T.st k'.1).m.regs P.arch.retReg = 1 := by
    rw [hret]; cases isFunArityBool fv av <;> simp
  have hv : LaneRepr (heapView P.arch P.prog (R.T.st k'.1)) .Bool ((R.T.st k'.1).m.regs P.arch.retReg)
      (.bool (isFunArityBool fv av)) := by
    rw [hret]; cases isFunArityBool fv av
    · exact .inl ⟨rfl, rfl⟩
    · exact .inr ⟨rfl, rfl⟩
  -- where it lands
  have fE : (R.T.st k'.1).func = g := cb.func.trans fk
  have pE : (R.T.st k'.1).m.pc = cl.pos.val + 1 := cb.pc
  have nf : ¬ AtFail P (R.T.st k'.1) := by
    rintro ⟨-, q, l', im', K | ⟨-, -, htr⟩, hpc, ho, hr⟩
    swap
    · rw [fE] at htr
      have hq : q = cl.pos := by
        apply UScalar.eq_of_val_eq
        rw [pE] at hpc
        omega
      subst hq
      unfold mach_verify.segprod.resolver_tramp_at at htr
      obtain ⟨i6, -, htr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp htr
      dsimp only at htr
      by_cases hge6 : i6 ≥ (P.W g).mf.ops.len
      · rw [ite_eq_left hge6] at htr; cases Result.ok_injective htr
      rw [ite_eq_right hge6] at htr
      obtain ⟨_, -, htr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp htr
      obtain ⟨mo, hmo, htr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp htr
      have hmo_eq : mo = .CallRt .Prim n0 := by
        have hat' : (P.W g).mf.ops.val[cl.pos.val]? = some (.CallRt .Prim n0) := cl.atOp.trans (congrArg some hcop)
        simp only [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize, alloc.vec.Vec.getElem?_Nat_eq, hat'] at hmo
        exact (Result.ok_injective hmo).symm
      subst hmo_eq
      obtain ⟨packed, hpk, htr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp htr
      have hpk' : packed = false := (Result.ok_injective hpk).symm
      subst hpk'
      obtain ⟨_, -, htr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp htr
      obtain ⟨_, -, htr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp htr
      obtain ⟨_, -, htr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp htr
      obtain ⟨_, -, htr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp htr
      obtain ⟨mo2, -, htr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp htr
      cases mo2 <;> try (dsimp only at htr; cases Result.ok_injective htr)
      rename_i c _
      cases c <;> try (dsimp only at htr; cases Result.ok_injective htr)
      obtain ⟨_, -, htr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp htr
      obtain ⟨_, -, htr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp htr
      obtain ⟨_, -, htr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp htr
      obtain ⟨_, -, htr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp htr
      obtain ⟨mo4, -, htr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp htr
      cases mo4 <;> try (dsimp only at htr; cases Result.ok_injective htr)
      obtain ⟨_, -, htr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp htr
      obtain ⟨_, -, htr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp htr
      obtain ⟨_, -, htr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp htr
      obtain ⟨_, -, htr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp htr
      obtain ⟨_, -, htr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp htr
      rw [ite_eq_right Bool.false_ne_true] at htr
      cases Result.ok_injective htr
    rw [fE] at K
    have hq : q = cl.pos := by
      apply UScalar.eq_of_val_eq
      rw [pE] at hpc
      omega
    subst hq
    obtain ⟨im'', k'', hcmp, ⟨i1, h1, h2⟩, hexc⟩ := K.cmp
    have hres := hexc cl.pB hri (fun r n h => by rw [cl.atOp, hcop] at h; cases h)
    unfold mach_verify.segprod.call_exc_value at hres
    obtain ⟨mo, hmo, hres⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hres
    have hmo_eq : mo = .CallRt .Prim n0 := by
      obtain ⟨lt', h2'⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hmo
      have h0 := List.getElem?_eq_getElem lt'
      rw [← h2', cl.atOp] at h0
      exact (Option.some.inj h0).symm.trans hcop
    subst hmo_eq
    unfold mach_verify.segprod.rt_exc_value at hres
    have e0 : abi_names.native_thunk.NativeThunk.from_rt .Prim = ok .Prim := by
      unfold abi_names.native_thunk.NativeThunk.from_rt; rfl
    rw [e0] at hres
    simp only [bind_ok] at hres
    obtain ⟨o, ho_eq, hres⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hres
    cases o with
    | none => simp at hres
    | some rtE =>
      have hpr := (BeamcProofs.RouteB.Checker.PrimStep.prim_row_facts ho_eq).1
      simp only [hpr] at hres
      unfold mach_verify.segprod.prim_exc_value at hres
      have i1' : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U8) cl.pB.ri.args 1#usize = ok r1 :=
        BeamcProofs.RouteB.Checker.ResolverTgt.index_of (by simpa using hr1)
      rw [i1'] at hres
      simp only [bind_ok] at hres
      rw [hdesc] at hres
      simp only [bind_ok] at hres
      obtain ⟨o2, hprow, hsent⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hres
      cases o2 with
      | none => simp at hsent
      | some prow =>
        dsimp only at hsent
        have hc2 : prow.code = 2#u32 := (BeamcProofs.SsaSym.Ext.prim_row_ok hprow prow rfl).1
        have hqrow : prow.result = .Query := by
          rcases (BeamcProofs.SsaSym.Ext.prim_row_ok hprow prow rfl).2.2 with
            ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨he, _⟩ | ⟨he, _⟩ | ⟨he, _⟩ | ⟨he, _⟩ | ⟨he, _⟩ | ⟨he, _⟩ | ⟨_, h, _⟩
          · exact h
          · exact h
          · exact absurd he (by decide)
          · exact absurd he (by decide)
          · exact absurd he (by decide)
          · exact absurd he (by decide)
          · exact absurd he (by decide)
          · exact absurd he (by decide)
          · exact h
        have hnsent : mach_verify.linear.table.prim_fail_sentinel
            { code := prow.code, result := .Query, collects := prow.collects, barrier := prow.barrier,
              branch_only := prow.branch_only } = ok none := by
          unfold mach_verify.linear.table.prim_fail_sentinel; rfl
        rw [hqrow] at hsent
        simp [hnsent, bind_ok, core.option.Option.Insts.CoreCmpPartialEqOption.eq,
          BeamcCore.LowerRt.core.option.Option.Insts.CoreCmpPartialEqOption.eq, read_discriminant] at hsent
  have land : Landed R g k k' := landed_next r.B r.frames r.pc S.thunk F.table S.shared
    (cutLabels_of (S.facts g hg) F.entry) hg hop he br A hcal (by rintro (h | h | h) <;> cases h) next
    (fun j' _ h => by
      rintro ⟨cal, h1, -, h2, -⟩
      rw [h] at h1 h2
      cases Option.some.inj (hcal'.symm.trans h1)
      rw [sem] at h2
      rcases h2 with h2 | ⟨_, _, ho, hy⟩
      · cases h2
      · have ho : P.prog.opAt (R.T.st k.1).func cl.pos.val = _ := ho
        rw [fk, hopP] at ho
        cases ho
        rcases hy with e | e | e | e <;> cases e)
    (fun sp h => by rw [hcop] at h; cases h) nf
  have trav' : R.ATrav k0 (i + 1) (k'.1, 0) := by
    rw [← hk0]
    exact atrav_next S r hg hop trav ep hI hp hx hl arm he ⟨land.stub, land.func, land.prop, land.window⟩ fk cb.frames
  have named : n0 ≠ opt_verify.seg.NONE := by
    rcases (cs.run.rowRoots g cl.pos.val _ hcal (.inl coll)).1 with ⟨_, _, h, -⟩ | ⟨_, _, h, -⟩ | ⟨s', n', h, hn⟩
    · cases h.symm.trans hopP
    · cases h.symm.trans hopP
    · cases Option.some.inj (h.symm.trans hopP)
      exact fun e => hn (by rw [e]; exact BeamcProofs.CertCheck.SegprodSound.seg_none_val)
  -- the homes
  have homes : ∀ r ∈ P.arch.csrs, homeCsr P.arch P.prog (R.T.st k.1) r = eC r := by
    obtain ⟨_, _, _, -, hcr, -⟩ := BS.writes
    have fr := BeamcProofs.CertCheck.OpenTgt.framed_of_roots hcr
      (prim_query_answer G H.hs ha BS).noNone
      fun h => S.ret.fc.noSave0 g (by rw [frame, h]; rfl)
    rw [x86] at fr
    exact homes_bar x86 S.shared hg F S.ret.fc frame R0 CutStepGlue.gcGrows H ha BS.kind
      (prim_query_answer G H.hs ha BS).col fr
  have cretEq : cl.pB.ri.cret.val = P.arch.retReg := by
    rw [(F.table.inv ci0 H.hs).lp _ _ H.call |>.2.ri]
    exact S.prod.cret g
  -- common first post-row state across all paths (`funArityPrim` is in `QuietRow`, so `ResVia.det` does not apply)
  let GF : State World → Prop := fun σ =>
    ∃ tr0, BeamcProofs.RouteB.Cut.Word.ResPlus (Quiet (P.X g).f (P.X g).base (P.X g).m)
      (P.X g).runtime (P.X g).code σs tr0 σ ∧
      BeamcProofs.Opt.FullPassSound.eraseInternalEvents tr0 = [] ∧ ProcKeep σs σ ∧ σ.frame.caught = none
  have inG : ∀ {σ1a σ0 : State World} {tr0 : Trace},
      ResVia (Quiet (P.X g).f (P.X g).base (P.X g).m) (P.X g).runtime (P.X g).code σs tr0 σ1a →
      BeamcProofs.Opt.FullPassSound.eraseInternalEvents tr0 = [] → ProcKeep σs σ1a →
      Quiet (P.X g).f (P.X g).base (P.X g).m σ1a →
      BeamcProofs.Top.resumeStep (FullSsa.step (P.X g).runtime (P.X g).code) σ1a = .next [] σ0 →
      ProcKeep σ1a σ0 → σ0.frame.caught = none → GF σ0 := by
    intro σ1a σ0 tr0 run0 er0 pk0 q0 hs0 pk0' free0
    refine ⟨tr0 ++ [], BeamcProofs.RouteB.Cut.Word.ResPlus.after
      ⟨[], σ0, [], q0, hs0, .refl _, rfl⟩ run0, ?_, pk0.trans pk0', free0⟩
    rw [List.append_nil]; exact er0
  have q1 : Quiet (P.X g).f (P.X g).base (P.X g).m σ1 :=
    ⟨md, b', sb, hsb, .inl ⟨kb, .Prim ds .IsFunctionArity us none, hins, pc1, by
      unfold BeamcProofs.SsaSym.Ext.QuietRow
      exact ⟨.inr (.inr (by simp [BeamcProofs.SsaSym.Ext.funArityPrim, hds, hus])), by
        rintro ⟨_, _, _, _, h, hop⟩; cases h; rcases hop with h | h <;> cases h⟩⟩⟩
  have hret_any : ∀ fv' av',
      FullRepr (heapView P.arch P.prog (R.T.st k.1)) (xWord abiReal (R.T.st k.1) 0) fv' →
      FullRepr (heapView P.arch P.prog (R.T.st k.1)) (xWord abiReal (R.T.st k.1) 1) av' →
      (R.T.st k'.1).m.regs P.arch.retReg = if isFunArityBool fv' av' then 1 else 0 := by
    intro fv' av' hf' ha'
    rw [FullRepr.functional hf' hfv, FullRepr.functional ha' hav]
    exact hret
  obtain ⟨σs', ⟨trS', plusS', erS', pkS', freeS'⟩, common⟩ :=
    next_common_free (P := Quiet (P.X g).f (P.X g).base (P.X g).m) (runtime := (P.X g).runtime)
      (code := (P.X g).code) stack.2.2.2.2.1.1 (G := GF)
      (fun σ ⟨tr0, r0, e0, k0, _⟩ => ⟨tr0, r0.via, e0, k0⟩)
      (fun _ ⟨_, _, _, _, hf⟩ => hf)
      ⟨σ', inG run er1 pk q1 (BeamcProofs.Top.resumeStep_next hs1) pk1 freeE⟩
  -- stack and entry invariants at the return
  have stack' : StackR P abiReal R row ks σs' (R.T.st k'.1) :=
    stack_makeFun S x86 cs rfl hereS hereE hcal' next (.inr sem) sat stack pkS' freeS'
  have ent' : EntryCsr P abiReal (homeCsr P.arch P.prog (R.T.st k'.1)) ks (R.T.st k'.1) :=
    entry_inline S x86 cs (t0 := R.T.st k.1) rfl hereS hcal' next sat homes
      (fun h => by rw [coll] at h; cases h) stack.2.1 ent
  have nx : (¬ R.Cut k' ∧ (R.T.st k'.1).frames.length = (R.T.st k.1).frames.length ∧ ¬ R.U k'.1) ∧
      EmptyPos (P.X g) (P.W g) R.Cut c (push π i (p.choice i)) (i + 1) k' := next_of land
  have pend' : Pend P R ks k'.1 := by
    obtain ⟨th, un, ex, htbl⟩ := S.tbl
    exact BeamcProofs.RouteB.Checker.Pending.pend_hop (BeamcProofs.RouteB.Checker.Pending.noRestart htbl)
      r.B hop nx.1.2.1.ge pend
  -- `CutWalk.inv_step` (no `NoArithAt` needed!) + `StepArm.resume_arm`
  have run' := run
  rw [e4, e5] at run'
  have FF := S.facts g hg
  have hsrc : p.shape.src i = true :=
    BeamcProofs.RouteB.Checker.RtcallArm.src_rtcall FF S.trace F.segs hp (Nat.lt_of_succ_lt hl) hk
  have no : ∀ pi ci ar0 w0 tr, RunAt (P.X g) c (push π i (p.choice i)) i pi ci ar0 w0 tr →
      ∀ (hpc : pi.val < (P.X g).cert.cut.paths.val.length) (hs : ci.val < (P.X g).segs.val.length) y psT lits y',
      TgtAt (P.X g) pi ci ar0 w0 i y psT lits →
      BeamcProofs.RouteB.Checker.Walk.Iter (P.X g).segs.val[ci.val]
        (alloc.vec.Vec.deref (P.X g).cert.cut.paths.val[pi.val].g_arms) y y' → y'.2.2.2.2 ≠ true := by
    intro pi ci ar0 w0 tr hr hpc hs y psT lits y' ht hi hy'
    obtain ⟨ar', st', cur', ev', run0⟩ := y'
    simp only at hy'
    subst hy'
    cases (BeamcProofs.CertCheck.CallMove.barrier_of_move FF.paths hp hx hsrc hr hs ht hi (fun h => by cases h)).1
  have nt1 : ¬ AtTail (P.X g) σ1 :=
    BeamcProofs.RouteB.Checker.RtOutRun.not_atTail hsb hins pc1
  obtain ⟨-, ln⟩ := BeamcProofs.CertCheck.CallMove.left_call (σ1 := σ1) FF.paths hp hx hsrc
    fun pi ci ar0 w0 tr hr hpc hs y psT lits ar st cur ev ps' ar2 st2 cur2 ht hy fa vu hi hte fa2 => by
      have nb := BeamcProofs.CertCheck.CutWalk.nobad_of_event hr.2.2.1 ht hpc hs hi hte
      obtain ⟨-, step1, op1, imm1, args1, rfl⟩ :=
        BeamcProofs.CertCheck.CallMove.barrier_of_move FF.paths hp hx hsrc hr hs ht hi (fun _ => nb)
      exact iff_of_false nt1 (by
        intro hL
        have hb := hI pi ci ar0 w0 tr hr.1 hr.2.1 hr.2.2.1 (by have := hr.2.2.2.1; omega)
          (fun j hj => (hr.2.2.2.2 j (by omega)).trans (by unfold push; rw [ite_eq_right (by omega)]))
          y psT lits ht fa vu hy
        obtain ⟨Zn, vn, npin, coh, zin, ⟨hpx_c, -, -, -, mvi⟩, -, ⟨-, al⟩, src, -⟩ := id hb
        have faA : BeamcProofs.CertCheck.Walk.Facts ar :=
          BeamcProofs.CertCheck.Walk.facts_back' (a := (ar, st)) (b := (ar2, st2))
            (BeamcProofs.CertCheck.CutWalk.tgt_event_grow (BeamcProofs.CertCheck.CutWalk.barGrows CutStepGlue.gcGrows) hte) fa2
        have nnv := (BeamcProofs.CertCheck.NoNewValue.event_noNew R0 hr.2.1 hr.2.2.1 hr.2.2.2.1 ht hpc hs hi hte).1
        have I' := F.table.inv ci hs
        obtain ⟨ch', hn'⟩ := (BeamcProofs.RouteB.Checker.EmptyMoved.step_of_trace ht hr.2.2.1 hy).resolve_right (by
          obtain ⟨_, _, _, -, -, -, -, -, -, -, -, c1, -, -, -, hc1, -⟩ := id hb
          have := I'.lt hc1; have := I'.cap; omega)
        obtain ⟨pi0', ar00', w00', t0', ch0', ra0', hn0'⟩ := ra
        obtain ⟨eci, est⟩ := BeamcProofs.RouteB.Checker.CallResume.same_step hr ra0' hn' hn0'
        have hc' : (P.W g).C ci y.2.2.1.step.val = some cl := by rw [eci, est]; exact A.call
        have seenA : seen (P.X g) (P.W g) ci (R.T.st k.1) y = R.T.st k.1 := by
          unfold seen; rw [ite_eq_right]
          rintro ⟨c2, hc2, t2, lt⟩
          rw [hc'] at hc2; cases hc2
          obtain ⟨-, -, -, b, hb0, h⟩ := BeamcProofs.CertCheck.SegprodTrace.tail_steps I' hc' ⟨t2.1, t2.2.1⟩
          obtain ⟨a1, ha1, plain⟩ := BeamcProofs.RouteB.Checker.CallHomes.stop_plain hi
          rw [ha1] at hb0; cases hb0
          rcases h with ⟨h, -⟩ | ⟨-, h⟩ | ⟨-, h⟩
          · omega
          · rw [h] at plain; exact plain.elim
          · rw [h] at plain; exact plain.elim
        have ba := (BeamcProofs.CertCheck.CutWalk.stop_coh
          (BeamcProofs.CertCheck.Walk.frameStable_walkEnvS _ _ _ _ _ _ _ _ _) hi faA nnv coh).1
        have pfB : BeamcProofs.CertCheck.PendPin.PendFree psT psT.lits (ar, st) := by
          obtain ⟨_, _, _, -, -, -, -, ⟨pf, -⟩, -⟩ := id hb
          exact BeamcProofs.CertCheck.CallMove.pendFree_stop R0 hi coh.1 pf
        obtain ⟨_, _, arS0, psS0, wS0, -, -, -, -, hss, -, -, -⟩ := src_walk_of_accepted hr.2.1
        obtain ⟨-, a'', ha''⟩ := barrier_at hi
        obtain ⟨n'', xs'', ro'', B''⟩ := prim_query_step (F.table.inv ci hs) (F.table.noErr ci hs) hc' hcop ha'' hr1 hdesc
        obtain ⟨hopE'', hii'', hres'', nn''⟩ := iter_args hi ha'' B''.kind
        obtain ⟨ar1'', hxw'', gr''⟩ := B''.words
        have pre'' := (F.grow i pi ci ar0 w0 y psT lits hr.2.1 ht).trans (iter_grow hi (good_of_event hte)).1
        obtain ⟨hpx, x', b'', sb'', bu'', fr'', z'', σ1'', tr1'', Es'', h1'', h2'', h5'', hn'', -, -, -, at1'',
          -, -, -, -⟩ :=
          BeamcProofs.CertCheck.BifVals.pair_at R0 CutStepGlue.gcGrows hr.2.1 ht hpc hs hi hte
            (by rwa [seenA] at coh) zin mvi.1 al (srcPart_of_stop R0 ht hpc hs hi (.inr (.inr ⟨_, _, _, _, rfl⟩)) src)
            faA nnv F.call.lk F.call.lf F.call.stat F.edge.heap (by rw [eA]; exact al8) (by rw [eA]; exact hnc) hres'' nn''
            (argWord := fun j => xWord abiReal (R.T.st k.1) j)
            (fun cohE e1 _ => BeamcProofs.CertCheck.SameArgs.resolver_words S.call.xr S.call.hoff hxw''
              hres'' nn'' faA.1 (gr''.1.trans pre'') (BeamcProofs.CertCheck.LiveWalk.ovf_of_grows gr'' F.room)
              faA.2.2.2.1 cohE (e1.trans hpx_c))
            hss
        rcases h5'' with ⟨z', hstep', hl', hq'⟩ | ⟨hidx'', arm'', ts'', a''', q''', w''', hleft'', hst'', -⟩ | hrais''
        · have r' := (⟨h2''.going, h2''.blk, h2''.hbu, h2''.hsb, h2''.harm, h2''.rows.tail hstep', hl'⟩ :
            RowAt (P.X g).f (P.X g).cert.paths.val[pi.val] (P.X g).cert.cut.paths.val[pi.val] x' b'' sb'' bu'' fr'' z')
          have hleL := BeamcProofs.CertCheck.CutWalk.left_ahead hr.2.1 hss
            (srcSync_row (hpc := hpc) (hpx := hpx) (b0 := 0) h1'' r') hL
          obtain ⟨_, _, _, _, -, -, -, hbars''⟩ := BeamcProofs.CertCheck.RetWord.barrier_finish hte
          rw [hbars'', List.length_append, List.length_singleton, hq', hn''] at hleL
          omega
        · exfalso
          obtain ⟨p1'', p2'', ⟨p1''', p2'''⟩, hnb0'', ⟨res'', hbar''⟩, -⟩ :=
            barrier_epochs R0 CutStepGlue.gcGrows ht hy hss hpc hs hi hte
          have hltB'' := (List.getElem?_eq_some_iff.mp hbar'').1
          obtain ⟨-, -, logZ'', curZ''⟩ := src_sync_facts hr.2.1 hss
            (srcSync_row (hpc := hpc) (hpx := hpx) (b0 := cutBlock (P.X g) c) h1'' h2'') hnb0'' (by omega)
          have hbz'' : z''.2.1.bars.val[z''.2.1.next_bar.val]? =
              some { step := step1, op := op1, imm := imm1, args := args1, results := res'', epoch := st.epoch } := by
            rw [show z''.2.1.bars = psS0.bars from congrArg (·.1) logZ'', curZ'', hn'']; exact hbar''
          have hsb_u : (P.X g).f.blocks.val[bu''.val]? = some sb'' := by rw [h2''.hbu]; exact h2''.hsb
          rcases id hleft'' with ⟨m, fn, bargs, hterm⟩ | ⟨m, fn, bargs, hterm⟩ | ⟨fn, bargs, hterm⟩
          · obtain ⟨_, _, _, _, _, hpb, -, -, hkind⟩ := BeamcProofs.SsaSym.Ext.src_term_bif hst'' hsb_u hterm
            obtain ⟨bar, hb1, hbop, -⟩ := BeamcProofs.CertCheck.CallVals.pair_barrier_op hpb
            rw [hbz''] at hb1; cases hb1
            rcases hkind with ⟨hopk, -⟩ | ⟨hopk, -⟩
            · have hne := (hbop.trans hopk).symm.trans hopE''
              simp [certcheck_mach.path_check.B_CALL_BIF] at hne
            · have hne := (hbop.trans hopk).symm.trans hopE''
              simp [certcheck_mach.path_check.B_TAIL_APPLY] at hne
          · obtain ⟨-, _, _, _, _, _, _, _, -, -, -, hpb, -⟩ :=
              BeamcProofs.SsaSym.Ext.src_term_apply hst'' (fun _ h => by cases h) hsb_u hterm
            obtain ⟨bar, hb1, hbop, -⟩ := BeamcProofs.CertCheck.CallVals.pair_barrier_op hpb
            rw [hbz''] at hb1; cases hb1
            have hne := hbop.symm.trans hopE''
            simp [certcheck_mach.path_check.B_TAIL_APPLY] at hne
          · obtain ⟨-, _, _, _, _, _, _, _, -, -, -, hpb, -⟩ :=
              BeamcProofs.SsaSym.Ext.src_term_fun hst'' (fun _ h => by cases h) hsb_u hterm
            obtain ⟨bar, hb1, hbop, -⟩ := BeamcProofs.CertCheck.CallVals.pair_barrier_op hpb
            rw [hbz''] at hb1; cases hb1
            have hne := hbop.symm.trans hopE''
            simp [certcheck_mach.path_check.B_TAIL_FUN] at hne
        · exfalso
          obtain ⟨p1'', p2'', ⟨p1''', p2'''⟩, hnb0'', ⟨res'', hbar''⟩, -⟩ :=
            barrier_epochs R0 CutStepGlue.gcGrows ht hy hss hpc hs hi hte
          have hltB'' := (List.getElem?_eq_some_iff.mp hbar'').1
          obtain ⟨-, -, logZ'', curZ''⟩ := src_sync_facts hr.2.1 hss
            (srcSync_row (hpc := hpc) (hpx := hpx) (b0 := cutBlock (P.X g) c) h1'' h2'') hnb0'' (by omega)
          have hbz'' : z''.2.1.bars.val[z''.2.1.next_bar.val]? =
              some { step := step1, op := op1, imm := imm1, args := args1, results := res'', epoch := st.epoch } := by
            rw [show z''.2.1.bars = psS0.bars from congrArg (·.1) logZ'', curZ'', hn'']; exact hbar''
          obtain ⟨_, _, _, _, _, ins'', _, _, _, -, -, hins'', -, -, -, -, htk'', -⟩ :=
            BeamcProofs.CertCheck.CutWalk.raisedAt_exc h2'' hrais''
          rcases BeamcProofs.CertCheck.CutWalk.raised_call_exc hr.2.1 hss
              (hpc := hpc) (hpx := hpx) h1'' h2'' hrais'' with
            ⟨d0'', m0'', fn0'', xs0'', t0'', hins0''⟩ | ⟨ds0'', fn0'', xs0'', t0'', hins0'', -⟩ | ⟨ds0'', pa0'', t0'', hins0''⟩
          · obtain rfl := Option.some.inj (hins0''.symm.trans hins'')
            rcases htk'' with ⟨-, _, _, -, -, tk''⟩ | ⟨_, _, _, _, _, b2'', _, hb2'', hop2'', -, -, -⟩
            · rcases tk'' with ⟨-, -, keyS'', _, _, _, _, _, hkey'', hpb'', -⟩ | ⟨-, -, keyS'', _, _, _, _, hkey'', hpb'', -⟩
              all_goals (
                obtain ⟨bar, hb1, hbop, -⟩ := BeamcProofs.CertCheck.CallVals.pair_barrier_op hpb''
                rw [hbz''] at hb1; cases hb1
                have hcb_op : keyS''.1 = certcheck_mach.path_check.B_CALL_BIF := by
                  unfold certcheck_mach.path_check.barrier_key at hkey''
                  obtain ⟨_, -, hkey''⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hkey''
                  obtain ⟨_, -, hkey''⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hkey''
                  obtain ⟨_, -, hkey''⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hkey''
                  exact (congrArg (·.1) (Option.some.inj (Result.ok_injective hkey''))).symm
                have hne := hbop.symm.trans hopE''
                rw [hcb_op] at hne
                simp [certcheck_mach.path_check.B_CALL_BIF] at hne)
            · rw [hbz''] at hb2''; cases Option.some.inj hb2''
              have hne := hop2''.symm.trans hopE''
              simp [certcheck_mach.path_check.B_CALL_APPLY] at hne
          · obtain rfl := Option.some.inj (hins0''.symm.trans hins'')
            rcases htk'' with ⟨-, _, _, -, -, tk''⟩ | ⟨_, _, _, _, _, b2'', _, hb2'', hop2'', -, -, -⟩
            · rcases tk'' with ⟨-, -, keyS'', _, _, _, _, _, hkey'', hpb'', -⟩ | ⟨-, -, keyS'', _, _, _, _, hkey'', hpb'', -⟩
              all_goals (
                obtain ⟨bar, hb1, hbop, -⟩ := BeamcProofs.CertCheck.CallVals.pair_barrier_op hpb''
                rw [hbz''] at hb1; cases hb1
                have hcd_op : keyS''.1 = certcheck_mach.path_check.B_CALL_DIRECT := by
                  unfold certcheck_mach.path_check.barrier_key at hkey''
                  obtain ⟨_, -, hkey''⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hkey''
                  obtain ⟨_, -, hkey''⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hkey''
                  obtain ⟨_, -, hkey''⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hkey''
                  exact (congrArg (·.1) (Option.some.inj (Result.ok_injective hkey''))).symm
                have hne := hbop.symm.trans hopE''
                rw [hcd_op] at hne
                simp [certcheck_mach.path_check.B_CALL_DIRECT] at hne)
            · rw [hbz''] at hb2''; cases Option.some.inj hb2''
              have hne := hop2''.symm.trans hopE''
              simp [certcheck_mach.path_check.B_CALL_APPLY] at hne
          · obtain rfl := Option.some.inj (hins0''.symm.trans hins'')
            obtain ⟨_, _, _, -, -, -, hpk', -⟩ := BeamcProofs.RouteB.E2.prim_desc_before_sound hdesc
            rcases htk'' with ⟨-, _, _, -, -, tk''⟩ | ⟨_, _, _, _, _, b2'', _, hb2'', hop2'', -, -, -⟩
            · rcases tk'' with ⟨-, -, keyS'', _, _, _, _, _, hkey'', hpb'', -⟩ | ⟨-, -, keyS'', _, _, _, _, hkey'', hpb'', -⟩
              all_goals (
                obtain ⟨bar, hb1, hbop, hbimm⟩ := BeamcProofs.CertCheck.CallVals.pair_barrier_op hpb''
                rw [hbz''] at hb1; cases hb1
                obtain ⟨_, _, _, _, code', hins_k, -, hpk, -, -⟩ := key_prim hkey'' (hbop.symm.trans hopE'')
                cases hins_k
                have h11 : code' = 11#u32 := prim_key_mge_code rfl hpk
                have h1' := prim_key_head hpk
                have h2' := prim_key_head hpk'
                rw [← hbimm, hii'', h2', h11] at h1'
                cases h1')
            · rw [hbz''] at hb2''; cases Option.some.inj hb2''
              have hne := hop2''.symm.trans hopE''
              simp [certcheck_mach.path_check.B_CALL_APPLY] at hne)
  have hI' : BeamcProofs.CertCheck.CutWalk.Inv (P.X g) (homeCsr P.arch P.prog (R.T.st k'.1)) pin
      (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g) c (push π i (p.choice i)) (i + 1) σs' (R.T.st k'.1) := by
    refine BeamcProofs.CertCheck.CutWalk.inv_step (inv_congr hI fun j hj => by unfold push; rw [ite_eq_right (by omega)])
      CutStepGlue.gcGrows (BeamcProofs.CertCheck.PendFreeIter.pendFree_iter (P.X g))
      (fun pi ci ar0 w0 tr hr hpc hs y psT lits y' ht hi _ hy' =>
        absurd hy' (no pi ci ar0 w0 tr hr hpc hs y psT lits y' ht hi))
      (fun pi ci ar0 w0 tr hr hpc hs y psT lits y' ht hi hy' =>
        absurd hy' (no pi ci ar0 w0 tr hr hpc hs y psT lits y' ht hi))
      (r.opens trav' c (push π i (p.choice i))) ?_
    intro pi ci ar0 w0 tr hr hpc hs y psT lits ar st cur ev ps' ar2 st2 cur2 ht hb hi hte fa2 sm
    have nb := BeamcProofs.CertCheck.CutWalk.nobad_of_event hr.2.2.1 ht hpc hs hi hte
    obtain ⟨-, step1, op1, imm1, args1, rfl⟩ :=
      BeamcProofs.CertCheck.CallMove.barrier_of_move FF.paths hp hx hsrc hr hs ht hi (fun _ => nb)
    have hy := BeamcProofs.RouteB.Checker.Walk.iter_running hi
    have I' := F.table.inv ci hs
    obtain ⟨ch', hn'⟩ := (BeamcProofs.RouteB.Checker.EmptyMoved.step_of_trace ht hr.2.2.1 hy).resolve_right (by
      obtain ⟨_, _, _, -, -, -, -, -, -, -, -, c1, -, -, -, hc1, -⟩ := id hb
      have := I'.lt hc1; have := I'.cap; omega)
    obtain ⟨pi0', ar00', w00', t0', ch0', ra0', hn0'⟩ := ra
    obtain ⟨eci, est⟩ := BeamcProofs.RouteB.Checker.CallResume.same_step hr ra0' hn' hn0'
    have hc' : (P.W g).C ci y.2.2.1.step.val = some cl := by rw [eci, est]; exact A.call
    have faA : BeamcProofs.CertCheck.Walk.Facts ar :=
      BeamcProofs.CertCheck.Walk.facts_back' (a := (ar, st)) (b := (ar2, st2))
        (BeamcProofs.CertCheck.CutWalk.tgt_event_grow (BeamcProofs.CertCheck.CutWalk.barGrows CutStepGlue.gcGrows) hte) fa2
    have nnv := (BeamcProofs.CertCheck.NoNewValue.event_noNew R0 hr.2.1 hr.2.2.1 hr.2.2.2.1 ht hpc hs hi hte).1
    have seenA : seen (P.X g) (P.W g) ci (R.T.st k.1) y = R.T.st k.1 := by
      unfold seen; rw [ite_eq_right]
      rintro ⟨c2, hc2, t2, lt⟩
      rw [hc'] at hc2; cases hc2
      obtain ⟨-, -, -, b, hb0, h⟩ := BeamcProofs.CertCheck.SegprodTrace.tail_steps I' hc' ⟨t2.1, t2.2.1⟩
      obtain ⟨a1, ha1, plain⟩ := BeamcProofs.RouteB.Checker.CallHomes.stop_plain hi
      rw [ha1] at hb0; cases hb0
      rcases h with ⟨h, -⟩ | ⟨-, h⟩ | ⟨-, h⟩
      · omega
      · rw [h] at plain; exact plain.elim
      · rw [h] at plain; exact plain.elim
    obtain ⟨a', n', xs', ro', _, _, _, _, _, _, _, _, _, _, _, _, ha', BS', _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, resInfo'⟩ :=
      prim_query_core R0 S hg hr.2.1 ht hpc hs hi hte hb seenA faA nnv hc' hcop hr1 hdesc al8 hnc
    have hresOk := resInfo' tr hr.2.2.1 fa2.2.2.1
    have H' : BarHere P g c k0 π i p eC pin σs (R.T.st k.1) pi ci ar0 w0 tr y psT ps' lits ar ar2 st st2 cur cur2
        step1 op1 imm1 args1 cl :=
      ⟨hr, ⟨hr.1, hr.2.1, hr.2.2.1, by have := hr.2.2.2.1; omega,
          fun j hj => (hr.2.2.2.2 j (by omega)).trans (by unfold push; rw [ite_eq_right (by omega)])⟩,
        hpc, hs, ht, hb, hi, hte, faA, nnv, fa2,
        (BeamcProofs.CertCheck.NoNewValue.event_noNew R0 hr.2.1 hr.2.2.1 hr.2.2.2.1 ht hpc hs hi hte).2,
        ⟨ch', hn'⟩, hc'⟩
    have heldW : ∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar → ∀ q ∈ bar.results.val,
        ∃ x, BeamcProofs.RouteB.Checker.MachInv.RegHolds st2 x q.val := by
      intro bar hbT q hq
      obtain ⟨_, _, _, coh, -⟩ := id hb
      have ba := (BeamcProofs.CertCheck.CutWalk.stop_coh
        (BeamcProofs.CertCheck.Walk.frameStable_walkEnvS _ _ _ _ _ _ _ _ _) hi faA nnv coh).1
      obtain ⟨estp, -⟩ := BeamcProofs.RouteB.Checker.BarTgtRun.barrier_at hi
      have hstp : ((P.X g).segs.val[ci.val]'hs).steps.val[step1.val]? = some a' := by
        simp only [estp]; exact ha'
      exact BeamcProofs.CertCheck.RetWord.result_held hs hpc ht hi hte fa2 ba
        (fun stp h w hw a0 wd hmem => by
          rw [← Option.some.inj (hstp.symm.trans h)] at hw
          by_contra hne
          obtain ⟨p0, hp0, loc⟩ := prim_query_onlyPlaces (ar := ar) BS' w hw hne
          cases hp0
          obtain ⟨q0, hq0, -⟩ := loc
          cases hq0.symm.trans hmem) hbT hq
    obtain ⟨⟨T', RR', HH', pw1', pw2', pw3'⟩, seenB'⟩ := prim_query_tgt R0 S r x86 hg G B hmf frame epo pwo H' hcop
      named ha' BS' (Nat.le_of_lt hlt) hin' trav' coll cb hret01 cretEq
      (fun bar hbT q hq => heldW bar hbT q (by rw [hq]; exact List.mem_singleton_self _))
      hresOk.1 hresOk.2 (BeamcProofs.RouteB.Checker.BarTgtRun.barStackOk_rt S cs hereS fk hopP)
    have P' := BeamcProofs.CertCheck.CallMove.callPrem_of R0 CutStepGlue.gcGrows hr.2.1 hr.2.2.1 hr.2.2.2.1 ht hpc hs
      hb hi hte fa2 T'
    refine BeamcProofs.CertCheck.CutWalk.invBody_event CutStepGlue.gcGrows CutStepGlue.gcGrows.2 hr.2.1 ht hpc hs hb
      hi hte fa2 (fun _ h => by cases h) (fun _ _ _ h => by cases h) FF.link FF.lits
      BeamcProofs.CertCheck.BootShape.termLane sm
      (fun _ _ _ h => by cases h) (fun _ => P'.op) (fun _ => P'.mv) (fun _ h => by cases h) ?_
    intro s' o' i' a0' e
    simp only [certcheck_mach.Ev.Barrier.injEq] at e
    obtain ⟨rfl, rfl, rfl, rfl⟩ := e
    refine ⟨P'.sia, P'.nnv, P'.nnv2, P'.tgt, ?_⟩
    intro Zn vn npin fz mv coh zin mvi al pp src
    have ba := (BeamcProofs.CertCheck.CutWalk.stop_coh
      (BeamcProofs.CertCheck.Walk.frameStable_walkEnvS _ _ _ _ _ _ _ _ _) hi faA nnv coh).1
    have pfB : BeamcProofs.CertCheck.PendPin.PendFree psT psT.lits (ar, st) := by
      obtain ⟨_, _, _, -, -, -, -, ⟨pf, -⟩, -⟩ := id hb
      exact BeamcProofs.CertCheck.CallMove.pendFree_stop R0 hi coh.1 pf
    have hpx_c : pin.ctx = (R.T.st k.1).proc.ctxAddr := by
      obtain ⟨_, _, _, -, -, ⟨h, -⟩, -⟩ := id hb
      exact h
    exact .inl (prim_query_srcPart (mv := mv) R0 S hg hr.2.1 hr.2.2.1 hr.2.2.2.1 ht hpc hs hi hte coh zin mvi al hpx_c src seenA
      faA fa2 nnv hc' hcop hr1 hdesc al8 hnc pfB ba pw1' pw2' pw3' stack.2.2.2.2.2.pos
      (fun bar hbT r hrEq q hq => by
        obtain ⟨estp, -⟩ := BeamcProofs.RouteB.Checker.BarTgtRun.barrier_at hi
        exact BeamcProofs.CertCheck.CallRet.call_held R0 CutStepGlue.gcGrows hr.2.2.1 ht hpc hs (F.fwd ci hs)
          hi hte fa2 ba pfB (cret := UScalar.cast .U32 cl.pB.ri.cret) (fun stp h => by
            rw [estp] at h
            cases Option.some.inj (ha'.symm.trans h)
            obtain ⟨_, _, -, hcc, -, -⟩ := BS'.writes
            intro w hw hne
            obtain ⟨r0, hr0, hl0⟩ := callClobbers_onlyRets hcc w hw hne
            have hr0' : r0 = UScalar.cast .U32 cl.pB.ri.cret := by
              simpa [Std.Array.make, Array.to_slice] using hr0
            exact ⟨r0, by simp [hr0'], hl0⟩)
          (hret := by
            rw [pw3', seenB']
            change (R.T.st k'.1).m.regs (UScalar.cast .U32 cl.pB.ri.cret).val = (R.T.st k'.1).m.regs P.arch.retReg
            rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by
              have h := cl.pB.ri.cret.hBounds
              change cl.pB.ri.cret.val < 2 ^ 32
              exact Nat.lt_trans h (by decide)), cretEq])
          hbT
          (BeamcProofs.CertCheck.NoFresh.noFresh_of_accepted_notMap R0 CutStepGlue.gcGrows hr.2.2.1 hr.2.1 ht hpc hs
            (F.fwd ci hs) hi hte fa2 (by
              rintro ⟨_, h11⟩
              obtain ⟨_, hii', -, -⟩ := BeamcProofs.RouteB.Checker.GuardPreRun.iter_args hi ha' BS'.kind
              obtain ⟨_, _, _, -, -, -, hpk', -⟩ := BeamcProofs.RouteB.E2.prim_desc_before_sound hdesc
              have h1' := prim_key_head hpk'
              rw [← hii', h11] at h1'
              cases h1'))
          r hrEq q hq)
      hret_any
      (fun run0 er0 pk0 q0 hs0 pk0' free0 => common _ (inG run0 er0 pk0 q0 hs0 pk0' free0))
      (fun bar hbT q hq => heldW bar hbT q (by rw [hq]; exact List.mem_singleton_self _)))
  have hplus : (semW P abiReal R).SrcPlus σs trS' σs' := by
    obtain ⟨e, s1, es, _, h1, r, rfl⟩ := plusS'
    rw [e4, e5] at h1 r
    exact ⟨s1, e, es, h1, BeamcProofs.RouteB.Checker.RetArm.srcSteps_of r, rfl⟩
  refine ⟨σs', trS', by show BeamcProofs.Opt.FullPassSound.eraseInternalEvents trS' = BeamcProofs.Opt.FullPassSound.eraseInternalEvents ev; rw [erS', hev, htr]; rfl, hplus,
    StepArm.resume_arm hg hp hx hk trav hop nx hI' ⟨stack', ent', pend'⟩ (ln nt1)
      (CutWhole.safeFrom_of_srcPlus hsafe hplus)⟩

end Run

end BeamcProofs.RouteB.Checker.RtOutFunArity
