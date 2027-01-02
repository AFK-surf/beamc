import BeamcProofs.RouteB.Checker.BarTgtRun
import BeamcProofs.RouteB.Checker.PrimStep
import BeamcProofs.RouteB.Checker.RtOutExc
import BeamcProofs.RouteB.Checker.RtOutFunArity
import BeamcProofs.RouteB.Checker.RtOutPrim
import BeamcProofs.RouteB.Checker.RtOutRun

/-!
# `NifStart` (`code = 49#u32`, `nargs = 3`, `PrimResult::Query`) in `RouteB/Checker`

At a `CallRt .Prim` step whose descriptor names `NifStart` (`¬ NotNifStart cl`), the machine reads three term
arguments from `x0`/`x1`/`x2` (`nargs = 3`), returns `0` in `cret` under `ROW-APPLY-NIF` (`nifLoadedAt = false`),
and the source evaluates `execNifStart` (the `nifLoadedAt = false` branch), binding `.bool false` to its single
`.Bool` destination and advancing silently to `pc + 1`.

Unlike `IsFunctionArity`, `NifStart` has no inline path (`W_FUN_ARITY` / `funArityPrim`).

This module provides:
* `nifStart_of_not_notNifStart`: unpacks `¬ NotNifStart cl`;
* `prim_nif_answer` / `prim_nif_onlyPlaces` / `prim_nif_tgt`: `BarAnswer`, `OnlyPlaces`, and `barTgt_at_ty` at `ty := .Bool`;
* `step_nifStart` / `nifStart_lands` / `free_nifStart`: source-side step and `caught = none`;
* `prim_nif_core` / `prim_nif_pair`: pairing both sides at the `NifStart` barrier;
* `out_nifStart`: `StepFacts.nifStart`.
-/

namespace BeamcProofs.RouteB.Checker.RtOutNifStart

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
open BeamcProofs.RouteB.Checker.CallResume (NotNifStart seen_back)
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
open BeamcProofs.RouteB.Checker.RtOutFunArity (bool_not_theNonValue callBack_row_bool)
open BeamcProofs.RouteB.Checker.RtOutRun (cast64_inj)
open BeamcProofs.RouteB.Checker.WalkStateAt (iter_grow good_of_event)
open BeamcProofs.RouteB.Checker.WholeStep
open BeamcProofs.RouteB.Checker.Walk (WState)
open BeamcProofs.Sim.F0.AbiWitness (abiReal)
open BeamcProofs.Sim.F0.CertBridge (MfIn)
open BeamcProofs.Sim.MachEv (Arch heapView xWord)
open BeamcProofs.Ssa (deref_val)
open BeamcProofs.SsaSym (Sigs)
open BeamcProofs.SsaSym.Ext (AtBarrier ProcKeep Quiet ResVia RowsAt step_at safeFrom_next)
open BeamcProofs.SsaSym.W (Reads WArena)
open BeamcProofs.Top (InLen)
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim

variable {World : Type}

/-! ## Pure helpers -/

/-- `¬ NotNifStart cl` unpacks to a `CallRt .Prim` call whose descriptor names `code = 49#u32`. -/
theorem nifStart_of_not_notNifStart {mf : BeamcCore.Mach.mach.PhysMachFunction} {sigs : Slice (U32 × U32)}
    {atoms : Slice String} {cl : Call mf sigs atoms} (h : ¬ NotNifStart cl) :
    ∃ n0 r1 key, cl.op = .CallRt .Prim n0 ∧ cl.pB.ri.args.val[1]? = some r1 ∧
      mach_verify.segprod.prim_desc_before mf cl.pos r1 = ok (some (49#u32, key)) := by
  by_contra hno
  exact h fun n0 r1 key h1 h2 h3 => hno ⟨n0, r1, key, h1, h2, h3⟩

/-! ## Target's barrier answer and `BarTgt` at `ty := .Bool` -/

section Tgt
variable {P : WProg World} {mabi : MachEv.Abi} {row : MachEv.AbiRow} {sigs : Sigs} {R : WRun P mabi}
  {g c k0 i : Nat} {k : Nat × Nat} {π : Nat → Nat} {p : CPath} {eC : Nat → BitVec 64} {pin : EntryPin}
  {σs : State World} {pi ci : Usize} {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : U64}
  {t : List (Nat × Nat)} {y : WState} {psT ps' : certcheck_mach.path_check.P} {lits : certcheck_word.Lits}
  {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena} {st st2 : certcheck_mach.MState} {cur cur2 : certcheck_mach.Cursor}
  {step op : U32} {imm : alloc.vec.Vec U64} {args : alloc.vec.Vec U32}
  {cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms}

/-- A `NifStart` barrier step as `barTgt_at_ty` reads it. -/
theorem prim_nif_answer (G : MoveStat P g) (hs : ci.val < (P.X g).segs.val.length) {j : Nat} {a : SymStep}
    (ha : ((P.X g).segs.val[ci.val]'hs).steps.val[j]? = some a) {n : U32} {immB : alloc.vec.Vec U64}
    {xs : alloc.vec.Vec U32} {ro : alloc.vec.Vec opt_verify.seg.Loc}
    (B : PrimNifQueryStep (P.W g) cl a n immB xs ro) : BarAnswer P g cl a 7#u32 immB xs ro := by
  obtain ⟨ar1, ar2, -, hcc, hcr, gA⟩ := B.writes
  have noNone : opt_verify.seg.Loc.Reg opt_verify.seg.NONE ∉ ro.val := by
    have h := BeamcProofs.CertCheck.SegprodGcInline.roots_ok_noNone
      (BeamcProofs.CertCheck.GcTgtWalk.step_tree_roots
        (BeamcProofs.CertCheck.SegCheckSound.check_segment_steps (G.chk ci hs) _ a ha).2 B.kind)
    rwa [deref_val] at h
  have noBsm : 7#u32 ≠ certcheck_mach.path_check.B_PRIM ∨
      immB.val[0]? ≠ some (UScalar.cast .U64 BeamcCore.CertCheck.ssa.PRIM_BS_START_MATCH) := by
    right
    obtain ⟨_, _, hdesc⟩ := B.desc
    obtain ⟨_, _, _, -, -, -, hpk, -⟩ := BeamcProofs.RouteB.E2.prim_desc_before_sound hdesc
    rw [prim_key_head hpk]
    intro heq; simp only [Option.some.injEq] at heq
    have := congrArg UScalar.val heq
    simp [BeamcCore.CertCheck.ssa.PRIM_BS_START_MATCH] at this
  exact ⟨B.kind, collects_prim, noBsm,
    ⟨cl.pB, _, a.writes, ar1, ar2, rfl, hcc, fun _ h => h⟩,
    ⟨cl.pB, ar2, cl.arA, hcr, gA⟩, noNone⟩

/-- The only place a `NifStart` barrier step writes a value is `cret`. -/
theorem prim_nif_onlyPlaces {a : SymStep} {n : U32} {immB : alloc.vec.Vec U64}
    {xs : alloc.vec.Vec U32} {ro : alloc.vec.Vec opt_verify.seg.Loc}
    (B : PrimNifQueryStep (P.W g) cl a n immB xs ro) :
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

/-- **The target's half at the return of a `NifStart` call** (`CallTgt`), using `barTgt_at_ty` at `ty := .Bool`. -/
theorem prim_nif_tgt (R0 : Reads) (S : ProgStat P mabi row sigs) (r : RunStat R) (x86 : P.arch = Arch.x86)
    (hg : g < P.nfun) (G : MoveStat P g) (BF : BifStat P g) (hmf : MfIn P.arch.csrs P.prog g (P.W g).mf)
    (frame : P.prog.frameSize g = (P.W g).mf.frame_size.val) (epo : EpochOpens R) (pwo : RetsOpen R)
    (H : BarHere P g c k0 π i p eC pin σs (R.T.st k.1) pi ci ar0 w0 t y psT ps' lits ar ar2 st st2 cur cur2 step op imm
      args cl) {n0 : U32} (hcop : cl.op = .CallRt .Prim n0) (named : n0 ≠ opt_verify.seg.NONE) {a : SymStep}
    (ha : ((P.X g).segs.val[ci.val]'H.hs).steps.val[y.2.2.1.step.val]? = some a) {n : U32}
    {immB : alloc.vec.Vec U64} {xs : alloc.vec.Vec U32} {ro : alloc.vec.Vec opt_verify.seg.Loc}
    (B : PrimNifQueryStep (P.W g) cl a n immB xs ro) {kr : Nat} (hk : k.1 ≤ kr) (hin : InLen R.T.len kr)
    (trav : R.ATrav k0 (i + 1) (kr, 0)) {rowC : MachEv.AbiRow} (coll : rowC.collects = true)
    (cb : CallContract.CallBack P.arch mabi P.prog rowC (movePc (R.T.st k.1) cl.pos.val) (R.T.st kr))
    (hret : (R.T.st kr).m.regs P.arch.retReg = 0)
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
  have BA := prim_nif_answer G H.hs ha B
  have onlyR := prim_nif_onlyPlaces (ar := ar) B
  have ops : CallOp cl.op := .inl ⟨.Prim, n0, hcop, .inr trivial⟩
  obtain ⟨pc, seenB⟩ := back_at S hg frame H ops (.inr ⟨_, hcop⟩) ha BA cb
  refine ⟨barTgt_at_ty R0 CutStepGlue.gcGrows S r x86 hg G BF hmf frame epo pwo H (.inr ⟨_, hcop⟩) named ha BA hk hin
    trav pc cb (cb.rootsMove coll) (by rw [seenB]) rfl rfl (ty := .Bool) onlyR
    (by rintro _ rfl; rfl)
    (by
      rintro _ rfl
      rw [cretEq]
      exact .inr (.inr ⟨false, hret, nmd, fun bar hb q hq u hu _ => resTy bar hb q hq u hu⟩))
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

/-! ## Source-side `NifStart` step (`nifLoadedAt = false`) -/

section Source
variable {X : CutCtx World} {b k : Nat} {sb : BeamcCore.Opt.ssa.SsaBlock} {σ : State World}
  {ds args : alloc.vec.Vec BeamcCore.Opt.ssa.ValId} {d u0 u1 u2 : BeamcCore.Opt.ssa.ValId}

/-- The source's code at a `NifStart` query row (`args = [u0, u1, u2]`, `dsts = [d]`, `d : .Bool`). -/
theorem step_nifStart (rows : RowsAt X.names X.code X.m X.f X.base X.entry X.link b)
    (hb : X.f.blocks.val[b]? = some sb) (md : σ.currentModule = X.m)
    (pc : σ.frame.point.pc = blockPc X.f X.base b + k)
    (hk : sb.instrs.val[k]? = some (.Prim ds .NifStart args none))
    (hd : ds.val = [d]) (hpa : args.val = [u0, u1, u2])
    (hdt : X.f.val_types.val[d.val]? = some .Bool) :
    FullSsa.step X.runtime X.code σ = FullSsa.exec X.runtime X.code σ
      (.ext (.nifStart (operand X.entry u0) (operand X.entry u1) (operand X.entry u2)
        (((BeamcProofs.Opt.Extracted.CoreToFullSsa.nifArgs X.f ds.val).getD X.entry).map (operand X.entry))
        [slot X.entry d] false)) := by
  obtain ⟨blk, rws, hb', hbe, hcode⟩ := rows
  obtain rfl : sb = blk := Option.some.inj (hb.symm.trans hb')
  obtain ⟨-, fwd, -⟩ := BeamcProofs.Opt.Extracted.CoreToFullSsa.blockExt_rows hbe
  obtain ⟨rw', hrw, lowered⟩ := fwd k _ hk
  have hbr : BeamcProofs.Opt.Extracted.CoreToFullSsa.boolRep X.f ds.val = some false := by
    simp [BeamcProofs.Opt.Extracted.CoreToFullSsa.boolRep, hd, hdt]
  have hl := BeamcProofs.Opt.Extracted.CoreToFullSsa.instrExt_nifStart_query
    (names := X.names) (f := X.f) (base := X.base) (entry := X.entry) (link := X.link)
    (resume := BeamcProofs.Opt.Extracted.CoreToFullSsa.resumeAt X.f X.base X.entry sb k)
    hpa hbr
  rw [hl, Option.some.injEq] at lowered
  subst lowered
  have hslot : ds.val.map (slot X.entry) = [slot X.entry d] := by simp [hd]
  rw [hslot] at hrw
  exact step_at (by rw [md, pc]; exact hcode k _ hrw)

/-- Executing a `NifStart` row when `nifLoadedAt = false` steps silently, writing `.bool false` into `d`. -/
theorem nifStart_lands {mv fv av : FullVal}
    (hs : FullSsa.step X.runtime X.code σ = FullSsa.exec X.runtime X.code σ
      (.ext (.nifStart (operand X.entry u0) (operand X.entry u1) (operand X.entry u2)
        (((BeamcProofs.Opt.Extracted.CoreToFullSsa.nifArgs X.f ds.val).getD X.entry).map (operand X.entry))
        [slot X.entry d] false)))
    (safe : BeamcProofs.Top.SafeFrom (FullSsa.step X.runtime X.code) σ)
    (hu0 : σ.frame.regs (slot X.entry u0) = some mv)
    (hu1 : σ.frame.regs (slot X.entry u1) = some fv)
    (hu2 : σ.frame.regs (slot X.entry u2) = some av)
    (hun : nifLoadedAt X.runtime σ.process.world mv fv av = false)
    (hd : ds.val = [d]) :
    ∃ σ', FullSsa.step X.runtime X.code σ = .next [] σ' ∧
      SrcRet X.runtime X.code X.entry (.Prim ds .NifStart args none) σ σ' ∧
      ProcKeep σ σ' ∧ σ'.frame.regs (slot X.entry d) = some (.bool false) := by
  have ex : FullSsa.exec X.runtime X.code σ
      (.ext (.nifStart (operand X.entry u0) (operand X.entry u1) (operand X.entry u2)
        (((BeamcProofs.Opt.Extracted.CoreToFullSsa.nifArgs X.f ds.val).getD X.entry).map (operand X.entry))
        [slot X.entry d] false)) =
      .next [] (σ.advance.withRegs (σ.frame.regs.write (slot X.entry d) (.bool false))) := by
    simp [FullSsa.exec, FullSsa.execExt, FullSsa.execNifStart, operand, FullSsa.Operand.read,
      hu0, hu1, hu2, hun, FullSsa.nifFalse, FullSsa.bindResults]
  have hs' := hs.trans ex
  refine ⟨_, hs', ⟨rfl, rfl, fun h => ?_, fun d' hd' => ?_,
    safeFrom_next safe (BeamcProofs.Top.resumeStep_next hs'), (by intros; simp), (by intros; simp)⟩,
    ⟨rfl, rfl, rfl, rfl, id, fun _ => id⟩, ?_⟩
  · simp [verifierDestinations, hd] at h
  · obtain rfl : d = d' := by simpa [verifierDestinations, hd] using hd'
    exact ⟨_, rfl⟩
  · simp [State.withRegs, RegFile.write]

/-- At a `NifStart` query row the frame holds no exception. -/
theorem free_nifStart (rows : RowsAt X.names X.code X.m X.f X.base X.entry X.link b)
    (hb : X.f.blocks.val[b]? = some sb) (md : σ.currentModule = X.m)
    (pc : σ.frame.point.pc = blockPc X.f X.base b + k)
    (hk : sb.instrs.val[k]? = some (.Prim ds .NifStart args none))
    (hd : ds.val = [d]) (hpa : args.val = [u0, u1, u2])
    (hdt : X.f.val_types.val[d.val]? = some .Bool)
    (pos : BeamcProofs.CertCheck.CaughtPos.CaughtPos X.code σ) : σ.frame.caught = none := by
  obtain ⟨row, r, h1, h2⟩ := BeamcProofs.CertCheck.CaughtPos.row_at rows hb hk
  have at_ : (X.code.blocks σ.currentModule)[σ.frame.point.pc]? = some row := by rw [md, pc]; exact h1
  have hbr : BeamcProofs.Opt.Extracted.CoreToFullSsa.boolRep X.f ds.val = some false := by
    simp [BeamcProofs.Opt.Extracted.CoreToFullSsa.boolRep, hd, hdt]
  have hl := BeamcProofs.Opt.Extracted.CoreToFullSsa.instrExt_nifStart_query
    (names := X.names) (f := X.f) (base := X.base) (entry := X.entry) (link := X.link) (resume := r) hpa hbr
  rw [hl, Option.some.injEq] at h2
  subst h2
  exact pos.none_at_row at_ (by nofun) (by intro _ _ h; cases h) (by intro _ h; cases h)

/-! ## Extracting types from `barrier_prim_types_ok` for `NifStart` -/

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
  obtain ⟨hlt', hget⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hvt
  have hvt' : vt = .Bool := by
    unfold ssa.ValType.Insts.CoreCmpPartialEqValType.eq at heq
    cases vt <;> first | rfl | (
      simp [read_discriminant, BeamcCore.Opt.ssa.ValType.read_discriminant] at heq)
  rw [show f.val_types.val[v.val]? = some f.val_types.val[i.val] by
    rw [← hi']; exact List.getElem?_eq_getElem hlt', ← hget, hvt']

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

private theorem nif_start_bool_of_srcTail {ar1 ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {f : BeamcCore.Opt.ssa.SsaFunction} {px : BeamcCore.Opt.certfmt.PathExt}
    {ps ps' : certcheck_mach.path_check.P} {args : alloc.vec.Vec U32} {w w' : U64}
    {ds : alloc.vec.Vec BeamcCore.Opt.ssa.ValId} {d0 : BeamcCore.Opt.ssa.ValId}
    {us : alloc.vec.Vec BeamcCore.Opt.ssa.ValId} {u0 u1 u2 : BeamcCore.Opt.ssa.ValId}
    (h : certcheck_mach.path_check.srcTail ar1 f px ps (.Prim ds .NifStart us none) args false w =
      ok (.Next, ar', ps', w'))
    (hpair : ps'.next_pair ≠ ps.next_pair)
    (hds : ds.val = [d0]) (hus : us.val = [u0, u1, u2]) :
    f.val_types.val[d0.val]? = some .Bool ∧
      f.val_types.val[u0.val]? = some .Term ∧
      f.val_types.val[u1.val]? = some .Term ∧
      f.val_types.val[u2.val]? = some .Term := by
  have hbt_spec : certcheck_mach.path_check.barrier_prim_types_ok f (.Prim ds .NifStart us none) = ok true →
      f.val_types.val[d0.val]? = some .Bool ∧
        f.val_types.val[u0.val]? = some .Term ∧
        f.val_types.val[u1.val]? = some .Term ∧
        f.val_types.val[u2.val]? = some .Term := by
    intro hbt
    unfold certcheck_mach.path_check.barrier_prim_types_ok at hbt
    have hfun : certcheck_mach.path_check.nif_start_types_ok f (.Prim ds .NifStart us none) = ok true := by
      simpa [bind_ok] using hbt
    unfold certcheck_mach.path_check.nif_start_types_ok at hfun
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
            have h0 := hg0.symm; simp [hds] at h0; exact h0.symm
          subst this
          obtain ⟨u0', hu0', hfun⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hfun
          obtain ⟨bt0, hbt0, hfun⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hfun
          cases bt0 with
          | false => simp at hfun
          | true =>
            obtain ⟨_, hgu0⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hu0'
            have : u0' = u0 := by
              have h0 := hgu0.symm; simp [hus] at h0; exact h0.symm
            subst this
            obtain ⟨u1', hu1', hfun⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hfun
            obtain ⟨bt1, hbt1', hfun⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hfun
            cases bt1 with
            | false => simp at hfun
            | true =>
              obtain ⟨_, hgu1⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hu1'
              have : u1' = u1 := by
                have h0 := hgu1.symm; simp [hus] at h0; exact h0.symm
              subst this
              obtain ⟨u2', hu2', hfun⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hfun
              obtain ⟨_, hgu2⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hu2'
              have : u2' = u2 := by
                have h0 := hgu2.symm; simp [hus] at h0; exact h0.symm
              subst this
              exact ⟨val_ty_is_bool_spec hbt1, val_ty_is_term_spec hbt0,
                val_ty_is_term_spec hbt1', val_ty_is_term_spec hfun⟩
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
  have hnot_as : certcheck_mach.path_check.is_add_sub (.Prim ds .NifStart us none) = ok false := by
    unfold certcheck_mach.path_check.is_add_sub; rfl
  have hnot_fa : certcheck_mach.path_check.is_fun_arity_prim (.Prim ds .NifStart us none) = ok false := by
    unfold certcheck_mach.path_check.is_fun_arity_prim; rfl
  cases k1 with
  | Pure =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    by_cases hne : (s0.defs.len != 1#usize) = true
    · rw [if_pos hne] at h
      exfalso; have e := Result.ok_injective h; simp at e
    · rw [if_neg hne] at h
      obtain ⟨b3, hb3, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      cases b3 with
      | true => exact absurd (Result.ok_injective (hnot_fa.symm.trans hb3)) (by decide)
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨⟨vi, i1⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        have h' : (if i1 = ssa_sym.sym.NONE then
            ok (certcheck_mach.path_check.RowOut.Bad certcheck.CC_UNDEF, ar2, ps, w)
          else do
            let i2 ← lift (UScalar.cast UScalarTy.Usize vi)
            let (_, index_mut_back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice U32) ps.env i2
            ok (certcheck_mach.path_check.RowOut.Next, ar2, { ps with env := index_mut_back i1 }, w)) =
            ok (certcheck_mach.path_check.RowOut.Next, ar', ps', w') := h
        by_cases hni : i1 = ssa_sym.sym.NONE
        · rw [if_pos hni] at h'
          exfalso; have e := Result.ok_injective h'; simp at e
        · rw [if_neg hni] at h'
          obtain ⟨i2, -, h'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h'
          obtain ⟨⟨_, _⟩, -, h'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h'
          have e := Result.ok_injective h'
          simp only [Prod.mk.injEq] at e
          obtain ⟨-, -, rfl, -⟩ := e
          exact absurd rfl hpair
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
      | true => exact absurd (Result.ok_injective (hnot_fa.symm.trans hbf)) (by decide)
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hk1
        have hne_er : core.cmp.PartialEq.ne.trait_default ssa_sym.ssa.Kind.Insts.CoreCmpPartialEqKind
            BeamcCore.Opt.ssa_sym.ssa.Kind.Effect BeamcCore.Opt.ssa_sym.ssa.Kind.Raising = ok true := by
          simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
            ssa_sym.ssa.Kind.Insts.CoreCmpPartialEqKind.eq, read_discriminant,
            BeamcCore.Opt.ssa_sym.ssa.Kind.read_discriminant]
        obtain ⟨b2, hb2, hk1⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hk1
        have := Result.ok_injective (hne_er.symm.trans hb2)
        subst this
        simp only [↓reduceIte] at hk1
        cases Result.ok_injective hk1
  | Raising =>
    obtain ⟨bt0, hbt0, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    cases bt0
    · have e := Result.ok_injective (BeamcProofs.SsaSym.Ext.iteB_f rfl h); simp at e
    exact hbt_spec hbt0
  | Effect =>
    simp only [↓reduceIte] at h
    obtain ⟨bpt, hbpt, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    cases bpt with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      exfalso; have e := Result.ok_injective h; simp at e
    | true => exact hbt_spec hbpt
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
      | true => exact absurd (Result.ok_injective (hnot_fa.symm.trans hbf)) (by decide)
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hk1
        have hne_er : core.cmp.PartialEq.ne.trait_default ssa_sym.ssa.Kind.Insts.CoreCmpPartialEqKind
            BeamcCore.Opt.ssa_sym.ssa.Kind.Effect BeamcCore.Opt.ssa_sym.ssa.Kind.Raising = ok true := by
          simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
            ssa_sym.ssa.Kind.Insts.CoreCmpPartialEqKind.eq, read_discriminant,
            BeamcCore.Opt.ssa_sym.ssa.Kind.read_discriminant]
        obtain ⟨b2, hb2, hk1⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hk1
        have := Result.ok_injective (hne_er.symm.trans hb2)
        subst this
        simp only [↓reduceIte] at hk1
        cases Result.ok_injective hk1
  | Unsupported =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    exfalso; have e := Result.ok_injective h; simp at e

private theorem nif_start_bool_of_src_row {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {f : BeamcCore.Opt.ssa.SsaFunction} {px : BeamcCore.Opt.certfmt.PathExt}
    {ps ps' : certcheck_mach.path_check.P} {b k : Std.Usize} {w w' : Std.U64}
    {ds : alloc.vec.Vec BeamcCore.Opt.ssa.ValId} {d0 : BeamcCore.Opt.ssa.ValId}
    {us : alloc.vec.Vec BeamcCore.Opt.ssa.ValId} {u0 u1 u2 : BeamcCore.Opt.ssa.ValId}
    (hrow : certcheck_mach.path_check.src_row ar f px ps b k false w = ok (.Next, ar', ps', w'))
    (hpair : ps'.next_pair ≠ ps.next_pair)
    {sb : BeamcCore.Opt.ssa.SsaBlock} (hbu : f.blocks.val[b.val]? = some sb)
    (hins : sb.instrs.val[k.val]? = some (.Prim ds .NifStart us none))
    (hds : ds.val = [d0]) (hus : us.val = [u0, u1, u2]) :
    f.val_types.val[d0.val]? = some .Bool ∧
      f.val_types.val[u0.val]? = some .Term ∧
      f.val_types.val[u1.val]? = some .Term ∧
      f.val_types.val[u2.val]? = some .Term := by
  unfold certcheck_mach.path_check.src_row at hrow
  obtain ⟨blk, hblk, h1⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hrow
  obtain ⟨ins, hins', h2⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h1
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
  obtain ⟨lt1, hbkEq⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hblk
  obtain ⟨lt2, hinsEq⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hins'
  have hbEq : blk = sb := by
    have h0 := List.getElem?_eq_getElem lt1
    rw [← hbkEq] at h0
    exact Option.some.inj (h0.symm.trans hbu)
  subst hbEq
  have hiEq : ins = .Prim ds .NifStart us none := by
    have h0 := List.getElem?_eq_getElem lt2
    rw [← hinsEq] at h0
    exact Option.some.inj (h0.symm.trans hins)
  subst hiEq
  exact nif_start_bool_of_srcTail h5 hpair hds hus

end Source

/-! ## Pairing both sides at a `NifStart` barrier -/

section Pair
variable {P : WProg World} {mabi : MachEv.Abi} {row : MachEv.AbiRow} {sigs : Sigs} {R : WRun P mabi}
  {g c k0 i : Nat} {k : Nat × Nat} {π : Nat → Nat} {p : CPath} {eC : Nat → BitVec 64} {pin : EntryPin}
  {σs : State World} {σt : MachEv.State World} {pi ci : Usize} {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : U64}
  {t : List (Nat × Nat)} {y : WState} {psT ps' : certcheck_mach.path_check.P} {lits : certcheck_word.Lits}
  {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena} {st st2 : certcheck_mach.MState} {cur cur2 : certcheck_mach.Cursor}
  {step op : U32} {imm : alloc.vec.Vec U64} {args : alloc.vec.Vec U32}
  {cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms} {tr : List certcheck_mach.Ev}

/-- The first word of a primitive barrier key is its code. -/
private theorem prim_key_head {pop : BeamcCore.Opt.ssa.PrimOp} {code : U32} {key : alloc.vec.Vec U64}
    (h : BeamcCore.CertCheck.encode.prim_key pop = ok (code, key)) :
    key.val[0]? = some (UScalar.cast .U64 code) := by
  unfold BeamcCore.CertCheck.encode.prim_key at h
  obtain ⟨⟨c, payload⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨i, hi, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨k0, hk0, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨k1, hk1, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  have e := Result.ok_injective h
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  have hi' : i = UScalar.cast .U64 c := by
    simp only [lift] at hi
    exact (Result.ok_injective hi).symm
  subst hi'
  have hk0' : k0.val = [UScalar.cast .U64 c] := by
    simpa [alloc.vec.Vec.new] using BeamcProofs.CertCheck.SubstMemo.vec_push_ok hk0
  have hpre : k0.val <+: k1.val := by
    have hloop : ∀ (p : alloc.vec.Vec Std.U8) (acc : alloc.vec.Vec Std.U64) (idx : Std.Usize)
        (res : alloc.vec.Vec Std.U64),
        encode.prim_key_loop p acc idx = ok res → acc.val <+: res.val := by
      intro p acc idx res hl
      unfold encode.prim_key_loop at hl
      refine BeamcProofs.Opt.Escape.loop_success _
        (fun s : alloc.vec.Vec Std.U64 × Std.Usize => acc.val <+: s.1.val)
        (fun r => acc.val <+: r.val)
        (fun s s' hI hs => ?_) (fun s r hI hs => ?_) _ _ (List.prefix_refl _) hl
      · obtain ⟨a, d⟩ := s
        change encode.prim_key_loop.body p a d = ok (cont s') at hs
        unfold encode.prim_key_loop.body at hs
        by_cases hlt : d < alloc.vec.Vec.len p
        · replace hs := BeamcProofs.SsaSym.Ext.iteP_t hlt hs
          obtain ⟨bt, -, hs⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hs
          obtain ⟨u, -, hs⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hs
          obtain ⟨a', ha', hs⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hs
          obtain ⟨d', -, hs⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hs
          have e' := Result.ok_injective hs
          simp only [ControlFlow.cont.injEq] at e'
          subst e'
          exact hI.trans (by rw [BeamcProofs.CertCheck.SubstMemo.vec_push_ok ha']; exact List.prefix_append _ _)
        · replace hs := BeamcProofs.SsaSym.Ext.iteP_f hlt hs
          simp at hs
      · obtain ⟨a, d⟩ := s
        change encode.prim_key_loop.body p a d = ok (done r) at hs
        unfold encode.prim_key_loop.body at hs
        by_cases hlt : d < alloc.vec.Vec.len p
        · replace hs := BeamcProofs.SsaSym.Ext.iteP_t hlt hs
          obtain ⟨bt, -, hs⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hs
          obtain ⟨u, -, hs⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hs
          obtain ⟨a', -, hs⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hs
          obtain ⟨d', -, hs⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hs
          simp at hs
        · replace hs := BeamcProofs.SsaSym.Ext.iteP_f hlt hs
          have e' := Result.ok_injective hs
          simp only [ControlFlow.done.injEq] at e'
          subst e'
          exact hI
    exact hloop payload k0 0#usize k1 hk1
  obtain ⟨tl, htl⟩ := hpre
  rw [← htl, hk0']; rfl

/-- **Core pairing at a `NifStart` barrier** (`code = 49#u32`, `n = 3`): the machine's barrier and the source at
`.Prim [d0] .NifStart [u0, u1, u2] none`, with all three operand `FullRepr`s. -/
theorem prim_nif_core (R0 : Reads) (S : ProgStat P mabi row sigs) (hg : g < P.nfun)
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
    {n0 : U32} (hop : cl.op = .CallRt .Prim n0) {r1 : U8} {key : alloc.vec.Vec U64}
    (hr1 : cl.pB.ri.args.val[1]? = some r1)
    (hdesc : mach_verify.segprod.prim_desc_before (P.W g).mf cl.pos r1 = ok (some (49#u32, key)))
    (al8 : (σt.m.regs P.arch.heapReg).toNat % 8 = 0)
    (hnc : ∀ a, σt.proc.youngLo.toNat ≤ a → a + 8 ≤ (σt.m.regs P.arch.heapReg).toNat →
      ∀ y, a ≤ y → y < a + 8 → σt.proc.ctxAddrs y = false) :
    ∃ (a : SymStep) (n : U32) (xs : alloc.vec.Vec U32) (ro : alloc.vec.Vec opt_verify.seg.Loc)
      (σ1 : State World) (tr1 : Trace) (b' kb : Nat) (sb : BeamcCore.Opt.ssa.SsaBlock)
      (ds : alloc.vec.Vec BeamcCore.Opt.ssa.ValId) (d0 : BeamcCore.Opt.ssa.ValId)
      (us : alloc.vec.Vec BeamcCore.Opt.ssa.ValId) (u0 u1 u2 : BeamcCore.Opt.ssa.ValId)
      (mv fv av : FullVal),
      ((P.X g).segs.val[ci.val]'hs).steps.val[y.2.2.1.step.val]? = some a ∧
      PrimNifQueryStep (P.W g) cl a n key xs ro ∧
      ResVia (Quiet (P.X g).f (P.X g).base (P.X g).m) (P.X g).runtime (P.X g).code σs tr1 σ1 ∧
      BeamcProofs.Opt.FullPassSound.eraseInternalEvents tr1 = [] ∧ ProcKeep σs σ1 ∧
      BeamcProofs.Top.SafeFrom (FullSsa.step (P.X g).runtime (P.X g).code) σ1 ∧
      AtBarrier (P.X g).f (P.X g).base σ1 ∧
      (P.X g).f.blocks.val[b']? = some sb ∧
      sb.instrs.val[kb]? = some (.Prim ds .NifStart us none) ∧
      σ1.currentModule = (P.X g).m ∧ σ1.frame.point.pc = blockPc (P.X g).f (P.X g).base b' + kb ∧
      ds.val = [d0] ∧ us.val = [u0, u1, u2] ∧
      (P.X g).f.val_types.val[d0.val]? = some .Bool ∧
      σ1.frame.regs (slot (P.X g).entry u0) = some mv ∧
      σ1.frame.regs (slot (P.X g).entry u1) = some fv ∧
      σ1.frame.regs (slot (P.X g).entry u2) = some av ∧
      FullRepr (heapView P.arch P.prog σt) (xWord mabi σt 0) mv ∧
      FullRepr (heapView P.arch P.prog σt) (xWord mabi σt 1) fv ∧
      FullRepr (heapView P.arch P.prog σt) (xWord mabi σt 2) av ∧
      ∀ tr, PathTrace (P.X g) pi ci tr → ar2.overflow = false →
        (∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar → ∀ q ∈ bar.results.val, ∀ u,
          ar.nodes.val[q.val]? = some (.Val u) → (P.X g).f.val_types.val[u.val]? = some .Bool) ∧
        ResNamed ar psT ps' step := by
  have F := S.fn g hg
  obtain ⟨eA, eP, -⟩ := S.shared g hg
  obtain ⟨-, a, ha⟩ := barrier_at hi
  obtain ⟨n, xs, ro, B⟩ :=
    prim_nif_query_step (F.table.inv ci hs) (F.table.noErr ci hs) hc hop ha hr1 hdesc
  obtain ⟨ar1, hxw, gr⟩ := B.words
  have hxl := (BeamcProofs.CertCheck.SegprodSound.xreg_words_writes hxw).1
  obtain ⟨hopE, hii, hres, nn⟩ := iter_args hi ha B.kind
  have hlen : args.val.length = 3 := by
    have h := (BeamcProofs.CertCheck.SameArgs.resolveAll_good R0 hres).1
    rw [deref_val] at h
    have : n.val = 3 := by rw [B.three]; rfl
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
      have ec : code' = 49#u32 := by
        have h1' := prim_key_head hpk
        have h2' := prim_key_head hpk'
        rw [← hbimm, hii, h2'] at h1'
        exact cast64_inj (Option.some.inj h1').symm
      have hpop : pop = .NifStart := (BeamcProofs.SsaSym.Ext.prim_key_admitted hpk).2.2.2.2.2.2.2.2 ec
      subst hpop
      have hfl_n : fl = none := hfl.elim id (fun ⟨h, _⟩ => by cases h)
      subst hfl_n
      have hex_none : s3.exit = none := by
        have h_ext : ∀ {ar0 ar1 : BeamcCore.Opt.ssa_sym.sym.Arena} {s' : BeamcCore.Opt.ssa_sym.ssa.InstrSym}
            {argsv' : Slice U32},
            BeamcCore.CertCheck.ssa_sym.ssa.instr_sym_ext ar0 (P.X g).f (.Prim ds .NifStart us none) argsv' = ok (s', ar1) →
            s'.exit = none := by
          intro ar0 ar1 s' argsv' h
          have hbase : BeamcCore.CertCheck.ssa_sym.ssa.instr_sym ar0 (P.X g).f (.Prim ds .NifStart us none) argsv' = ok (s', ar1) := by
            unfold BeamcCore.CertCheck.ssa_sym.ssa.instr_sym_ext at h
            dsimp only at h
            (try split at h) <;> (try split at h) <;> exact h
          have hother : ∀ {r : BeamcCore.Opt.ssa_sym.ssa.InstrSym},
              BeamcCore.CertCheck.ssa_sym.ssa.other BeamcCore.Opt.ssa_sym.ssa.Kind.Unsupported = ok r →
              (r, ar0) = (s', ar1) → s'.exit = none := by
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
                  · obtain ⟨r, hr, hbase⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbase
                    exact hother hr (Result.ok_injective hbase)
                  · obtain ⟨r, hr, hbase⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbase
                    exact hother hr (Result.ok_injective hbase)
              · obtain ⟨_, -, hbase⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbase
                split at hbase
                · obtain ⟨r, hr, hbase⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbase
                  exact hother hr (Result.ok_injective hbase)
                · obtain ⟨r, hr, hbase⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbase
                  exact hother hr (Result.ok_injective hbase)
        unfold certcheck_mach.path_check.instr_sym at hsym
        obtain ⟨⟨ins1, o_d⟩, hpair, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hsym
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
            exact h_ext h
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
              exact h_ext h
      rw [hex_none] at hexit
      unfold certcheck_mach.path_check.exit_block at hexit
      cases Result.ok_injective hexit
      unfold certcheck_mach.path_check.is_prim_branch_only at hbo_ok
      (try split at hbo_ok) <;> simp at hbo_ok
    obtain ⟨hkind, keyS, psp, a3p, rr, w1p, psq, a3, hkey, hpb, -, hlenR, hexc, -, hbA, dst1⟩ := hbn
    rw [hbu, hsb] at hbk; cases hbk
    obtain ⟨bar, hb1, hbop, hbimm⟩ := BeamcProofs.CertCheck.CallVals.pair_barrier_op hpb
    rw [hbz] at hb1; cases hb1
    have hop5 : op = keyS.1 := hbop
    obtain ⟨ds, pop, us, fl, code', rfl, hkus, hpk, hfl, hcase⟩ := key_prim hkey (hop5.symm.trans hopE)
    obtain ⟨r1', -, hdesc'⟩ := B.desc
    obtain ⟨_, _, _, -, -, -, hpk', -⟩ := BeamcProofs.RouteB.E2.prim_desc_before_sound hdesc'
    have ec : code' = 49#u32 := by
      have h1' := prim_key_head hpk
      have h2' := prim_key_head hpk'
      rw [← hbimm, hii, h2'] at h1'
      exact cast64_inj (Option.some.inj h1').symm
    have hpop : pop = .NifStart := (BeamcProofs.SsaSym.Ext.prim_key_admitted hpk).2.2.2.2.2.2.2.2 ec
    subst hpop
    have hfl_n : fl = none := hfl.elim id (fun ⟨h, _⟩ => by cases h)
    subst hfl_n
    have hdlen : ds.val.length = 1 := by
      rcases hcase with ⟨h, -⟩ | ⟨h, -⟩ | ⟨⟨_, _, _, h⟩, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, l⟩
      · cases h
      · cases h
      · cases h
      · cases h
      · cases h
      · cases h
      · cases h
      · cases h
      · exact l
    obtain ⟨d0, hds⟩ := List.length_eq_one_iff.mp hdlen
    have huslen : us.val.length = 3 := by
      obtain ⟨bar3, n3, hb3, hn3, hl3⟩ := BeamcProofs.CertCheck.BifVals.pair_barrier_len hpb
      rw [hbz] at hb3; cases hb3
      have hnz : n3 = 0#usize := by
        rw [← hop5, BeamcProofs.CertCheck.BifVals.spArgs_zero (by
          rw [hopE]; unfold BeamcProofs.CertCheck.BarrierRow.IsArith mach_verify.segprod.B_ADD mach_verify.segprod.B_SUB; decide)] at hn3
        exact (Result.ok_injective hn3).symm
      rw [hnz] at hl3
      have : args.val.length = keyS.2.2.val.length := by simpa using hl3
      rw [← hkus, ← this]; exact hlen
    obtain ⟨u0, u1, u2, hus⟩ : ∃ u0 u1 u2, us.val = [u0, u1, u2] := by
      rcases hlist : us.val with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨_, _⟩⟩⟩⟩
      · simp [hlist] at huslen
      · simp [hlist] at huslen
      · simp [hlist] at huslen
      · exact ⟨a, b, c, rfl⟩
      · simp [hlist] at huslen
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
    obtain ⟨hdty, hu0ty, hu1ty, hu2ty⟩ :=
      nif_start_bool_of_src_row hrow (fun e => by rw [e] at hq; omega) hsb_u hins hds hus
    have hns := BeamcProofs.SsaSym.Ext.safeFrom_now at1.safe
    have hstep_ns := step_nifStart (F.edge.rows b' (List.getElem?_eq_some_iff.mp hsb).1)
      hsb at1.md at1.pc hins hds hus hdty
    obtain ⟨mv, hu0⟩ : ∃ mv, σ1.frame.regs (slot (P.X g).entry u0) = some mv := by
      cases h : σ1.frame.regs (slot (P.X g).entry u0) with
      | some v => exact ⟨v, rfl⟩
      | none =>
        exfalso; apply hns; rw [hstep_ns]
        simp [FullSsa.exec, FullSsa.execExt, FullSsa.execNifStart, operand, FullSsa.Operand.read, h]
    obtain ⟨fv, hu1⟩ : ∃ fv, σ1.frame.regs (slot (P.X g).entry u1) = some fv := by
      cases h : σ1.frame.regs (slot (P.X g).entry u1) with
      | some v => exact ⟨v, rfl⟩
      | none =>
        exfalso; apply hns; rw [hstep_ns]
        simp [FullSsa.exec, FullSsa.execExt, FullSsa.execNifStart, operand, FullSsa.Operand.read, hu0, h]
    obtain ⟨av, hu2⟩ : ∃ av, σ1.frame.regs (slot (P.X g).entry u2) = some av := by
      cases h : σ1.frame.regs (slot (P.X g).entry u2) with
      | some v => exact ⟨v, rfl⟩
      | none =>
        exfalso; apply hns; rw [hstep_ns]
        simp [FullSsa.exec, FullSsa.execExt, FullSsa.execNifStart, operand, FullSsa.Operand.read, hu0, hu1, h]
    have hreads : (keyS.2.2.val.map (operand (P.X g).entry)).mapM (FullSsa.Operand.read σ1.frame.regs) =
        some [mv, fv, av] := by
      rw [hkus, hus]
      simp [operand, FullSsa.Operand.read, hu0, hu1, hu2]
    have hdom := BeamcProofs.SsaSym.Ext.row_scoped hStat.pscope at1.reach hsb hins huses
    have hus_sub : ∀ u ∈ keyS.2.2.val, u ∈ BeamcProofs.SsaSym.Ext.symOperands (.Prim ds .NifStart us none) := by
      rw [hkus]; intro u hu
      simpa [BeamcProofs.SsaSym.Ext.symOperands, BeamcProofs.Opt.Extracted.CoreToFullSsa.instrOperands] using hu
    have hty_us : BeamcProofs.SsaSym.AllTy (P.X g).f keyS.2.2.val .Term := by
      rw [hkus, hus]
      intro u hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl
      · exact hu0ty
      · exact hu1ty
      · exact hu2ty
    have word0 := pairW.2 hpb Fe fF Fz (fun u hu => hdom u (hus_sub u hu)) hty_us hreads 0 u0 mv
      (by simp [hkus, hus]) rfl
    have word1 := pairW.2 hpb Fe fF Fz (fun u hu => hdom u (hus_sub u hu)) hty_us hreads 1 u1 fv
      (by simp [hkus, hus]) rfl
    have word2 := pairW.2 hpb Fe fF Fz (fun u hu => hdom u (hus_sub u hu)) hty_us hreads 2 u2 av
      (by simp [hkus, hus]) rfl
    have hnr0 : ¬ BeamcProofs.SsaSym.Ext.RawId (P.X g).f u0 :=
      hStat.raw.row sb (List.mem_of_getElem? hsb) _ (List.mem_of_getElem? hins)
        (by intros; simp) u0 (by simp [BeamcProofs.SsaSym.Ext.symOperands, BeamcProofs.Opt.Extracted.CoreToFullSsa.instrOperands, hus])
    have hnr1 : ¬ BeamcProofs.SsaSym.Ext.RawId (P.X g).f u1 :=
      hStat.raw.row sb (List.mem_of_getElem? hsb) _ (List.mem_of_getElem? hins)
        (by intros; simp) u1 (by simp [BeamcProofs.SsaSym.Ext.symOperands, BeamcProofs.Opt.Extracted.CoreToFullSsa.instrOperands, hus])
    have hnr2 : ¬ BeamcProofs.SsaSym.Ext.RawId (P.X g).f u2 :=
      hStat.raw.row sb (List.mem_of_getElem? hsb) _ (List.mem_of_getElem? hins)
        (by intros; simp) u2 (by simp [BeamcProofs.SsaSym.Ext.symOperands, BeamcProofs.Opt.Extracted.CoreToFullSsa.instrOperands, hus])
    have hmv : FullRepr (heapView P.arch P.prog σt) (xWord mabi σt 0) mv := by
      obtain ⟨y0, heq0, -, hr0⟩ := word0
      rw [heq0 hnr0] at hr0; rw [← eA, ← eP]; exact hr0
    have hfv : FullRepr (heapView P.arch P.prog σt) (xWord mabi σt 1) fv := by
      obtain ⟨y1, heq1, -, hr1'⟩ := word1
      rw [heq1 hnr1] at hr1'; rw [← eA, ← eP]; exact hr1'
    have hav : FullRepr (heapView P.arch P.prog σt) (xWord mabi σt 2) av := by
      obtain ⟨y2, heq2, -, hr2'⟩ := word2
      rw [heq2 hnr2] at hr2'; rw [← eA, ← eP]; exact hr2'
    have Fc : BeamcProofs.RouteB.Checker.ArenaFrame.Fr a2 aS :=
      (BeamcProofs.RouteB.Checker.SrcFrame.gt_pair_barrier _ hpb).trans Fe
    have bd2 : (BeamcProofs.SsaSym.Ext.absArena a2).length < BeamcProofs.SsaSym.NONE :=
      Nat.lt_of_le_of_lt (Fc.2 nova bd).length_le bd
    have preA : ar.nodes.val <+: aS.nodes.val :=
      ((p1'.trans p2').trans p3).trans (BeamcProofs.SsaSym.Ext.ext_prefix ((Fz.trans Fc).2 nova bd))
    obtain ⟨hd0, -, -, -⟩ := BeamcProofs.SsaSym.Ext.bar_row_dests hsym nov2 bd2 hkind hkey
    have hres1 : rr = res := by
      obtain ⟨bar, hb1, e, -⟩ := BeamcProofs.CertCheck.CutWalk.pair_barrier_shape hpb
      rw [hbz] at hb1; cases hb1; exact e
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
    refine ⟨a, n, xs, ro, σ1, tr1, b', k.val, sb, ds, d0, us, u0, u1, u2, mv, fv, av,
      ha, B, st1, er1, pk, at1.safe,
      ⟨b', sb, hsb, .inl ⟨k.val, .Prim ds .NifStart us none, keyS, hins, at1.pc, hkey, rfl, rfl⟩⟩,
      hsb, hins, at1.md, at1.pc, hds, hus, hdty,
      hu0, hu1, hu2, hmv, hfv, hav, fun tr ct no2 => ⟨?_, .inl ?_⟩⟩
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
      rw [resEq tr ct no2 bar hbT, hcond] at hq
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
        have gF := BeamcProofs.CertCheck.CutWalk.finishBarrier_grow CutStepGlue.gcGrows.2 hfb
        have no1 : arf.overflow = false := BeamcProofs.CertCheck.LiveWalk.ovf_of_grows gF no2
        have pre1 : arf.nodes.val <+: aS.nodes.val :=
          (gF.1.trans (p2'.trans p3)).trans (BeamcProofs.SsaSym.Ext.ext_prefix ((Fz.trans Fc).2 nova bd))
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
                have := (BeamcProofs.CertCheck.CutWalk.walkRun_grow R0 CutStepGlue.gcGrows
                  (BeamcProofs.CertCheck.CutWalk.barGrows CutStepGlue.gcGrows)
                  (BeamcProofs.CertCheck.CutWalk.WalkRun.event
                    (BeamcProofs.CertCheck.CutWalk.WalkRun.iter hw hi) hte) (.inl rfl)).2 (o4s h0)
                rw [no2] at this; cases this
            have rv4 : BeamcProofs.CertCheck.ResVal.ResVal ps0 ar4 :=
              BeamcProofs.CertCheck.PendFreeStart.resVal_start (ps := ps0) (by rw [hps0]; rfl) hpr no4
            exact BeamcProofs.CertCheck.ResVal.resVal_run R0 CutStepGlue.gcGrows
              (BeamcProofs.CertCheck.CutWalk.WalkRun.iter hw hi)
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
  · exfalso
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
      have hne := hbop.symm.trans hopE
      simp [certcheck_mach.path_check.B_TAIL_APPLY] at hne
    · obtain ⟨-, _, _, _, _, _, _, _, -, -, -, hpb, -⟩ :=
        BeamcProofs.SsaSym.Ext.src_term_fun hst (fun _ h => by cases h) hsb_u hterm
      obtain ⟨bar, hb1, hbop, -⟩ := BeamcProofs.CertCheck.CallVals.pair_barrier_op hpb
      rw [hbz] at hb1; cases hb1
      have hne := hbop.symm.trans hopE
      simp [certcheck_mach.path_check.B_TAIL_FUN] at hne
  · -- Raised row cannot be `B_PRIM` (`NifStart` never raises)
    exfalso
    obtain ⟨_, _, _, _, _, ins, _, _, _, -, -, hins, -, -, -, -, hdisj, -⟩ :=
      BeamcProofs.CertCheck.CutWalk.raisedAt_exc h2 hrais
    rcases hdisj with ⟨-, _, _, -, -, tk⟩ | ⟨_, _, _, _, _, _, -, hb2, hb2op, -⟩
    swap
    · rw [hbz] at hb2; cases hb2
      have hne := hb2op.symm.trans hopE
      simp [certcheck_mach.path_check.B_CALL_APPLY] at hne
    rcases BeamcProofs.CertCheck.CutWalk.raised_call_exc hA hss
        (hpc := hpc) (hpx := hpx) h1 h2 hrais with
      ⟨d0, m0, fn0, xs0, t0, hins0⟩ | ⟨ds0, fn0, xs0, t0, hins0, -⟩ | ⟨ds0, pa0, t0, hins0⟩
    · obtain rfl := Option.some.inj (hins0.symm.trans hins)
      rcases tk with ⟨-, -, keyS, _, _, _, _, _, hkey, hpb, -⟩ | ⟨-, -, keyS, _, _, _, _, hkey, hpb, -⟩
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
    · obtain rfl := Option.some.inj (hins0.symm.trans hins)
      rcases tk with ⟨-, -, keyS, _, _, _, _, _, hkey, hpb, -⟩ | ⟨-, -, keyS, _, _, _, _, hkey, hpb, -⟩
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
    · obtain rfl := Option.some.inj (hins0.symm.trans hins)
      rcases tk with ⟨-, -, keyS, _, _, _, _, _, hkey, hpb, -⟩ | ⟨-, -, keyS, _, _, _, _, hkey, hpb, -⟩
      all_goals (
        obtain ⟨bar, hb1, hbop, hbimm⟩ := BeamcProofs.CertCheck.CallVals.pair_barrier_op hpb
        rw [hbz] at hb1; cases hb1
        obtain ⟨ds', op', us', fl', code', heq, -, hpk, hfl, -⟩ := key_prim hkey (hbop.symm.trans hopE)
        cases heq
        rcases hfl with hfl | ⟨hop', -⟩
        · cases hfl
        · obtain ⟨_, -, hdesc'⟩ := B.desc
          obtain ⟨_, _, _, -, -, -, hpk', -⟩ := BeamcProofs.RouteB.E2.prim_desc_before_sound hdesc'
          have h11 : code' = 11#u32 := by
            have hk11 : ssa.PRIM_MAP_GET_ELEMENTS = 11#u32 := by simp [ssa.PRIM_MAP_GET_ELEMENTS]
            unfold encode.prim_key encode.serialize_prim at hpk
            simp only [ssa.prim_opcode, bind_ok, hk11] at hpk
            obtain ⟨_, -, hpk⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hpk
            obtain ⟨_, -, hpk⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hpk
            obtain ⟨_, -, hpk⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hpk
            exact (Prod.mk.inj (Result.ok_injective hpk)).1.symm
          have h1' := prim_key_head hpk
          have h2' := prim_key_head hpk'
          rw [← hbimm, hii, h2', h11] at h1'
          cases h1')

/-- `prim_nif_core` unpacked from a `BarHere`. -/
theorem prim_nif_pair (R0 : Reads) (S : ProgStat P mabi row sigs) (hg : g < P.nfun)
    (H : BarHere P g c k0 π i p eC pin σs σt pi ci ar0 w0 t y psT ps' lits ar ar2 st st2 cur cur2 step op imm
      args cl) {n0 : U32} (hcop : cl.op = .CallRt .Prim n0) {r1 : U8} {key : alloc.vec.Vec U64}
    (hr1 : cl.pB.ri.args.val[1]? = some r1)
    (hdesc : mach_verify.segprod.prim_desc_before (P.W g).mf cl.pos r1 = ok (some (49#u32, key)))
    (al8 : (σt.m.regs P.arch.heapReg).toNat % 8 = 0)
    (hnc : ∀ a, σt.proc.youngLo.toNat ≤ a → a + 8 ≤ (σt.m.regs P.arch.heapReg).toNat →
      ∀ y, a ≤ y → y < a + 8 → σt.proc.ctxAddrs y = false) :
    ∃ (a : SymStep) (n : U32) (xs : alloc.vec.Vec U32) (ro : alloc.vec.Vec opt_verify.seg.Loc)
      (σ1 : State World) (tr1 : Trace) (b' kb : Nat) (sb : BeamcCore.Opt.ssa.SsaBlock)
      (ds : alloc.vec.Vec BeamcCore.Opt.ssa.ValId) (d0 : BeamcCore.Opt.ssa.ValId)
      (us : alloc.vec.Vec BeamcCore.Opt.ssa.ValId) (u0 u1 u2 : BeamcCore.Opt.ssa.ValId)
      (mv fv av : FullVal),
      ((P.X g).segs.val[ci.val]'H.hs).steps.val[y.2.2.1.step.val]? = some a ∧
      PrimNifQueryStep (P.W g) cl a n key xs ro ∧
      ResVia (Quiet (P.X g).f (P.X g).base (P.X g).m) (P.X g).runtime (P.X g).code σs tr1 σ1 ∧
      BeamcProofs.Opt.FullPassSound.eraseInternalEvents tr1 = [] ∧ ProcKeep σs σ1 ∧
      BeamcProofs.Top.SafeFrom (FullSsa.step (P.X g).runtime (P.X g).code) σ1 ∧
      AtBarrier (P.X g).f (P.X g).base σ1 ∧
      (P.X g).f.blocks.val[b']? = some sb ∧
      sb.instrs.val[kb]? = some (.Prim ds .NifStart us none) ∧
      σ1.currentModule = (P.X g).m ∧ σ1.frame.point.pc = blockPc (P.X g).f (P.X g).base b' + kb ∧
      ds.val = [d0] ∧ us.val = [u0, u1, u2] ∧
      (P.X g).f.val_types.val[d0.val]? = some .Bool ∧
      σ1.frame.regs (slot (P.X g).entry u0) = some mv ∧
      σ1.frame.regs (slot (P.X g).entry u1) = some fv ∧
      σ1.frame.regs (slot (P.X g).entry u2) = some av ∧
      FullRepr (heapView P.arch P.prog σt) (xWord mabi σt 0) mv ∧
      FullRepr (heapView P.arch P.prog σt) (xWord mabi σt 1) fv ∧
      FullRepr (heapView P.arch P.prog σt) (xWord mabi σt 2) av ∧
      ∀ tr, PathTrace (P.X g) pi ci tr → ar2.overflow = false →
        (∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar → ∀ q ∈ bar.results.val, ∀ u,
          ar.nodes.val[q.val]? = some (.Val u) → (P.X g).f.val_types.val[u.val]? = some .Bool) ∧
        ResNamed ar psT ps' step :=
  prim_nif_core R0 S hg H.path.2.1 H.tgt H.hpc H.hs H.iter H.event H.body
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

end Pair

/-! ## The call on the run (`StepFacts.nifStart`) -/

section Run
open BeamcProofs.RouteB.Checker.BranchHopOf (cutLabels_of)
open BeamcProofs.RouteB.Checker.CallHomes (homes_bar)
open BeamcProofs.RouteB.Checker.GcRun (entry_inline row_run)
open BeamcProofs.RouteB.Checker.RtOutMakeFun (stack_makeFun)
open BeamcProofs.RouteB.Checker.RtOutRun (bar_here held_core)
open BeamcProofs.RouteB.Checker.RtcallArm (srcPlus_snoc)
open BeamcProofs.RouteB.Checker.RtcallClause (Landed RtAt RtOut landed_next)
open BeamcProofs.RouteB.Checker.RunGuard (CodeStatic)
open BeamcProofs.RouteB.Checker.StackRun (StackR pos_quiet)
open BeamcProofs.RouteB.Checker.StayRunsOf (atrav_next macro_at)
open BeamcProofs.RouteB.Checker.StoreRun (RunHere)
open BeamcProofs.Sim.F0.AbiWitness (abiReal)

variable {P : WProg World} {row : MachEv.AbiRow} {sigs : Sigs} {R : WRun P abiReal}

/-- **What a `NifStart` call (`CallRt .Prim`, `code = 49#u32`, `nargs = 3`) did** (`RtOut.returned`):
under `ROW-APPLY-NIF` (`nifLoadedAt = false`) it returned `0` in `cret`, the source steps silently across
`execNifStart` writing `.bool false` to `d0`, and `runs_prim` + `callBack_row_bool` discharges `RtcallClause.RtOut`. -/
theorem out_nifStart (R0 : Reads) (S : ProgStat P abiReal row sigs) (r : RunStat R) (x86 : P.arch = Arch.x86)
    {g : Nat} (hg : g < P.nfun) (G : MoveStat P g) (B : BifStat P g) (hmf : MfIn P.arch.csrs P.prog g (P.W g).mf)
    (frame : P.prog.frameSize g = (P.W g).mf.frame_size.val) {dep : Nat → Nat → Bool}
    {fl : Nat → Nat → beamc_core.mach.Cond → Bool} (cs : CodeStatic P.prog P.tbl dep fl) (epo : EpochOpens R)
    (pwo : RetsOpen R) (PO : RtOutPrim.PrimOk P)
    (apart : ∀ m, InLen R.T.len m → P.runtime.FetchApart (R.T.st m).proc.pid P.prog.f0Adm)
    {f0 : Nat} (init : MachEv.Init P.arch abiReal P.prog f0 (R.T.st 0))
    (here : ∀ m, InLen R.T.len m → (R.T.st m).outcome = .running → RunHere P dep (R.T.st m))
    {c k0 i : Nat} {k k' : Nat × Nat} {ev : List (semM P abiReal).Ev} (hop : R.T.hop R.B R.E k ev k')
    (trav : R.Trav g c k0 i k) {π : Nat → Nat} (ep : EmptyPos (P.X g) (P.W g) R.Cut c π i k)
    {eC : Nat → BitVec 64} {pin : EntryPin} {σs σ1 : State World} {tr1 : Trace}
    (hI : BeamcProofs.CertCheck.CutWalk.Inv (P.X g) eC pin (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g) c π i σs
      (R.T.st k.1))
    {p : CPath} (hp : p ∈ P.paths g) (hx : Extends p c π i) (hl : i + 1 < p.shape.len) (hk : P.kind g p i = .rtcall)
    (arm : OnArm (P.X g) eC pin c π i p (R.T.st k.1)) {ks : List (Kont World)}
    (stack : StackR P abiReal R row ks σs (R.T.st k.1))
    {ci : Usize} {y : WState} {cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms}
    (A : RtAt P g pin (R.T.st k.1) ci y cl) (hnns : ¬ NotNifStart cl) (he : k.2 = R.E k.1)
    (ra : ∃ pi ar0 w0 t ch, RunAt (P.X g) c (push π i (p.choice i)) i pi ci ar0 w0 t ∧
      t[i]? = some (y.2.2.1.step.val, ch))
    (run : ResVia (Quiet (P.X g).f (P.X g).base (P.X g).m) (P.X g).runtime (P.X g).code σs tr1 σ1)
    (stop : AtBarrier (P.X g).f (P.X g).base σ1) (pk : ProcKeep σs σ1) :
    RtOut P abiReal R (StackR P abiReal R row) g c k0 (push π i (p.choice i)) i eC pin ks σs σ1 k ev k'
      (movePc (R.T.st k.1) cl.pos.val) := by
  have F := S.fn g hg
  obtain ⟨eA, eP, -, e4, e5, eF⟩ := S.shared g hg
  have fk : (R.T.st k.1).func = g := A.pos.1.trans eF
  obtain ⟨hlt, hin', -, -⟩ := macro_at r hop he
  have al8 := (r.mem k.1 (hin'.le (Nat.le_of_lt hlt))).al8
  have br := r.branch S hg trav hop hI ⟨p, hp, hx⟩
  obtain ⟨n0, r1, key, hcop, hr1, hdesc⟩ := nifStart_of_not_notNifStart hnns
  have ops : CallOp cl.op := .inl ⟨.Prim, n0, hcop, .inr trivial⟩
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
  obtain ⟨j, tr, hkj, hk', hinj, hsj, hcal', sat, hev⟩ :=
    row_run S r hg hop he br A.pos A.call hcal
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
  obtain ⟨a, n, xs, ro, σ1', tr1', b', kb, sb, ds, d0, us, u0, u1, u2, mv, fv, av, ha, BS, run', -, pk', safe1,
    hstop', hsb, hins, md, pc1, hds, hus, hdty, hu0, hu1, hu2, hmv, hfv, hav, resInfo⟩ :=
    prim_nif_pair R0 S hg H hcop hr1 hdesc al8
    (by have hm := r.mem k.1 (hin'.le (Nat.le_of_lt hlt)); exact fun a h1 h2 y hy1 hy2 => hm.sep.2.2.2.2.2 y (Nat.le_trans h1 hy1) (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hy2 h2) hm.sep.1))
  obtain ⟨eσ, -⟩ := BeamcProofs.RouteB.Cut.Word.sil_det run' run hstop' stop
  rw [eσ] at safe1 md pc1 hu0 hu1 hu2
  -- the machine's call: `primNifStart` (`nargs = 3`, `nifLoadedAt = false`, `retReg = 0`)
  have hri : cl.pB.ri = (P.W g).p0.ri := ((F.table.inv ci0 H.hs).lp _ _ H.call).2.ri
  have hr1_p0 : (P.W g).p0.ri.args.val[1]? = some r1 := by rw [← hri]; exact hr1
  have C := PO g hg ci0 _ cl H.call n0 hcop 49#u32 key r1 hr1_p0 hdesc
  have hprim : P.prog.primOf (P.arch.arg (movePc (R.T.st k.1) cl.pos.val).m 1).toNat =
      some MachEv.primNifStart := by
    obtain ⟨j0, hj0, str, main⟩ := C.desc
    obtain ⟨ms, lr, hm, henv⟩ := BeamcProofs.RouteB.E2.lineRun_of_init (σ := R.T.st) (ev := R.T.ev) (K := j)
      (fun q hq => R.T.step q (hinj.le (by omega))) init (by rw [hsj]; exact stack.1.1) (by rw [hsj]; exact fk)
      (S.facts g hg).code (congrArg (fun s => s.m.pc) hsj) hj0.le str
      (fun l h => by rw [cl.atOp, hcop] at h; cases h)
      (cs.run.noPoll_at_of (op := cl.op) (by simp [MachEv.Prog.opAt, (S.facts g hg).code, cl.atOp]) (by rw [hcop]; simp))
    rw [hsj] at hm henv
    have d := main ms lr (by rw [← hm]; exact henv)
    rw [← hm] at d
    exact d
  obtain ⟨htr, mv', fv', av', hmv', hfv', hav', hun', hret⟩ : tr = [] ∧
      ∃ mv' fv' av',
        FullRepr (heapView P.arch P.prog (movePc (R.T.st k.1) cl.pos.val))
          (MachEv.ctxWord abiReal (movePc (R.T.st k.1) cl.pos.val) (.xReg 0)) mv' ∧
        FullRepr (heapView P.arch P.prog (movePc (R.T.st k.1) cl.pos.val))
          (MachEv.ctxWord abiReal (movePc (R.T.st k.1) cl.pos.val) (.xReg 1)) fv' ∧
        FullRepr (heapView P.arch P.prog (movePc (R.T.st k.1) cl.pos.val))
          (MachEv.ctxWord abiReal (movePc (R.T.st k.1) cl.pos.val) (.xReg 2)) av' ∧
        nifLoadedAt P.runtime (movePc (R.T.st k.1) cl.pos.val).proc.world mv' fv' av' = false ∧
        (R.T.st k'.1).m.regs P.arch.retReg = 0 := by
    have h := sat
    unfold MachEv.RowSat at h
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, w₁, h, -⟩ := h
    rw [sem] at h
    unfold MachEv.RowSem.holds at h
    obtain ⟨htr, -, ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, -, mv', fv', av', hm', hf', ha', hun', hr'⟩⟩ := h
    · exact absurd (hprim.symm.trans h) (by simp [MachEv.primNifStart, MachEv.primGetException])
    · exact absurd (hprim.symm.trans h) (by simp [MachEv.primNifStart, MachEv.primReRaise])
    · exact absurd (hprim.symm.trans h) (by simp [MachEv.primNifStart, MachEv.primIsFunctionArity])
    · exact absurd (hprim.symm.trans h) (by simp [MachEv.primNifStart, MachEv.primHasMapFields])
    · exact absurd (hprim.symm.trans h) (by simp [MachEv.primNifStart, MachEv.primMapGetElements])
    · exact absurd (hprim.symm.trans h) (by simp [MachEv.primNifStart, MachEv.primMapPutAssoc])
    · exact absurd (hprim.symm.trans h) (by simp [MachEv.primNifStart, MachEv.primMapPutExact])
    · exact absurd (hprim.symm.trans h) (by simp [MachEv.primNifStart, MachEv.primUpdateRecord])
    · refine ⟨htr, mv', fv', av', hm', hf', ha', ?_, hr'⟩
      unfold nifLoadedAt
      split
      · rename_i m f n
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, not_and, not_le]
        by_cases h0 : 0 ≤ n
        · by_cases h255 : n ≤ 255
          · exact .inr (hun' h0 h255)
          · exact .inl fun _ => by omega
        · exact .inl fun h => absurd h h0
      · rfl
  have hmv_eq : mv' = mv := FullRepr.functional hmv' hmv
  have hfv_eq : fv' = fv := FullRepr.functional hfv' hfv
  have hav_eq : av' = av := FullRepr.functional hav' hav
  rw [hmv_eq, hfv_eq, hav_eq] at hun'
  -- the source's step
  have hun1 : nifLoadedAt (P.X g).runtime σ1.process.world mv fv av = false := by
    obtain ⟨pending, hap, -⟩ := stack.2.2.1.world
    have hfa := apart k.1 (hin'.le (Nat.le_of_lt hlt))
    have hnf : nifLoadedAt P.runtime σs.process.world mv fv av =
        nifLoadedAt P.runtime (R.T.st k.1).proc.world mv fv av := by
      unfold nifLoadedAt
      split
      · simp only [hfa.nifLoaded _ _ _ hap]
      · rfl
    rw [e4, pk.world]
    exact hnf.trans hun'
  have hstep_ns := step_nifStart (F.edge.rows b' (List.getElem?_eq_some_iff.mp hsb).1) hsb md pc1 hins hds hus hdty
  obtain ⟨σ', hs1, land1, pk1, val⟩ := nifStart_lands hstep_ns safe1 hu0 hu1 hu2 hun1 hds
  have free1 : σ1.frame.caught = none :=
    free_nifStart (F.edge.rows b' (List.getElem?_eq_some_iff.mp hsb).1) hsb md pc1 hins hds hus hdty
      (by rw [e5]; exact pos_quiet S.shared hg F.edge.rows stack.2.2.2.2.2.pos run pk)
  have freeE : σ'.frame.caught = none := by
    cases h : σ'.frame.caught with
    | none => rfl
    | some x => exact absurd (free1.symm.trans (pk1.caught x h)) (by simp)
  -- where it lands
  have fE : (R.T.st k'.1).func = g := cb.func.trans fk
  have pE : (R.T.st k'.1).m.pc = cl.pos.val + 1 := cb.pc
  have nf : ¬ AtFail P (R.T.st k'.1) := by
    rintro ⟨-, q, l', im', K, hpc, ho, hr⟩
    rw [fE] at K
    have hq : q = cl.pos := by
      apply UScalar.eq_of_val_eq
      rw [pE] at hpc
      omega
    subst hq
    rcases K with K | ⟨-, -, htr⟩
    swap
    · exfalso
      unfold mach_verify.segprod.resolver_tramp_at at htr
      obtain ⟨i6, -, htr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp htr
      dsimp only at htr
      by_cases hge6 : i6 ≥ (P.W g).mf.ops.len
      · rw [ite_eq_left hge6] at htr; cases Result.ok_injective htr
      rw [ite_eq_right hge6] at htr
      obtain ⟨_, -, htr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp htr
      obtain ⟨mo, hmo, htr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp htr
      have hmo_eq : mo = .CallRt .Prim n0 := by
        have hat : (P.W g).mf.ops.val[cl.pos.val]? = some (.CallRt .Prim n0) := cl.atOp.trans (congrArg some hcop)
        simp only [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize, alloc.vec.Vec.getElem?_Nat_eq, hat] at hmo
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
  have land : BeamcProofs.RouteB.Checker.RtcallClause.Landed R g k k' :=
    BeamcProofs.RouteB.Checker.RtcallClause.landed_next r.B r.frames r.pc S.thunk F.table S.shared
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
    exact BeamcProofs.RouteB.Checker.StayRunsOf.atrav_next S r hg hop trav ep hI hp hx hl arm he
      ⟨land.stub, land.func, land.prop, land.window⟩ fk cb.frames
  have named : n0 ≠ opt_verify.seg.NONE := by
    rcases (cs.run.rowRoots g cl.pos.val _ hcal (.inl coll)).1 with ⟨_, _, h, -⟩ | ⟨_, _, h, -⟩ | ⟨s', n', h, hn⟩
    · cases h.symm.trans hopP
    · cases h.symm.trans hopP
    · cases Option.some.inj (h.symm.trans hopP)
      exact fun e => hn (by rw [e]; exact BeamcProofs.CertCheck.SegprodSound.seg_none_val)
  have cretEq : cl.pB.ri.cret.val = P.arch.retReg := by
    rw [(F.table.inv ci0 H.hs).lp _ _ H.call |>.2.ri]
    exact S.prod.cret g
  have homes : ∀ r ∈ P.arch.csrs, homeCsr P.arch P.prog (R.T.st k.1) r = eC r := by
    obtain ⟨_, _, _, -, hcr, -⟩ := BS.writes
    have fr := BeamcProofs.CertCheck.OpenTgt.framed_of_roots hcr
      (prim_nif_answer G H.hs ha BS).noNone
      fun h => S.ret.fc.noSave0 g (by rw [frame, h]; rfl)
    rw [x86] at fr
    exact BeamcProofs.RouteB.Checker.CallHomes.homes_bar x86 S.shared hg F S.ret.fc frame R0
      CutStepGlue.gcGrows H ha BS.kind (prim_nif_answer G H.hs ha BS).col fr
  have hna : BeamcProofs.RouteB.Checker.CallResume.NotArith cl := fun s n h => by
    rw [hcop] at h; cases h; exact ⟨nofun, nofun, nofun⟩
  have hnfa : BeamcProofs.RouteB.Checker.CallResume.NotFunArity cl := by
    intro n0' r1' key' h1' h2' h3'
    rw [hcop] at h1'; cases h1'
    rw [hr1] at h2'; cases Option.some.inj h2'
    rw [hdesc] at h3'; cases Result.ok_injective h3'
  refine .returned land (homeCsr P.arch P.prog (R.T.st k'.1)) ?_ (fun ent =>
    entry_inline S x86 cs (t0 := R.T.st k.1) rfl hereS hcal' next sat homes
      (fun h => by rw [coll] at h; cases h) stack.2.1 ent)
  refine BeamcProofs.RouteB.Checker.RtOutExc.runs_prim R0 S hg hI H hna hnfa run stop hsb hins pc1 hs1 rfl (hev.trans htr)
    (BeamcProofs.RouteB.Checker.RtOutMakeFun.stack_makeFun S x86 cs rfl hereS hereE hcal' next (.inr sem) sat stack
      (pk.trans pk1) freeE) ?_
  intro pi ci ar0 w0 t y psT ps' lits ar ar2 st st2 cur cur2 step op imm args H'
  obtain ⟨a2, n2, xs2, ro2, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ha2, B2, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, resInfo2⟩ := prim_nif_pair R0 S hg H' hcop hr1 hdesc al8
    (by have hm := r.mem k.1 (hin'.le (Nat.le_of_lt hlt)); exact fun a h1 h2 y hy1 hy2 => hm.sep.2.2.2.2.2 y (Nat.le_trans h1 hy1) (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hy2 h2) hm.sep.1))
  have hres2 := resInfo2 _ H'.path.2.2.1 H'.facts2.2.2.1
  have heldW : ∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar → ∀ q ∈ bar.results.val,
      ∃ x, BeamcProofs.RouteB.Checker.MachInv.RegHolds st2 x q.val := by
    intro bar hbT q hq
    obtain ⟨_, _, _, coh, -⟩ := id H'.body
    have ba := (BeamcProofs.CertCheck.CutWalk.stop_coh
      (BeamcProofs.CertCheck.Walk.frameStable_walkEnvS _ _ _ _ _ _ _ _ _) H'.iter H'.facts H'.noNew coh).1
    obtain ⟨estp, -⟩ := BeamcProofs.RouteB.Checker.BarTgtRun.barrier_at H'.iter
    have hstp : ((P.X g).segs.val[ci.val]'H'.hs).steps.val[step.val]? = some a2 := by
      simp only [estp]; exact ha2
    exact BeamcProofs.CertCheck.RetWord.result_held H'.hs H'.hpc H'.tgt H'.iter H'.event H'.facts2 ba
      (fun stp h w hw a0 wd hmem => by
        rw [← Option.some.inj (hstp.symm.trans h)] at hw
        by_contra hne
        obtain ⟨p0, hp0, loc⟩ := prim_nif_onlyPlaces (ar := ar) B2 w hw hne
        cases hp0
        obtain ⟨q0, hq0, -⟩ := loc
        cases hq0.symm.trans hmem) hbT hq
  obtain ⟨T, seenB⟩ := prim_nif_tgt R0 S r x86 hg G B hmf frame epo pwo H' hcop named ha2 B2 (Nat.le_of_lt hlt) hin'
    trav' coll cb hret cretEq
    (fun bar hbT q hq => heldW bar hbT q (by rw [hq]; exact List.mem_singleton_self _))
    hres2.1 hres2.2 (BeamcProofs.RouteB.Checker.BarTgtRun.barStackOk_rt S cs hereS fk hopP)
  refine ⟨T, fun bar hbar => .inl ⟨.inl ?_, fun r hr => heldW bar hbar r (by rw [hr]; simp)⟩⟩
  rw [seenB]
  exact callBack_row_bool hsb pc1 hins (by simp [verifierDestinations, hds]) (fun _ _ _ h => by cases h) hdty
    (fun r' hr' q hq => by
      obtain ⟨estp, -⟩ := BeamcProofs.RouteB.Checker.BarTgtRun.barrier_at H'.iter
      obtain ⟨_, _, _, coh, -, -, -, ⟨pf, -⟩, -⟩ := id H'.body
      exact BeamcProofs.CertCheck.CallRet.call_held (R' := Reads.ofState (R.T.st k'.1).m) R0 CutStepGlue.gcGrows H'.path.2.2.1 H'.tgt H'.hpc H'.hs
        (F.fwd ci H'.hs) H'.iter H'.event H'.facts2
        (BeamcProofs.CertCheck.CutWalk.stop_coh
          (BeamcProofs.CertCheck.Walk.frameStable_walkEnvS _ _ _ _ _ _ _ _ _) H'.iter H'.facts H'.noNew
          coh).1
        (BeamcProofs.CertCheck.CallMove.pendFree_stop R0 H'.iter coh.1 pf)
        (cret := UScalar.cast .U32 cl.pB.ri.cret) (fun stp h => by
          have ha2' : ((P.X g).segs.val[ci.val]'H'.hs).steps.val[step.val]? = some a2 := by
            simpa [estp] using ha2
          cases Option.some.inj (ha2'.symm.trans h)
          obtain ⟨_, _, -, hcc, -, -⟩ := B2.writes
          intro w hw hne
          obtain ⟨r0, hr0, hl0⟩ := callClobbers_onlyRets hcc w hw hne
          have hr0' : r0 = UScalar.cast .U32 cl.pB.ri.cret := by
            simpa [Std.Array.make, Array.to_slice] using hr0
          exact ⟨r0, by simp [hr0'], hl0⟩)
        (hret := by
          rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by
            have h := cl.pB.ri.cret.hBounds
            change cl.pB.ri.cret.val < 2 ^ 32
            exact Nat.lt_trans h (by decide))]
          rw [cretEq]
          exact rfl)
        hbar
        (BeamcProofs.CertCheck.NoFresh.noFresh_of_accepted_notMap R0 CutStepGlue.gcGrows H'.path.2.2.1 H'.path.2.1
          H'.tgt H'.hpc H'.hs (F.fwd ci H'.hs) H'.iter H'.event H'.facts2 (by
            rintro ⟨_, h11⟩
            obtain ⟨_, hii', -, -⟩ := BeamcProofs.RouteB.Checker.GuardPreRun.iter_args H'.iter ha2 B2.kind
            obtain ⟨_, _, _, -, -, -, hpk', -⟩ := BeamcProofs.RouteB.E2.prim_desc_before_sound hdesc
            have h1' := prim_key_head hpk'
            rw [← hii', h11] at h1'
            cases h1'))
        r' hr' q hq)
    land1 ⟨.bool false, val, .inl ⟨hret, rfl⟩⟩

end Run

end BeamcProofs.RouteB.Checker.RtOutNifStart
