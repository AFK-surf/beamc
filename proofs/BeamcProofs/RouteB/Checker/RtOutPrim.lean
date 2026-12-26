import BeamcProofs.RouteB.Checker.PrimStep
import BeamcProofs.RouteB.Checker.RtOutMakeFun

/-!
# What a primitive's call did, on the run (`StepFacts.out` at `Prim`; EXC-RAW)

At a `.rtcall` step whose call is `CallRt Prim` the producer took one of the two exception primitives
(`PrimStep.prim_step`), and the source, some signal fetches behind, is at the same one's row (`prim_pair`).

`reRaise_site`: at a `ReRaise` the machine's row and the source's raise the same exception, of the class of the raw stack
trace both read, with the reason both read and no trace. That is `RtcallClause.PrimSite`.

Named premise: `PrimOk`, what the image says of each accepted call: the word it passes names the primitive the producer
read off the descriptor, and what follows a failure is a propagation code.

The consumer is `StepsOwed.steps_owed`.
-/

namespace BeamcProofs.RouteB.Checker.RtOutPrim

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.CertCheck
open BeamcProofs.CertCheck.BifVals (WordIs bar_pair)
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.SegprodTrace
open BeamcProofs.Opt.Extracted.CoreToFullSsa (operand slot blockPc)
open BeamcProofs.Opt.FullPassSound (eraseInternalEvents)
open BeamcProofs.RouteB.Checker.BarTgtRun (barrier_at)
open BeamcProofs.RouteB.Checker.CallClause (BarHere)
open BeamcProofs.RouteB.Checker.CallHomes (bar_at)
open BeamcProofs.RouteB.Checker.CutCompose
open BeamcProofs.RouteB.Checker.CutUnwind (PropCode Loads)
open BeamcProofs.RouteB.Checker.CutUnwindEntry
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.GuardPreRun (iter_args)
open BeamcProofs.RouteB.Checker.PrimStep
open BeamcProofs.RouteB.Checker.RtOutRun (cast64_inj)
open BeamcProofs.RouteB.Checker.WalkStateAt (iter_grow good_of_event)
open BeamcProofs.RouteB.Checker.WholeStep
open BeamcProofs.RouteB.Checker.Walk (WState)
open BeamcProofs.RouteB.E2 (LineRun Straight)
open BeamcProofs.Sim.MachEv (heapView xWord)
open BeamcProofs.Ssa (bind_eq_ok deref_val)
open BeamcProofs.SsaSym (Sigs)
open BeamcProofs.SsaSym.Ext (ResVia Quiet AtBarrier RowsAt RawId step_at safeFrom_now)
open BeamcProofs.SsaSym.W (Reads)
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim

variable {World : Type}

/-! ## The premise -/

/-- **What the image says of one accepted primitive call** `cl` of function `g`, of the code `code`: on every straight run
of the function's own code into the call the descriptor argument names that primitive; and after the call the check
against `0` leads into a propagation code that loads the non-value. -/
structure PrimCall (P : WProg World) (g : Nat) (cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms) (code : U32) : Prop where
  desc : ∃ j : Nat, j < cl.pos.val ∧ Straight (P.W g).mf.ops.val j cl.pos.val ∧
    ∀ (ms : Nat → MState), LineRun (P.W g).mf.ops.val ms j cl.pos.val →
      (ms cl.pos.val).env = P.prog.consts g →
      P.prog.primOf (P.arch.arg (ms cl.pos.val) 1).toNat = some code.val
  prop : ∃ (ops : List beamc_core.mach.MachOp) (pcs : List Nat), P.prog.funcs[g]? = some ops ∧ pcs.length ∈ P.ulens ∧
    PropCode P.arch P.prog g ops pcs ∧ pcs[0]? = some (cl.pos.val + 1) ∧ Loads ops pcs 0 ∧
    ∃ r imm, ops[cl.pos.val + 1]? = some (.CmpRI r imm) ∧ imm.bv.signExtend 64 = 0

/-- **The image's primitives are the producer's** (named premise, of the program): `PrimCall` at every `Prim` call the
producer accepted, of the code whose key its barrier has. -/
def PrimOk (P : WProg World) : Prop :=
  ∀ g, g < P.nfun → ∀ ci m (cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms), (P.W g).C ci m = some cl →
    ∀ n0, cl.op = .CallRt .Prim n0 → ∀ (code : U32) (key : alloc.vec.Vec U64) (r1 : U8),
      (P.W g).p0.ri.args.val[1]? = some r1 →
      mach_verify.segprod.prim_desc_before (P.W g).mf cl.pos r1 = ok (some (code, key)) → PrimCall P g cl code

/-! ## The source's row -/

section Source
variable {X : CutCtx World} {b k : Nat} {sb : BeamcCore.Opt.ssa.SsaBlock} {σ : State World}
  {ds args : alloc.vec.Vec BeamcCore.Opt.ssa.ValId}

/-- The source's code at a `ReRaise` row. -/
theorem step_reRaise (rows : RowsAt X.names X.code X.m X.f X.base X.entry X.link b) (hb : X.f.blocks.val[b]? = some sb)
    (md : σ.currentModule = X.m) (pc : σ.frame.point.pc = blockPc X.f X.base b + k)
    (hk : sb.instrs.val[k]? = some (.Prim ds .ReRaise args none)) :
    FullSsa.step X.runtime X.code σ = FullSsa.execPrim X.runtime σ
      ⟨.reRaise, args.val.map (operand X.entry), ds.val.map (slot X.entry), none⟩ := by
  obtain ⟨blk, rws, hb', hbe, hcode⟩ := rows
  obtain rfl : sb = blk := Option.some.inj (hb.symm.trans hb')
  obtain ⟨-, fwd, -⟩ := BeamcProofs.Opt.Extracted.CoreToFullSsa.blockExt_rows hbe
  obtain ⟨rw', hrw, lowered⟩ := fwd k _ hk
  have e : rw' = .prim ⟨.reRaise, args.val.map (operand X.entry), ds.val.map (slot X.entry), none⟩ := by
    have h : BeamcProofs.Opt.Extracted.CoreToFullSsa.instrExt X.names X.f X.base X.entry (.Prim ds .ReRaise args none)
        X.link (BeamcProofs.Opt.Extracted.CoreToFullSsa.resumeAt X.f X.base X.entry sb k) =
        some (.prim ⟨.reRaise, args.val.map (operand X.entry), ds.val.map (slot X.entry), none⟩) := rfl
    exact Option.some.inj (lowered.symm.trans h)
  rw [step_at (by rw [md, pc]; exact hcode k rw' hrw), e]
  rfl

/-- **`ReRaise` with no handler anywhere** ends the run with the exception of the raw stack trace's class. -/
theorem reRaise_ends {cls : ExcClass} {reason : FullVal}
    (hs : FullSsa.step X.runtime X.code σ = FullSsa.execPrim X.runtime σ
      ⟨.reRaise, args.val.map (operand X.entry), ds.val.map (slot X.entry), none⟩)
    (reads : (args.val.map (operand X.entry)).mapM (FullSsa.Operand.read σ.frame.regs) =
      some [.rawStacktrace cls .nil, reason]) (hn : NoHandlers σ) :
    stepEnds (low X.runtime X.code) σ ([] ++ [.evExit ⟨cls, reason, .nil⟩]) (.exited ⟨cls, reason, .nil⟩) := by
  have h : FullSsa.step X.runtime X.code σ = .done [.evExit ⟨cls, reason, .nil⟩] (.exited ⟨cls, reason, .nil⟩) := by
    have ev : Prim.reRaise.eval X.runtime σ.currentModule σ.process [.rawStacktrace cls .nil, reason] =
        .failed ⟨cls, reason, .nil⟩ σ.process [] := rfl
    rw [hs]
    simp only [FullSsa.execPrim, reads, ev, State.raise, unwind_noHandler σ.stack σ.frame hn.1 hn.2]
    first | done | rfl
  show BeamcProofs.Top.resumeStep (FullSsa.step X.runtime X.code) σ = _
  exact BeamcProofs.Top.resumeStep_done h

end Source

/-! ## The walk at the call -/

/-- `classAtom` names the class. -/
theorem classAtom_inj {a b : ExcClass} (h : Beam.classAtom a = Beam.classAtom b) : a = b := by
  cases a <;> cases b <;> first | rfl | (simp [Beam.classAtom] at h)

section Here
variable {P : WProg World} {mabi : MachEv.Abi} {row : MachEv.AbiRow} {sigs : Sigs} {g c k0 i : Nat} {π : Nat → Nat}
  {p : CPath} {eC : Nat → BitVec 64} {pin : EntryPin} {σs : State World} {σt : MachEv.State World} {pi ci : Usize}
  {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : U64} {t : List (Nat × Nat)} {y : WState}
  {psT ps' : certcheck_mach.path_check.P} {lits : certcheck_word.Lits} {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena}
  {st st2 : certcheck_mach.MState} {cur cur2 : certcheck_mach.Cursor} {step op : U32} {imm : alloc.vec.Vec U64}
  {args : alloc.vec.Vec U32} {cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms}

/-- **The source at a primitive's row**, `σ1`, and what the machine's first x registers hold of the values it reads. -/
structure SrcPrim (P : WProg World) (mabi : MachEv.Abi) (g : Nat) (σ1 : State World) (σt : MachEv.State World)
    (b k : Nat) (sb : BeamcCore.Opt.ssa.SsaBlock) (ds : alloc.vec.Vec BeamcCore.Opt.ssa.ValId)
    (pop : BeamcCore.Opt.ssa.PrimOp) (us : alloc.vec.Vec BeamcCore.Opt.ssa.ValId) : Prop where
  rows : RowsAt (P.X g).names (P.X g).code (P.X g).m (P.X g).f (P.X g).base (P.X g).entry (P.X g).link b
  hb : (P.X g).f.blocks.val[b]? = some sb
  hk : sb.instrs.val[k]? = some (.Prim ds pop us none)
  md : σ1.currentModule = (P.X g).m
  pc : σ1.frame.point.pc = blockPc (P.X g).f (P.X g).base b + k
  raw : BeamcProofs.SsaSym.Ext.RawFlow (P.X g).f
  words : ∀ vs, BeamcProofs.SsaSym.AllTy (P.X g).f us.val .Term →
    (us.val.map (operand (P.X g).entry)).mapM (FullSsa.Operand.read σ1.frame.regs) = some vs →
    ∀ (j : Nat) u v, us.val[j]? = some u → vs[j]? = some v →
      WordIs (P.X g) u (heapView (P.X g).arch (P.X g).prog σt) (xWord mabi σt j) v

/-- **Both sides at a primitive's call** (SAME-REQUEST): the barrier's step, and the source at its row of the same
primitive, with as many operands. -/
theorem prim_pair (R0 : Reads) (S : ProgStat P mabi row sigs) (hg : g < P.nfun)
    (H : BarHere P g c k0 π i p eC pin σs σt pi ci ar0 w0 t y psT ps' lits ar ar2 st st2 cur cur2 step op imm args cl)
    {n0 : U32} (hop : cl.op = .CallRt .Prim n0) (al8 : (σt.m.regs P.arch.heapReg).toNat % 8 = 0) :
    ∃ (a : SymStep) (code nr n : U32) (immB : alloc.vec.Vec U64) (xs : alloc.vec.Vec U32)
      (ro : alloc.vec.Vec opt_verify.seg.Loc) (σ1 : State World) (tr1 : Trace) (b k : Nat)
      (sb : BeamcCore.Opt.ssa.SsaBlock) (ds : alloc.vec.Vec BeamcCore.Opt.ssa.ValId) (pop : BeamcCore.Opt.ssa.PrimOp)
      (us : alloc.vec.Vec BeamcCore.Opt.ssa.ValId),
      ((P.X g).segs.val[ci.val]'H.hs).steps.val[y.2.2.1.step.val]? = some a ∧
      PrimStep (P.W g) cl a code nr n immB xs ro ∧
      ResVia (Quiet (P.X g).f (P.X g).base (P.X g).m) (P.X g).runtime (P.X g).code σs tr1 σ1 ∧
      AtBarrier (P.X g).f (P.X g).base σ1 ∧
      BeamcProofs.Top.SafeFrom (FullSsa.step (P.X g).runtime (P.X g).code) σ1 ∧
      SrcPrim P mabi g σ1 σt b k sb ds pop us ∧ us.val.length = n.val ∧
      ((code = 18#u32 ∧ pop = .GetException ∧ ds.val.length = 3) ∨
        (code = 22#u32 ∧ pop = .ReRaise ∧ ds.val.length = 0)) := by
  have F := S.fn g hg
  have hs := H.hs
  obtain ⟨eA, -⟩ := S.shared g hg
  obtain ⟨-, a, ha⟩ := barrier_at H.iter
  obtain ⟨-, seenA, -⟩ := bar_at H
  obtain ⟨code, nr, n, immB, xs, ro, B⟩ := prim_step (F.table.inv ci hs) (F.table.noErr ci hs) H.call hop ha
  obtain ⟨ar1, hxw, gr⟩ := B.words
  have hxl := (BeamcProofs.CertCheck.SegprodSound.xreg_words_writes hxw).1
  obtain ⟨hopE, hii, hres, nn⟩ := iter_args H.iter ha B.kind
  have hlen : args.val.length = n.val := by
    have h := (BeamcProofs.CertCheck.SameArgs.resolveAll_good R0 hres).1
    rw [deref_val] at h
    exact h.trans hxl
  have pre := (F.grow i pi ci ar0 w0 y psT lits H.path.2.1 H.tgt).trans (iter_grow H.iter (good_of_event H.event)).1
  have hctx : pin.ctx = σt.proc.ctxAddr := by
    obtain ⟨_, _, _, -, -, ⟨h, -⟩, -⟩ := id H.body
    exact h
  obtain ⟨σ1, tr1, run, -, -, md, stop, safe, arms⟩ :=
    bar_pair R0 CutStepGlue.gcGrows H.path.2.1 H.tgt H.hpc hs H.iter H.event
      (fun e => key_ne_prim.2.2.2.1 (e.symm.trans hopE))
      (fun e => absurd (e.symm.trans hopE) (by
        unfold certcheck_mach.path_check.B_TAIL_APPLY; decide)) H.body seenA H.facts H.noNew
      F.call.lk F.call.lf F.call.stat F.call.small F.edge.wf F.edge.heap (by rw [eA]; exact al8) hres nn
      (argWord := fun j => xWord mabi σt j)
      (fun coh e1 _ => BeamcProofs.CertCheck.SameArgs.resolver_words S.call.xr S.call.hoff hxw hres nn H.facts.1
        (gr.1.trans pre) (BeamcProofs.CertCheck.LiveWalk.ovf_of_grows gr F.room) H.facts.2.2.2.1 coh (e1.trans hctx))
  rcases arms with ⟨b, k, sb, ins, key, r, hbop, hbimm, klen, -, -, fin⟩ | ⟨e, -⟩
  swap
  · exact absurd (e.symm.trans hopE) key_ne_prim.2.1
  obtain ⟨ds, pop, us, code', rfl, hkus, hpk, hcase⟩ := key_prim r.hkey (hbop.symm.trans hopE)
  -- one key, so one code
  obtain ⟨r1, -, hdesc⟩ := B.desc
  obtain ⟨_, _, _, -, -, -, hpk', -⟩ := BeamcProofs.RouteB.E2.prim_desc_before_sound hdesc
  have ec : code' = code := by
    have h1 := prim_key_head hpk
    have h2 := prim_key_head hpk'
    rw [← hbimm, hii, h2] at h1
    exact cast64_inj (Option.some.inj h1).symm
  subst ec
  refine ⟨a, code', nr, n, immB, xs, ro, σ1, tr1, b, k, sb, ds, pop, us, ha, B, run, stop, safe,
    ⟨r.code, r.hb, r.hk, md, r.pc, r.raw, fun vs ty reads => ?_⟩, by rw [← hkus, ← klen]; exact hlen, ?_⟩
  · have h := fin.2 vs (fun _ h => by rw [hkus] at h; exact h) (by rw [hkus]; exact ty) (by rw [hkus]; exact reads)
    rw [hkus] at h
    exact h
  · -- the code is the primitive's
    have cc := BeamcProofs.SsaSym.Ext.prim_key_exc hpk
    rcases B.row with ⟨h, -⟩ | ⟨h, -⟩
    · refine .inl ⟨h, cc.1 h, ?_⟩
      rcases hcase with ⟨-, l⟩ | ⟨e, -⟩
      · exact l
      · cases (cc.1 h).symm.trans e
    · refine .inr ⟨h, cc.2 h, ?_⟩
      rcases hcase with ⟨e, -⟩ | ⟨-, l⟩
      · cases (cc.2 h).symm.trans e
      · exact l

/-- **The row at a `ReRaise` raises what the source raises.** `named`: the descriptor argument names `ReRaise`. -/
theorem reRaise_raises (S : ProgStat P mabi row sigs) (hg : g < P.nfun) {σ1 : State World} {b k : Nat}
    {sb : BeamcCore.Opt.ssa.SsaBlock} {ds us : alloc.vec.Vec BeamcCore.Opt.ssa.ValId}
    (Q : SrcPrim P mabi g σ1 σt b k sb ds .ReRaise us)
    (safe : BeamcProofs.Top.SafeFrom (FullSsa.step (P.X g).runtime (P.X g).code) σ1) (hn : NoHandlers σ1)
    (named : P.prog.primOf (P.arch.arg σt.m 1).toNat = some 22) :
    RowRaises P mabi (P.tbl.row (.rt .Prim)) σ1 σt := by
  obtain ⟨eA, eP, -, e4, e5, -⟩ := S.shared g hg
  have sem : (P.tbl.row (.rt .Prim)).sem = .prim := by
    obtain ⟨thunkOf, unpack, exportOf, htbl⟩ := S.tbl
    rw [htbl]
    rfl
  obtain ⟨tv, rv, eus, ht, hr, tyT, tyR⟩ :=
    Q.raw.reraise sb (List.mem_of_getElem? Q.hb) ds us none (List.mem_of_getElem? Q.hk)
  have hstep := step_reRaise Q.rows Q.hb Q.md Q.pc Q.hk
  obtain ⟨vs, reads⟩ : ∃ vs, (us.val.map (operand (P.X g).entry)).mapM (FullSsa.Operand.read σ1.frame.regs) =
      some vs := by
    cases h : (us.val.map (operand (P.X g).entry)).mapM (FullSsa.Operand.read σ1.frame.regs) with
    | some vs => exact ⟨vs, rfl⟩
    | none =>
      refine absurd ?_ (safeFrom_now safe)
      rw [hstep]
      simp only [FullSsa.execPrim, h]
  have len : vs.length = 2 := by
    rw [(BeamcProofs.CertCheck.SameArgs.reads_at reads).1, eus]
    rfl
  obtain ⟨v0, v1, rfl⟩ := List.length_eq_two.mp len
  have ty : BeamcProofs.SsaSym.AllTy (P.X g).f us.val .Term := by
    rw [eus]
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact tyT
    · obtain rfl := List.mem_singleton.mp hv
      exact tyR
  obtain ⟨y0, -, w0, f0⟩ := Q.words _ ty reads 0 tv v0 (by rw [eus]; rfl) rfl
  obtain ⟨y1, w1, -, f1⟩ := Q.words _ ty reads 1 rv v1 (by rw [eus]; rfl) rfl
  obtain ⟨cls, rest, h0, h0', -⟩ := w0 ht
  cases Option.some.inj h0
  cases Option.some.inj h0'
  obtain rfl := w1 hr
  have xr : 16 ≤ mabi.xRegs := S.call.xr
  rw [eA, eP, MachEv.xWord_lt (i := 0) (by omega)] at f0
  rw [eA, eP, MachEv.xWord_lt (i := 1) (by omega)] at f1
  refine ⟨by rw [sem]; nofun, fun tr σt' sat => ?_⟩
  unfold MachEv.RowSat at sat
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, w₁, hh, -⟩ := sat
  rw [sem] at hh
  unfold MachEv.RowSem.holds at hh
  obtain ⟨htr, -, ⟨h, -⟩ | ⟨-, -, cls', reason, ⟨rest', -, r0⟩, r1, hret, exc⟩⟩ := hh
  · exact absurd (named.symm.trans h) (by simp [MachEv.primGetException])
  have e0 := FullRepr.functional r0 f0
  simp only [FullVal.tuple.injEq, List.cons.injEq, FullVal.atom.injEq] at e0
  obtain rfl := classAtom_inj e0.2.1
  obtain rfl := FullRepr.functional r1 f1
  refine ⟨hret, _, [], by rw [htr], ?_, exc⟩
  have h := reRaise_ends hstep reads hn
  rwa [e4, e5] at h

end Here

/-! ## The call -/

section Run
open BeamcProofs.CertCheck.CallMove
open BeamcProofs.CertCheck.CutChecked
open BeamcProofs.RouteB.Checker.BranchHopOf
open BeamcProofs.RouteB.Checker.CutUnwind (PropSite)
open BeamcProofs.RouteB.Checker.EmptySteps
open BeamcProofs.RouteB.Checker.GcRun (row_run)
open BeamcProofs.RouteB.Checker.MacroBounds
open BeamcProofs.RouteB.Checker.MidState (movePc)
open BeamcProofs.RouteB.Checker.RetSiteOf (CallOp retSite_of NextOk)
open BeamcProofs.RouteB.Checker.RtcallClause
open BeamcProofs.RouteB.Checker.RtOutRun (bar_here)
open BeamcProofs.RouteB.Checker.RunGuard (CodeStatic)
open BeamcProofs.RouteB.Checker.StackRun
open BeamcProofs.RouteB.Checker.StayRunsOf (macro_at)
open BeamcProofs.RouteB.Cut.Word (sil_det)
open BeamcProofs.Sim.F0.AbiWitness (abiReal)
open BeamcProofs.SsaSym.Ext (ProcKeep)
open BeamcProofs.Top (InLen)

variable {P : WProg World} {row : MachEv.AbiRow} {sigs : Sigs} {R : WRun P abiReal}

set_option maxHeartbeats 1000000 in
/-- **What a primitive's call is**: a `ReRaise`, which raised (`PrimSite`), or a `GetException`, the source at its row. -/
theorem prim_site (R0 : Reads) (S : ProgStat P abiReal row sigs) (r : RunStat R) {g : Nat} (hg : g < P.nfun)
    (nx : ∀ (ci : Usize) (h : ci.val < (P.X g).segs.val.length), NextOk (P.X g).segs.val[ci.val])
    {dep : Nat → Nat → Bool} {fl : Nat → Nat → beamc_core.mach.Cond → Bool} (cs : CodeStatic P.prog P.tbl dep fl)
    (PO : PrimOk P) {f0 : Nat} (init : MachEv.Init P.arch abiReal P.prog f0 (R.T.st 0))
    (callers : ∀ m pc cal, InLen R.T.len m → P.tbl.calleeAt P.prog (R.T.st m).func pc = some cal →
      ¬ CallChecks.Quiet cal → ∀ fr ∈ (R.T.st m).frames, ∃ L' ∈ P.ulens, PropSite P.arch P.prog L' fr ∧
        RetSite P fr.func fr.retOp)
    {c k0 i : Nat} {k k' : Nat × Nat} {ev : List (semM P abiReal).Ev} (hop : R.T.hop R.B R.E k ev k')
    (trav : R.Trav g c k0 i k) {π : Nat → Nat} {eC : Nat → BitVec 64} {pin : EntryPin} {σs : State World}
    (hI : BeamcProofs.CertCheck.CutWalk.Inv (P.X g) eC pin (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g) c π i σs
      (R.T.st k.1))
    {p : CPath} (hp : p ∈ P.paths g) (hx : Extends p c π i) (hl : i + 1 < p.shape.len) (hk : P.kind g p i = .rtcall)
    {ks : List (Kont World)} (stack : StackR P abiReal R row ks σs (R.T.st k.1)) {ci : Usize} {y : WState}
    {cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms} {σ1 : State World} {tr1 : Trace}
    (A : RtAt P g pin (R.T.st k.1) ci y cl) (he : k.2 = R.E k.1)
    (ra : ∃ pi ar0 w0 t ch, RunAt (P.X g) c (push π i (p.choice i)) i pi ci ar0 w0 t ∧
      t[i]? = some (y.2.2.1.step.val, ch))
    (run : ResVia (Quiet (P.X g).f (P.X g).base (P.X g).m) (P.X g).runtime (P.X g).code σs tr1 σ1)
    (stop : AtBarrier (P.X g).f (P.X g).base σ1) (pk : ProcKeep σs σ1) {n0 : U32} (hcop : cl.op = .CallRt .Prim n0) :
    PrimSite P abiReal R (movePc (R.T.st k.1) cl.pos.val) σ1 ∨
      ∃ b kb sb ds us, SrcPrim P abiReal g σ1 (movePc (R.T.st k.1) cl.pos.val) b kb sb ds .GetException us ∧
        ds.val.length = 3 := by
  have F := S.fn g hg
  obtain ⟨-, -, -, -, -, eF⟩ := S.shared g hg
  have fk : (R.T.st k.1).func = g := A.pos.1.trans eF
  have ft : (movePc (R.T.st k.1) cl.pos.val).func = g := fk
  obtain ⟨hlt, hin', -, -⟩ := macro_at r hop he
  have hin : InLen R.T.len k.1 := hin'.le (Nat.le_of_lt hlt)
  have br := r.branch S hg trav hop hI ⟨p, hp, hx⟩
  have ops : CallOp cl.op := .inl ⟨.Prim, n0, hcop, .inr trivial⟩
  have hopP : P.prog.opAt g cl.pos.val = some (.CallRt .Prim n0) := by
    simp only [MachEv.Prog.opAt, F.table.code, Option.bind_eq_bind, Option.bind_some]
    exact cl.atOp.trans (congrArg some hcop)
  have hcal : P.tbl.calleeAt P.prog g cl.pos.val = some (.rt .Prim) := by
    simp [MachEv.AbiTable.calleeAt, hopP]
  obtain ⟨j, tr, hkj, -, hinj, hsj, -, -, -⟩ := row_run S r hg hop he br A.pos A.call hcal
    (by rintro (h | h) <;> cases h)
  -- both sides at the call
  obtain ⟨pi0, ci0, ar00, w00, t0, y0, psT0, ps0, lits0, arA, arB, stA, stB, curA, curB, step0, op0, imm0, args0, H⟩ :=
    bar_here S hg hp hx hl hk hI A ra
  obtain ⟨a, code, nr, n, immB, xs, ro, σ1', tr1', b, kb, sb, ds, pop, us, -, B, run', stop', safe, Q, -, hcase⟩ :=
    prim_pair R0 S hg H hcop (r.mem k.1 hin).al8
  obtain ⟨eσ, -⟩ := sil_det run' run stop' stop
  rw [eσ] at safe Q
  have Q : SrcPrim P abiReal g σ1 (movePc (R.T.st k.1) cl.pos.val) b kb sb ds pop us :=
    ⟨Q.rows, Q.hb, Q.hk, Q.md, Q.pc, Q.raw, Q.words⟩
  rcases hcase with ⟨-, rfl, h3⟩ | ⟨rfl, rfl, -⟩
  · exact .inr ⟨b, kb, sb, ds, us, Q, h3⟩
  -- a `ReRaise`
  refine .inl ?_
  obtain ⟨r1, hr1, hdesc⟩ := B.desc
  have C := PO g hg ci _ cl A.call n0 hcop 22#u32 immB r1 hr1 hdesc
  have named : P.prog.primOf (P.arch.arg (movePc (R.T.st k.1) cl.pos.val).m 1).toNat = some 22 := by
    obtain ⟨j0, hj0, str, main⟩ := C.desc
    obtain ⟨ms, lr, hm, henv⟩ := BeamcProofs.RouteB.E2.lineRun_of_init (σ := R.T.st) (ev := R.T.ev) (K := j)
      (fun q hq => R.T.step q (hinj.le (by omega))) init (by rw [hsj]; exact stack.1.1) (by rw [hsj]; exact fk)
      (S.facts g hg).code (congrArg (fun s => s.m.pc) hsj) hj0.le str
      (fun l h => by
        rw [cl.atOp, hcop] at h
        cases h)
      (fun cal h => cs.run.noPoll _ _ _ h)
    rw [hsj] at hm henv
    have d := main ms lr (by rw [← hm]; exact henv)
    rw [← hm] at d
    exact d
  have hopS : P.prog.opAt (movePc (R.T.st k.1) cl.pos.val).func (movePc (R.T.st k.1) cl.pos.val).m.pc =
      some (.CallRt .Prim n0) := by
    rw [ft]
    exact hopP
  obtain ⟨l, _, K, -, -⟩ := B.check
  have st : StepAt P g cl.pos.val := by
    obtain ⟨hs, a', _, _, _, _, ha', -⟩ := A.bar
    exact ⟨hg, ci, hs, _, cl, (List.getElem?_eq_some_iff.mp ha').1, A.call, rfl, fun l h => by
      rw [hcop] at h
      cases h⟩
  refine ⟨⟨n0, hopS⟩, ?_, fun m hm e h => ?_, ?_, ?_, ?_⟩
  · obtain ⟨thunkOf, unpack, exportOf, htbl⟩ := S.tbl
    rw [htbl]
    rfl
  · obtain ⟨op, ho, hs⟩ := r.stub m hm h
    have ho' : P.prog.opAt (R.T.st m).func (R.T.st m).m.pc = some op := ho
    rw [e, hopS] at ho'
    cases ho'
    rcases hs.2.2.2.2.2 _ _ rfl with h | h <;> cases h
  · obtain ⟨ops, pcs, h1, h2, h3, h4, h5, h6⟩ := C.prop
    refine ⟨ops, pcs, ⟨h2, ?_, ?_, h4, stack.1.2, ?_⟩, h5, h6⟩
    · show P.prog.funcs[(R.T.st k.1).func]? = some ops
      rw [fk]
      exact h1
    · show PropCode P.arch P.prog (R.T.st k.1).func ops pcs
      rw [fk]
      exact h3
    · exact callers k.1 cl.pos.val (.rt .Prim) hin (by rw [fk]; exact hcal) (fun h => h)
  · show RetSite P (R.T.st k.1).func (cl.pos.val + 1)
    rw [fk]
    exact retSite_of F.table hg nx K cl.atOp ops st
  · exact reRaise_raises S hg Q safe (stack.2.2.2.2.1.keep pk.handlers pk.stack) named

end Run

end BeamcProofs.RouteB.Checker.RtOutPrim
