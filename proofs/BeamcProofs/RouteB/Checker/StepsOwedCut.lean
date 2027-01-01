import BeamcProofs.RouteB.Checker.RtcallCut
import BeamcProofs.RouteB.Checker.StepsOwed

/-!
# CUT `StepsOwe` and `StepW` (`Wall 1 A2`, Fable/Lead Option A)

`StepsOwedCut` threads `BifSync` (explicit `drainPrefix`, never wrapped in `∃`) and
`SafeFromWCut` through `StepFactsCut`, `stepW_of_cut`, and `steps_owed_cut`, consuming
`RtOutCut` from `RtOutApplyEnter`, `RtOutApplyFun`, `RtOutRun`, `RtOutResolver` and calling
`RtcallCut.rtcall_clause_cut`. The strict `StepsOwed.steps_owed` and `WholeStep.stepW_of` are
left untouched.
-/

namespace BeamcProofs.RouteB.Checker.StepsOwedCut

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.CertCheck
open BeamcProofs.CertCheck.CutChecked (EmptyPos OnArm)
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.Opt.FullPassSound (eraseInternalEvents)
open BeamcProofs.RouteB.Checker
open BeamcProofs.RouteB.Checker.AheadStay (KeepsCallers SlotsStay StaysAt)
open BeamcProofs.RouteB.Checker.BarTgtRun (SafeCalls resume_run retsOpen_self)
open BeamcProofs.RouteB.Checker.BranchHopOf (BranchRun cutLabels_of)
open BeamcProofs.RouteB.Checker.CallClause (AtDirect CallHere)
open BeamcProofs.RouteB.Checker.CallResume (NotArith TgtRuns)
open BeamcProofs.RouteB.Checker.CalleeRun (RunSite)
open BeamcProofs.RouteB.Checker.CutUnwind (LocalCheck)
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.CutWholeBoot (BootX)
open BeamcProofs.RouteB.Checker.CutWholeBootRun
open BeamcProofs.RouteB.Checker.CutWholeRuns
open BeamcProofs.RouteB.Checker.CutWholeSync
open BeamcProofs.RouteB.Checker.FollowRun
open BeamcProofs.RouteB.Checker.FollowStub (SoFar abs_run memHere_run)
open BeamcProofs.RouteB.Checker.GcBifRun (BifStat)
open BeamcProofs.RouteB.Checker.GcRun (epochOpens_self)
open BeamcProofs.RouteB.Checker.GcStubRun (StubStat)
open BeamcProofs.RouteB.Checker.GuardPreRun (BifKeys)
open BeamcProofs.RouteB.Checker.HeapMovesRun (MoveStat)
open BeamcProofs.RouteB.Checker.HopLimit (hopRun_of)
open BeamcProofs.RouteB.Checker.HopMachOf (SegStat)
open BeamcProofs.RouteB.Checker.MacroBounds (AtCut InStub)
open BeamcProofs.RouteB.Checker.MidState (movePc)
open BeamcProofs.RouteB.Checker.RaiseClause (RaiseAt RaiseSite)
open BeamcProofs.RouteB.Checker.RtOutApplyMfa (ApplyOk)
open BeamcProofs.RouteB.Checker.RtOutMakeFun (MakeFunOk)
open BeamcProofs.RouteB.Checker.RtOutPrim (PrimOk)
open BeamcProofs.RouteB.Checker.RtOutRun (BifLink BifSync)
open BeamcProofs.RouteB.Checker.RtOutSend (SendCode)
open BeamcProofs.RouteB.Checker.RtcallClause (ArithOut RtAt RtOutCut)
open BeamcProofs.RouteB.Checker.RunGuard (CodeStatic)
open BeamcProofs.RouteB.Checker.StackRun
open BeamcProofs.RouteB.Checker.StepsRun
open BeamcProofs.RouteB.Checker.StoreRun (RunHere StubStore hereAll)
open BeamcProofs.RouteB.Checker.StubRun (stubStore_of)
open BeamcProofs.RouteB.Checker.WholeStep
open BeamcProofs.SsaSym (Sigs)
open BeamcProofs.SsaSym.Ext (AtBarrier ProcKeep Quiet ResVia)
open BeamcProofs.SsaSym.W (Reads)
open BeamcProofs.Sim
open BeamcProofs.Sim.F0.AbiWitness (abiReal)
open BeamcProofs.Spec FullMachine FullSsa
open BeamcProofs.Top

variable {World : Type} {P : WProg World} {mabi : MachEv.Abi} {R : WRun P mabi}

/-- **What `StepWCut` asks of one step**: identical to `WholeStep.StepFacts` except `out`
returns `RtOutCut` (with explicit `drainPrefix`). -/
structure StepFactsCut (R : WRun P mabi)
    (drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop)
    (row : MachEv.AbiRow) (g c k0 : Nat) (π : Nat → Nat) (i : Nat) (p : CPath)
    (eC : Nat → BitVec 64) (pin : EntryPin) (ks : List (Kont World)) (σs : State World) (k : Nat × Nat) (ev : Trace)
    (k' : Nat × Nat) : Prop extends ExitFacts R g c k0 π i p eC pin ks σs k k' where
  homes : P.kind g p i = .call → ∀ r ∈ P.arch.csrs, Callee.homeCsr P.arch P.prog (R.T.st k.1) r = eC r
  site : P.kind g p i = .call → ∀ q f n, AtDirect P g (R.T.st k.1) q f n →
    RunSite P.arch P.prog (movePc (R.T.st k.1) q)
  resume : P.kind g p i = .call → ∀ {pi ci ar0 w0 t y psT ps' lits ar ar2 st st2 cur cur2 step op imm args cl f n},
    CallHere P g c k0 π i p eC pin σs (R.T.st k.1) pi ci ar0 w0 t y psT ps' lits ar ar2 st st2 cur cur2 step op imm
      args cl f n → ∀ ct kr, R.Returns k kr → R.Trav g c k0 (i + 1) (kr, 0) →
    TgtBack P mabi row ⟨g, c, chOf p (i + 1), eC, pin, k0, k, movePc (R.T.st k.1) cl.pos.val, ct⟩ (R.T.st kr) →
    ∀ ts vs, ResTys P ⟨g, c, chOf p (i + 1), eC, pin, k0, k, movePc (R.T.st k.1) cl.pos.val, ct⟩ ts →
    ts = [.Term] →
    (RetRepr (MachEv.heapView P.arch P.prog (R.T.st kr)) ((R.T.st kr).m.regs P.arch.retReg) ts vs ∨
      ((R.T.st kr).m.regs P.arch.retReg = MachEv.theNonValue ∧ LocalCheck P g cl.pos.val)) →
    TgtRuns (P.X g) eC (Callee.homeCsr P.arch P.prog (R.T.st kr)) pin c (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g)
      (push π i (p.choice i)) i σs (R.T.st k.1) (R.T.st kr)
  raise : P.kind g p i = .raise → ∀ ci m (cl : BeamcProofs.CertCheck.SegprodTrace.Call (P.W g).mf (P.W g).sigs
      (P.W g).atoms), (P.W g).C ci m = some cl → ∀ n, cl.op = .CallRt .Raise n →
    RaiseSite P mabi g (movePc (R.T.st k.1) cl.pos.val) (R.T.st k'.1)
  raiseLand : P.kind g p i = .raise → ∀ ci y cl σ1 tr1 cls o x, RaiseAt P g eC pin (R.T.st k.1) ci y cl →
    k.2 = R.E k.1 → BranchRun P R.T.st k.1 →
    ResVia (Quiet (P.X g).f (P.X g).base (P.X g).m) (P.X g).runtime (P.X g).code σs tr1 σ1 → ProcKeep σs σ1 →
    ((P.X g).code.blocks σ1.currentModule)[σ1.frame.point.pc]? = some (.control (.throwException cls o (.constant .nil))) →
    o.read σ1.frame.regs = some x → UnwStacked P mabi R (StackR P mabi R row) σ1 k'.1
  arith : P.kind g p i = .rtcall → ∀ ci y cl, RtAt P g pin (R.T.st k.1) ci y cl → ¬ NotArith cl → k.2 = R.E k.1 →
    (∃ pi ar0 w0 t ch, BeamcProofs.CertCheck.CutChecked.RunAt (P.X g) c (push π i (p.choice i)) i pi ci ar0 w0 t ∧
      t[i]? = some (y.2.2.1.step.val, ch)) →
    ∃ o va vb, BeamcProofs.CertCheck.CallMove.ArithReads (P.X g) pin c (P.W g) (push π i (p.choice i)) i (R.T.st k.1) o va vb ∧
      ArithOut P mabi R (StackR P mabi R row) g c k0 (push π i (p.choice i)) i eC pin ks σs k ev k'
        (movePc (R.T.st k.1) cl.pos.val) o va vb
  out : P.kind g p i = .rtcall → ∀ ci y cl σ1 tr1, RtAt P g pin (R.T.st k.1) ci y cl → NotArith cl → k.2 = R.E k.1 →
    (∃ pi ar0 w0 t ch, BeamcProofs.CertCheck.CutChecked.RunAt (P.X g) c (push π i (p.choice i)) i pi ci ar0 w0 t ∧
      t[i]? = some (y.2.2.1.step.val, ch)) →
    ResVia (Quiet (P.X g).f (P.X g).base (P.X g).m) (P.X g).runtime (P.X g).code σs tr1 σ1 →
    eraseInternalEvents tr1 = [] → AtBarrier (P.X g).f (P.X g).base σ1 → ProcKeep σs σ1 →
    RtOutCut P mabi R drainPrefix (StackR P mabi R row) g c k0 (push π i (p.choice i)) i eC pin ks σs σ1 k ev k'
      (movePc (R.T.st k.1) cl.pos.val)

/-- **`StepWCut` at `StackR`**, lifting the 4 non-`.rtcall` clauses from `wholeChecked` and
calling `RtcallCut.rtcall_clause_cut` for `.rtcall`. -/
theorem stepW_of_cut (R0 : Reads)
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    {row : MachEv.AbiRow} {sigs : Sigs} (S : ProgStat P mabi row sigs) (r : RunStat R)
    (at_ : ∀ g eC pin c π i σs k ev k' ks k0, g < P.nfun → R.Trav g c k0 i k →
      EmptyPos (P.X g) (P.W g) R.Cut c π i k →
      BeamcProofs.CertCheck.CutWalk.Inv (P.X g) eC pin (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g) c π i σs
        (R.T.st k.1) →
      LeftNone (P.X g) c π i → Stacked P mabi R (StackR P mabi R row) eC ks σs k →
      SafeFromWCut P mabi R drainPrefix σs → R.T.hop R.B R.E k ev k' →
      ∀ p ∈ P.paths g, Extends p c π i → OnArm (P.X g) eC pin c π i p (R.T.st k.1) →
        StepFactsCut R drainPrefix row g c k0 π i p eC pin ks σs k ev k') :
    StepWCut P mabi R drainPrefix (StackR P mabi R row) := by
  intro g eC pin c π i σs k ev k' ks k0 hg trav ep hI hno hs hsafe hpx hstep
  have hop : R.T.hop R.B R.E k ev k' := hstep
  have stubB : AtCut P (R.T.st k.1) → ¬ InStub P R.T.st k.1 := fun _ => r.noStub S trav hop
  have F := S.facts g hg
  have G := S.fn g hg
  have CL := cutLabels_of F G.entry
  have br := fun _ : k.2 = R.E k.1 => r.branch S hg trav hop hI hpx
  obtain ⟨p, hp, hx, arm⟩ := ArmPath.arm_path S.facts r.B r.Cut r.E r.frames r.pc S.thunk r.abs hg G.table CL G.room
    G.good G.fwd hop br trav hI (G.grow i) hpx
  have A := at_ g eC pin c π i σs k ev k' ks k0 hg trav ep hI hno hs hsafe hop p hp hx arm
  have ctx : pin.ctx = (R.T.st k.1).proc.ctxAddr := RaisingRun.pinCtx_here F hI hpx
  have M := r.mem k.1 (WTrace.hop_in hop).1
  have M' := r.mem k'.1 (WTrace.hop_in hop).2
  obtain ⟨_, _, _, htbl⟩ := S.tbl
  refine ⟨p, hp, hx, fun hk => ?_, fun hk => ?_, fun hk => ?_, fun hk => ?_, fun hk => ?_⟩
  · rcases Nat.lt_or_ge (i + 1) p.shape.len with hl | hl
    · obtain ⟨_, runs, ent⟩ := A.runs hk hl
      obtain ⟨σs', evs, her, hmv, hrest⟩ := PlainStay.plain_stay S.facts r.B r.Cut r.U r.E r.frames r.pc S.thunk htbl r.abs S.prod S.shared hg G.table
        G.entry G.room F.link F.lits G.fwd hop stubB trav ep hI hno (G.grow i) hp hx hl
        (LeftEnd.src_plain F S.trace G.segs hp hl hk) (fun _ => arm) runs
        (fun _ h => r.opens h _ _) (A.stub hk hl)
        (fun he => ⟨br he, A.next hk hl he⟩) hs.1 (ent hs.2.1) hs.2.2 r.keep
      refine ⟨σs', evs, her, ?_, hrest⟩
      by_cases hsrc : p.shape.src i <;> simp only [hsrc, if_true, if_false] at hmv ⊢
      · exact srcPlus_WCut R hmv
      · exact hmv
    · have hl : ¬ i + 1 < p.shape.len := Nat.not_lt.mpr hl
      obtain ⟨σs', evs, her, hmv, hrest⟩ := EdgeArm.plain_edge R0 CutStepGlue.gcGrows S.facts r.B r.Cut r.U r.E r.frames r.pc S.thunk r.abs S.shared hg
        G.table CL F.link F.lits G.ri G.edge G.fwd S.trace G.segs hop stubB trav ep hI hno br hp hx hl hk
        (by rw [(S.shared g hg).1]; exact M.al8)
        (by rw [(S.shared g hg).1, G.mabi]; exact M'.sep) (by rw [(S.shared g hg).2.1, G.mabi]; exact M'.osep)
        (by rw [(S.shared g hg).2.1]; exact M'.omem) hs.1 hs.2.1 S.ret.nr S.ret.fc hs.2.2
      refine ⟨σs', evs, her, ?_, hrest⟩
      by_cases hsrc : p.shape.src i <;> simp only [hsrc, if_true, if_false] at hmv ⊢
      · exact srcPlus_WCut R hmv
      · exact hmv
  · rcases hk with hk | hk
    · obtain ⟨h, σs', evs, hh, her, hplus, hC⟩ :=
        CallClause.call_clause R0 CutStepGlue.gcGrows S.facts r.B r.Cut r.U r.E r.frames r.pc S.thunk r.abs S.shared
          S.trace S.ret.nr S.call hg G.table G.segs CL G.call G.edge G.ri G.callees G.room G.args
          (fun ci n cl h => (G.rets ci n cl h).imp fun _ h => ⟨h.1, h.2.1⟩) G.tie hop stubB trav ep hI (G.grow i)
          br hp hx hk M.al8 hs ctx (A.site hk) (fun _ _ _ _ => M.sep) (A.resume hk) S.rets (A.homes hk)
          (fun _ h => r.opens h _ _) A.regions ⟨M'.sep, M'.osep, M'.omem⟩
      exact ⟨h, σs', evs, hh, her, srcPlus_WCut R hplus, WContractCut.of_base hC (hsafe.of_srcPlus (srcPlus_WCut R hplus))⟩
    · obtain ⟨h, σs', evs, hh, her, hplus, hC⟩ :=
        TailClause.tail_clause R0 CutStepGlue.gcGrows S.facts r.B r.Cut r.U r.E r.frames r.pc S.thunk r.abs S.shared
          S.trace S.ret.nr S.tail hg G.table G.segs G.fwd CL F.link F.lits G.edge G.ri G.callees G.room G.args hop stubB
          trav ep hI hno (G.grow i) br hp hx hk M.al8
          (fun a h1 h2 y hy1 hy2 => M.sep.2.2.2.2.2 y (Nat.le_trans h1 hy1) (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hy2 h2) M.sep.1)) hs ctx A.regions
          ⟨M'.sep, M'.osep, M'.omem⟩
      exact ⟨h, σs', evs, hh, her, srcPlus_WCut R hplus, WContractCut.of_base hC (hsafe.of_srcPlus (srcPlus_WCut R hplus))⟩
  · obtain ⟨σs', evs, hmv, hout⟩ := RetClause.ret_clause R0 CutStepGlue.gcGrows S.facts r.B r.Cut r.U r.E r.frames r.pc S.thunk r.abs S.shared
      S.trace S.ret (fun g hg => ⟨(S.fn g hg).table, (S.fn g hg).segs, (S.fn g hg).fwd⟩) hg CL F.link F.lits G.edge
      G.room G.rets (S.prod.cret g) G.mabi S.xret hop stubB trav ep hI hno (G.grow i) br hp hx hk M.al8
      (fun a h1 h2 y hy1 hy2 => M.sep.2.2.2.2.2 y (Nat.le_trans h1 hy1) (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hy2 h2) M.sep.1)) hs
      (r.tailXret S hg hop) (RaisingRun.retSafe_of S.prod S.thunk r.frames) (S.rets g hg)
    have hsafe' : SafeFromWCut P mabi R drainPrefix σs' := by
      rcases hmv with hp' | ⟨rfl, -, -⟩
      · exact hsafe.of_srcPlus (srcPlus_WCut R hp')
      · exact hsafe
    refine ⟨σs', evs, hmv.imp (srcPlus_WCut R) id, ?_⟩
    rcases hout with ⟨hex, heq⟩ | ⟨L, hC, heq⟩ | ⟨w, hw, hC, her⟩
    · exact .inl ⟨hex, heq⟩
    · exact .inr (.inl ⟨L, WContractCut.of_base hC hsafe', heq⟩)
    · exact .inr (.inr ⟨w, hw, WContractCut.of_base hC hsafe', her⟩)
  · obtain ⟨b, σs', evs, hmv, heq, L, hC⟩ :=
      RaiseClause.raise_step R0 CutStepGlue.gcGrows S.facts S.unw S.arch S.prod r.B r.Cut r.E r.frames r.pc S.thunk
        r.abs S.shared S.trace S.keep S.exc hg G.table G.segs G.fwd
        (fun g hg => cutLabels_of (S.facts g hg) (S.fn g hg).entry) F.link F.lits G.edge G.room G.args hop stubB trav
        ep hI hno (G.grow i) br hp hx hk M.al8
        (fun a h1 h2 y hy1 hy2 => M.sep.2.2.2.2.2 y (Nat.le_trans h1 hy1) (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hy2 h2) M.sep.1)) (A.raise hk) hs.1.2.2.2.2.1
        (A.raiseLand hk)
    exact ⟨b, σs', evs, hmv.imp (fun h => ⟨h.1, srcPlus_WCut R h.2⟩) id, heq, L,
      WContractCut.of_base hC (by
        rcases hmv with ⟨-, hp'⟩ | ⟨-, rfl, -, -⟩
        · exact hsafe.of_srcPlus (srcPlus_WCut R hp')
        · exact hsafe)⟩
  · exact RtcallCut.rtcall_clause_cut R0 CutStepGlue.gcGrows S.facts S.unw S.arch S.prod r.B r.Cut r.U r.E r.frames r.pc
      S.thunk r.abs S.shared S.trace S.keep S.exc0 (fun g ops h => S.lp g (S.all g ops h))
      (fun g ops h => S.below g (S.all g ops h)) hg G.table G.segs
      (fun g hg => cutLabels_of (S.facts g hg) (S.fn g hg).entry) G.call G.room hop stubB trav ep hI (G.grow i)
      br hs.1.1.1 hp hx hk hs.2.1 S.ret.nr hs.2.2 hsafe hs.1.2.2.2.2.1 hs.1.2.2.2.2.2.pos
      (fun h => G.edge.heap (by rwa [show BeamcCore.CertCheck.ssa_sym.sym.NONE = BeamcCore.Opt.ssa_sym.sym.NONE by
        rw [BeamcCore.CertCheck.ssa_sym.sym.NONE, BeamcCore.Opt.ssa_sym.sym.NONE]]))
      (by rw [(S.shared g hg).1]; exact M.al8)
      (by rw [(S.shared g hg).1]; exact fun a h1 h2 y hy1 hy2 => M.sep.2.2.2.2.2 y (Nat.le_trans h1 hy1) (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hy2 h2) M.sep.1))
      (A.arith hk) (A.out hk) (fun _ h => r.opens h _ _)

/-- **What the steps of a CUT run ask** (`stepW_of_cut`, `stepL_of`). -/
structure StepsOweCut (R : WRun P mabi)
    (drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop)
    (row : MachEv.AbiRow) : Prop where
  keep : ∀ m, InLen R.T.len (m + 1) → StaysAt P (R.T.st m) (R.T.st (m + 1)) →
    KeepsCallers P mabi (R.T.st m) (R.T.st (m + 1))
  slots : SlotsStay R
  step : ∀ g eC pin c π i σs k ev k' ks k0, g < P.nfun → R.Trav g c k0 i k →
    EmptyPos (P.X g) (P.W g) R.Cut c π i k →
    BeamcProofs.CertCheck.CutWalk.Inv (P.X g) eC pin (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g) c π i σs
      (R.T.st k.1) →
    LeftNone (P.X g) c π i → Stacked P mabi R (StackR P mabi R row) eC ks σs k →
    SafeFromWCut P mabi R drainPrefix σs → R.T.hop R.B R.E k ev k' →
    ∀ p ∈ P.paths g, Extends p c π i → OnArm (P.X g) eC pin c π i p (R.T.st k.1) →
      StepFactsCut R drainPrefix row g c k0 π i p eC pin ks σs k ev k'
  left : ∀ g eC pin c π i σs k ev k' ks k0, g < P.nfun → R.Trav g c k0 i k →
    EmptyPos (P.X g) (P.W g) R.Cut c π i k →
    BeamcProofs.CertCheck.CutWalk.Inv (P.X g) eC pin (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g) c π i σs
      (R.T.st k.1) →
    LeftAll (P.X g) c π i → Stacked P mabi R (StackL P mabi (StackR P mabi R row)) eC ks σs k →
    R.T.hop R.B R.E k ev k' → ∀ p ∈ P.paths g, Extends p c π i → OnArm (P.X g) eC pin c π i p (R.T.st k.1) →
      ExitFacts R g c k0 π i p eC pin ks σs k k'

/-- **`StepsOweCut` of a run with its own prophecies**, threading `BifSync` and `safeSync`
to `RtOutApplyEnter.out_applyMfa`, `RtOutApplyFun.out_applyFun`, `RtOutRun.out_direct`,
`RtOutResolver.out_resolver`, and wrapping `out_makeFun`, `out_send`, `out_prim`, `out_packedExport`
in `.base`. -/
theorem steps_owed_cut (R0 : Reads) {row : MachEv.AbiRow} {sigs : Sigs} {cert : MachRel.Cert}
    {s0 : MachEv.State World} {σ0 : State World}
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    (S : ∀ cm ma pw, ProgStat (withProph P cm ma pw) abiReal row sigs) (b : Boot P abiReal cert s0 σ0)
    (G : ∀ g, g < P.nfun → MoveStat P g) (H : ∀ g, g < P.nfun → StubStat P g) (B : ∀ g, g < P.nfun → BifStat P g)
    (SS : ∀ g, g < P.nfun → SegStat P g) {dep : Nat → Nat → Bool} {fl : Nat → Nat → beamc_core.mach.Cond → Bool}
    (cs : CodeStatic P.prog P.tbl dep fl) (x86 : P.arch = MachEv.Arch.x86)
    (frame : ∀ g, g < P.nfun → P.prog.frameSize g = (P.W g).mf.frame_size.val)
    (prop : ∀ g, g < P.nfun → ∀ ci m (cl : BeamcProofs.CertCheck.SegprodTrace.Call (P.W g).mf (P.W g).sigs
      (P.W g).atoms), (P.W g).C ci m = some cl → ∀ n, cl.op = .CallRt .Raise n →
      ∃ (ops : List beamc_core.mach.MachOp) (pcs : List Nat) (l : U32), pcs.length ∈ P.ulens ∧
        P.prog.funcs[g]? = some ops ∧ CutUnwind.PropCode P.arch P.prog g ops pcs ∧ pcs[0]? = some (cl.pos.val + 1) ∧
        ops[cl.pos.val + 1]? = some (.Jmp l))
    {τ : Traj (edgeW P abiReal) s0} (so : SoFar σ0 τ)
    (CS : CallersRun.CallersStat P) {names : List String}
    (BL : RtOutRun.BifLink P names σ0.process.pid)
    (BSync : RtOutRun.BifSync P names σ0.process.pid drainPrefix)
    (SC : RtOutSend.SendCode P) (BK : GuardPreRun.BifKeys P)
    {unpack : BitVec 64 → Option (Nat × Nat × Nat)}
    {exportOf : Nat → Nat → Nat → Option (BitVec 64)} (K : ResolverKey.Keys P unpack exportOf)
    (AL : RtOutApplyMfa.ApplyOk P exportOf) (MF : RtOutMakeFun.MakeFunOk P abiReal) (PO : RtOutPrim.PrimOk P)
    (CF : ∀ g, g < P.nfun → P.prog.funcs[g]? = some (P.W g).mf.ops.val ∧
      PropCodeOf.CodeFacts P.arch P.prog g (P.W g).p0 (P.W g).mf)
    (regs : ∀ g, g < P.nfun → StubStays.RegsAre P.arch (P.W g).p0)
    (U : ∀ (g : Nat) (ops : List beamc_core.mach.MachOp) (n : Nat), P.prog.funcs[g]? = some ops → 0 < n → n ≤ 4 * ops.length + 3 → n ∈ P.ulens)
    (ops : ∀ g pc s sp, P.prog.opAt g pc = some (.CallRt s sp) →
      s = .Yield ∨ s = .GcAlloc ∨ s = .Raise ∨ s = .GrowStack ∨ s = .BifCmp ∨ s = .MakeFun ∨
        s = .ApplyMfa ∨ s = .Prim ∨ s = .BifAdd ∨ s = .BifSub ∨ s = .BifMul ∨ s = .Send ∨ s = .ApplyFun) :
    StepsOweCut (selfRun τ) drainPrefix row := by
  have S0 : ProgStat P abiReal row sigs := S P.cm P.ma P.pw
  have S1 : ProgStat (selfProg τ) abiReal row sigs := S _ _ _
  have stub : StubStore P dep σ0 s0 := stubStore_of S0 x86
  have here : ∀ n, InLen τ.len n → (τ.st n).outcome = .running → RunHere P dep (τ.st n) :=
    fun n hin run => hereAll b S0 G cs x86 frame stub so hin run
  have keep := keep_run rfl b S0 G cs x86 frame stub so
  have slots := slots_run rfl b S0 G cs x86 frame stub so
  obtain ⟨f0, _, _, _, init, -⟩ := b.boot
  have init0 : MachEv.Init P.arch abiReal P.prog f0 (τ.st 0) := by
    rw [τ.start]
    exact init
  have rs : RunStat (selfRun τ) := runStat_self R0 init.2.2.1 init.2.1 (abs_run S b τ) so.stub
    (fun m hin => memHere_run b m hin (so.mem m hin)) so.xret keep slots
  have G1 : ∀ g, g < P.nfun → MoveStat (selfProg τ) g := fun g hg =>
    ⟨(G g hg).hreg, (G g hg).chk, (G g hg).logic⟩
  have H1 : ∀ g, g < P.nfun → StubStat (selfProg τ) g := fun g hg =>
    ⟨(H g hg).mf, (H g hg).fits, (H g hg).frame, (H g hg).regs, (H g hg).still, (H g hg).words, (H g hg).noLoop,
      (H g hg).roomRegs⟩
  have B1 : ∀ g, g < P.nfun → BifStat (selfProg τ) g := fun g hg =>
    ⟨(B g hg).roles, (B g hg).regs, (B g hg).writes, fun h => (B g hg).start h, (B g hg).names⟩
  have SS1 : ∀ g, g < P.nfun → SegStat (selfProg τ) g := fun g hg =>
    ⟨(SS g hg).arch, (SS g hg).real, (SS g hg).hreg, (SS g hg).chk, (SS g hg).nw, (SS g hg).free,
      (SS g hg).keep, (SS g hg).logic, (SS g hg).csrs⟩
  have BL1 : RtOutRun.BifLink (selfProg τ) names σ0.process.pid :=
    ⟨BL.atoms, BL.exports, BL.notApply, BL.apart, BL.code, BL.res, BL.xret0⟩
  have BSync1 : RtOutRun.BifSync (selfProg τ) names σ0.process.pid drainPrefix := ⟨BSync.sync⟩
  have pids : ∀ m, InLen τ.len m → (τ.st m).proc.pid = σ0.process.pid := fun m hin =>
    (PidRun.run_pid τ m hin).trans b.ahead.pid.symm
  have BK1 : GuardPreRun.BifKeys (selfProg τ) := ⟨BK.uniq, BK.direct, BK.native, fun g hg => BK.key g hg,
    fun g hg => BK.atoms g hg⟩
  have K1 : ResolverKey.Keys (selfProg τ) unpack exportOf := ⟨K.sem, K.unpack, fun g hg => K.atoms g hg, K.uniq,
    K.terms, K.fun_, K.entries, K.codes⟩
  have SC1 : RtOutSend.SendCode (selfProg τ) := fun g pc n hop => SC g pc n hop
  have MF1 : RtOutMakeFun.MakeFunOk (selfProg τ) abiReal := fun g hg ci m cl hC n0 o hop hr => by
    obtain ⟨f, n, target, M⟩ := MF g hg ci m cl hC n0 o hop hr
    exact ⟨f, n, target, M.bar, M.src, M.mach⟩
  have PO1 : RtOutPrim.PrimOk (selfProg τ) := fun g hg ci m cl hC n0 hop code key r1 h1 h2 =>
    have M := PO g hg ci m cl hC n0 hop code key r1 h1 h2
    ⟨M.desc, M.count, M.prop, M.updatePayload⟩
  have callers : ∀ m pc cal, InLen τ.len m → P.tbl.calleeAt P.prog (τ.st m).func pc = some cal →
      ¬ CallChecks.Quiet cal → ∀ fr ∈ (τ.st m).frames, (∃ L' ∈ P.ulens, CutUnwind.PropSite P.arch P.prog L' fr ∧
        CutUnwind.RetSite P fr.func fr.retOp) ∨ CutUnwind.LocalCheck P fr.func (fr.retOp - 1) := fun m pc cal hin hc nq =>
    CallersRun.callers_run S0 CS init.2.2.1 init.2.1 (fun k hk =>
      (so.before k hk).pos k (Nat.le_refl k)) so.stub hin hc nq
  have here1 : ∀ n, InLen τ.len n → (τ.st n).outcome = .running → RunHere (selfProg τ) dep (τ.st n) :=
    fun n hin run =>
      have R := here n hin run
      ⟨R.frames, R.probe, R.up, R.heap, R.off, R.bins, R.extra⟩
  have func : ∀ {g eC pin c π i σs} {k : Nat × Nat} {k0}, g < P.nfun →
      BeamcProofs.CertCheck.CutWalk.Inv ((selfProg τ).X g) eC pin ((selfProg τ).cm g k0) ((selfProg τ).ma g k0)
        ((selfProg τ).pw g k0) ((selfProg τ).W g) c π i σs (τ.st k.1) →
      (∃ p ∈ (selfProg τ).paths g, Extends p c π i) → (τ.st k.1).func = g := by
    intro g _ _ _ _ _ _ _ _ hg hI hpx
    obtain ⟨_, _, h⟩ := RaisingRun.tgtPc_here (S1.facts g hg) hI hpx
    exact h.1.trans (S1.shared g hg).2.2.2.2.2
  have exits : ∀ g eC pin c π i σs k ev k' ks k0 σa, g < P.nfun → (selfRun τ).Trav g c k0 i k →
      EmptyPos ((selfProg τ).X g) ((selfProg τ).W g) (selfRun τ).Cut c π i k →
      BeamcProofs.CertCheck.CutWalk.Inv ((selfProg τ).X g) eC pin ((selfProg τ).cm g k0) ((selfProg τ).ma g k0)
        ((selfProg τ).pw g k0) ((selfProg τ).W g) c π i σs ((selfRun τ).T.st k.1) →
      StackR (selfProg τ) abiReal (selfRun τ) row ks σa ((selfRun τ).T.st k.1) →
      (selfRun τ).T.hop (selfRun τ).B (selfRun τ).E k ev k' → ∀ p ∈ (selfProg τ).paths g, Extends p c π i →
      OnArm ((selfProg τ).X g) eC pin c π i p ((selfRun τ).T.st k.1) →
        ExitFacts (selfRun τ) g c k0 π i p eC pin ks σs k k' := by
    intro g eC pin c π i σs k ev k' ks k0 σa hg trav ep hI stack hop p hp hx arm
    obtain ⟨hin, hin'⟩ := WTrace.hop_in hop
    have run : (τ.st k.1).outcome = .running := stack.1.1
    have stays := StubStaysRun.stubStays_run S x86 cs H frame so here hin run
    refine ⟨fun hk hl => ?_, fun _ _ => stays,
      fun hk hl he => PlainLand.next_run S1 rs hg trav hop ep hI hp hx hk hl he,
      fun f hf' fn pc r => regions_run rfl b S0 G cs x86 frame stub so hin' hf' fn pc r⟩
    exact StayRunsOf.runs_of S1 rs x86 hg (G1 g hg) (H1 g hg) (B1 g hg) (frame g hg) cs R0 (epochOpens_self R0 τ) init0
      hop trav ep hI hp hx hk hl arm (fun m hm r => here1 m (InLen.le hin' hm) r) stays
      stack (SS1 g hg) (hopRun_of b so.mem S0.shared hg hop (func hg hI ⟨p, hp, hx⟩))
  refine ⟨fun m h q => ⟨(keep m h q).own, (keep m h q).exc⟩, slots, ?_, ?_⟩
  · intro g eC pin c π i σs k ev k' ks k0 hg trav ep hI _ hs hsafe hop p hp hx arm
    obtain ⟨hin, hin'⟩ := WTrace.hop_in hop
    have stack := hs.1
    have run : (τ.st k.1).outcome = .running := stack.1.1
    have hf : (τ.st k.1).func = g := func hg hI ⟨p, hp, hx⟩
    exact
      { exits g eC pin c π i σs k ev k' ks k0 σs hg trav ep hI stack hop p hp hx arm with
        homes := fun hk => homes_run R0 S1 G1 x86 frame hg hI hp hx hk
        site := fun _ => StepSites.site_of_run (P := selfProg τ) x86 cs.run cs.step (S1.fn g hg).table hf
          (here k.1 hin run).frames
        resume := by
          have safeC : SafeCalls (selfProg τ) g := by
            intro q f n hq nt e
            rcases (cs.run.pushRoots g q (.inl ⟨f, n, hq, nt⟩)).1 with ⟨f', n', h, hn⟩ | ⟨_, _, h, -⟩ | ⟨_, _, h, -⟩
            · cases Option.some.inj (h.symm.trans hq)
              exact hn (by rw [e]; exact BeamcProofs.CertCheck.SegprodSound.seg_none_val)
            · cases h.symm.trans hq
            · cases h.symm.trans hq
          intro _ pi ci ar0 w0 t y psT ps' lits ar ar2 st st2 cur cur2 step op imm args cl f n here ct kr ret trav' back
            ts vs _ one hretW
          exact resume_run R0 CutStepGlue.gcGrows S1 rs x86 hg (G1 g hg) (B1 g hg) (H1 g hg).mf (frame g hg)
            safeC (epochOpens_self R0 τ) (retsOpen_self τ) here ret trav' back one hretW
        raise := fun hk ci m cl hC n hopc => by
          have hopP : P.prog.opAt g cl.pos.val = some (.CallRt .Raise n) := by
            simp only [MachEv.Prog.opAt, (S0.fn g hg).table.code, Option.bind_eq_bind, Option.bind_some]
            exact hopc ▸ cl.atOp
          refine raise_run rfl S1 (s := movePc (τ.st k.1) cl.pos.val) hf hopP stack.1.2 ?_
            (callers k.1 cl.pos.val (.rt .Raise) hin (by
              rw [hf]
              simp only [MachEv.AbiTable.calleeAt, hopP]) (fun h => h))
          obtain ⟨ops, pcs, l, h1, h2, h3, h4, h5⟩ := prop g hg ci m cl hC n hopc
          refine ⟨ops, pcs, l, h1, ?_, ?_, h4, h5⟩
          · show P.prog.funcs[(τ.st k.1).func]? = some ops
            rw [hf]
            exact h2
          · show CutUnwind.PropCode P.arch P.prog (τ.st k.1).func ops pcs
            rw [hf]
            exact h3
        raiseLand := fun _ _ _ _ _ _ _ _ _ A he br run pk at_ read =>
          RaiseHere.unwStacked_raise S1 rs x86 hg (frame g hg) cs here1 hop A he br stack hs.2.1 hs.2.2 run pk hsafe.toSafeFrom at_ read
        arith := fun hk ci y cl A hna he ra => by
          have hl : i + 1 < p.shape.len := by
            have h1 := hx.2.1
            by_contra h
            exact (lastNoCall_of S1.trace g p hp).2 (by rw [show p.shape.len - 1 = i by omega]; exact hk)
          by_cases hm : ∃ n, cl.op = .CallRt .BifMul n
          · obtain ⟨n, hcop⟩ := hm
            exact RtOutMul.out_arith_mul R0 S1 rs x86 hg (G1 g hg) (B1 g hg) (H1 g hg).mf (frame g hg) cs
              (CF g hg).2 (regs g hg) U
              (epochOpens_self R0 τ) (retsOpen_self τ) here1 callers hop trav ep hI hp hx hl hk arm
              stack hs.2.1 hs.2.2 A hcop he ra
          · exact RtOutArith.out_arith R0 S1 rs x86 hg (G1 g hg) (B1 g hg) (H1 g hg).mf (frame g hg) cs
              (CF g hg).2 (regs g hg) U
              (epochOpens_self R0 τ) (retsOpen_self τ) init0 here1 callers hop trav ep hI hp hx hl hk arm
              stack hs.2.1 hs.2.2 A hna (fun n h => hm ⟨n, h⟩) he ra
        out := fun hk ci y cl σ1 tr1 A hna he ra run er1 stop pk => by
          have hl : i + 1 < p.shape.len := by
            have h1 := hx.2.1
            by_contra h
            exact (lastNoCall_of S1.trace g p hp).2 (by rw [show p.shape.len - 1 = i by omega]; exact hk)
          obtain ⟨-, -, -, e4, e5, -⟩ := S1.shared g hg
          have safeSync : ∀ pending w',
              isSyncCallSite ((selfProg τ).X g).code σ1 →
              SyncStep ((selfProg τ).X g).runtime σ1.process.pid ((selfProg τ).X g).prog.f0Adm drainPrefix
                σ1.process.world pending w' →
              BeamcProofs.Top.SafeFrom (FullSsa.step ((selfProg τ).X g).runtime ((selfProg τ).X g).code)
                { σ1 with process := { σ1.process with
                    world := w'
                    mailbox := BeamcProofs.CertCheck.WorldAhead.enqueueAll σ1.process.mailbox pending } } :=
            fun pending w' hat hsync => by
              have hrun' := run
              rw [e4, e5] at hrun'
              have hat' : isSyncCallSite (selfProg τ).code σ1 := by
                rw [e5] at hat; exact hat
              have hsync' : SyncStep (selfProg τ).runtime σ1.process.pid (selfProg τ).prog.f0Adm drainPrefix
                  σ1.process.world pending w' := by
                rw [e4, (S1.shared g hg).2.1] at hsync
                exact hsync
              rw [e4, e5]
              exact ((hsafe.of_resVia hrun').of_sync hat' hsync').toSafeFrom
          rcases A.op with ⟨f, n, e⟩ | ⟨sym, n, e, h1, h2⟩
          swap
          · rcases RtOps.rt_owed (S1.fn g hg).table A hna (fun f pc s sp h => by
              rw [(S1.shared g hg).2.1] at h
              exact ops f pc s sp h) e h1 h2 with rfl | rfl | rfl | rfl | rfl
            · exact .base (RtOutMakeFun.out_makeFun R0 S1 rs x86 hg (G1 g hg) (B1 g hg) (H1 g hg).mf (frame g hg) cs
                (epochOpens_self R0 τ) (retsOpen_self τ) MF1 init0 here1 hop trav ep hI hp hx hl hk arm stack A he ra
                run stop pk e)
            · exact .base (RtOutSend.out_send R0 S1 rs x86 hg (G1 g hg) (B1 g hg) (H1 g hg).mf (frame g hg) cs
                (epochOpens_self R0 τ) (retsOpen_self τ) BL1 SC1 pids here1 callers hop trav ep hI hp hx hl hk arm
                stack hs.2.1 hs.2.2 A he ra run stop pk e)
            · have hopP : P.prog.opAt g cl.pos.val = some (.CallRt .ApplyMfa n) := by
                simp only [MachEv.Prog.opAt, (S0.fn g hg).table.code, Option.bind_eq_bind, Option.bind_some]
                exact e ▸ cl.atOp
              have AL0 := AL g cl.pos.val n (.inl hopP)
              have AL1 : RtOutApplyMfa.ApplyLink (selfProg τ) exportOf :=
                ⟨AL0.nonzero, AL0.function, AL0.missing, AL0.applies, AL0.code0, AL0.lambda, AL0.code, AL0.rows,
                  AL0.codeFun, AL0.rowsFun, AL0.codePacked, AL0.rowsPacked⟩
              exact RtOutApplyEnter.out_applyMfa R0 S1 rs x86 hg (G1 g hg) (B1 g hg) (H1 g hg).mf (frame g hg) cs
                (epochOpens_self R0 τ) (retsOpen_self τ) BL1 BSync1 pids K1 AL1 init0 here1 callers hop trav ep hI hp hx hl hk
                arm stack A he ra run stop pk safeSync e er1 hs.2.1 hs.2.2
                (fun f hf' fn pc r => regions_run rfl b S0 G cs x86 frame stub so hin' hf' fn pc r)
                fun pc r n h => by
                  obtain ⟨_, ⟨q, l, hq, hck⟩, -⟩ := CS.ind g pc r n h
                  rw [← hq]; exact BeamcProofs.RouteB.Checker.OwnCheck.not_localCheck_of_checkAt hck
            · exact .base (RtOutExc.out_prim R0 S1 rs x86 hg (G1 g hg) (B1 g hg) (H1 g hg).mf (frame g hg) (CS.next g hg) cs
                (epochOpens_self R0 τ) (retsOpen_self τ) PO1 init0 callers here1 hop trav ep hI hp hx hl hk arm stack
                hs.2.1 hs.2.2 A he ra run stop pk e)
            · have hopP : P.prog.opAt g cl.pos.val = some (.CallRt .ApplyFun n) := by
                simp only [MachEv.Prog.opAt, (S0.fn g hg).table.code, Option.bind_eq_bind, Option.bind_some]
                exact e ▸ cl.atOp
              have AL0 := AL g cl.pos.val n (.inr (.inl hopP))
              have AL1 : RtOutApplyMfa.ApplyLink (selfProg τ) exportOf :=
                ⟨AL0.nonzero, AL0.function, AL0.missing, AL0.applies, AL0.code0, AL0.lambda, AL0.code, AL0.rows,
                  AL0.codeFun, AL0.rowsFun, AL0.codePacked, AL0.rowsPacked⟩
              exact RtOutApplyFun.out_applyFun R0 S1 rs x86 hg (G1 g hg) (B1 g hg) (H1 g hg).mf (frame g hg) cs
                (epochOpens_self R0 τ) (retsOpen_self τ) BL1 BSync1 pids K1 AL1 init0 here1 callers hop trav ep hI hp hx hl hk
                arm stack A he ra run stop pk e er1 hs.2.1 hs.2.2
                (fun f hf' fn pc r => regions_run rfl b S0 G cs x86 frame stub so hin' hf' fn pc r)
                (fun pc r n h => by
                  obtain ⟨_, ⟨q, l, hq, hck⟩, -⟩ := CS.ind g pc r n h
                  rw [← hq]; exact BeamcProofs.RouteB.Checker.OwnCheck.not_localCheck_of_checkAt hck)
                safeSync
          rcases RtOutRun.thunk_of_call S1 hg (G1 g hg) A e with h | h
          · exact RtOutRun.out_direct R0 S1 rs x86 hg (G1 g hg) (B1 g hg) (H1 g hg).mf (frame g hg) cs
              (epochOpens_self R0 τ) (retsOpen_self τ) BL1 BSync1 pids BK1 init0 here1 callers hop trav ep hI hp hx hl hk arm
              stack hs.2.1 hs.2.2 A he ra run stop pk safeSync e h
          · by_cases hbif : ∀ op imm xs roots ws, cl.r = .Ok (.Step (.Barrier op imm xs roots) ws) →
                op = mach_verify.segprod.B_CALL_BIF
            · exact RtOutResolver.out_resolver R0 S1 rs x86 hg (G1 g hg) (B1 g hg) (H1 g hg).mf (frame g hg) cs
                (epochOpens_self R0 τ) (retsOpen_self τ) BL1 BSync1 pids K1 init0 here1 callers hop trav ep hI hp hx hl hk arm
                stack hs.2.1 hs.2.2 A he ra run stop pk safeSync e h hbif
            · have ⟨op, imm, xs, roots, ws, hr, hne⟩ :
                  ∃ op imm xs roots ws, cl.r = .Ok (.Step (.Barrier op imm xs roots) ws) ∧
                    op ≠ mach_verify.segprod.B_CALL_BIF := by
                by_contra hnone
                exact hbif fun op imm xs roots ws hr => Classical.byContradiction fun hne =>
                  hnone ⟨op, imm, xs, roots, ws, hr, hne⟩
              have hexp : op = mach_verify.segprod.B_CALL_APPLY := by
                have eop := cl.eq
                rw [hr, e] at eop
                obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hbr⟩ :=
                  BeamcProofs.RouteB.E2.one_op_applyMfaPacked_barrier_or_export h eop
                rcases hbr with ⟨hb, -⟩ | ⟨ha, -⟩
                · exact absurd hb hne
                · exact ha
              have AL0 := AL g cl.pos.val n (.inr (.inr ⟨hg, ci, _, cl, _, n, op, imm, xs, roots, ws,
                A.call, rfl, e, h, hr, hexp⟩))
              have AL1 : RtOutApplyMfa.ApplyLink (selfProg τ) exportOf :=
                ⟨AL0.nonzero, AL0.function, AL0.missing, AL0.applies, AL0.code0, AL0.lambda, AL0.code, AL0.rows,
                  AL0.codeFun, AL0.rowsFun, AL0.codePacked, AL0.rowsPacked⟩
              exact .base (RtOutApplyEnter.out_packedExport R0 S1 rs x86 hg (G1 g hg) (B1 g hg) (H1 g hg).mf (frame g hg) cs
                (epochOpens_self R0 τ) (retsOpen_self τ) BL1 BSync1 pids K1 AL1 init0 here1 callers hop trav ep hI hp hx hl hk
                arm stack A he ra run stop pk e h hr hexp er1 hs.2.1 hs.2.2
                (fun f hf' fn pc r => regions_run rfl b S0 G cs x86 frame stub so hin' hf' fn pc r)
                fun pc r n h => by
                  obtain ⟨_, ⟨q, l, hq, hck⟩, -⟩ := CS.ind g pc r n h
                  rw [← hq]; exact BeamcProofs.RouteB.Checker.OwnCheck.not_localCheck_of_checkAt hck) }
  · intro g eC pin c π i σs k ev k' ks k0 hg trav ep hI hleft hs hop p hp hx arm
    obtain ⟨_, stack, -⟩ := hs.1
    exact exits g eC pin c π i σs k ev k' ks k0 _ hg trav ep hI stack hop p hp hx arm

end BeamcProofs.RouteB.Checker.StepsOwedCut
