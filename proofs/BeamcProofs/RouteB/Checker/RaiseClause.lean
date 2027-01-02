import BeamcProofs.RouteB.Checker.RaiseArm
import BeamcProofs.RouteB.Checker.RetClause

/-!
# `StepW`'s `.raise` clause, assembled (WHOLE-STEP; LV)

At a `.raise` step the walk is at its path's `End` (`RetClause.end_here`) and the call that pushed it is a
`CallRt Raise` (`EndKind.op_raise`). The source runs silently to its raise, whose class and reason the argument
registers hold (`RaiseVals.raise_vals`); the machine unwinds to the first frame's propagation code (`RaiseArm.raise_clause`).

Named premises: `RetClause.ret_clause`'s; `RaiseSite`: the raise's row, the propagation block after it and the callers'
return points at the machine's `CallRt Raise` (RAISE-PROP-CODE, SCOPE-LANDING-PENDING, R-RT-Raise, ABI table); `nh`: the
source has no handler (N1); `land`: the callers and the entry words where the machine is after the row, the source at
its raise (`UnwStacked`, CUT-WORLD-AHEAD), of what the walk says of the machine at the call (`RaiseAt`;
`RaiseHere.unwStacked_raise`).
-/

namespace BeamcProofs.RouteB.Checker.RaiseClause

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.CertCheck
open BeamcProofs.CertCheck.BarStepOnce (SegFwd)
open BeamcProofs.CertCheck.CutChecked (EmptyPos)
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.SegprodTrace
open BeamcProofs.RouteB.Checker.AbsorbedOf (TableOf)
open BeamcProofs.RouteB.Checker.BranchHopOf
open BeamcProofs.RouteB.Checker.CutUnwind
open BeamcProofs.RouteB.Checker.CutUnwindEntry
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.EdgeArm (EdgeStat)
open BeamcProofs.RouteB.Checker.EmptyCall (SegsOk)
open BeamcProofs.RouteB.Checker.EmptySteps
open BeamcProofs.RouteB.Checker.EndKind
open BeamcProofs.RouteB.Checker.MacroBounds
open BeamcProofs.RouteB.Checker.MacroWindow (ProducerOf)
open BeamcProofs.RouteB.Checker.MidState (movePc)
open BeamcProofs.RouteB.Checker.RetClause
open BeamcProofs.RouteB.Checker.UnwindPos
open BeamcProofs.RouteB.Checker.WalkPos (FnFacts)
open BeamcProofs.RouteB.Checker.WalkReach (AbsorbedAt)
open BeamcProofs.SsaSym.Ext (ResVia Quiet ProcKeep)
open BeamcProofs.SsaSym.W (Reads)
open BeamcProofs.Top (InLen)
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim

variable {World : Type} {P : WProg World} {mabi : MachEv.Abi} {R : WRun P mabi}
  {Stack : List (Kont World) → State World → MachEv.State World → Prop}

/-- **The machine at a `CallRt Raise`** `s`, whose step ends in `s'`: the row is the raising one, collects nothing and
keeps no pending exit; the frame's propagation block follows; every caller returns to a point with a check. -/
structure RaiseSite (P : WProg World) (mabi : MachEv.Abi) (g : Nat) (s s' : MachEv.State World) : Prop where
  row : ∃ cal, P.tbl.calleeAt P.prog g s.m.pc = some cal ∧ ¬ CutWhole.ResolverCallee cal ∧
    (P.tbl.row cal).resumes = .next ∧ (P.tbl.row cal).sem = .raise ∧ (P.tbl.row cal).collects = false ∧
    ((P.tbl.row cal).TouchesBuf mabi s.m → MachEv.XExtraSep mabi P.prog s)
  prop : ∃ (ops : List beamc_core.mach.MachOp) (pcs : List Nat) (l : U32), pcs.length ∈ P.ulens ∧
    P.prog.funcs[s.func]? = some ops ∧ PropCode P.arch P.prog s.func ops pcs ∧ pcs[0]? = some (s.m.pc + 1) ∧
    ops[s.m.pc + 1]? = some (.Jmp l)
  quiet : s.proc.pendingExit = none
  callers : ∀ fr ∈ s.frames, (∃ L' ∈ P.ulens, PropSite P.arch P.prog L' fr ∧ RetSite P fr.func fr.retOp) ∨ LocalCheck P fr.func (fr.retOp - 1)
  trace : ∃ st, mabi.traceRepr (MachEv.heapView P.arch P.prog s') (MachEv.ctxWord mabi s' .excTrace)
    s'.proc.excTrace st

/-- **The walk at a `CallRt Raise`** `cl` the machine `s` has not run yet: its position, and the entry words at the
callee-saved registers' homes if the frame is up (`csr_raise_ok`; x86-64). -/
structure RaiseAt (P : WProg World) (g : Nat) (eC : Nat → BitVec 64) (pin : EntryPin) (s : MachEv.State World)
    (ci : Usize) (y : BeamcProofs.RouteB.Checker.Walk.WState) (cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms) :
    Prop where
  pos : TgtPc (P.X g) (P.W g) pin ci s y
  call : (P.W g).C ci y.2.2.1.step.val = some cl
  op : ∃ n, cl.op = .CallRt .Raise n
  homes : BeamcProofs.CertCheck.RaiseHomes.SavedUp (P.X g).abi.csr_slots.val P.prog s pin.sp →
    ∀ r ∈ MachEv.Arch.x86.csrs, Callee.homeCsr MachEv.Arch.x86 P.prog s r = eC r

/-- **`StepW`'s `.raise` clause.** -/
theorem raise_step (R0 : Reads) (gcG : GcGrows) (fn : ∀ g, g < P.nfun → FnFacts P g) (hP : P.unw = unwW P mabi)
    (hA : UnwArch P.arch P.prog) (hW : ProducerOf P) (hRB : R.B = B P R.T.st) (hC : R.Cut = CutAt P R.T.st)
    (hE : R.E = E P R.T.st R.T.len) (h0 : (R.T.st 0).frames = []) (hz : (R.T.st 0).m.pc = 0)
    (thunk : ∀ f, mach_verify.segprod.THUNK_APPLY_MFA_PACKED = ok f → P.tbl.thunkOf f.val = some .applyMfaPacked)
    (abs : ∀ g, g < P.nfun → ∀ i, InLen R.T.len (i + 1) → ¬ B P R.T.st (i + 1) → AbsorbedAt P R.T.st g i)
    (Sh : P.Shared) (tr : P.TraceOk) (keep : RowKeepsNoExit P.arch mabi P.prog P.runtime P.tbl)
    (hxc : ∀ {cl cls}, BeamcProofs.Opt.Extracted.CoreToFullSsa.exceptionClass cl = some cls →
      mabi.excClassOf (BitVec.ofNat 64 cl.val) = some cls)
    {g : Nat} (hg : g < P.nfun) (T : TableOf P g) (segs : SegsOk P g)
    (sf : ∀ (ci : Usize) (hs : ci.val < (P.X g).segs.val.length), SegFwd (P.X g).segs.val[ci.val])
    (CL : ∀ g, g < P.nfun → CutLabels P g) (lk : (P.X g).LinkOk) (lf : (P.X g).LitFacts)
    {sigs : BeamcProofs.SsaSym.Sigs} (S : EdgeStat (P.X g) sigs) (no : (P.W g).arF.overflow = false)
    (args0 : ∀ ci n (cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms), (P.W g).C ci n = some cl →
      cl.pB.ri.args.val.map (·.val) = P.arch.cArgs)
    {k k' : Nat × Nat} {ev : List (semM P mabi).Ev} (hop : R.T.hop R.B R.E k ev k') {k0 c i : Nat}
    (stubB : AtCut P (R.T.st k.1) → ¬ InStub P R.T.st k.1) (trav : R.Trav g c k0 i k) {π : Nat → Nat}
    (ep : EmptyPos (P.X g) (P.W g) R.Cut c π i k) {eC : Nat → BitVec 64} {pin : EntryPin} {σs : State World}
    (hI : BeamcProofs.CertCheck.CutWalk.Inv (P.X g) eC pin (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g) c π i σs
      (R.T.st k.1)) (hno : LeftNone (P.X g) c π i)
    (pre : ∀ pi ci ar0 w0 y psT lits, Accepted (P.X g) pi ci ar0 w0 → TgtAt (P.X g) pi ci ar0 w0 i y psT lits →
      (P.W g).arF.nodes.val <+: y.1.nodes.val)
    (br : k.2 = R.E k.1 → BranchRun P R.T.st k.1) {p : CPath} (hp : p ∈ P.paths g) (hx : Extends p c π i)
    (hk : P.kind g p i = .raise) (al8 : ((R.T.st k.1).m.regs P.arch.heapReg).toNat % 8 = 0)
    (hnc : ∀ a, (R.T.st k.1).proc.youngLo.toNat ≤ a → a + 8 ≤ ((R.T.st k.1).m.regs P.arch.heapReg).toNat →
      ∀ y, a ≤ y → y < a + 8 → (R.T.st k.1).proc.ctxAddrs y = false)
    (site : ∀ ci m (cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms), (P.W g).C ci m = some cl → ∀ n,
      cl.op = .CallRt .Raise n → RaiseSite P mabi g (movePc (R.T.st k.1) cl.pos.val) (R.T.st k'.1))
    (nh : RaiseLand.StackLand P.code σs)
    (land : ∀ ci y cl σ1 tr1 cls o x, RaiseAt P g eC pin (R.T.st k.1) ci y cl → k.2 = R.E k.1 →
      BranchRun P R.T.st k.1 →
      ResVia (Quiet (P.X g).f (P.X g).base (P.X g).m) (P.X g).runtime (P.X g).code σs tr1 σ1 →
      ProcKeep σs σ1 → ((P.X g).code.blocks σ1.currentModule)[σ1.frame.point.pc]? =
        some (.control (.throwException cls o (.constant .nil))) → o.read σ1.frame.regs = some x →
      UnwStacked P mabi R Stack σ1 k'.1) :
    RaiseTo P mabi R Stack σs k ev k' := by
  have F := fn g hg
  obtain ⟨pi, ci, ar0, w0, t, y, psT, lits, ar, st, stp, e, a, cl, H⟩ :=
    end_here F T tr segs hI hp hx (.inr (.inr hk))
  rw [hk] at H
  have en := F.ends ci H.hs
  obtain ⟨n, hr⟩ := op_raise (T.inv ci H.hs) en H.step H.isEnd H.call H.kind
  have nop : ∀ {o : beamc_core.mach.MachOp}, cl.op = o → o ≠ .CallRt .Raise n → False := fun h hn =>
    hn (h.symm.trans hr)
  have he : k.2 = R.E k.1 := StepArm.macro_at fn hW.ops hRB hC hE abs (EmptyMoved.hnd_of hW (τ := EmptyWire.trajOf R)) (EmptyMoved.htr_of hW h0 hz (τ := EmptyWire.trajOf R)) hg (CL g hg) stubB sf trav hop hI ep H.path H.here H.call
    (fun _ h => nop h nofun) (fun _ _ h => nop h nofun)
    (fun h => by rcases h with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, _, h, -⟩ <;> exact nop h nofun)
    (fun _ => by
      obtain ⟨c1, hc1, o, -⟩ := (T.inv ci H.hs).get _ _ H.step
      rw [H.call] at hc1; cases hc1
      have hlen : cl.pA.steps.val.length ≤ cl.pB.steps.val.length + 1 ∧
          ∀ k ws, cl.r ≠ .Ok (.Step k ws) := by
        have e := cl.eq; rw [hr] at e
        unfold mach_verify.segprod.one_op at e
        obtain ⟨b, -, e⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp e
        cases b with
        | false =>
          have e' := Result.ok_injective e; simp only [Prod.mk.injEq] at e'
          exact ⟨by rw [← e'.2.1]; exact Nat.le_succ _, fun _ _ hk => by rw [← e'.1] at hk; cases hk⟩
        | true =>
          obtain ⟨i, -, e⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp e
          obtain ⟨i1, -, e⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp e
          obtain ⟨n0, -, e⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp e
          obtain ⟨⟨cls, ar1⟩, -, e⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp e
          obtain ⟨i2, -, e⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp e
          obtain ⟨i3, -, e⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp e
          obtain ⟨n1, -, e⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp e
          obtain ⟨⟨rsn, ar2⟩, -, e⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp e
          obtain ⟨⟨r0, p1⟩, hpe, e⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp e
          have h1 : p1.steps.val.length ≤ cl.pB.steps.val.length + 1 := by
            rcases BeamcProofs.CertCheck.SegprodTrace.push_end_ok hpe with ⟨-, rfl⟩ | ⟨_, -, -, hs, -, -⟩
            · exact Nat.le_succ _
            · simp [hs]
          obtain ⟨cf, -, e⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp e
          cases cf with
          | Continue val =>
            obtain ⟨⟨p2, f1⟩, hl, e⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp e
            have h2 := (BeamcProofs.CertCheck.SegprodTrace.link_mono hl).2.1
            have e' := Result.ok_injective e; simp only [Prod.mk.injEq] at e'
            exact ⟨by rw [← e'.2.1, h2]; exact h1, fun _ _ hk => by rw [← e'.1] at hk; cases hk⟩
          | Break res =>
            obtain ⟨r1, hr1, e⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp e
            have e' := Result.ok_injective e; simp only [Prod.mk.injEq] at e'
            refine ⟨by rw [← e'.2.1]; exact h1, fun _ _ hk => ?_⟩
            rw [← e'.1] at hk
            unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual at hr1
            cases res with
            | Ok x => cases x
            | Err e0 =>
              obtain ⟨_, -, hr1⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hr1
              have hr1' := Result.ok_injective hr1
              rw [← hr1'] at hk; cases hk
      cases o with
      | stepped h _ _ _ => exact absurd h (hlen.2 _ _)
      | inCall _ hb _ _ =>
        have hlt := (List.getElem?_eq_some_iff.mp hb).1
        omega)
  obtain ⟨e1, e2, -, -, -, -⟩ := Sh g hg
  obtain ⟨σ1, tr1, a1, a2, xc, cls, o, x, run, er, pk, row, read, h1, h2, hcls, hw, hx', hom⟩ :=
    BeamcProofs.CertCheck.RaiseVals.raise_vals R0 gcG H.path.2.1 H.tgt H.hpc H.hs H.iter H.body (H.none hno) H.facts
      H.run lk lf S.stat S.heap S.ret (by rw [e1]; exact al8) (by rw [e1]; exact hnc) (T.inv ci H.hs) en no
      (pre _ _ _ _ _ _ _ H.path.2.1 H.tgt) H.pos H.call hr S.wf
  rw [e1, e2] at hx'
  rw [e2] at hom
  have RS := site _ _ _ H.call _ hr
  obtain ⟨cal, hcal, nres, hres, hsem, hcol, hbuf⟩ := RS.row
  obtain ⟨ops, pcs, l, hL, hops, hpc, hp0, hjmp⟩ := RS.prop
  exact RaiseArm.raise_clause hP hA hRB hE hW CL h0 hz thunk Sh T hg hop he (br he) H.pos H.call hcal nres rfl hL hops
    hpc hp0 RS.quiet RS.callers keep hres hr hjmp hsem hcol hbuf RS.trace (args0 _ _ _ H.call) hxc run er row read
    (nh.keep pk.handlers pk.stack) h1 h2 hcls hw hx'
      (land _ _ _ _ _ _ _ _ ⟨H.pos, H.call, ⟨_, hr⟩, hom⟩ he (br he) run pk row read)

end BeamcProofs.RouteB.Checker.RaiseClause
