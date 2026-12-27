import BeamcProofs.CertCheck.BarNcWalk
import BeamcProofs.CertCheck.MovedCrossOf
import BeamcProofs.RouteB.Checker.ArithCode
import BeamcProofs.RouteB.Checker.RtOutMakeFun
import BeamcProofs.RouteB.Checker.RtOutRun
import BeamcProofs.RouteB.Checker.RtcallClause

/-!
# What a `BifAdd` / `BifSub` call did, on the run (`StepFacts.arith`; ARITH-CALL-RUN; LV)

At a `.rtcall` step whose call is `CallRt BifAdd` / `BifSub`, the machine's row runs OTP's mixed arithmetic on its two
arguments (`MachEv.RowSem.arith`), which neither collects nor suspends and leaves the world alone:

* `arithRes o va vb = .ok v`: the call returns a word representing `v` in `retReg`, lands at `pc + 1`, and runs
  silently; the target half uses `BarNcWalk.coh_barrier_nc` and `MovedCrossOf.movedCross_ncbar`.
* `arithRes o va vb = .error e`: the call returns `theNonValue` with `ExcOf ... e` (`rowThrows_arith`), and the folded
  window after it (`ArithCode.arith_code` + `ArithCode.fails_out_inv`) is an `ArithSite`.

The consumer is `StepsOwed.steps_owed`.
-/

namespace BeamcProofs.RouteB.Checker.RtOutArith

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.CertCheck
open BeamcProofs.CertCheck.ArithStep (arithOp arithRes)
open BeamcProofs.CertCheck.BarrierRow (IsArith)
open BeamcProofs.CertCheck.BarNcWalk (NcMach coh_barrier_nc)
open BeamcProofs.CertCheck.CallMove
open BeamcProofs.CertCheck.CutChecked
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.CutWalk (movedCross_ncbar)
open BeamcProofs.CertCheck.RetWord (pwOf)
open BeamcProofs.CertCheck.SegprodTrace
open BeamcProofs.CertCheck.Walk (Facts)
open BeamcProofs.CertCheck.WorldAhead (Ahead effect_of_quiet)
open BeamcProofs.Opt.FullPassSound (eraseInternalEvents)
open BeamcProofs.RouteB.Checker.AbsorbedOf (TableOf)
open BeamcProofs.RouteB.Checker.ArithCode (arith_code fails_out_inv)
open BeamcProofs.RouteB.Checker.BarTgtRun (RetsOpen barrier_at)
open BeamcProofs.RouteB.Checker.CallHomes (homes_bar)
open BeamcProofs.RouteB.Checker.CallResume (NotArith seen_back)
open BeamcProofs.RouteB.Checker.Callee (homeCsr)
open BeamcProofs.RouteB.Checker.CutUnwind (PropSite RetSite)
open BeamcProofs.RouteB.Checker.CutUnwindEntry (rowThrows_arith)
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.GcBifRun (BifStat)
open BeamcProofs.RouteB.Checker.GcRun (EpochOpens entry_inline row_run)
open BeamcProofs.RouteB.Checker.HeapMovesRun (MoveStat)
open BeamcProofs.RouteB.Checker.MachInv (RegHolds)
open BeamcProofs.RouteB.Checker.MacroBounds
open BeamcProofs.RouteB.Checker.MidState (movePc)
open BeamcProofs.RouteB.Checker.RtOutRun (bar_here cast64_inj)
open BeamcProofs.RouteB.Checker.RtcallClause
open BeamcProofs.RouteB.Checker.RunGuard (CodeStatic)
open BeamcProofs.RouteB.Checker.StackRun
open BeamcProofs.RouteB.Checker.StayRunsOf (atrav_next macro_at)
open BeamcProofs.RouteB.Checker.StoreRun (RunHere limFacts_of tblFacts_of)
open BeamcProofs.RouteB.Checker.Walk (WState Iter)
open BeamcProofs.RouteB.Checker.WholeStep
open BeamcProofs.Sim.F0.AbiWitness (abiReal)
open BeamcProofs.Sim.F0.CertBridge (MfIn)
open BeamcProofs.Sim.MachEv (Arch ArgsRepr heapView)
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.SsaSym (Sigs)
open BeamcProofs.SsaSym.Ext (ProcKeep)
open BeamcProofs.SsaSym.W (Reads)
open BeamcProofs.Top (InLen)
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim

variable {World : Type}

/-! ## The row and producer step -/

/-- `BifAdd` / `BifSub` in `RT_ENTRIES`: `result = .Arith`, non-collecting, `barrier = B_ADD` / `B_SUB`,
and `fail_sentinel = some TERM_THE_NON_VALUE`. -/
theorem arith_row {sym : beamc_core.mach.RtSym} (hs : sym = .BifAdd ∨ sym = .BifSub)
    {nt : BeamcCore.Mach.abi_names.native_thunk.NativeThunk}
    (hnt : abi_names.native_thunk.NativeThunk.from_rt sym = ok nt)
    {r : BeamcCore.Verify.mach_verify.linear.table.RtEntry}
    (hrow : mach_verify.linear.table.rt_row nt = ok (some r)) :
    r.result = .Arith ∧ IsArith r.barrier ∧
      arithOp r.barrier = (match sym with | .BifAdd => I64Op.add | _ => I64Op.sub) := by
  have hnt' : nt = (match sym with | .BifAdd => .BifAdd | _ => .BifSub) := by
    rcases hs with rfl | rfl <;>
    · unfold abi_names.native_thunk.NativeThunk.from_rt at hnt
      simpa using (Result.ok_injective hnt).symm
  obtain ⟨a, ha, hmem, hkey⟩ := BeamcProofs.RouteB.E2.rt_row_sound hrow
  unfold mach_verify.linear.table.RT_ENTRIES at ha
  simp [BeamcProofs.RouteB.E2.ctx_exc, BeamcProofs.RouteB.E2.ctx_stack_limit, BeamcProofs.RouteB.E2.ctx_saved_sp,
    lift] at ha
  subst ha
  simp [Std.Array.make] at hmem
  rcases hs with rfl | rfl <;>
  · dsimp only at hnt'
    subst hnt'
    rcases hmem with h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 <;>
      simp_all [IsArith, arithOp, mach_verify.segprod.B_ADD, mach_verify.segprod.B_SUB,
        mach_verify.linear.table.BAR_ADD, mach_verify.linear.table.BAR_SUB]

/-- A `CallRt` that is not `NotArith` is `CallRt BifAdd` or `CallRt BifSub`. -/
theorem sym_of_not_notArith {W : SegCalls} {cl : Call W.mf W.sigs W.atoms} (hna : ¬ NotArith cl) :
    ∃ sym n, cl.op = .CallRt sym n ∧ (sym = .BifAdd ∨ sym = .BifSub) := by
  cases h : cl.op with
  | CallRt sym n =>
    by_cases ha : sym = .BifAdd ∨ sym = .BifSub
    · exact ⟨sym, n, rfl, ha⟩
    · exfalso
      apply hna
      intro s' n' h'
      rw [h] at h'
      cases h'
      exact ⟨fun e => ha (.inl e), fun e => ha (.inr e)⟩
  | _ =>
    exfalso
    apply hna
    intro s' n' h'
    rw [h] at h'
    cases h'

/-- The producer's step at `CallRt BifAdd` / `BifSub`: a single `Barrier B_ADD/B_SUB [] [a, b, sp] []` step
from `arith_call`. -/
theorem arith_step {W : SegCalls} {ci : Usize} {steps : List SymStep} {j : Nat}
    {c : Call W.mf W.sigs W.atoms} {a : SymStep}
    (I : Inv W.mf W.sigs W.atoms W.p0 steps W.arF (W.C ci))
    (hc : W.C ci j = some c) {sym : beamc_core.mach.RtSym} {n0 : U32}
    (hop : c.op = .CallRt sym n0) (hs : sym = .BifAdd ∨ sym = .BifSub) {o : mach_verify.segprod.Op}
    (hr : c.r = .Ok o) (ha : steps[j]? = some a) :
    ∃ bar imm args roots ws r1 r2 na nb nsp ar1 ar2 ar3,
      IsArith bar ∧ arithOp bar = (match sym with | .BifAdd => I64Op.add | _ => I64Op.sub) ∧
      o = .Step (.Barrier bar imm args roots) ws ∧
      a.kind = .Barrier bar imm args roots ∧
      c.pB.ri.args.val[1]? = some r1 ∧
      mach_verify.segprod.reg c.pB c.arB r1 c.sp = ok (na, ar1) ∧
      c.pB.ri.args.val[2]? = some r2 ∧
      mach_verify.segprod.reg c.pB ar1 r2 c.sp = ok (nb, ar2) ∧
      mach_verify.segprod.call_clobbers c.pB ar2
        (Array.to_slice (Array.make 1#usize [UScalar.cast .U32 c.pB.ri.cret])) = ok (ws, ar3) ∧
      mach_verify.segprod.sp_node ar3 c.sp = ok (nsp, c.arA) ∧
      args.val = [na, nb, nsp] ∧ imm.val = [] ∧ roots.val = [] := by
  have e := c.eq
  rw [hr, hop] at e
  have hrc : mach_verify.segprod.rt_row_call c.pB W.mf W.sigs c.arB c.pos c.sp sym = ok (.Ok o, c.pA, c.arA) := by
    rcases hs with rfl | rfl <;>
      exact (BeamcProofs.RouteB.E2.one_op_callRt_row (sym := _) (by simp [BeamcProofs.RouteB.E2.RowSym]) e).1
  obtain ⟨nt, r, hnt, hrow, -, -, -, -, hrun⟩ := BeamcProofs.RouteB.E2.rt_row_call_ok hrc
  obtain ⟨hres, hia, hopB⟩ := arith_row hs hnt hrow
  rcases hrun with ⟨_, _, _, _, _, ⟨h1, -⟩ | ⟨h1, -⟩⟩ | ⟨-, hp, har⟩
  · rw [hres] at h1; cases h1
  · rw [hres] at h1; cases h1
  obtain ⟨r1, r2, na, ar1, nb, ar2, ws, ar3, nsp, imm, args, roots, hr1, hreg1, hr2, hreg2, hcc, hsp,
    hargs, himm, hroots, rfl⟩ := BeamcProofs.RouteB.E2.arith_call_ok har
  obtain ⟨hk, -, hw⟩ := BeamcProofs.RouteB.Checker.GuardPreRun.kind_of_step I hc ha hr (by rw [hp])
  exact ⟨r.barrier, imm, args, roots, ws, r1, r2, na, nb, nsp, ar1, ar2, ar3, hia, by rcases hs with rfl | rfl <;> exact hopB, rfl, hk,
    hr1, hreg1, hr2, hreg2, hcc, hsp, hargs, himm, hroots⟩

/-! ## The stack relation after the call -/

/-- **The stack relation after a `BifAdd` / `BifSub`**, which neither collects nor touches the world. -/
theorem stack_arith {P : WProg World} {row : MachEv.AbiRow} {sigs : Sigs} {R : WRun P abiReal}
    (S : ProgStat P abiReal row sigs) (x86 : P.arch = Arch.x86) {dep : Nat → Nat → Bool}
    {fl : Nat → Nat → beamc_core.mach.Cond → Bool} (cs : CodeStatic P.prog P.tbl dep fl)
    {t0 t t' : MachEv.State World} {q : Nat} (ht : t = movePc t0 q) (here : RunHere P dep t) (here' : RunHere P dep t')
    {cal : MachEv.Callee} (hcal : P.tbl.calleeAt P.prog t.func t.m.pc = some cal)
    (next : (P.tbl.row cal).resumes = .next) {op : I64Op} (sem : (P.tbl.row cal).sem = .arith op) {tr : Trace}
    (sat : MachEv.RowSat P.arch abiReal P.prog P.runtime P.tbl.signals (P.tbl.row cal) t tr t') {ks : List (Kont World)}
    {σs σ' : State World} (stack : StackR P abiReal R row ks σs t0) (pk : ProcKeep σs σ') :
    StackR P abiReal R row ks σ' t' := by
  obtain ⟨⟨run, npend⟩, sk, ahead, rc, nh⟩ := stack
  have cb := CallContract.rowSat_callBack sat next here.extra
  have ahead1 : Ahead P.runtime P.arch P.prog σs t := AheadStay.ahead_move ht ahead
  have np1 : t.proc.pendingExit = none := (congrArg (fun s => s.proc.pendingExit) ht).trans npend
  have fr : t'.frames = t0.frames := cb.frames.trans (congrArg (fun s => s.frames) ht)
  have fn' : t'.func = t0.func := cb.func.trans (congrArg (fun s => s.func) ht)
  refine ⟨⟨cb.running, ?_⟩, ?_, ?_, ?_, ?_⟩
  · exact S.keep _ _ _ _ sat (by rw [sem]; nofun) np1
  · refine CalleeRun.stackK_keep sk pk.stack fr fun a site ka => ?_
    have ka' : CalleeRun.Kept P.arch abiReal P.prog a t := by
      rw [ht]
      exact AheadStay.kept_move ka
    have fc := S.ret.fc
    rw [x86] at fc site ka' sat ⊢
    exact KeptStep.kept_row cs.run cs.probe (tblFacts_of S) (limFacts_of S) fc here.frames here.probe here'.probe
      here.heap.sep here.extra hcal next (by rw [sem]; rfl) sat site ka'
  · obtain ⟨thunkOf, unpack, exportOf, htbl⟩ := S.tbl
    refine Ahead.row (signals := P.tbl.signals) (fun h => by rw [htbl] at h; exact h)
      (commutes := fun _ _ _ => False) (fun _ _ _ _ _ _ _ h _ => h.elim) ahead1 sat (by rw [sem]; rfl)
      (fun _ => here.extra) np1 fun w₁ hh => ?_
    rw [sem] at hh
    exact effect_of_quiet pk hh.2.1
  · rw [fn']
    exact rc
  · exact nh.keep pk.handlers pk.stack

/-! ## The main theorem -/

section Run
variable {P : WProg World} {row : MachEv.AbiRow} {sigs : Sigs} {R : WRun P abiReal}

set_option maxHeartbeats 1000000 in
/-- **What a `BifAdd` / `BifSub` call did** (`StepFacts.arith`): decodes the two arguments from the machine row,
supplies `ArithReads`, and delivers `ArithOut.returned` or `ArithOut.raised`. -/
theorem out_arith (R0 : Reads) (S : ProgStat P abiReal row sigs) (r : RunStat R) (x86 : P.arch = Arch.x86) {g : Nat}
    (hg : g < P.nfun) (G : MoveStat P g) (B : BifStat P g) (hmf : MfIn P.arch.csrs P.prog g (P.W g).mf)
    (frame : P.prog.frameSize g = (P.W g).mf.frame_size.val) {dep : Nat → Nat → Bool}
    {fl : Nat → Nat → beamc_core.mach.Cond → Bool} (cs : CodeStatic P.prog P.tbl dep fl) (epo : EpochOpens R)
    (pwo : RetsOpen R) {f0 : Nat} (init : MachEv.Init P.arch abiReal P.prog f0 (R.T.st 0))
    (here : ∀ m, InLen R.T.len m → (R.T.st m).outcome = .running → RunHere P dep (R.T.st m))
    (callers : ∀ m pc cal, InLen R.T.len m → P.tbl.calleeAt P.prog (R.T.st m).func pc = some cal →
      ¬ CallChecks.Quiet cal → ∀ fr ∈ (R.T.st m).frames, ∃ L' ∈ P.ulens, PropSite P.arch P.prog L' fr ∧
        RetSite P fr.func fr.retOp)
    {c k0 i : Nat} {k k' : Nat × Nat} {ev : List (semM P abiReal).Ev} (hop : R.T.hop R.B R.E k ev k')
    (trav : R.Trav g c k0 i k) {π : Nat → Nat} (ep : EmptyPos (P.X g) (P.W g) R.Cut c π i k) {eC : Nat → BitVec 64}
    {pin : EntryPin} {σs : State World}
    (hI : BeamcProofs.CertCheck.CutWalk.Inv (P.X g) eC pin (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g) c π i σs
      (R.T.st k.1))
    {p : CPath} (hp : p ∈ P.paths g) (hx : Extends p c π i) (hl : i + 1 < p.shape.len) (hk : P.kind g p i = .rtcall)
    (arm : OnArm (P.X g) eC pin c π i p (R.T.st k.1)) {ks : List (Kont World)}
    (stack : StackR P abiReal R row ks σs (R.T.st k.1)) {ci : Usize} {y : WState}
    {cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms}
    (A : RtAt P g pin (R.T.st k.1) ci y cl) (hna : ¬ NotArith cl) (he : k.2 = R.E k.1)
    (ra : ∃ pi ar0 w0 t ch, RunAt (P.X g) c (push π i (p.choice i)) i pi ci ar0 w0 t ∧
      t[i]? = some (y.2.2.1.step.val, ch)) :
    ∃ o va vb, ArithReads (P.X g) pin c (P.W g) (push π i (p.choice i)) i (R.T.st k.1) o va vb ∧
      ArithOut P abiReal R (StackR P abiReal R row) g c k0 (push π i (p.choice i)) i eC pin ks σs k ev k'
        (movePc (R.T.st k.1) cl.pos.val) o va vb := by
  have F := S.fn g hg
  obtain ⟨eA, eP, -, -, -, eF⟩ := S.shared g hg
  have fk : (R.T.st k.1).func = g := A.pos.1.trans eF
  obtain ⟨sym, n0, hcop, hsym⟩ := sym_of_not_notArith hna
  let op : I64Op := match sym with | .BifAdd => .add | _ => .sub
  obtain ⟨hlt, hin', -, -⟩ := macro_at r hop he
  have br := r.branch S hg trav hop hI ⟨p, hp, hx⟩
  -- the row
  obtain ⟨coll, next, sem⟩ : (P.tbl.row (.rt sym)).collects = false ∧
      (P.tbl.row (.rt sym)).resumes = .next ∧ (P.tbl.row (.rt sym)).sem = .arith op := by
    obtain ⟨thunkOf, unpack, exportOf, htbl⟩ := S.tbl
    rw [htbl]
    dsimp [op]
    rcases hsym with rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩
  have hopP : P.prog.opAt g cl.pos.val = some (.CallRt sym n0) := by
    simp only [MachEv.Prog.opAt, F.table.code, Option.bind_eq_bind, Option.bind_some]
    exact cl.atOp.trans (congrArg some hcop)
  have hcal : P.tbl.calleeAt P.prog g cl.pos.val = some (.rt sym) := by
    simp [MachEv.AbiTable.calleeAt, hopP]
  obtain ⟨j, tr, hkj, hk', hinj, hsj, hcal', sat, hev⟩ := row_run S r hg hop he br A.pos A.call hcal
    (by rcases hsym with rfl | rfl <;> simp [CutWhole.ResolverCallee])
  have hk0 : k' = (k'.1, 0) := by rw [hk']
  have hereS : RunHere P dep (movePc (R.T.st k.1) cl.pos.val) := by
    have h := here j (hinj.le (Nat.le_succ j)) (by rw [hsj]; exact stack.1.1)
    rwa [hsj] at h
  have cb := CallContract.rowSat_callBack sat next hereS.extra
  have hereE : RunHere P dep (R.T.st k'.1) := here k'.1 hin' cb.running
  -- the machine's call
  obtain ⟨w₁, holds⟩ : ∃ w₁, MachEv.RowSem.holds P.arch abiReal P.prog P.runtime (.arith op)
      (movePc (R.T.st k.1) cl.pos.val) tr w₁ (R.T.st k'.1) := by
    have h := sat
    unfold MachEv.RowSat at h
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, w₁, h, -⟩ := h
    rw [sem] at h
    exact ⟨w₁, h⟩
  obtain ⟨htr, -, va, vb, hva, hvb, hres⟩ := holds
  refine ⟨op, va, vb, ?_, ?_⟩
  · -- ArithReads
    intro pi ci' ar0 w0 tr' hRun hpc hsg y' psT lits ar st cur step opB imm args ht' hi'
    sorry
  · cases hval : arithRes op va vb with
    | ok v =>
      -- returned
      unfold arithRes at hval
      rw [hval] at hres
      have fE : (R.T.st k'.1).func = g := cb.func.trans fk
      have pE : (R.T.st k'.1).m.pc = cl.pos.val + 1 := cb.pc
      have nf : ¬ AtFail P (R.T.st k'.1) := by
        intro hf
        sorry
      have land : Landed R g k k' := landed_next r.B r.frames r.pc S.thunk F.table S.shared
        (BranchHopOf.cutLabels_of (S.facts g hg) F.entry) hg hop he br A hcal
        (by rcases hsym with rfl | rfl <;> simp [CutWhole.ResolverCallee]) next
        (fun j' h _ => not_bifRaised (h := heapView P.arch P.prog (R.T.st k'.1)) (v := v)
          (by rw [← h]; exact hres))
        (fun sp h => by rw [hcop] at h; cases h; rcases hsym with h' | h' <;> cases h') nf
      have hv' : LaneRepr (heapView (P.X g).arch (P.X g).prog (R.T.st k'.1)) .Term
          ((R.T.st k'.1).m.regs P.arch.retReg) v := by
        rw [eA, eP]; exact hres
      refine .returned land (homeCsr P.arch P.prog (R.T.st k'.1)) v ((R.T.st k'.1).m.regs P.arch.retReg)
        hval ?_ (by rw [hev, htr]; rfl) ?_ ?_
      · -- ArithRuns
        exact ⟨hv', fun pi ci' ar0 w0 tr' hRun hpc hsg y' psT lits ar st cur step opB imm args ps' ar2 st2 cur2
          ht' hb' hi' hte' fa2' => sorry⟩
      · intro σ' pk
        exact stack_arith S x86 cs rfl hereS hereE hcal' next sem sat stack pk
      · intro ent
        sorry
    | error e =>
      -- raised
      unfold arithRes at hval
      rw [hval] at hres
      refine .raised e hval fun σ1 hlast => ?_
      refine ⟨⟨sym, n0, by show opOf P (movePc (R.T.st k.1) cl.pos.val) = _; simp [opOf, MachEv.Prog.opAt, F.table.code, movePc, fk]; exact cl.atOp.trans (congrArg some hcop), hsym⟩,
        ⟨.rt sym, by rw [show (movePc (R.T.st k.1) cl.pos.val).func = g from fk]; exact hcal,
          by rcases hsym with rfl | rfl <;> simp [CutWhole.ResolverCallee], next, ?_⟩,
        ?_, stack.1.2, ?_, ?_⟩
      · exact rowThrows_arith sem hva hvb hval (by
          show BeamcProofs.Top.resumeStep (FullSsa.step P.runtime P.code) σ1 = .done ([] ++ [.evExit e]) (.exited e)
          simp [BeamcProofs.Top.resumeStep, hlast])
      · sorry
      · exact callers k.1 cl.pos.val (.rt sym) (hin'.le (Nat.le_of_lt hlt))
          (by rw [fk]; exact hcal) (by rcases hsym with rfl | rfl <;> simp [CallChecks.Quiet])
      · sorry

end Run

end BeamcProofs.RouteB.Checker.RtOutArith
