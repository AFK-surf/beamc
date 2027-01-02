import BeamcProofs.RouteB.Checker.RetClause
import BeamcProofs.RouteB.Checker.TailArm

/-!
# `StepW`'s `.tail` clause, assembled (WHOLE-STEP; LV)

At a `.tail` step the walk is at its path's `End` (`RetClause.end_here`) and the call that pushed it is a `TailJmpFunc`
(`EndKind.op_tail`). The source runs silently to its tail call of the same function, whose arguments the argument
locations represent (`TailVals.tail_vals`), and enters it (`tail_run`); the machine is at the callee's entry
(`TailArm.tail_arm`).

Named premises: `RetClause.ret_clause`'s; `Callees`: what the program's link and signatures say of a function a call
names (CUT-SELHOP's instance); `TailAbi`: the register roles; `hctx`, `hrg`: the machine at the jump (the context register, the
callee's regions).
-/

namespace BeamcProofs.RouteB.Checker.TailClause

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.CertCheck
open BeamcProofs.CertCheck.BarStepOnce (SegFwd)
open BeamcProofs.CertCheck.CutArgLoc (ctxOffXRegs)
open BeamcProofs.CertCheck.CutChecked (EmptyPos)
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.SegprodTrace
open BeamcProofs.RouteB.Checker.AbsorbedOf (TableOf)
open BeamcProofs.RouteB.Checker.BranchHopOf
open BeamcProofs.RouteB.Checker.Callee (FrameCert)
open BeamcProofs.RouteB.Checker.CalleeRun (CallKeeps)
open BeamcProofs.RouteB.Checker.CutBoot
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.EdgeArm (EdgeStat)
open BeamcProofs.RouteB.Checker.EmptyCall (SegsOk)
open BeamcProofs.RouteB.Checker.EmptySteps
open BeamcProofs.RouteB.Checker.EndKind
open BeamcProofs.RouteB.Checker.EntryCsrOf
open BeamcProofs.RouteB.Checker.MacroBounds
open BeamcProofs.RouteB.Checker.RetClause
open BeamcProofs.RouteB.Checker.StackRun
open BeamcProofs.RouteB.Checker.TailArm
open BeamcProofs.RouteB.Checker.WalkPos (FnFacts)
open BeamcProofs.RouteB.Checker.WalkReach (AbsorbedAt)
open BeamcProofs.SsaSym (WfTyped Sigs)
open BeamcProofs.SsaSym.W (Reads)
open BeamcProofs.Top (InLen)
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim

variable {World : Type} {P : WProg World} {mabi : MachEv.Abi} {R : WRun P mabi}

/-- **The functions a call of `g` names** (`self`: `g`'s module is its context's): each is a function of the
program, entered at its own entry cut, typed under the same signatures; an exported name is its entry in the source's
export table and no `erlang:apply`. -/
structure Callees (P : WProg World) (mabi : MachEv.Abi) (sigs : Sigs) (g : Nat) : Prop where
  self : (P.X g).m = (P.X g).f.mod_atom.val
  fn : ∀ (f : U32) cf pc, (P.X g).link.callee f = some (cf, pc) →
    f.val < P.nfun ∧ P.tbl.thunkOf f.val = none ∧ cf.mod_atom.val = (P.X f.val).m ∧ pc = (P.X f.val).base ∧
      EntryCut (P.X f.val) (P.entry f.val) ∧ EntryAbiCtx (P.X f.val) mabi ∧ WfTyped sigs (P.X f.val).f ∧
      sigs.params f = some (P.X f.val).f.param_types.val ∧ sigs.rets f = some (P.X f.val).f.ret_types.val
  export_ : ∀ m n a id cf pc, (P.X g).link.exportId m n a = some id → (P.X g).link.callee id = some (cf, pc) →
    P.code.exports m n a = .function pc ∧ P.runtime.isApply m n a = false

/-- **The register roles a tail call uses.** -/
structure TailAbi (P : WProg World) (mabi : MachEv.Abi) : Prop where
  fc : FrameCert P.arch P.prog
  ck : CallKeeps P.arch
  sph : P.arch.spReg ∉ P.arch.havoc
  ah : ∀ r ∈ P.arch.cArgs, r ∉ P.arch.havoc
  hoff : ∀ i, i < 16 → mabi.ctxOff (.xReg i) = ctxOffXRegs + 8 * i
  csrs : ∀ r ∈ P.arch.csrs, r ∈ ([3, 5, 12] : List Nat) ∧ r ≠ P.arch.retReg

/-- The context register at the walk's position is the pinned word. -/
theorem ctx_at {X : CutCtx World} {W : SegCalls} {pin : EntryPin} {ci : Usize} {σt : MachEv.State World}
    {y : BeamcProofs.RouteB.Checker.Walk.WState} (h : TgtPc X W pin ci σt y) {cl : Call W.mf W.sigs W.atoms}
    (hc : W.C ci y.2.2.1.step.val = some cl) {rs rc : Nat} (hri : W.p0.ri.sp.val = rs ∧ W.p0.ri.ctx.val = rc) :
    σt.m.regs rc = pin.ctx := by
  obtain ⟨-, _, _, _, -, I, hc', -, hctx, -⟩ := h
  rw [hc] at hc'
  cases hc'
  rw [← hri.2, ← (I.lp _ _ hc).2.ri]
  exact hctx

/-- **`StepW`'s `.tail` clause** at `StackR`. -/
theorem tail_clause (R0 : Reads) (gcG : GcGrows) (fn : ∀ g, g < P.nfun → FnFacts P g) (hRB : R.B = B P R.T.st)
    (hC : R.Cut = CutAt P R.T.st)
    (hU : R.U = Raising P R.T.st) (hE : R.E = E P R.T.st R.T.len) (h0 : (R.T.st 0).frames = [])
    (hz : (R.T.st 0).m.pc = 0)
    (thunk : ∀ f, mach_verify.segprod.THUNK_APPLY_MFA_PACKED = ok f → P.tbl.thunkOf f.val = some .applyMfaPacked)
    (hops : ∀ g ops, P.prog.funcs[g]? = some ops → ops = (P.W g).mf.ops.val)
    (abs : ∀ g, g < P.nfun → ∀ i, InLen R.T.len (i + 1) → ¬ B P R.T.st (i + 1) → AbsorbedAt P R.T.st g i)
    (hnd : ∀ i, InLen R.T.len (i + 1) → AtHandlerResolver P (R.T.st i) →
      (R.T.st (i + 1)).m.regs P.arch.retReg = 0 →
      (InLen R.T.len (i + 8) → HandlerJump P (R.T.st (i + 8))) ∧
      ∀ m, InLen R.T.len m → i < m → m ≤ i + 8 → ¬ LeadOp P (R.T.st m))
    (htr : ∀ i, InLen R.T.len (i + 1) → WalkReach.TrampolineJump P (R.T.st i) →
      ∃ i0, i0 + 2 = i ∧ AtHandlerResolver P (R.T.st i0) ∧ (R.T.st (i0 + 1)).m.regs P.arch.retReg = 0)
    (Sh : P.Shared) (tr : P.TraceOk) (nr : ∀ c, (P.tbl.row c).resumes ≠ .restart)
    {row : MachEv.AbiRow} (A : TailAbi P mabi) {g : Nat} (hg : g < P.nfun)
    (T : TableOf P g) (segs : SegsOk P g)
    (sf : ∀ (ci : Usize) (hs : ci.val < (P.X g).segs.val.length), SegFwd (P.X g).segs.val[ci.val])
    (CL : CutLabels P g) (lk : (P.X g).LinkOk) (lf : (P.X g).LitFacts) {sigs : Sigs} (S : EdgeStat (P.X g) sigs)
    (hri : (P.W g).p0.ri.sp.val = P.arch.spReg ∧ (P.W g).p0.ri.ctx.val = P.arch.ctxReg)
    (L : Callees P mabi sigs g) (no : (P.W g).arF.overflow = false)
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
    (hk : P.kind g p i = .tail) (al8 : ((R.T.st k.1).m.regs P.arch.heapReg).toNat % 8 = 0)
    (hnc : ∀ a, (R.T.st k.1).proc.youngLo.toNat ≤ a → a + 8 ≤ ((R.T.st k.1).m.regs P.arch.heapReg).toNat →
      ∀ y, a ≤ y → y < a + 8 → (R.T.st k.1).proc.ctxAddrs y = false) {ks : List (Kont World)}
    (hs : Stacked P mabi R (StackR P mabi R row) eC ks σs k)
    (hctx : pin.ctx = (R.T.st k.1).proc.ctxAddr)
    (hrg : ∀ f, f < P.nfun → (R.T.st k'.1).func = f → (R.T.st k'.1).m.pc = 0 → (R.T.st k'.1).outcome = .running →
      EntryRegions (P.X f) (R.T.st k'.1) ((R.T.st k'.1).m.regs P.arch.spReg) (R.T.st k'.1).proc.ctxAddr)
    (heap : MachEv.Separated P.arch mabi (R.T.st k'.1) ∧ MachEv.OffSeparated mabi P.prog (R.T.st k'.1) ∧
      MachEv.OffInMem P.prog (R.T.st k'.1)) :
    ∃ h σs' evs, h < P.nfun ∧ (semW P mabi R).erase evs = (semW P mabi R).erase ev ∧
      (semW P mabi R).SrcPlus σs evs σs' ∧
      (wholeChecked P mabi R (StackR P mabi R row)).Contract (wc (.cut h (P.entry h))) σs' k' := by
  have F := fn g hg
  obtain ⟨pi, ci, ar0, w0, t, y, psT, lits, ar, st, stp, e, a, cl, H⟩ :=
    end_here F T tr segs hI hp hx (.inr (.inl hk))
  rw [hk] at H
  have en := F.ends ci H.hs
  obtain ⟨f, hf⟩ := op_tail (T.inv ci H.hs) en H.step H.isEnd H.call H.kind
  have nop : ∀ {o : beamc_core.mach.MachOp}, cl.op = o → o ≠ .TailJmpFunc f → False := fun h hn => hn (h.symm.trans hf)
  have he : k.2 = R.E k.1 := StepArm.macro_at fn hops hRB hC hE abs hnd htr hg CL stubB sf trav hop hI ep H.path H.here H.call
    (fun _ h => nop h nofun) (fun _ _ h => nop h nofun)
    (fun h => by rcases h with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, _, h, -⟩ <;> exact nop h nofun)
    (fun _ => by
      obtain ⟨c1, hc1, o, -⟩ := (T.inv ci H.hs).get _ _ H.step
      rw [H.call] at hc1; cases hc1
      have hlen : cl.pA.steps.val.length ≤ cl.pB.steps.val.length + 1 ∧
          ∀ k ws, cl.r ≠ .Ok (.Step k ws) := by
        have e := cl.eq; rw [hf] at e
        unfold mach_verify.segprod.one_op at e
        obtain ⟨i, -, e⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp e
        by_cases hge : i >= Slice.len (P.W g).sigs
        · rw [if_pos hge] at e
          have e' := Result.ok_injective e; simp only [Prod.mk.injEq] at e'
          exact ⟨by rw [← e'.2.1]; exact Nat.le_succ _, fun _ _ hk => by rw [← e'.1] at hk; cases hk⟩
        · rw [if_neg hge] at e
          obtain ⟨i2, -, e⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp e
          obtain ⟨⟨np, _⟩, -, e⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp e
          obtain ⟨⟨r0, ar1⟩, -, e⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp e
          obtain ⟨cf, -, e⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp e
          cases cf with
          | Continue val =>
            obtain ⟨⟨r1, p1⟩, hpe, e⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp e
            have h1 : p1.steps.val.length ≤ cl.pB.steps.val.length + 1 := by
              rcases BeamcProofs.CertCheck.SegprodTrace.push_end_ok hpe with ⟨-, rfl⟩ | ⟨_, -, -, hs, -, -⟩
              · exact Nat.le_succ _
              · simp [hs]
            obtain ⟨cf1, -, e⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp e
            cases cf1 with
            | Continue val1 =>
              obtain ⟨⟨p2, f1⟩, hl, e⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp e
              have h2 := (BeamcProofs.CertCheck.SegprodTrace.link_mono hl).2.1
              have e' := Result.ok_injective e; simp only [Prod.mk.injEq] at e'
              exact ⟨by rw [← e'.2.1, h2]; exact h1, fun _ _ hk => by rw [← e'.1] at hk; cases hk⟩
            | Break res =>
              obtain ⟨r2, hr2, e⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp e
              have e' := Result.ok_injective e; simp only [Prod.mk.injEq] at e'
              refine ⟨by rw [← e'.2.1]; exact h1, fun _ _ hk => ?_⟩
              rw [← e'.1] at hk
              unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual at hr2
              cases res with
              | Ok x => cases x
              | Err e0 =>
                obtain ⟨_, -, hr2⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hr2
                have hr2' := Result.ok_injective hr2
                rw [← hr2'] at hk; cases hk
          | Break res =>
            obtain ⟨r1, hr1, e⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp e
            have e' := Result.ok_injective e; simp only [Prod.mk.injEq] at e'
            refine ⟨by rw [← e'.2.1]; exact Nat.le_succ _, fun _ _ hk => ?_⟩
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
  obtain ⟨d, ab⟩ := absorb_here H.pos H.call
    (fun h => by rcases h with ⟨_, _, -, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> exact nop h nofun) fun _ _ h => nop h nofun
  obtain ⟨e1, e2, -, e4, e5, e6⟩ := Sh g hg
  have hfn : (R.T.st k.1).func = g := H.pos.1.trans e6
  obtain ⟨σ1, tr1, tm, us, args, vs, ps, run, er, pk, md, hstep, safe, low, hca, hread, hps, hrets, hlen, hle, repr,
    hcsr⟩ := BeamcProofs.CertCheck.TailVals.tail_vals R0 gcG H.path.2.1 H.tgt H.hpc H.hs H.iter H.body (H.none hno)
    H.facts H.run lk lf S.stat S.heap S.ret (by rw [e1]; exact al8) (by rw [e1]; exact hnc) (T.inv ci H.hs) en no
    (pre _ _ _ _ _ _ _ H.path.2.1 H.tgt) H.pos H.call hf S.wf (by rw [e1]; exact A.csrs)
  rw [e1, e2] at repr
  rw [e1] at hcsr
  obtain ⟨cf, pc, hl, hex⟩ := BeamcProofs.CertCheck.TailVals.tail_run (runtime := (P.X g).runtime)
      (code := (P.X g).code) low (md.trans L.self)
    (fun m n a id cf pc h1 h2 => by rw [e4, e5]; exact L.export_ m n a id cf pc h1 h2) hca hread
    (by rw [← hstep]; exact BeamcProofs.SsaSym.Ext.safeFrom_now safe)
  obtain ⟨hf', nt, hm, rfl, ec, ea, wf, sig, sigr⟩ := L.fn f cf pc hl
  rw [hm] at hex
  -- the machine is in the callee after the jump
  have hfunc : (R.T.st k'.1).func = f.val ∧ (R.T.st k'.1).m.pc = 0 ∧ (R.T.st k'.1).outcome = .running := by
    obtain ⟨-, -, ⟨i, -, hk', hin, hsi⟩, -⟩ :=
      StepArm.enter_arm (Stack := StackR P mabi R row) hRB hC hU h0 hz thunk T CL
      hop he (br he) hfn ab (.inr hf) nt hf' ⟨ec.lt, ec.pc0⟩
    have hopi : P.prog.opAt (R.T.st i).func (R.T.st i).m.pc = some (.TailJmpFunc f) := by
      have h : opOf P (R.T.st i) = some cl.op := call_opAt cl (by rw [hsi]; exact hfn ▸ T.code) (by rw [hsi]; rfl)
      rw [hf] at h
      exact h
    have e := R.T.step i hin
    rw [← hk'] at e
    have run0 := RowStep.running_of_step e
    obtain ⟨-, m', post, hs'⟩ := BeamcProofs.Sim.F0.step_tailFunc hopi e
    rw [hs']
    exact ⟨rfl, post.2.2.1, run0⟩
  obtain ⟨σs', evs, h1, h2, h3⟩ :=
    tail_arm Sh hRB hC hU h0 hz thunk A.fc A.ck A.ah A.hoff hg T CL hop he (br he) hfn
    ab hf nt hf' ec ea wf sig sigr (args0 _ _ _ H.call) hs nr hctx (ctx_at H.pos H.call hri) run er
    (BeamcProofs.CertCheck.TailVals.charge_erase σ1 1) pk (hstep.trans hex) safe hps hrets hlen hle repr hcsr
    (hrg _ hf' hfunc.1 hfunc.2.1 hfunc.2.2) heap
  exact ⟨f.val, σs', evs, hf', h1, h2, h3⟩

end BeamcProofs.RouteB.Checker.TailClause
