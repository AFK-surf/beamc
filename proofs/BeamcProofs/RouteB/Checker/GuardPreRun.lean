import BeamcProofs.CertCheck.BifVals
import BeamcProofs.CertCheck.SameArgs
import BeamcProofs.CertCheck.TailFirst
import BeamcProofs.RouteB.Checker.CallClause
import BeamcProofs.RouteB.Checker.EmptyMoved
import BeamcProofs.RouteB.Checker.GuardRun

/-!
# A builtin call's row has its domain (GUARD-PRE, the builtin half; LV)

`GuardRun.GuardPre` asks that at every runtime call of a followed run the called row's domain (`RowSem.pre`) holds. At
the two builtin thunks, the direct call (`CallBifDirect`) and the packed resolver (`ApplyMfaPacked`), it is proved:

* the machine is at the walk's current call (`current_call`), a producer's call that pushed a `B_CALL_BIF` barrier on
  the machine's argument words (`direct_step`, `resolver_step`);
* the walk stops at that barrier and takes it (`barrier_next`), so the source reads the paired call's operands and the
  words represent them (`BifVals.bif_vals`);
* the key in argument 1 is the constant the producer read (`arg1_at`), whose builtin the barrier names.

A `CallFunc` on any other native thunk is refused by the producer. The rows with no condition are closed by the table.
Left: `RtPre`, the rows of the `CallRt` symbols that do ask something (`BifCmp`'s operands: proved,
`CmpOperandsRun.rtPre_bifCmp`; `MakeFun`'s registers and captures: proved, `MakeFunPreRun.rtPre_makeFun`);
`BifKeys`, of the program: the thunk ids, that the machine's key table reads the producer's key (BIF-KEY, V5), and that
the producer's atoms have the program's names.
-/

namespace BeamcProofs.RouteB.Checker.GuardPreRun

open Aeneas Aeneas.Std Result
open BeamcCore.CertCheck
open BeamcProofs.CertCheck.ArmsReach (ArmRun)
open BeamcProofs.CertCheck.CallMove (barrier_of_src CallStat)
open BeamcProofs.CertCheck.CutShape (barrierAt srcAt)
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.SegprodTrace
open BeamcProofs.CertCheck.Walk (Facts Grow)
open BeamcProofs.RouteB.Checker.CallClause (CallAbi)
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.CutWholeBoot (BootX)
open BeamcProofs.RouteB.Checker.CutWholeBootRun (withProph)
open BeamcProofs.RouteB.Checker.CutWholeRuns
open BeamcProofs.RouteB.Checker.EmptyMoved (step_of_trace)
open BeamcProofs.RouteB.Checker.FollowRun
open BeamcProofs.RouteB.Checker.FollowStub
open BeamcProofs.RouteB.Checker.GuardRun (GuardPre guardRuns_run)
open BeamcProofs.RouteB.Checker.HeapMovesRun (AtBody MoveStat here_followed)
open BeamcProofs.RouteB.Checker.MachInv (wArena FlagState)
open BeamcProofs.RouteB.Checker.MacroBounds
open BeamcProofs.RouteB.Checker.MacroWindow (window_state)
open BeamcProofs.RouteB.Checker.ResolverKey (Admitted Keys key_followed)
open BeamcProofs.RouteB.Checker.RunGuard (CodeStatic)
open BeamcProofs.RouteB.Checker.RunPos (noCall_of_prop)
open BeamcProofs.RouteB.Checker.StoreRun (StubStore opAt_of)
open BeamcProofs.RouteB.Checker.Walk (WState Iter)
open BeamcProofs.RouteB.Checker.WalkPos (FnFacts running_of_step)
open BeamcProofs.RouteB.Checker.WalkStateAt (iter_grow good_of_event)
open BeamcProofs.RouteB.Checker.WholeStep
open BeamcProofs.RouteB.E2 (MfaDecode BifArgs)
open BeamcProofs.Sim.F0.AbiWitness (abiReal)
open BeamcProofs.Sim.MachEv (ArgsRepr heapView xWord)
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.SsaSym (Sigs WfTyped)
open BeamcProofs.SsaSym.W (Reads WEnv)
open BeamcProofs.Top (Traj InLen)
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim

variable {World : Type}

/-! ## The producer's step at a builtin thunk -/

set_option maxHeartbeats 1000000 in
/-- **The packed resolver's barrier reads the x registers in an arena its call only grows**
(`E2.one_op_applyMfaPacked_barrier` with the roots and their arena). -/
theorem resolver_words_grow {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task} {func k0 op : U32}
    {imm : alloc.vec.Vec U64} {args : alloc.vec.Vec U32} {roots : alloc.vec.Vec opt_verify.seg.Loc}
    {ws : alloc.vec.Vec opt_verify.seg.Write} (hf : mach_verify.segprod.THUNK_APPLY_MFA_PACKED = ok func)
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.CallFunc func k0) pos sp start onPath first prev sub =
      ok (.Ok (.Step (.Barrier op imm args roots) ws), p', ar', sp', onPath', first', prev', sub')) :
    ∃ a1 k m f n ar1, p.ri.args.val[1]? = some a1 ∧ mach_verify.segprod.const_before mf pos a1 = ok (some k) ∧
      MfaDecode k m f n ∧ mach_verify.segprod.xreg_words ar n = ok (.Ok args, ar1) ∧ Grows ar1 ar' ∧
      p'.steps = p.steps ∧ op = mach_verify.segprod.B_CALL_BIF ∧
      imm.val = [UScalar.cast .U64 m, UScalar.cast .U64 f] ∧ Admitted atoms m f n ∧ p'.ri = p.ri ∧
      ∃ (r0 : U8) (rets : Slice U32) (ar2 : BeamcCore.Opt.ssa_sym.sym.Arena), p.ri.rets.val[0]? = some r0 ∧
        rets.val = [UScalar.cast .U32 r0] ∧ mach_verify.segprod.call_clobbers p' ar1 rets = ok (ws, ar2) ∧
        mach_verify.segprod.call_roots p' mf ar2 pos sp = ok (roots, ar') := by
  obtain ⟨a1, k, m, f, n, h1, h2, -, dec, hp, -, nt, -, hadm, -, hop, himm⟩ :=
    BeamcProofs.RouteB.E2.one_op_applyMfaPacked_barrier hf h
  unfold mach_verify.segprod.one_op at h
  dsimp only at h
  obtain ⟨t1, ht1, h⟩ := (bind_eq_ok _ _ _).mp h
  have v1 := BeamcProofs.RouteB.E2.u32_max_sub
    (by unfold mach_verify.segprod.THUNK_CALL_BIF_DIRECT at ht1; exact ht1)
  have v0 := BeamcProofs.RouteB.E2.u32_max_sub
    (by unfold mach_verify.segprod.THUNK_APPLY_MFA_PACKED at hf; exact hf)
  split at h
  · rename_i e
    exfalso
    have := congrArg UScalar.val e
    simp at v1 v0
    scalar_tac
  obtain ⟨t2, ht2, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [hf] at ht2
  cases Result.ok_injective ht2
  rw [if_pos rfl] at h
  obtain ⟨a1', ha1, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain rfl : a1' = a1 := Option.some.inj ((BeamcProofs.RouteB.E2.vidx_some ha1).symm.trans h1)
  rw [h2] at h
  simp only [bind_ok] at h
  obtain ⟨i3, hi3, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨m', hm, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨i4, hi4, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨i5, hi5, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨f', hfm, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨i6, hi6, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨i7, hi7, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨n', hn, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨b, hb, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨j4, j6, hj4, hj6, em, ef, en⟩ := id dec
  obtain rfl := Result.ok_injective (hi4.symm.trans hj4)
  obtain rfl := Result.ok_injective (hi6.symm.trans hj6)
  obtain rfl : m' = m := by
    rw [em, BeamcProofs.RouteB.E2.lift_eq hi3]; exact (BeamcProofs.RouteB.E2.lift_eq hm).symm
  obtain rfl : f' = f := by
    rw [ef, BeamcProofs.RouteB.E2.lift_eq hi5]; exact (BeamcProofs.RouteB.E2.lift_eq hfm).symm
  obtain rfl : n' = n := by
    rw [en, BeamcProofs.RouteB.E2.lift_eq hi7]; exact (BeamcProofs.RouteB.E2.lift_eq hn).symm
  obtain rfl : b = false := by
    rw [hp] at nt
    exact Result.ok_injective (hb.symm.trans nt)
  rw [if_neg Bool.false_ne_true] at h
  obtain ⟨b1, -, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  swap
  · have e := Result.ok_injective h
    simp at e
  obtain ⟨b2, -, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  swap
  · have e := Result.ok_injective h
    simp at e
  obtain ⟨⟨r, ar1⟩, hx, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨cf, hcf, h⟩ := (bind_eq_ok _ _ _).mp h
  rcases BeamcProofs.RouteB.E2.branch_cases hcf with ⟨val, rfl, rfl⟩ | ⟨c, rfl, rfl⟩
  swap
  · dsimp only at h
    obtain ⟨r1, hr1, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨c', rfl⟩ := BeamcProofs.RouteB.E2.residual_err hr1
    have e := Result.ok_injective h
    simp at e
  dsimp only at h
  obtain ⟨r0, hr0, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨cr, hcr, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨rets, hrets, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨ws1, ar2⟩, hws, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨roots1, ar3⟩, hroots, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  have e := Result.ok_injective h
  simp only [Prod.mk.injEq, core.result.Result.Ok.injEq, mach_verify.segprod.Op.Step.injEq,
    opt_verify.seg.StepKind.Barrier.injEq, and_assoc] at e
  obtain ⟨-, -, eargs, ero, ews, -, ear, -⟩ := e
  subst eargs ero ews ear
  exact ⟨_, k, _, _, _, ar1, h1, h2, dec, hx,
    (call_clobbers_grows hws).trans (call_roots_grows hroots), by rw [hp], hop, himm, hadm, by rw [hp],
    r0, rets, ar2, BeamcProofs.RouteB.E2.vidx_some hr0,
    (by rw [← BeamcProofs.RouteB.E2.lift_eq hrets, ← BeamcProofs.RouteB.E2.lift_eq hcr]; rfl),
    by rw [hp]; exact hws, by rw [hp]; exact hroots⟩

section Producer
variable {W : SegCalls} {ci : Usize} {steps : List SymStep} {j : Nat} {c : Call W.mf W.sigs W.atoms} {a : SymStep}

/-- **The step of a call that handed a barrier back** and pushed nothing itself is that barrier. -/
theorem kind_of_step (I : Inv W.mf W.sigs W.atoms W.p0 steps W.arF (W.C ci)) (hc : W.C ci j = some c)
    (ha : steps[j]? = some a) {op : U32} {imm : alloc.vec.Vec U64} {xs : alloc.vec.Vec U32}
    {roots : alloc.vec.Vec opt_verify.seg.Loc} {ws : alloc.vec.Vec opt_verify.seg.Write}
    (hr : c.r = .Ok (.Step (.Barrier op imm xs roots) ws)) (hp : c.pA.steps = c.pB.steps) :
    a.kind = .Barrier op imm xs roots ∧ Grows c.arA W.arF ∧ ws = a.writes := by
  obtain ⟨c1, hc1, o, -⟩ := I.get _ a ha
  rw [hc] at hc1
  cases hc1
  cases o with
  | inCall lo hb _ _ =>
    have := (List.getElem?_eq_some_iff.mp hb).1
    rw [hp] at this
    omega
  | stepped hr' _ same pre =>
    rw [hr] at hr'
    cases hr'
    exact ⟨kind_of_skel same.1 (fun _ _ _ h => by cases h), pre, same.2.1⟩

/-- **The step of a direct builtin call**: the key it read, and its barrier on the C argument registers `2, 3, …`.
`own`: the function checks the call's exception itself, and then the barrier's immediate has a third word. -/
theorem direct_step (I : Inv W.mf W.sigs W.atoms W.p0 steps W.arF (W.C ci)) (ne : NoErr (W.C ci))
    (hc : W.C ci j = some c) {f k0 : U32} (hf : mach_verify.segprod.THUNK_CALL_BIF_DIRECT = ok f)
    (hop : c.op = .CallFunc f k0) (ha : steps[j]? = some a) :
    ∃ o a1 k m fn n imm xs roots ar1,
      mach_verify.segprod.call_bif_direct c.pB W.mf W.atoms c.arB c.pos c.sp = ok (.Ok o, c.arA) ∧
      c.pB.ri.args.val[1]? = some a1 ∧ mach_verify.segprod.const_before W.mf c.pos a1 = ok (some k) ∧
      mach_verify.segprod.direct_bif_fun W.atoms (UScalar.cast .U32 k) = ok (.Ok (m, fn, n)) ∧
      2 + n.val ≤ c.pB.ri.args.val.length ∧ xs.val.length = n.val ∧ BifArgs c.pB c.sp c.arB ar1 xs.val ∧
      Grows ar1 W.arF ∧ a.kind = .Barrier mach_verify.segprod.B_CALL_BIF imm xs roots ∧
      (∃ own, mach_verify.segprod.own_check c.pB W.mf c.pos = ok own ∧
        imm.val = [UScalar.cast .U64 m, UScalar.cast .U64 fn] ++ (if own then [1#u64] else [])) ∧
      Grows c.arA W.arF ∧
      ∃ ar2,
        mach_verify.segprod.call_clobbers c.pB ar1
          (Array.to_slice (Array.make 1#usize [UScalar.cast .U32 c.pB.ri.cret])) = ok (a.writes, ar2) ∧
        mach_verify.segprod.call_roots c.pB W.mf ar2 c.pos c.sp = ok (roots, c.arA) := by
  obtain ⟨o, hr⟩ : ∃ o, c.r = .Ok o := by
    rcases EventTgt.rt_answer hc ne (.inr (.inr ⟨f, k0, hop⟩)) with ⟨kind, ws, h⟩ | ⟨h, -⟩
    · exact ⟨_, h⟩
    · exact ⟨_, h⟩
  have e := c.eq
  rw [hr, hop] at e
  obtain ⟨hp, -, hcb⟩ := BeamcProofs.RouteB.E2.one_op_callBifDirect hf e
  obtain ⟨a1, k, h1, h2, m, fn, n, h3, h4, xs, ar1, h5, h6, ws, ar2, roots, imm, hcc, hcr, ⟨own, hown, him⟩, ho⟩ :=
    BeamcProofs.RouteB.E2.call_bif_direct_ok hcb
  rw [ho] at hr
  obtain ⟨hk, g, hw⟩ := kind_of_step I hc ha hr (by rw [hp])
  exact ⟨o, a1, k, m, fn, n, imm, xs, roots, ar1, hcb, h1, h2, h3, h4, h5, h6,
    ((call_clobbers_grows hcc).trans (call_roots_grows hcr)).trans g, hk,
    ⟨own, hown, BeamcProofs.RouteB.E2.bif_imm_val him⟩, g, ar2, by rw [← hw]; exact hcc, hcr⟩

/-- **The first step of a packed resolver's call**, tail or not: the key it read, and its barrier on the first x
registers; the locations it writes and roots, `q` the producer after the check of the call's shape. -/
theorem resolver_step (I : Inv W.mf W.sigs W.atoms W.p0 steps W.arF (W.C ci)) (ne : NoErr (W.C ci))
    (hc : W.C ci j = some c) {f k0 : U32} (hf : mach_verify.segprod.THUNK_APPLY_MFA_PACKED = ok f)
    (hop : c.op = .CallFunc f k0) (ha : steps[j]? = some a) (tl : TailRes W c → j = c.pB.steps.val.length) :
    ∃ a1 k m fn n imm xs roots ar1, c.pB.ri.args.val[1]? = some a1 ∧
      mach_verify.segprod.const_before W.mf c.pos a1 = ok (some k) ∧ MfaDecode k m fn n ∧
      mach_verify.segprod.xreg_words c.arB n = ok (.Ok xs, ar1) ∧ Grows ar1 W.arF ∧
      a.kind = .Barrier mach_verify.segprod.B_CALL_BIF imm xs roots ∧
      imm.val = [UScalar.cast .U64 m, UScalar.cast .U64 fn] ∧ Admitted W.atoms m fn n ∧
      ∃ (q : mach_verify.segprod.Prod) (r0 : U8) (rets : Slice U32) (ar2 ar3 : BeamcCore.Opt.ssa_sym.sym.Arena),
        q.ri = c.pB.ri ∧ c.pB.ri.rets.val[0]? = some r0 ∧ rets.val = [UScalar.cast .U32 r0] ∧
        mach_verify.segprod.call_clobbers q ar1 rets = ok (a.writes, ar2) ∧
        mach_verify.segprod.call_roots q W.mf ar2 c.pos c.sp = ok (roots, ar3) ∧ Grows ar3 W.arF := by
  have e := c.eq
  rcases EventTgt.rt_answer hc ne (.inr (.inr ⟨f, k0, hop⟩)) with ⟨kind, ws, hr⟩ | ⟨hr, -⟩
  · rw [hr, hop] at e
    obtain ⟨op, imm, xs, roots, rfl⟩ := callFunc_bar e kind ws rfl
    obtain ⟨a1, k, m, fn, n, ar1, h1, h2, h3, h4, h5, h6, rfl, him, hadm, hri, r0, rets, ar2, hr0, hrets, hcc, hcr⟩ :=
      resolver_words_grow hf e
    obtain ⟨hk, g, hw⟩ := kind_of_step I hc ha hr h6
    exact ⟨a1, k, m, fn, n, imm, xs, roots, ar1, h1, h2, h3, h4, h5.trans g, hk, him, hadm, c.pA, r0, rets, ar2,
      c.arA, hri, hr0, hrets, by rw [← hw]; exact hcc, hcr, g⟩
  · have hj := tl (EventTgt.tailRes_of hr (.inl ⟨_, _, hf, hop⟩))
    rw [hr, hop] at e
    obtain ⟨a1, k, m, fn, n, h1, h2, -, h3, -, hadm, -, -, -, xs, imm, roots, ws, _, _, r8, _, _, _, _, _, ar1, ar2,
      ar3, ar4, hx, him, hr8, hcc, hcr, hfw, -, hi, -, -, -, -, -, s0, -⟩ :=
      BeamcProofs.RouteB.E2.one_op_applyMfaPacked_tail hf e
    obtain ⟨c1, hc1, o, -⟩ := I.get _ a ha
    rw [hc] at hc1
    cases hc1
    cases o with
    | stepped hr' _ _ _ => rw [hr] at hr'; cases hr'
    | inCall lo hb same pre =>
      rw [hj, s0] at hb
      cases hb
      have hw : ws = a.writes := same.2.1
      have g3 : Grows ar3 W.arF := ((frame_exit_writes_grows hfw).trans (intern_grows' hi)).trans pre
      exact ⟨a1, k, m, fn, n, imm, xs, roots, ar1, h1, h2, h3, hx,
        ((call_clobbers_grows hcc).trans (call_roots_grows hcr)).trans g3,
        kind_of_skel same.1 (fun _ _ _ h => by cases h), him, hadm,
        { c.pB with resolved := some (m, fn, n), resolver_pos := c.pos }, r8, _, ar2, ar3, rfl, hr8, rfl,
        by rw [← hw]; exact hcc, hcr, g3⟩

end Producer

/-! ## The walk at the call -/

section Walk
variable {X : CutCtx World} {W : SegCalls} {pin : EntryPin} {ci : Usize} {σt : MachEv.State World} {y : WState}

/-- **At a `CallFunc` the machine is at the walk's current call**, and is read as it is: the ops the producer absorbs,
a tail resolver's exit and a cut's `Label` are no `CallFunc`. A tail resolver's call is at its first step. -/
theorem current_call (h : TgtPc X W pin ci σt y) {f k : U32}
    (hop : X.prog.opAt σt.func σt.m.pc = some (.CallFunc f k)) :
    ∃ (hs : ci.val < X.segs.val.length) (c : Call W.mf W.sigs W.atoms),
      BeamcProofs.CertCheck.SegprodTrace.Inv W.mf W.sigs W.atoms W.p0 X.segs.val[ci.val].steps.val W.arF (W.C ci) ∧
      W.C ci y.2.2.1.step.val = some c ∧ c.op = .CallFunc f k ∧ σt.m.pc = c.pos.val ∧
      (TailRes W c → y.2.2.1.step.val = c.pB.steps.val.length) ∧ seen X W ci σt y = σt ∧
      σt.m.regs c.pB.ri.ctx.val = pin.ctx ∧ σt.m.regs c.pB.ri.sp.val = pin.sp + c.sp.bv := by
  obtain ⟨hf, hs, c, d, hfn, hI, hc, ha, hctx, hsp, -⟩ := h
  have hfn' : X.prog.funcs[σt.func]? = some W.mf.ops.val := by rw [hf]; exact hfn
  have hop' : W.mf.ops.val[σt.m.pc]? = some (.CallFunc f k) := by rw [← opAt_of hfn']; exact hop
  have at_op : ∀ c' : Call W.mf W.sigs W.atoms, σt.m.pc = c'.pos.val → c'.op = .CallFunc f k := fun c' hp => by
    have e := c'.atOp
    rw [← hp, hop'] at e
    exact (Option.some.inj e).symm
  rcases ha with ⟨ha, tl, -⟩ | tl | ed
  · generalize hx : (σt.m.pc, d) = x at ha
    cases ha with
    | refl =>
      have hp : σt.m.pc = c.pos.val := congrArg Prod.fst hx
      have hd : d = c.sp := congrArg Prod.snd hx
      subst hd
      refine ⟨hs, c, hI, hc, at_op c hp, hp, tl, if_neg ?_, hctx, hsp⟩
      rintro ⟨c2, hc2, t, lt⟩
      rw [hc] at hc2
      cases hc2
      have := tl t
      omega
    | goto ca hx' hr np lp rest =>
      exfalso
      have e := at_op ca (congrArg Prod.fst (hx.trans hx'.symm))
      rcases goto_op ca hr with ⟨l, h⟩ | ⟨l, h⟩ | ⟨_, l, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases e.symm.trans h
  · exfalso
    rcases MidState.tailAt_op hfn' tl with ⟨n, h⟩ | ⟨r, h⟩ <;> cases hop.symm.trans h
  · exfalso
    obtain ⟨-, -, cond, l, l', -, -, hpc⟩ := ed
    rcases (hI.ok _ _ hc).pb.1.labOk l' with h | ⟨l2, h⟩
    · have lt := (List.getElem?_eq_some_iff.mp hop').1
      have le : W.mf.ops.val.length ≤ Usize.max := W.mf.ops.property
      rw [hpc, h, HeapStepRun.nopos_val] at lt
      omega
    · rw [← hpc, hop'] at h
      cases h

/-- **A path does not end at a barrier.** -/
theorem armRun_next {s : opt_verify.seg.Segment} {n : Nat} {arms : List U32} {tr : List (Nat × Nat)}
    (r : ArmRun s n arms tr) : ∀ (i st ch : Nat) (stp : SymStep), tr[i]? = some (st, ch) →
      s.steps.val[st]? = some stp → (∃ op imm xs ro, stp.kind = .Barrier op imm xs ro) → i + 1 < tr.length := by
  have cons : ∀ {x : Nat × Nat} {t : List (Nat × Nat)}, t ≠ [] →
      (∀ (i st ch : Nat) (stp : SymStep), t[i]? = some (st, ch) → s.steps.val[st]? = some stp →
        (∃ op imm xs ro, stp.kind = .Barrier op imm xs ro) → i + 1 < t.length) →
      ∀ (i st ch : Nat) (stp : SymStep), (x :: t)[i]? = some (st, ch) → s.steps.val[st]? = some stp →
        (∃ op imm xs ro, stp.kind = .Barrier op imm xs ro) → i + 1 < (x :: t).length := by
    intro x t ne ih i st ch stp h hs hk
    have pos : 0 < t.length := List.length_pos_iff.mpr ne
    rw [List.length_cons]
    rcases i with _ | i
    · omega
    · have := ih i st ch stp (by simpa using h) hs hk
      omega
  have last : ∀ {m c : Nat} {stp0 : SymStep}, s.steps.val[m]? = some stp0 →
      (∀ op imm xs ro, stp0.kind ≠ .Barrier op imm xs ro) →
      ∀ (i st ch : Nat) (stp : SymStep), [(m, c)][i]? = some (st, ch) → s.steps.val[st]? = some stp →
        (∃ op imm xs ro, stp.kind = .Barrier op imm xs ro) → i + 1 < [(m, c)].length := by
    intro m c stp0 h0 nb i st ch stp h hs hk
    exfalso
    rcases i with _ | i
    · simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      obtain rfl := Option.some.inj (h0.symm.trans hs)
      obtain ⟨op, imm, xs, ro, hk⟩ := hk
      exact nb op imm xs ro hk
    · simp at h
  induction r with
  | stop hs hk => exact last hs (fun _ _ _ _ h => by rw [hk] at h; cases h)
  | fail hs hk _ => exact last hs (fun _ _ _ _ h => by rw [hk] at h; cases h)
  | pass _ _ _ r ih => exact cons r.ne_nil ih
  | float _ _ _ r ih => exact cons r.ne_nil ih
  | branch _ _ _ r ih => exact cons r.ne_nil ih
  | plain _ _ r ih => exact cons r.ne_nil ih

/-- **The walk's iteration at a `Barrier` step resolves the step's arguments**, none of them `NONE`,
and has the step's immediates. -/
theorem iter_args {s : opt_verify.seg.Segment} {arms : Slice U32} {ar : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st : certcheck_mach.MState} {cur : certcheck_mach.Cursor} {step op : U32} {imm : alloc.vec.Vec U64}
    {args : alloc.vec.Vec U32} (hi : Iter s arms y (ar, st, cur, .Barrier step op imm args, false)) {a : SymStep}
    (ha : s.steps.val[y.2.2.1.step.val]? = some a) {op0 : U32} {imm0 : alloc.vec.Vec U64} {xs : alloc.vec.Vec U32}
    {ro : alloc.vec.Vec opt_verify.seg.Loc} (hk : a.kind = .Barrier op0 imm0 xs ro) :
    op = op0 ∧ imm.val = imm0.val ∧
      certcheck_mach.resolve_all y.1 y.2.1 (alloc.vec.Vec.deref xs) = ok (args, ar, st) ∧
      ∀ j (hj : j < args.val.length), args.val[j] ≠ ssa_sym.sym.NONE := by
  have hy := BeamcProofs.RouteB.Checker.Walk.iter_running hi
  obtain ⟨ary, sty, cury, evy, ry⟩ := y
  simp only at ha hy ⊢
  subst hy
  unfold Iter at hi
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := BeamcProofs.CertCheck.SameArgs.stop_args hi ha hk
  exact ⟨h1, h2, h3, h4⟩

variable {c : Nat} {pi : Usize} {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : U64}
  {psT : certcheck_mach.path_check.P} {lits : certcheck_word.Lits} {tr : List (Nat × Nat)} {i : Nat}

/-- **At a paired barrier's step the walk of an accepted path stops at the barrier and takes it.** -/
theorem barrier_next (R0 : Reads) (hA : Accepted X pi ci ar0 w0) (ct : PathTrace X pi ci tr)
    (ht : TgtAt X pi ci ar0 w0 i y psT lits) (hr : y.2.2.2.2 = true) (hsg : ci.val < X.segs.val.length)
    (small : y.2.2.1.step.val ≠ opt_verify.seg.NONE.val) {a : SymStep}
    (ha : X.segs.val[ci.val].steps.val[y.2.2.1.step.val]? = some a) {op0 : U32} {imm0 : alloc.vec.Vec U64}
    {xs : alloc.vec.Vec U32} {ro : alloc.vec.Vec opt_verify.seg.Loc} (hk : a.kind = .Barrier op0 imm0 xs ro)
    (nb : op0 ≠ mach_verify.segprod.B_BIFCMP) :
    ∃ (hpc : pi.val < X.cert.cut.paths.val.length) (ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena)
      (st st2 : certcheck_mach.MState) (cur cur2 : certcheck_mach.Cursor) (step op : U32) (imm : alloc.vec.Vec U64)
      (args : alloc.vec.Vec U32) (ps' : certcheck_mach.path_check.P),
      Iter X.segs.val[ci.val] (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y
        (ar, st, cur, .Barrier step op imm args, false) ∧
      certcheck_mach.path_check.tgt_event ar X.segs.val[ci.val] st psT cur (.Barrier step op imm args) =
        ok ((opt_verify.VALID, none), ar2, st2, ps', cur2) ∧
      Facts ar ∧ BeamcProofs.CertCheck.Extend.NoNewVal (wArena y.1) (wArena ar) ∧ y.1.nodes.val <+: ar.nodes.val := by
  obtain ⟨hpc, hsg', r⟩ := id ct
  obtain ⟨ch, hn⟩ := (step_of_trace ht ct hr).resolve_right small
  have hlt : i + 1 < tr.length := armRun_next r i _ ch a hn ha ⟨_, _, _, _, hk⟩
  have hb : barrierAt X.segs.val[ci.val] y.2.2.1.step.val = true := by
    unfold barrierAt
    rw [ha]
    simp only [hk]
    simpa using nb
  have hsrc : srcAt X.segs.val[ci.val] tr false i = true := by
    simp [srcAt, hn, hb]
  obtain ⟨y', psT', lits', ar, st, cur, step, op, imm, args, ar2, st2, cur2, ps', ht', hr', -, -, hi, hte, fa2⟩ :=
    barrier_of_src hA ct hlt hpc hsg hsrc
  obtain ⟨x0, ps0, _, _, h0, w, w'⟩ := BeamcProofs.CertCheck.RetWord.tgtAt_same hpc hsg ht ht'
  obtain ⟨e1, e2⟩ := BeamcProofs.CertCheck.RetWord.walkRun_det h0 i _ _ _ _ w w' hr hr'
  rw [e1] at hi
  rw [e2] at hte
  have gEv : Grow (ar, st) (ar2, st2) := tgt_event_grow (barGrows CutStepGlue.gcGrows) hte
  exact ⟨hpc, ar, ar2, st, st2, cur, cur2, step, op, imm, args, ps', hi, hte,
    BeamcProofs.CertCheck.Walk.facts_back' (a := (ar, st)) (b := (ar2, st2)) gEv fa2,
    (BeamcProofs.CertCheck.NoNewValue.event_noNew R0 hA ct hlt ht hpc hsg hi hte).1,
    (iter_grow hi (good_of_event hte)).1⟩

/-- **At a builtin call's step the barrier's argument words represent values.** `words`: what the step's argument nodes
hold, resolved at the walk's state. -/
theorem vals_here (R0 : Reads) (hA : Accepted X pi ci ar0 w0) (ct : PathTrace X pi ci tr)
    (ht : TgtAt X pi ci ar0 w0 i y psT lits) (hr : y.2.2.2.2 = true) (hsg : ci.val < X.segs.val.length)
    (small : y.2.2.1.step.val ≠ opt_verify.seg.NONE.val) {entryCsr : Nat → BitVec 64}
    {cm : Usize → BeamcProofs.CertCheck.PendPin.PathCm} {ma : Usize → BeamcProofs.CertCheck.PendPin.PathMa}
    {pw : Usize → BeamcProofs.CertCheck.PendPin.PathRets} {σs : State World}
    (hb : InvBody X entryCsr pin c cm ma pw W σs σt pi ci ar0 w0 y psT) (hseen : seen X W ci σt y = σt)
    (CS : CallStat X) {sigs : Sigs} (wf : WfTyped sigs X.f)
    (hreg : X.abi.heap_reg ≠ ssa_sym.sym.NONE → X.abi.heap_reg.val = X.arch.heapReg)
    (al8 : (σt.m.regs X.arch.heapReg).toNat % 8 = 0)
    (hnc : ∀ a, σt.proc.youngLo.toNat ≤ a → a + 8 ≤ (σt.m.regs X.arch.heapReg).toNat →
      σt.proc.ctxAddrs a = false) {a : SymStep}
    (ha : X.segs.val[ci.val].steps.val[y.2.2.1.step.val]? = some a) {imm0 : alloc.vec.Vec U64}
    {xs : alloc.vec.Vec U32} {ro : alloc.vec.Vec opt_verify.seg.Loc}
    (hk : a.kind = .Barrier mach_verify.segprod.B_CALL_BIF imm0 xs ro) {argWord : Nat → BitVec 64}
    (words : ∀ {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {st : certcheck_mach.MState} {args : alloc.vec.Vec U32},
      certcheck_mach.resolve_all y.1 y.2.1 (alloc.vec.Vec.deref xs) = ok (args, ar, st) →
      (∀ j (hj : j < args.val.length), args.val[j] ≠ ssa_sym.sym.NONE) → Facts ar →
      y.1.nodes.val <+: ar.nodes.val → ∀ {Zn : BeamcProofs.CertCheck.Region.Zones} {E : WEnv}
        {ρ : Nat → BitVec 64} {φ : Nat → FlagState},
      BeamcProofs.CertCheck.Coh.Coh Zn (Reads.ofState σt.m) ar st E ρ φ → E.ctx = pin.ctx → E.spEntry = pin.sp →
        ∀ j (hj : j < args.val.length), ρ args.val[j].val = argWord j) :
    ∃ vs, ArgsRepr (heapView X.arch X.prog σt) ((List.range xs.val.length).map argWord) vs := by
  obtain ⟨hpc, ar, ar2, st, st2, cur, cur2, step, op, imm, args, ps', hi, hte, fa, nnv, pre⟩ :=
    barrier_next R0 hA ct ht hr hsg small ha hk BeamcProofs.CertCheck.SegprodBifCmp.b_call_bif_ne
  obtain ⟨hop, -, hres, nn⟩ := iter_args hi ha hk
  have hl : args.val.length = xs.val.length := by
    have := (BeamcProofs.CertCheck.SameArgs.resolveAll_good R0 hres).1
    rwa [BeamcProofs.Ssa.deref_val] at this
  obtain ⟨vs, h⟩ := BeamcProofs.CertCheck.BifVals.bif_vals R0 CutStepGlue.gcGrows hA ht hpc hsg hi hte hop hb hseen fa
    nnv CS.lk CS.lf CS.stat CS.small wf hreg al8 hnc hres nn (argWord := argWord)
    (fun coh h1 h2 => words hres nn fa pre coh h1 h2)
  rw [hl] at h
  exact ⟨vs, h⟩

end Walk

/-! ## The machine at the call -/

section Machine
variable {P : WProg World} {mabi : MachEv.Abi} {sigs : Sigs} {g : Nat} {s : MachEv.State World}

/-- **What the walk gives at a builtin thunk's call** at a position where its invariant holds: the walk's current call,
and that the words of the arguments represent values once the call's step is known. -/
theorem call_here (F : FnFacts P g) (S : FnStat P mabi sigs g) (arch : (P.X g).arch = P.arch) (h : AtBody P g s)
    (al8 : (s.m.regs P.arch.heapReg).toNat % 8 = 0)
    (hnc : ∀ a, s.proc.youngLo.toNat ≤ a → a + 8 ≤ (s.m.regs P.arch.heapReg).toNat →
      s.proc.ctxAddrs a = false)
    {f k0 : U32} (hop : P.prog.opAt s.func s.m.pc = some (.CallFunc f k0)) :
    ∃ (ci : Usize) (c : Call (P.W g).mf (P.W g).sigs (P.W g).atoms) (n : Nat) (steps : List SymStep) (a : SymStep)
      (pin : EntryPin), s.func = g ∧
      BeamcProofs.CertCheck.SegprodTrace.Inv (P.W g).mf (P.W g).sigs (P.W g).atoms (P.W g).p0 steps (P.W g).arF
        ((P.W g).C ci) ∧ NoErr ((P.W g).C ci) ∧ (P.W g).C ci n = some c ∧ steps[n]? = some a ∧
      c.op = .CallFunc f k0 ∧ s.m.pc = c.pos.val ∧ (TailRes (P.W g) c → n = c.pB.steps.val.length) ∧
      pin.ctx = s.proc.ctxAddr ∧ s.m.regs c.pB.ri.ctx.val = pin.ctx ∧
      s.m.regs c.pB.ri.sp.val = pin.sp + c.sp.bv ∧
      ∀ {imm0 : alloc.vec.Vec U64} {xs : alloc.vec.Vec U32} {ro : alloc.vec.Vec opt_verify.seg.Loc}
        {argWord : Nat → BitVec 64}, a.kind = .Barrier mach_verify.segprod.B_CALL_BIF imm0 xs ro →
        (∀ {ary ar : BeamcCore.Opt.ssa_sym.sym.Arena} {sty st : certcheck_mach.MState} {args : alloc.vec.Vec U32},
          certcheck_mach.resolve_all ary sty (alloc.vec.Vec.deref xs) = ok (args, ar, st) →
          (∀ j (hj : j < args.val.length), args.val[j] ≠ ssa_sym.sym.NONE) → Facts ar →
          (P.W g).arF.nodes.val <+: ar.nodes.val → ∀ {Zn : BeamcProofs.CertCheck.Region.Zones} {E : WEnv}
            {ρ : Nat → BitVec 64} {φ : Nat → FlagState},
          BeamcProofs.CertCheck.Coh.Coh Zn (Reads.ofState s.m) ar st E ρ φ → E.ctx = pin.ctx →
            E.spEntry = pin.sp → ∀ j (hj : j < args.val.length), ρ args.val[j].val = argWord j) →
        ∃ vs, ArgsRepr (heapView P.arch P.prog s) ((List.range xs.val.length).map argWord) vs := by
  obtain ⟨-, eC, pin, c0, cm, ma, pw, σs, pi, ci, ar0, w0, y, psT, lits, tr, i, hb, hA, ct, -, ht, hr, -⟩ := h
  obtain ⟨_, _, _, -, -, ⟨hctx, -⟩, -, -, -, tp⟩ := id hb
  have hf : s.func = g := tp.1.trans F.func
  obtain ⟨hs, c, I, hc, hcop, hp, tl, hseen, rc, rs⟩ := current_call tp (by rw [F.prog]; exact hop)
  have hlt := I.lt hc
  have cap := I.cap
  refine ⟨ci, c, _, _, _, pin, hf, I, S.table.noErr ci hs, hc, List.getElem?_eq_getElem hlt, hcop, hp, tl, hctx, rc, rs,
    ?_⟩
  intro imm0 xs ro argWord hk words
  have pre := S.grow i pi ci ar0 w0 y psT lits hA ht
  obtain ⟨vs, h⟩ := vals_here (Reads.ofState s.m) hA ct ht hr hs (by omega) hb hseen S.call S.edge.wf
    S.edge.heap (by rw [arch]; exact al8) (by rw [arch]; exact hnc)
    (List.getElem?_eq_getElem hlt) hk (argWord := argWord)
    (fun hres nn fa pr => fun coh h1 h2 => words hres nn fa (pre.trans pr) coh h1 h2)
  rw [arch, F.prog] at h
  exact ⟨vs, h⟩

/-- **At a direct builtin call the C arguments `2, 3, …` represent values**, as many as the called builtin takes. -/
theorem direct_vals (F : FnFacts P g) (S : FnStat P mabi sigs g) (arch : (P.X g).arch = P.arch) (h : AtBody P g s)
    (al8 : (s.m.regs P.arch.heapReg).toNat % 8 = 0)
    (hnc : ∀ a, s.proc.youngLo.toNat ≤ a → a + 8 ≤ (s.m.regs P.arch.heapReg).toNat →
      s.proc.ctxAddrs a = false)
    {f k0 : U32} (hop : P.prog.opAt s.func s.m.pc = some (.CallFunc f k0))
    (hf : mach_verify.segprod.THUNK_CALL_BIF_DIRECT = ok f) :
    ∃ (c : Call (P.W g).mf (P.W g).sigs (P.W g).atoms) (o : mach_verify.segprod.Op) (a1 : U8) (k : U64) (m fn : U32)
      (n : U8), s.func = g ∧ c.op = .CallFunc f k0 ∧ s.m.pc = c.pos.val ∧ c.pB.ri.args.val.map (·.val) = P.arch.cArgs ∧
      mach_verify.segprod.call_bif_direct c.pB (P.W g).mf (P.W g).atoms c.arB c.pos c.sp = ok (.Ok o, c.arA) ∧
      c.pB.ri.args.val[1]? = some a1 ∧ mach_verify.segprod.const_before (P.W g).mf c.pos a1 = ok (some k) ∧
      mach_verify.segprod.direct_bif_fun (P.W g).atoms (UScalar.cast .U32 k) = ok (.Ok (m, fn, n)) ∧
      2 + n.val ≤ P.arch.cArgs.length ∧
      ∃ vs, ArgsRepr (heapView P.arch P.prog s) ((List.range n.val).map (fun i => P.arch.arg s.m (2 + i))) vs := by
  obtain ⟨ci, c, j, steps, a, pin, hg, I, ne, hc, ha, hcop, hp, -, -, rc, rs, vals⟩ := call_here F S arch h al8 hnc hop
  obtain ⟨o, a1, k, m, fn, n, imm, xs, ro, ar1, h1, h2, h3, h4, h5, hl, args, gr, hk, -⟩ :=
    direct_step I ne hc hf hcop ha
  have hri := S.args ci j c hc
  refine ⟨c, o, a1, k, m, fn, n, hg, hcop, hp, hri, h1, h2, h3, h4, by rw [← hri, List.length_map]; exact h5, ?_⟩
  rw [← hl]
  refine vals hk fun hres nn fa pre => ?_
  intro Zn E ρ φ coh e1 e2
  exact BeamcProofs.CertCheck.SameArgs.bifDirect_words (by rw [BeamcProofs.Ssa.deref_val]; exact args) hri hres nn fa.1
    (gr.1.trans pre) (BeamcProofs.CertCheck.LiveWalk.ovf_of_grows gr S.room) fa.2.2.2.1 coh
    ⟨rc.trans e1.symm, by rw [rs, e2]⟩

/-- **At a packed resolver's call the first x registers represent values**, as many as its key says. -/
theorem resolver_vals (A : CallAbi P mabi) (F : FnFacts P g) (S : FnStat P mabi sigs g)
    (arch : (P.X g).arch = P.arch) (h : AtBody P g s) (al8 : (s.m.regs P.arch.heapReg).toNat % 8 = 0)
    (hnc : ∀ a, s.proc.youngLo.toNat ≤ a → a + 8 ≤ (s.m.regs P.arch.heapReg).toNat →
      s.proc.ctxAddrs a = false) {f k0 : U32}
    (hop : P.prog.opAt s.func s.m.pc = some (.CallFunc f k0))
    (hf : mach_verify.segprod.THUNK_APPLY_MFA_PACKED = ok f) :
    ∃ (c : Call (P.W g).mf (P.W g).sigs (P.W g).atoms) (a1 : U8) (k : U64) (m fn n : U32),
      s.func = g ∧ c.op = .CallFunc f k0 ∧ s.m.pc = c.pos.val ∧ c.pB.ri.args.val.map (·.val) = P.arch.cArgs ∧
      c.pB.ri.args.val[1]? = some a1 ∧ mach_verify.segprod.const_before (P.W g).mf c.pos a1 = ok (some k) ∧
      MfaDecode k m fn n ∧
      ∃ vs, ArgsRepr (heapView P.arch P.prog s) ((List.range n.val).map (fun i => xWord mabi s i)) vs := by
  obtain ⟨ci, c, j, steps, a, pin, hg, I, ne, hc, ha, hcop, hp, tl, hctx, -, -, vals⟩ := call_here F S arch h al8 hnc hop
  obtain ⟨a1, k, m, fn, n, imm, xs, ro, ar1, h1, h2, h3, hx, gr, hk, -⟩ := resolver_step I ne hc hf hcop ha tl
  refine ⟨c, a1, k, m, fn, n, hg, hcop, hp, S.args ci j c hc, h1, h2, h3, ?_⟩
  rw [← (BeamcProofs.CertCheck.SegprodSound.xreg_words_writes hx).1]
  refine vals hk fun hres nn fa pre => ?_
  intro Zn E ρ φ coh e1 _
  exact BeamcProofs.CertCheck.SameArgs.resolver_words A.xr A.hoff hx hres nn fa.1 (gr.1.trans pre)
    (BeamcProofs.CertCheck.LiveWalk.ovf_of_grows gr S.room) fa.2.2.2.1 coh (e1.trans hctx)

/-- **At a producer's `CallFunc` on a native thunk** the thunk is the direct builtin call or the packed resolver: every
other id is refused. -/
theorem thunk_of_body (F : FnFacts P g) (S : FnStat P mabi sigs g) (arch : (P.X g).arch = P.arch) (h : AtBody P g s)
    (al8 : (s.m.regs P.arch.heapReg).toNat % 8 = 0)
    (hnc : ∀ a, s.proc.youngLo.toNat ≤ a → a + 8 ≤ (s.m.regs P.arch.heapReg).toNat →
      s.proc.ctxAddrs a = false)
    {f k0 : U32} (hop : P.prog.opAt s.func s.m.pc = some (.CallFunc f k0)) (big : 4294967040 ≤ f.val) :
    mach_verify.segprod.THUNK_CALL_BIF_DIRECT = ok f ∨ mach_verify.segprod.THUNK_APPLY_MFA_PACKED = ok f := by
  obtain ⟨ci, c, j, steps, a, pin, -, I, ne, hc, -, hcop, -⟩ := call_here F S arch h al8 hnc hop
  rcases EventTgt.rt_answer hc ne (.inr (.inr ⟨f, k0, hcop⟩)) with ⟨kind, ws, hr⟩ | ⟨-, ho⟩
  swap
  · rw [hcop] at ho
    exact .inr ho.callFunc
  have e := c.eq
  rw [hr, hcop] at e
  obtain ⟨t1, ht1⟩ : ∃ t, mach_verify.segprod.THUNK_CALL_BIF_DIRECT = ok t := by
    have h := e
    unfold mach_verify.segprod.one_op at h
    dsimp only at h
    obtain ⟨t, ht, -⟩ := (bind_eq_ok _ _ _).mp h
    exact ⟨t, ht⟩
  by_cases n1 : f = t1
  · exact .inl (n1 ▸ ht1)
  obtain ⟨t2, ht2⟩ : ∃ t, mach_verify.segprod.THUNK_APPLY_MFA_PACKED = ok t := by
    have h := e
    unfold mach_verify.segprod.one_op at h
    dsimp only at h
    obtain ⟨t, ht, h⟩ := (bind_eq_ok _ _ _).mp h
    rw [ht1] at ht
    cases Result.ok_injective ht
    rw [if_neg n1] at h
    obtain ⟨t, ht, -⟩ := (bind_eq_ok _ _ _).mp h
    exact ⟨t, ht⟩
  by_cases n2 : f = t2
  · exact .inr (n2 ▸ ht2)
  · exact (OpenTgtOf.one_op_native_absurd ht1 ht2 n1 n2 big e).elim

end Machine

/-! ## The guard's `pre` -/

section Run
variable {P : WProg World} {mabi : MachEv.Abi} {s0 : MachEv.State World} {σ0 : State World} {row : MachEv.AbiRow}
  {sigs : Sigs}

/-- **On every run from the boot state argument 1 at a thunk's call is the constant the producer read before it**: the
run as its states `σ` and events `ev`. -/
theorem arg1_run {f0 : Nat} {σ : Nat → MachEv.State World} {ev : Nat → Trace} {n g : Nat}
    (steps : ∀ q, q < n → MachEvStep P.arch mabi P.prog P.tbl P.runtime (σ q) (ev q) (σ (q + 1)))
    (init : MachEv.Init P.arch mabi P.prog f0 (σ 0)) (run : (σ n).outcome = .running) (hg : (σ n).func = g)
    (code : P.prog.funcs[g]? = some (P.W g).mf.ops.val) {c : Call (P.W g).mf (P.W g).sigs (P.W g).atoms}
    (hp : (σ n).m.pc = c.pos.val) {f x : U32} (hcop : c.op = .CallFunc f x)
    (args : c.pB.ri.args.val.map (·.val) = P.arch.cArgs)
    (np : ∀ cal, P.tbl.calleeAt P.prog (σ n).func (σ n).m.pc = some cal → (P.tbl.row cal).resumes ≠ .poll)
    {a1 : U8} {k : U64} (h1 : c.pB.ri.args.val[1]? = some a1)
    (h2 : mach_verify.segprod.const_before (P.W g).mf c.pos a1 = ok (some k)) : P.arch.arg (σ n).m 1 = k.bv := by
  obtain ⟨j0, hj0, st, v⟩ := BeamcProofs.RouteB.E2.const_before_value_straight h2
  obtain ⟨mm, lr, hm, -⟩ := BeamcProofs.RouteB.E2.lineRun_of_init (σ := σ) (ev := ev) (K := n)
    steps init run hg code hp hj0.le st
    (fun l h => by
      rw [c.atOp, hcop] at h
      cases h)
    (fun cal h => np cal (by rw [hg, hp]; exact h))
  have e : P.arch.cArgs[1]? = some a1.val := by
    rw [← args, List.getElem?_map, h1]
    rfl
  unfold MachEv.Arch.arg
  rw [e, hm]
  exact v mm lr

/-- `arg1_run` on a trajectory. -/
theorem arg1_at {f0 : Nat} (init : MachEv.Init P.arch mabi P.prog f0 s0) {τ : Traj (edgeW P mabi) s0} {n g : Nat}
    (hin : InLen τ.len n) (run : (τ.st n).outcome = .running) (hg : (τ.st n).func = g)
    (code : P.prog.funcs[g]? = some (P.W g).mf.ops.val) {c : Call (P.W g).mf (P.W g).sigs (P.W g).atoms}
    (hp : (τ.st n).m.pc = c.pos.val) {f x : U32} (hcop : c.op = .CallFunc f x)
    (args : c.pB.ri.args.val.map (·.val) = P.arch.cArgs)
    (np : ∀ cal, P.tbl.calleeAt P.prog (τ.st n).func (τ.st n).m.pc = some cal → (P.tbl.row cal).resumes ≠ .poll)
    {a1 : U8} {k : U64} (h1 : c.pB.ri.args.val[1]? = some a1)
    (h2 : mach_verify.segprod.const_before (P.W g).mf c.pos a1 = ok (some k)) : P.arch.arg (τ.st n).m 1 = k.bv :=
  arg1_run (σ := τ.st) (ev := τ.ev) (fun q hq => τ.step q (hin.le hq)) (by rw [τ.start]; exact init) run hg code hp
    hcop args np h1 h2

/-- **The program's native thunks** (named premises; of the program): the two builtin thunks have the producer's ids,
every thunk id is a reserved one, the machine reads the key of a direct call the producer accepted as the builtin
the producer read it as (BIF-KEY, V5: `E2.direct_bif_fun_ok`), and the producer's atoms have the program's names. -/
structure BifKeys (P : WProg World) : Prop where
  uniq : ∀ f : U32, P.tbl.thunkOf f.val = some .bifDirect → mach_verify.segprod.THUNK_CALL_BIF_DIRECT = ok f
  direct : ∀ f : U32, mach_verify.segprod.THUNK_CALL_BIF_DIRECT = ok f → P.tbl.thunkOf f.val = some .bifDirect
  native : ∀ (f : U32) k, P.tbl.thunkOf f.val = some k → 4294967040 ≤ f.val
  key : ∀ g, g < P.nfun → ∀ {p : mach_verify.segprod.Prod} {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {pos : Usize}
    {d : I64} {o : mach_verify.segprod.Op},
    mach_verify.segprod.call_bif_direct p (P.W g).mf (P.W g).atoms ar pos d = ok (.Ok o, ar') →
    ∀ {a1 : U8} {k : U64} {m f : U32} {n : U8}, p.ri.args.val[1]? = some a1 →
      mach_verify.segprod.const_before (P.W g).mf pos a1 = ok (some k) →
      mach_verify.segprod.direct_bif_fun (P.W g).atoms (UScalar.cast .U32 k) = ok (.Ok (m, f, n)) →
      P.prog.bifOfKey k.val = some (m.val, f.val, n.val)
  atoms : ∀ g, g < P.nfun → ∀ i s, (P.W g).atoms.val[i]? = some s → P.prog.atomName i = s

/-- **GUARD-PRE at the runtime symbols whose row asks something of the calling state** (named premise): `BifCmp`,
whose case `CmpOperandsRun.rtPre_bifCmp` proves (TERMCMP-OPERAND-WORDS), `MakeFun`, whose case
`MakeFunPreRun.rtPre_makeFun` proves, and the symbols that are not admitted. -/
def RtPre (P : WProg World) (σ0 : State World) (s0 : MachEv.State World) : Prop :=
  ∀ (τ : Traj (edgeW P abiReal) s0) n, InLen τ.len n → (τ.st n).outcome = .running → SoFar σ0 τ → FollowedTo σ0 τ n →
    ∀ sym, sym ≠ .Yield → sym ≠ .GcAlloc → sym ≠ .Raise → sym ≠ .RecvPeek → sym ≠ .RecvWait →
      P.tbl.calleeAt P.prog (τ.st n).func (τ.st n).m.pc = some (.rt sym) →
        (P.tbl.row (.rt sym)).sem.pre MachEv.Arch.x86 abiReal P.prog (τ.st n)

/-- **GUARD-PRE, the builtin half**: at every runtime call of a followed run the called row's domain holds, over the
`CallRt` rows' own (`RtPre`). -/
theorem guardPre_of {cert : MachRel.Cert} (b : Boot P abiReal cert s0 σ0) (S : ProgStat P abiReal row sigs)
    (x86 : P.arch = MachEv.Arch.x86) {unpack : BitVec 64 → Option (Nat × Nat × Nat)}
    {exportOf : Nat → Nat → Nat → Option (BitVec 64)} (K : Keys P unpack exportOf) (BK : BifKeys P)
    (rt : RtPre P σ0 s0) : GuardPre P σ0 s0 := by
  intro τ n hin run so H c hc
  obtain ⟨th, un, ex, tbl⟩ := S.tbl
  rcases c with sym | kind | _
  · by_cases h1 : sym = .Yield
    · subst h1; rw [tbl]; trivial
    by_cases h2 : sym = .GcAlloc
    · subst h2; rw [tbl]; trivial
    by_cases h3 : sym = .Raise
    · subst h3; rw [tbl]; trivial
    by_cases h4 : sym = .RecvPeek
    · subst h4; rw [tbl]; trivial
    by_cases h5 : sym = .RecvWait
    · subst h5; rw [tbl]; trivial
    exact rt τ n hin run so H sym h1 h2 h3 h4 h5 hc
  swap
  · rw [tbl]; trivial
  obtain ⟨f0, _, _, _, init, -⟩ := b.boot
  obtain ⟨f, k0, hop, hth⟩ : ∃ f k0, P.prog.opAt (τ.st n).func (τ.st n).m.pc = some (.CallFunc f k0) ∧
      P.tbl.thunkOf f.val = some kind := by
    have h := hc
    unfold MachEv.AbiTable.calleeAt at h
    split at h
    · cases h
    · cases h
    · rename_i f x e
      cases ht : P.tbl.thunkOf f.val with
      | none => rw [ht] at h; cases h
      | some t =>
        rw [ht] at h
        cases h
        exact ⟨f, x, e, ht⟩
    · cases h
  have runs : ∀ j, j ≤ n → (τ.st j).outcome = .running := by
    intro j hj
    rcases Nat.lt_or_ge j n with h | h
    · exact running_of_step (τ := τ) (hin.le h)
    · obtain rfl : j = n := by omega
      exact run
  have nS : ¬ InStub P τ.st n := fun h => by
    obtain ⟨op, ho, hs⟩ := so.stub n hin h
    have ho' : P.prog.opAt (τ.st n).func (τ.st n).m.pc = some op := ho
    rw [hop] at ho'
    cases ho'
    exact hs.2.1 f k0 rfl
  have nW : ¬ InWindow P τ.st n := fun h => by
    rw [(window_state S.prod hin h).2] at hc
    cases hc
  rcases here_followed b S hin (Nat.le_refl n) runs H nS nW with ⟨g, body⟩ | hp
  swap
  · rw [noCall_of_prop hp] at hc
    cases hc
  have hg := body.1
  have F := S.facts g hg
  have SF := S.fn g hg
  have arch := (S.shared g hg).1
  have rows : (P.tbl.row (.thunk .bifDirect)).sem = .bifDirect ∧ (P.tbl.row (.thunk .bifDirect)).resumes = .next := by
    rw [tbl]; exact ⟨rfl, rfl⟩
  have hm := FollowStub.memHere_run b n hin (so.mem n hin)
  have al8 := hm.al8
  have hnc : ∀ a, (τ.st n).proc.youngLo.toNat ≤ a → a + 8 ≤ ((τ.st n).m.regs P.arch.heapReg).toNat →
      (τ.st n).proc.ctxAddrs a = false := fun a h1 h2 => hm.sep.2.2.2.2.2 a h1 (h2.trans hm.sep.1)
  rw [← x86]
  rcases thunk_of_body F SF arch body al8 hnc hop (BK.native f kind hth) with hf | hf
  · obtain rfl : kind = .bifDirect := Option.some.inj (hth.symm.trans (BK.direct f hf))
    obtain ⟨cl, o, a1, k, m, fn, a, hfn, hcop, hp, hri, h1, h2, h3, h4, h5, vs, hv⟩ :=
      direct_vals F SF arch body al8 hnc hop hf
    have ha := arg1_at init hin run hfn F.code hp hcop hri
      (fun cal h => by rw [hc] at h; cases h; rw [rows.2]; exact fun e => by cases e) h2 h3
    rw [rows.1]
    simp only [MachEv.RowSem.pre]
    exact ⟨m.val, fn.val, a.val, vs, by rw [ha]; exact BK.key g hg h1 h2 h3 h4, h5, hv⟩
  · obtain rfl : kind = .applyMfaPacked := Option.some.inj (hth.symm.trans (S.thunk f hf))
    obtain ⟨cl, a1, k, m, fn, a, hfn, hcop, hp, hri, h2, h3, h4, vs, hv⟩ :=
      resolver_vals S.call F SF arch body al8 hnc hop hf
    have ha := arg1_at init hin run hfn F.code hp hcop hri
      (fun cal h => by rw [hc] at h; cases h; rw [S.prod.next _ (.inl rfl)]; exact fun e => by cases e) h2 h3
    obtain ⟨m', f', a', hu, hb⟩ := key_followed K S.prod init (fun g hg => (S.fn g hg).table)
      (fun g hg => (S.fn g hg).args) hin run so H hc
    have e : unpack (P.arch.arg (τ.st n).m 1) = some (m.val, fn.val, a.val) := by
      rw [ha, K.unpack, BeamcProofs.RouteB.E2.AdmittedF0.mfaDecode_vals h4]
    have e' := Option.some.inj (hu.symm.trans e)
    simp only [Prod.mk.injEq] at e'
    obtain ⟨rfl, rfl, ea⟩ := e'
    rw [K.sem]
    simp only [MachEv.RowSem.pre]
    refine ⟨m.val, fn.val, a', hu, fun _ => ⟨?_, fun _ => ⟨vs, by rw [ea]; exact hv⟩⟩⟩
    rintro ⟨n1, n2, h⟩
    rw [n1, n2] at hb
    rcases h with h | h <;> rw [h] at hb <;> exact absurd hb (by decide)

end Run

/-- **The guard along every run from the boot** (`GuardRun.guardRuns_run`), with GUARD-PRE's builtin half proved. -/
theorem guardRuns_rt {P : WProg World} {s0 : MachEv.State World} {σ0 : State World} (R0 : Reads) {row : MachEv.AbiRow}
    {sigs : Sigs} (S : ∀ cm ma pw, ProgStat (withProph P cm ma pw) abiReal row sigs) (ulens : ∀ L ∈ P.ulens, 0 < L)
    (hne : ∃ L, L ∈ P.ulens) {cert : MachRel.Cert} (hX : BootX P abiReal cert)
    (hcert : ∀ g fc, cert.funcs g = some fc → g < P.nfun) (b : Boot P abiReal cert s0 σ0)
    (O : RunsOwe P abiReal row σ0 s0) {dep : Nat → Nat → Bool} {fl : Nat → Nat → beamc_core.mach.Cond → Bool}
    (G : ∀ g, g < P.nfun → MoveStat P g) (cs : CodeStatic P.prog P.tbl dep fl) (x86 : P.arch = MachEv.Arch.x86)
    (frame : ∀ g, g < P.nfun → P.prog.frameSize g = (P.W g).mf.frame_size.val) (stub : StubStore P dep σ0 s0)
    {unpack : BitVec 64 → Option (Nat × Nat × Nat)} {exportOf : Nat → Nat → Nat → Option (BitVec 64)}
    (K : Keys P unpack exportOf) (BK : BifKeys P) (rt : RtPre P σ0 s0)
    {rows : Nat → Option (Nat × List MachEv.FLoc)} (ro : FrameChain.RowsOf P.prog rows) :
    CutGuard.GuardRuns MachEv.Arch.x86 abiReal P.prog P.tbl rows P.runtime s0 := by
  have S0 : ProgStat P abiReal row sigs := S P.cm P.ma P.pw
  exact guardRuns_run R0 S ulens hne hX hcert b O G cs x86 frame stub K (guardPre_of b S0 x86 K BK rt) ro

end BeamcProofs.RouteB.Checker.GuardPreRun
