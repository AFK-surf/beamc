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
      ok (.Ok (.Step (.Barrier op imm args roots) ws), p', ar', sp', onPath', first', prev', sub'))
    (hbif : op = mach_verify.segprod.B_CALL_BIF) :
    ∃ a1 k m f n ar1, p.ri.args.val[1]? = some a1 ∧ mach_verify.segprod.const_before mf pos a1 = ok (some k) ∧
      MfaDecode k m f n ∧ mach_verify.segprod.xreg_words ar n = ok (.Ok args, ar1) ∧ Grows ar1 ar' ∧
      p'.steps = p.steps ∧ op = mach_verify.segprod.B_CALL_BIF ∧
      (∃ own, mach_verify.segprod.resolver_tramp_at p' mf pos = ok own ∧
        imm.val = [UScalar.cast .U64 m, UScalar.cast .U64 f] ++ if own then [1#u64] else []) ∧
      Admitted atoms m f n ∧ p'.ri = p.ri ∧
      ∃ (r0 : U8) (rets : Slice U32) (ar2 : BeamcCore.Opt.ssa_sym.sym.Arena), p.ri.rets.val[0]? = some r0 ∧
        rets.val = [UScalar.cast .U32 r0] ∧ mach_verify.segprod.call_clobbers p' ar1 rets = ok (ws, ar2) ∧
        mach_verify.segprod.call_roots p' mf ar2 pos sp = ok (roots, ar') := by
  obtain ⟨a1, k, m, f, n, h1, h2, -, dec, hp, -, nt, -, hadm, -, hop, himm⟩ :=
    BeamcProofs.RouteB.E2.one_op_applyMfaPacked_barrier hf h hbif
  unfold mach_verify.segprod.one_op at h
  dsimp only at h
  obtain ⟨t1, ht1, h⟩ := (bind_eq_ok _ _ _).mp h
  have v1 := BeamcProofs.RouteB.E2.u32_max_sub
    (by unfold mach_verify.segprod.THUNK_CALL_BIF_DIRECT at ht1; exact ht1)
  have v0 := BeamcProofs.RouteB.E2.u32_max_sub
    (by unfold mach_verify.segprod.THUNK_APPLY_MFA_PACKED at hf; exact hf)
  by_cases e : func = t1
  · rw [if_pos e] at h
    exfalso
    have := congrArg UScalar.val e
    simp at v1 v0
    scalar_tac
  rw [if_neg e] at h
  obtain ⟨t2, ht2, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [hf] at ht2
  cases Result.ok_injective ht2
  rw [if_pos rfl] at h
  obtain ⟨a1', ha1, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain rfl : a1' = a1 := Option.some.inj ((BeamcProofs.RouteB.E2.vidx_some ha1).symm.trans h1)
  rw [h2] at h
  obtain ⟨_, h2', h⟩ := (bind_eq_ok _ _ _).mp h
  cases Result.ok_injective h2'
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
  · obtain ⟨⟨r_e, p_e, ar_e⟩, hpe, he⟩ := (bind_eq_ok _ _ _).mp h
    have e := Result.ok_injective he
    simp only [Prod.mk.injEq] at e
    obtain ⟨er, -⟩ := e
    rw [er] at hpe
    obtain ⟨-, eop, -⟩ := BeamcProofs.RouteB.E2.packed_export_call_step hpe
    rw [eop] at hbif
    unfold mach_verify.segprod.B_CALL_APPLY mach_verify.segprod.B_CALL_BIF at hbif
    cases hbif
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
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
  obtain ⟨imm_b, -, h⟩ := (bind_eq_ok _ _ _).mp h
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
    (hop : c.op = .CallFunc f k0) (ha : steps[j]? = some a) (tl : TailRes W c → j = c.pB.steps.val.length)
    (hbif : ∀ op imm xs roots ws, c.r = .Ok (.Step (.Barrier op imm xs roots) ws) →
      op = mach_verify.segprod.B_CALL_BIF) :
    ∃ a1 k m fn n barOp imm xs roots arX ar1, c.pB.ri.args.val[1]? = some a1 ∧
      mach_verify.segprod.const_before W.mf c.pos a1 = ok (some k) ∧ MfaDecode k m fn n ∧
      mach_verify.segprod.xreg_words arX n = ok (.Ok xs, ar1) ∧ Grows ar1 W.arF ∧
      a.kind = .Barrier barOp imm xs roots ∧
      ((TailRes W c ∧ imm.val = [UScalar.cast .U64 m, UScalar.cast .U64 fn]) ∨
        (barOp = mach_verify.segprod.B_CALL_BIF ∧
          ∃ own, mach_verify.segprod.resolver_tramp_at c.pA W.mf c.pos = ok own ∧
            imm.val = [UScalar.cast .U64 m, UScalar.cast .U64 fn] ++ if own then [1#u64] else [])) ∧
      ((barOp = mach_verify.segprod.B_CALL_BIF ∧ Admitted W.atoms m fn n) ∨
        (barOp = mach_verify.segprod.B_TAIL_APPLY ∧
          mach_verify.segprod.packed_tail_apply_ok W.atoms m fn n = ok true)) ∧
      ∃ (q : mach_verify.segprod.Prod) (r0 : U8) (rets : Slice U32) (arC ar2 ar3 : BeamcCore.Opt.ssa_sym.sym.Arena),
        q.ri = c.pB.ri ∧ c.pB.ri.rets.val[0]? = some r0 ∧ rets.val = [UScalar.cast .U32 r0] ∧
        mach_verify.segprod.call_clobbers q arC rets = ok (a.writes, ar2) ∧
        mach_verify.segprod.call_roots q W.mf ar2 c.pos c.sp = ok (roots, ar3) ∧ Grows ar3 W.arF := by
  have e := c.eq
  rcases EventTgt.rt_answer hc ne (.inr (.inr ⟨f, k0, hop⟩)) with ⟨kind, ws, hr⟩ | ⟨hr, -⟩
  · rw [hr, hop] at e
    obtain ⟨op, imm, xs, roots, rfl⟩ := callFunc_bar e kind ws rfl
    obtain ⟨a1, k, m, fn, n, ar1, h1, h2, h3, h4, h5, h6, rfl, him, hadm, hri, r0, rets, ar2, hr0, hrets, hcc, hcr⟩ :=
      resolver_words_grow hf e (hbif op imm xs roots ws hr)
    obtain ⟨hk, g, hw⟩ := kind_of_step I hc ha hr h6
    exact ⟨a1, k, m, fn, n, mach_verify.segprod.B_CALL_BIF, imm, xs, roots, c.arB, ar1, h1, h2, h3, h4, h5.trans g, hk,
      .inr ⟨rfl, him⟩, .inl ⟨rfl, hadm⟩, c.pA, r0, rets, ar1, ar2, c.arA, hri, hr0, hrets, by rw [← hw]; exact hcc, hcr, g⟩
  · have hT : TailRes W c := EventTgt.tailRes_of hr (.inl ⟨_, _, hf, hop⟩)
    have hj := tl hT
    rw [hr, hop] at e
    obtain ⟨a1, k, m, fn, n, barOp, h1, h2, -, h3, -, hdisj, -, -, -, xs, imm, roots, ws, _, _, r8, _, _, _, _, _,
      ar1, ar2, ar3, ar4, hr8, hcc, hcr, hx, him, hfw, -, hi, -, -, -, -, -, s0, -⟩ :=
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
      have g2 : Grows ar2 W.arF := (xreg_words_grows hx).trans g3
      exact ⟨a1, k, m, fn, n, barOp, imm, xs, roots, ar2, ar3, h1, h2, h3, hx, g3,
        kind_of_skel same.1 (fun _ _ _ h => by cases h), .inl ⟨hT, him⟩,
        hdisj.imp_right fun ⟨hb1, _, hb3⟩ => ⟨hb1, hb3⟩,
        { c.pB with resolved := some (m, fn, n), resolver_pos := c.pos }, r8, _, c.arB, ar1, ar2, rfl, hr8, rfl,
        by rw [← hw]; exact hcc, hcr, g2⟩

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
  obtain ⟨x0, ps0, h0, w, w'⟩ := BeamcProofs.CertCheck.RetWord.tgtAt_same hpc hsg ht ht'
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
      ∀ y, a ≤ y → y < a + 8 → σt.proc.ctxAddrs y = false) {a : SymStep}
    (ha : X.segs.val[ci.val].steps.val[y.2.2.1.step.val]? = some a) {barOp : U32} {imm0 : alloc.vec.Vec U64}
    {xs : alloc.vec.Vec U32} {ro : alloc.vec.Vec opt_verify.seg.Loc}
    (hk : a.kind = .Barrier barOp imm0 xs ro)
    (nb : barOp = mach_verify.segprod.B_CALL_BIF ∨ barOp = mach_verify.segprod.B_TAIL_APPLY)
    {argWord : Nat → BitVec 64}
    (words : ∀ {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {st : certcheck_mach.MState} {args : alloc.vec.Vec U32},
      certcheck_mach.resolve_all y.1 y.2.1 (alloc.vec.Vec.deref xs) = ok (args, ar, st) →
      (∀ j (hj : j < args.val.length), args.val[j] ≠ ssa_sym.sym.NONE) → Facts ar →
      y.1.nodes.val <+: ar.nodes.val → ∀ {Zn : BeamcProofs.CertCheck.Region.Zones} {E : WEnv}
        {ρ : Nat → BitVec 64} {φ : Nat → FlagState},
      BeamcProofs.CertCheck.Coh.Coh Zn (Reads.ofState σt.m) ar st E ρ φ → E.ctx = pin.ctx → E.spEntry = pin.sp →
        ∀ j (hj : j < args.val.length), ρ args.val[j].val = argWord j) :
    ∃ vs, ArgsRepr (heapView X.arch X.prog σt) ((List.range xs.val.length).map argWord) vs := by
  have nbc : barOp ≠ mach_verify.segprod.B_BIFCMP := by
    rcases nb with rfl | rfl
    · exact BeamcProofs.CertCheck.SegprodBifCmp.b_call_bif_ne
    · unfold mach_verify.segprod.B_TAIL_APPLY mach_verify.segprod.B_BIFCMP; decide
  obtain ⟨hpc, ar, ar2, st, st2, cur, cur2, step, op, imm, args, ps', hi, hte, fa, nnv, pre⟩ :=
    barrier_next R0 hA ct ht hr hsg small ha hk nbc
  obtain ⟨hop, -, hres, nn⟩ := iter_args hi ha hk
  have hl : args.val.length = xs.val.length := by
    have := (BeamcProofs.CertCheck.SameArgs.resolveAll_good R0 hres).1
    rwa [BeamcProofs.Ssa.deref_val] at this
  obtain ⟨vs, h⟩ := BeamcProofs.CertCheck.BifVals.bif_vals_gen R0 CutStepGlue.gcGrows hA ht hpc hsg hi hte
    (by
      rw [hop]
      rcases nb with hcb | hta
      · exact .inl hcb
      · exact .inr hta) hb hseen fa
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
      ∀ y, a ≤ y → y < a + 8 → s.proc.ctxAddrs y = false)
    {f k0 : U32} (hop : P.prog.opAt s.func s.m.pc = some (.CallFunc f k0)) :
    ∃ (ci : Usize) (c : Call (P.W g).mf (P.W g).sigs (P.W g).atoms) (n : Nat) (steps : List SymStep) (a : SymStep)
      (pin : EntryPin), s.func = g ∧ ci.val < (P.X g).segs.val.length ∧
      BeamcProofs.CertCheck.SegprodTrace.Inv (P.W g).mf (P.W g).sigs (P.W g).atoms (P.W g).p0 steps (P.W g).arF
        ((P.W g).C ci) ∧ NoErr ((P.W g).C ci) ∧ (P.W g).C ci n = some c ∧ steps[n]? = some a ∧
      c.op = .CallFunc f k0 ∧ s.m.pc = c.pos.val ∧ (TailRes (P.W g) c → n = c.pB.steps.val.length) ∧
      pin.ctx = s.proc.ctxAddr ∧ s.m.regs c.pB.ri.ctx.val = pin.ctx ∧
      s.m.regs c.pB.ri.sp.val = pin.sp + c.sp.bv ∧
      ∀ {barOp : U32} {imm0 : alloc.vec.Vec U64} {xs : alloc.vec.Vec U32} {ro : alloc.vec.Vec opt_verify.seg.Loc}
        {argWord : Nat → BitVec 64}, a.kind = .Barrier barOp imm0 xs ro →
        (barOp = mach_verify.segprod.B_CALL_BIF ∨ barOp = mach_verify.segprod.B_TAIL_APPLY) →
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
  refine ⟨ci, c, _, _, _, pin, hf, hs, I, S.table.noErr ci hs, hc, List.getElem?_eq_getElem hlt, hcop, hp, tl, hctx, rc, rs,
    ?_⟩
  intro barOp imm0 xs ro argWord hk nb words
  have pre := S.grow i pi ci ar0 w0 y psT lits hA ht
  obtain ⟨vs, h⟩ := vals_here (Reads.ofState s.m) hA ct ht hr hs (by omega) hb hseen S.call S.edge.wf
    S.edge.heap (by rw [arch]; exact al8) (by rw [arch]; exact hnc)
    (List.getElem?_eq_getElem hlt) hk nb (argWord := argWord)
    (fun hres nn fa pr => fun coh h1 h2 => words hres nn fa (pre.trans pr) coh h1 h2)
  rw [arch, F.prog] at h
  exact ⟨vs, h⟩

/-- **At a packed export call's step (`B_CALL_APPLY`) the barrier's argument words `2, 3, …` represent values.** -/
private theorem vals_here_export (R0 : Reads) (hA : Accepted X pi ci ar0 w0) (ct : PathTrace X pi ci tr)
    (ht : TgtAt X pi ci ar0 w0 i y psT lits) (hr : y.2.2.2.2 = true) (hsg : ci.val < X.segs.val.length)
    (small : y.2.2.1.step.val ≠ opt_verify.seg.NONE.val) {entryCsr : Nat → BitVec 64}
    {cm : Usize → BeamcProofs.CertCheck.PendPin.PathCm} {ma : Usize → BeamcProofs.CertCheck.PendPin.PathMa}
    {pw : Usize → BeamcProofs.CertCheck.PendPin.PathRets} {σs : State World}
    (hb : InvBody X entryCsr pin c cm ma pw W σs σt pi ci ar0 w0 y psT) (hseen : seen X W ci σt y = σt)
    (CS : CallStat X) {sigs : Sigs} (wf : WfTyped sigs X.f)
    (hreg : X.abi.heap_reg ≠ ssa_sym.sym.NONE → X.abi.heap_reg.val = X.arch.heapReg)
    (al8 : (σt.m.regs X.arch.heapReg).toNat % 8 = 0)
    (hnc : ∀ a, σt.proc.youngLo.toNat ≤ a → a + 8 ≤ (σt.m.regs X.arch.heapReg).toNat →
      ∀ y, a ≤ y → y < a + 8 → σt.proc.ctxAddrs y = false) {a : SymStep}
    (ha : X.segs.val[ci.val].steps.val[y.2.2.1.step.val]? = some a) {imm0 : alloc.vec.Vec U64}
    {xs : alloc.vec.Vec U32} {ro : alloc.vec.Vec opt_verify.seg.Loc}
    (hk : a.kind = .Barrier mach_verify.segprod.B_CALL_APPLY imm0 xs ro) {argWord : Nat → BitVec 64}
    (words : ∀ {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {st : certcheck_mach.MState} {args : alloc.vec.Vec U32},
      certcheck_mach.resolve_all y.1 y.2.1 (alloc.vec.Vec.deref xs) = ok (args, ar, st) →
      (∀ j (hj : j < args.val.length), args.val[j] ≠ ssa_sym.sym.NONE) → Facts ar →
      y.1.nodes.val <+: ar.nodes.val → ∀ {Zn : BeamcProofs.CertCheck.Region.Zones} {E : WEnv}
        {ρ : Nat → BitVec 64} {φ : Nat → FlagState},
      BeamcProofs.CertCheck.Coh.Coh Zn (Reads.ofState σt.m) ar st E ρ φ → E.ctx = pin.ctx → E.spEntry = pin.sp →
        ∀ j (hj : j < args.val.length), ρ args.val[j].val = argWord j) :
    ∃ vs, ArgsRepr (heapView X.arch X.prog σt)
      ((List.range (xs.val.length - 2)).map fun j => argWord (2 + j)) vs := by
  have hne : mach_verify.segprod.B_CALL_APPLY ≠ mach_verify.segprod.B_BIFCMP := by
    unfold mach_verify.segprod.B_CALL_APPLY mach_verify.segprod.B_BIFCMP; decide
  obtain ⟨hpc, ar, ar2, st, st2, cur, cur2, step, op, imm, args, ps', hi, hte, fa, nnv, pre⟩ :=
    barrier_next R0 hA ct ht hr hsg small ha hk hne
  obtain ⟨hop, -, hres, nn⟩ := iter_args hi ha hk
  have hl : args.val.length = xs.val.length := by
    simpa [alloc.vec.Vec.deref] using (BeamcProofs.CertCheck.SameArgs.resolveAll_good R0 hres).1
  rw [← hl]
  exact BeamcProofs.CertCheck.BifVals.bifApply_vals R0 CutStepGlue.gcGrows hA ht hpc hsg hi hte hop
    hb hseen fa nnv CS.lk CS.lf CS.stat CS.small wf hreg al8 hnc hres nn (words hres nn fa pre)

/-- **At a direct builtin call the C arguments `2, 3, …` represent values**, as many as the called builtin takes. -/
theorem direct_vals (F : FnFacts P g) (S : FnStat P mabi sigs g) (arch : (P.X g).arch = P.arch) (h : AtBody P g s)
    (al8 : (s.m.regs P.arch.heapReg).toNat % 8 = 0)
    (hnc : ∀ a, s.proc.youngLo.toNat ≤ a → a + 8 ≤ (s.m.regs P.arch.heapReg).toNat →
      ∀ y, a ≤ y → y < a + 8 → s.proc.ctxAddrs y = false)
    {f k0 : U32} (hop : P.prog.opAt s.func s.m.pc = some (.CallFunc f k0))
    (hf : mach_verify.segprod.THUNK_CALL_BIF_DIRECT = ok f) :
    ∃ (c : Call (P.W g).mf (P.W g).sigs (P.W g).atoms) (o : mach_verify.segprod.Op) (a1 : U8) (k : U64) (m fn : U32)
      (n : U8), s.func = g ∧ c.op = .CallFunc f k0 ∧ s.m.pc = c.pos.val ∧ c.pB.ri.args.val.map (·.val) = P.arch.cArgs ∧
      mach_verify.segprod.call_bif_direct c.pB (P.W g).mf (P.W g).atoms c.arB c.pos c.sp = ok (.Ok o, c.arA) ∧
      c.pB.ri.args.val[1]? = some a1 ∧ mach_verify.segprod.const_before (P.W g).mf c.pos a1 = ok (some k) ∧
      mach_verify.segprod.direct_bif_fun (P.W g).atoms (UScalar.cast .U32 k) = ok (.Ok (m, fn, n)) ∧
      2 + n.val ≤ P.arch.cArgs.length ∧
      ∃ vs, ArgsRepr (heapView P.arch P.prog s) ((List.range n.val).map (fun i => P.arch.arg s.m (2 + i))) vs := by
  obtain ⟨ci, c, j, steps, a, pin, hg, -, I, ne, hc, ha, hcop, hp, -, -, rc, rs, vals⟩ := call_here F S arch h al8 hnc hop
  obtain ⟨o, a1, k, m, fn, n, imm, xs, ro, ar1, h1, h2, h3, h4, h5, hl, args, gr, hk, -⟩ :=
    direct_step I ne hc hf hcop ha
  have hri := S.args ci j c hc
  refine ⟨c, o, a1, k, m, fn, n, hg, hcop, hp, hri, h1, h2, h3, h4, by rw [← hri, List.length_map]; exact h5, ?_⟩
  rw [← hl]
  refine vals hk (.inl rfl) fun hres nn fa pre => ?_
  intro Zn E ρ φ coh e1 e2
  exact BeamcProofs.CertCheck.SameArgs.bifDirect_words (by rw [BeamcProofs.Ssa.deref_val]; exact args) hri hres nn fa.1
    (gr.1.trans pre) (BeamcProofs.CertCheck.LiveWalk.ovf_of_grows gr S.room) fa.2.2.2.1 coh
    ⟨rc.trans e1.symm, by rw [rs, e2]⟩

/-- **`packed_export_call_loop` appends `xs[i..]` to `args`.** -/
private theorem packed_export_call_loop_val (xs : alloc.vec.Vec U32) (args args' : alloc.vec.Vec U32) (i : Usize)
    (h : mach_verify.segprod.packed_export_call_loop args xs i = ok args') :
    args'.val = args.val ++ xs.val.drop i.val := by
  unfold mach_verify.segprod.packed_export_call_loop at h
  have gen : ∀ (n : Nat) (a : alloc.vec.Vec U32) (k : Usize), xs.val.length - k.val ≤ n →
      loop (fun (a1, i1) => mach_verify.segprod.packed_export_call_loop.body xs a1 i1) (a, k) = ok args' →
      args'.val = a.val ++ xs.val.drop k.val := by
    intro n
    induction n with
    | zero =>
      intro a k hle hl
      rw [loop.eq_1] at hl
      dsimp only at hl
      unfold mach_verify.segprod.packed_export_call_loop.body at hl
      have hge : ¬ k < xs.len := by simp [alloc.vec.Vec.len]; omega
      simp only [hge, ↓reduceIte, bind_ok] at hl
      have e := Result.ok_injective hl
      subst e
      have : xs.val.drop k.val = [] := List.drop_eq_nil_of_le (by omega)
      simp [this]
    | succ n ih =>
      intro a k hle hl
      rw [loop.eq_1] at hl
      dsimp only at hl
      unfold mach_verify.segprod.packed_export_call_loop.body at hl
      by_cases hlt : k < xs.len
      · simp only [hlt, ↓reduceIte] at hl
        obtain ⟨r, hr, hl⟩ := (bind_eq_ok _ _ _).mp hl
        obtain ⟨v, hv, hr⟩ := (bind_eq_ok _ _ _).mp hr
        obtain ⟨a1, ha1, hr⟩ := (bind_eq_ok _ _ _).mp hr
        obtain ⟨k1, hk1, hr⟩ := (bind_eq_ok _ _ _).mp hr
        have hre : r = ControlFlow.cont (a1, k1) := (Result.ok_injective hr).symm
        subst hre
        dsimp only at hl
        have hk' : k.val < xs.val.length := by simpa [alloc.vec.Vec.len] using hlt
        have hv' : v = xs.val[k.val] := by
          have := BeamcProofs.RouteB.E2.vidx_some hv
          rw [List.getElem?_eq_getElem hk'] at this
          exact Option.some.inj this.symm
        have hk1v : k1.val = k.val + 1 := by
          have := UScalar.add_equiv k 1#usize
          rw [hk1] at this
          simp at this
          exact this.2.1
        have ha1v : a1.val = a.val ++ [v] := by
          have := BeamcProofs.CertCheck.SubstMemo.vec_push_ok ha1
          exact this
        have res := ih a1 k1 (by omega) hl
        rw [res, ha1v, hv', hk1v, List.append_assoc, List.singleton_append,
          List.drop_eq_getElem_cons hk']
      · simp only [hlt, ↓reduceIte, bind_ok] at hl
        have e := Result.ok_injective hl
        subst e
        have : xs.val.drop k.val = [] := List.drop_eq_nil_of_le (by simp [alloc.vec.Vec.len] at hlt; omega)
        simp [this]
  exact gen (xs.val.length - i.val) args i (Nat.le_refl _) h

/-- **`words` at a packed export barrier** (`args = [m_enc, f_enc] ++ xs`): argument node `2 + j` holds x register `j`. -/
theorem packed_export_words {World : Type} {mabi : MachEv.Abi} {s : MachEv.State World}
    (xr : 16 ≤ mabi.xRegs)
    (off : ∀ i < 16, mabi.ctxOff (.xReg i) = BeamcProofs.CertCheck.CutArgLoc.ctxOffXRegs + 8 * i)
    {arP0 arP1 arP2 arP' : BeamcCore.Opt.ssa_sym.sym.Arena} {n : U32}
    {m_val f_val : U64}
    {m_enc f_enc : U32} {xs : alloc.vec.Vec U32} {full : alloc.vec.Vec U32}
    (hm_imm : ssa_sym.sym.Arena.imm arP0 m_val = ok (m_enc, arP1))
    (hf_imm : ssa_sym.sym.Arena.imm arP1 f_val = ok (f_enc, arP2))
    (hx : mach_verify.segprod.xreg_words arP2 n = ok (.Ok xs, arP'))
    (hfull : full.val = [m_enc, f_enc] ++ xs.val)
    {Zn : BeamcProofs.CertCheck.Region.Zones} {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st st' : certcheck_mach.MState} {args : alloc.vec.Vec U32}
    (h : certcheck_mach.resolve_all ar st (alloc.vec.Vec.deref full) = ok (args, ar', st'))
    (ne : ∀ j (hj : j < args.val.length), args.val[j] ≠ ssa_sym.sym.NONE)
    (wf : BeamcProofs.CertCheck.SegprodSound.WFC ar')
    (pre : arP'.nodes.val <+: ar'.nodes.val) (no : arP'.overflow = false)
    (sm : ar'.nodes.val.length ≤ 4294967295) {E : WEnv} {ρ : Nat → BitVec 64} {φ : Nat → FlagState}
    (hc : BeamcProofs.CertCheck.Coh.Coh Zn (Reads.ofState s.m) ar' st' E ρ φ)
    (hctx : E.ctx = s.proc.ctxAddr) :
    ∀ k (hk : k < args.val.length),
      ρ args.val[k].val =
        if k = 0 then m_val.bv
        else if k = 1 then f_val.bv
        else xWord mabi s (k - 2) := by
  obtain ⟨hlen, hn, wr⟩ := BeamcProofs.CertCheck.SegprodSound.xreg_words_writes hx
  intro k hk
  exact BeamcProofs.CertCheck.SameArgs.words_of (Reads.ofState s.m) h ne hc
    (argWord := fun k =>
      if k = 0 then m_val.bv
      else if k = 1 then f_val.bv
      else xWord mabi s (k - 2)) (fun k hk => by
      rcases k with _ | _ | k'
      · simp only [↓reduceIte]
        have g12 := BeamcProofs.CertCheck.LiveWalk.grows_trans
          (BeamcProofs.CertCheck.SegprodTrace.imm_grows' hf_imm)
          (BeamcProofs.CertCheck.SegprodTrace.xreg_words_grows hx)
        simpa [alloc.vec.Vec.deref, hfull] using
          (BeamcProofs.CertCheck.SegprodSound.imm_writes hm_imm ⟨wf, sm, hc.pv⟩ (g12.1.trans pre)
            (BeamcProofs.CertCheck.LiveWalk.ovf_of_grows g12 no)).1
      · simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
        have gx := BeamcProofs.CertCheck.SegprodTrace.xreg_words_grows hx
        simpa [alloc.vec.Vec.deref, hfull] using
          (BeamcProofs.CertCheck.SegprodSound.imm_writes hf_imm ⟨wf, sm, hc.pv⟩
            (gx.1.trans pre) (BeamcProofs.CertCheck.LiveWalk.ovf_of_grows gx no)).1
      · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
        have hk' : k' < xs.val.length := by
          simp [alloc.vec.Vec.deref, hfull] at hk
          omega
        have j16 : k' < 16 := by
          have hn16 : n.val ≤ 16 := by
            have hxw := hx
            unfold mach_verify.segprod.xreg_words at hxw
            simp only [lift, bind_ok] at hxw
            by_cases hgt : UScalar.cast .Usize n > abi.CTX_X_REG_COUNT
            · rw [if_pos hgt] at hxw; cases Result.ok_injective hxw
            · have hle : (UScalar.cast .Usize n).val ≤ abi.CTX_X_REG_COUNT.val :=
                Nat.le_of_not_lt (by simpa [gt_iff_lt] using hgt)
              have hcx : abi.CTX_X_REG_COUNT.val = 16 := by
                unfold abi.CTX_X_REG_COUNT; decide
              have hnv : (UScalar.cast .Usize n).val = n.val := by
                rcases System.Platform.numBits_eq with nb | nb <;>
                  simp [UScalar.cast_val_eq, nb] <;> omega
              omega
          rw [hlen] at hk'
          omega
        have w' := wr E ρ ar' ⟨wf, sm, hc.pv⟩ pre no s.m k' hk'
        have e' : xWord mabi s k' =
            s.m.mem.readSized
              (E.ctx + BitVec.ofNat 64 (BeamcProofs.CertCheck.CutArgLoc.ctxOffXRegs + 8 * k')) 8 := by
          rw [BeamcProofs.Sim.MachEv.xWord_lt (Nat.lt_of_lt_of_le j16 xr), hctx, ← off k' j16]
          rfl
        show BeamcProofs.RouteB.Checker.MachStepEffect.Writes _ _ _ _ (xWord mabi s k')
        rw [e']
        simpa [alloc.vec.Vec.deref, hfull] using w') k hk

/-- **If `packed_export_call` succeeded, `is_erlang_apply` answered `false`.** -/
private theorem packed_export_call_not_apply {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {pos : Usize} {s : I64} {atoms : Slice String}
    {m f n : U32} {op : U32} {imm : alloc.vec.Vec U64} {args : alloc.vec.Vec U32}
    {roots : alloc.vec.Vec opt_verify.seg.Loc} {ws : alloc.vec.Vec opt_verify.seg.Write}
    (h : mach_verify.segprod.packed_export_call p mf ar pos s atoms m f n =
      ok (.Ok (.Step (.Barrier op imm args roots) ws), p', ar')) :
    ∃ sm sf dm df,
      Slice.index_usize atoms (UScalar.cast .Usize m) = ok sm ∧
      Slice.index_usize atoms (UScalar.cast .Usize f) = ok sf ∧
      alloc.string.String.Insts.CoreOpsDerefDerefStr.deref sm = ok dm ∧
      alloc.string.String.Insts.CoreOpsDerefDerefStr.deref sf = ok df ∧
      mach_verify.segprod.is_erlang_apply dm df n = ok false := by
  unfold mach_verify.segprod.packed_export_call at h
  obtain ⟨im, -, h⟩ := (bind_eq_ok _ _ _).mp h
  by_cases hm : im ≥ atoms.len
  · rw [if_pos hm] at h; have e := Result.ok_injective h; simp at e
  rw [if_neg hm] at h
  obtain ⟨ifun, -, h⟩ := (bind_eq_ok _ _ _).mp h
  by_cases hf : ifun ≥ atoms.len
  · rw [if_pos hf] at h; have e := Result.ok_injective h; simp at e
  rw [if_neg hf] at h
  obtain ⟨i4, hi4, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨sm, hsm, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨dm, hdm, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨i5, hi5, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨sf, hsf, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨df, hdf, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨ba, hba, h⟩ := (bind_eq_ok _ _ _).mp h
  by_cases ha : ba = true
  · rw [if_pos ha] at h; have e := Result.ok_injective h; simp at e
  rw [if_neg ha] at h
  have hba' : ba = false := by simpa using ha
  subst hba'
  have h4 := BeamcProofs.RouteB.E2.lift_eq hi4
  have h5 := BeamcProofs.RouteB.E2.lift_eq hi5
  exact ⟨sm, sf, dm, df, by simpa [h4] using hsm, by simpa [h5] using hsf, hdm, hdf, hba⟩

/-- **What `packed_export_call` checked and emitted**: `B_CALL_APPLY`, `imm = [1]` iff `resolver_tramp_at` holds, atom bounds, `is_erlang_apply = false`,
and `args = [m_enc, f_enc] ++ xs_words` where `xreg_words ar2 n = ok (.Ok xs_words, ar3)`. -/
theorem packed_export_call_info {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {pos : Usize} {s : I64} {atoms : Slice String}
    {m f n op : U32} {imm : alloc.vec.Vec U64} {args : alloc.vec.Vec U32}
    {roots : alloc.vec.Vec opt_verify.seg.Loc} {ws : alloc.vec.Vec opt_verify.seg.Write}
    (h : mach_verify.segprod.packed_export_call p mf ar pos s atoms m f n =
      ok (.Ok (.Step (.Barrier op imm args roots) ws), p', ar')) :
    p' = p ∧ op = mach_verify.segprod.B_CALL_APPLY ∧
      (∃ tramp : Bool, mach_verify.segprod.resolver_tramp_at p mf pos = ok tramp ∧
        imm.val = if tramp then [1#u64] else []) ∧
      m.val < atoms.val.length ∧ f.val < atoms.val.length ∧
      (∃ sm sf dm df,
        Slice.index_usize atoms (UScalar.cast .Usize m) = ok sm ∧
        Slice.index_usize atoms (UScalar.cast .Usize f) = ok sf ∧
        alloc.string.String.Insts.CoreOpsDerefDerefStr.deref sm = ok dm ∧
        alloc.string.String.Insts.CoreOpsDerefDerefStr.deref sf = ok df ∧
        mach_verify.segprod.is_erlang_apply dm df n = ok false ∧
        mach_verify.linear.table.arg_row_from dm df (UScalar.cast .Usize n) 0#usize = ok none) ∧
      (∃ sp1 q sp2,
        mach_verify.segprod.call_safepoint mf pos = ok sp1 ∧
        pos + 3#usize = ok q ∧
        mach_verify.segprod.call_safepoint mf q = ok sp2 ∧
        mach_verify.segprod.same_safepoint mf sp1 sp2 = ok true) ∧
      ∃ m_val f_val m_enc f_enc ar1 ar2 ar3 xs,
        abi.encode_atom m = ok m_val ∧
        abi.encode_atom f = ok f_val ∧
        ssa_sym.sym.Arena.imm ar m_val = ok (m_enc, ar1) ∧
        ssa_sym.sym.Arena.imm ar1 f_val = ok (f_enc, ar2) ∧
        mach_verify.segprod.xreg_words ar2 n = ok (.Ok xs, ar3) ∧
        args.val = [m_enc, f_enc] ++ xs.val ∧
        Grows ar3 ar' := by
  have hna := packed_export_call_not_apply h
  unfold mach_verify.segprod.packed_export_call at h
  obtain ⟨im, him, h⟩ := (bind_eq_ok _ _ _).mp h
  by_cases hm : im ≥ atoms.len
  · rw [if_pos hm] at h; have e := Result.ok_injective h; simp at e
  rw [if_neg hm] at h
  obtain ⟨ifun, hifun, h⟩ := (bind_eq_ok _ _ _).mp h
  by_cases hf : ifun ≥ atoms.len
  · rw [if_pos hf] at h; have e := Result.ok_injective h; simp at e
  rw [if_neg hf] at h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨ba, -, h⟩ := (bind_eq_ok _ _ _).mp h
  by_cases ha : ba = true
  · rw [if_pos ha] at h; have e := Result.ok_injective h; simp at e
  rw [if_neg ha] at h
  obtain ⟨i6, hi6, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨sm', hsm', h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨dm', hdm', h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨i7, hi7, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨sf', hsf', h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨df', hdf', h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨i8, hi8, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨o_arg, ho_arg, h⟩ := (bind_eq_ok _ _ _).mp h
  by_cases harg : core.option.Option.is_some o_arg = true
  · rw [if_pos harg] at h; have e := Result.ok_injective h; simp at e
  rw [if_neg harg] at h
  have harg_none : o_arg = none := by
    cases o_arg with
    | none => rfl
    | some _ => exact absurd rfl harg
  have hna' : ∃ sm sf dm df,
      Slice.index_usize atoms (UScalar.cast .Usize m) = ok sm ∧
      Slice.index_usize atoms (UScalar.cast .Usize f) = ok sf ∧
      alloc.string.String.Insts.CoreOpsDerefDerefStr.deref sm = ok dm ∧
      alloc.string.String.Insts.CoreOpsDerefDerefStr.deref sf = ok df ∧
      mach_verify.segprod.is_erlang_apply dm df n = ok false ∧
      mach_verify.linear.table.arg_row_from dm df (UScalar.cast .Usize n) 0#usize = ok none := by
    obtain ⟨sm, sf, dm, df, hsm, hsf, hdm, hdf, hba⟩ := hna
    have ei6 : i6 = UScalar.cast .Usize m := (BeamcProofs.RouteB.E2.lift_eq hi6).symm
    have ei7 : i7 = UScalar.cast .Usize f := (BeamcProofs.RouteB.E2.lift_eq hi7).symm
    have ei8 : i8 = UScalar.cast .Usize n := (BeamcProofs.RouteB.E2.lift_eq hi8).symm
    rw [ei6, hsm] at hsm'; obtain rfl := Result.ok_injective hsm'
    rw [ei7, hsf] at hsf'; obtain rfl := Result.ok_injective hsf'
    obtain rfl := Result.ok_injective (hdm.symm.trans hdm')
    obtain rfl := Result.ok_injective (hdf.symm.trans hdf')
    rw [ei8, harg_none] at ho_arg
    exact ⟨sm, sf, dm, df, hsm, hsf, hdm, hdf, hba, ho_arg⟩
  obtain ⟨sp1, hsp1, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨q3, hq3, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨sp2, hsp2, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨b, hb_sp, h⟩ := (bind_eq_ok _ _ _).mp h
  by_cases hb : b = true
  swap
  · rw [if_neg hb] at h; have e := Result.ok_injective h; simp at e
  rw [if_pos hb] at h
  obtain ⟨m_val, hm_ea, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨m_enc, ar1⟩, hm_imm, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨a1, ha1, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨f_val, hf_ea, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨f_enc, ar2⟩, hf_imm, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨a2, ha2, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨r, ar3⟩, hx, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨cf, hcf, h⟩ := (bind_eq_ok _ _ _).mp h
  rcases BeamcProofs.RouteB.E2.branch_cases hcf with ⟨val, rfl, rfl⟩ | ⟨c, rfl, rfl⟩
  swap
  · obtain ⟨r1, hr1, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨c', rfl⟩ := BeamcProofs.RouteB.E2.residual_err hr1
    have e := Result.ok_injective h; simp at e
  obtain ⟨args2, hloop, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨_, ar4⟩, hcc, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨_, ar5⟩, hcr, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨b3, hb3, h⟩ := (bind_eq_ok _ _ _).mp h
  have htr : ∃ tramp : Bool, mach_verify.segprod.resolver_tramp_at p mf pos = ok tramp ∧
      imm.val = (if tramp then [1#u64] else []) ∧ op = mach_verify.segprod.B_CALL_APPLY ∧
      args.val = args2.val ∧ p' = p ∧ ar' = ar5 := by
    cases b3 with
    | true =>
      rw [if_pos rfl] at h
      obtain ⟨imm1, himm1, h⟩ := (bind_eq_ok _ _ _).mp h
      have e := Result.ok_injective h
      simp only [Prod.mk.injEq, core.result.Result.Ok.injEq, mach_verify.segprod.Op.Step.injEq,
        opt_verify.seg.StepKind.Barrier.injEq, and_assoc] at e
      obtain ⟨eop, eimm, eargs, -, -, ep, ear⟩ := e
      have himm1_v : imm1.val = [1#u64] := by
        unfold mach_verify.segprod.one at himm1
        simpa [alloc.vec.Vec.new] using BeamcProofs.CertCheck.SubstMemo.vec_push_ok himm1
      exact ⟨true, hb3, by rw [← eimm, himm1_v]; rfl, eop.symm, by rw [← eargs], ep.symm, ear.symm⟩
    | false =>
      rw [if_neg (by decide)] at h
      have e := Result.ok_injective h
      simp only [Prod.mk.injEq, core.result.Result.Ok.injEq, mach_verify.segprod.Op.Step.injEq,
        opt_verify.seg.StepKind.Barrier.injEq, and_assoc] at e
      obtain ⟨eop, eimm, eargs, -, -, ep, ear⟩ := e
      exact ⟨false, hb3, by rw [← eimm]; rfl, eop.symm, by rw [← eargs], ep.symm, ear.symm⟩
  obtain ⟨tramp, htramp, himm_eq, eop, eargs, ep, ear⟩ := htr
  subst ep ear
  have ha1v : a1.val = [m_enc] := by
    simpa [alloc.vec.Vec.new] using BeamcProofs.CertCheck.SubstMemo.vec_push_ok ha1
  have ha2v : a2.val = [m_enc, f_enc] := by
    have := BeamcProofs.CertCheck.SubstMemo.vec_push_ok ha2
    simpa [ha1v] using this
  have hlv := packed_export_call_loop_val val a2 args2 0#usize hloop
  refine ⟨rfl, eop, ⟨tramp, htramp, himm_eq⟩, ?_, ?_, hna', ⟨sp1, q3, sp2, hsp1, hq3, hsp2, hb ▸ hb_sp⟩,
    m_val, f_val, m_enc, f_enc, ar1, ar2, ar3, val,
    hm_ea, hf_ea, hm_imm, hf_imm, hx, ?_,
    (call_clobbers_grows hcc).trans (call_roots_grows hcr)⟩
  · have : im.val < atoms.val.length := by simp only [ge_iff_le, not_le] at hm; exact hm
    rw [← BeamcProofs.RouteB.E2.lift_eq him] at this; simpa using this
  · have : ifun.val < atoms.val.length := by simp only [ge_iff_le, not_le] at hf; exact hf
    rw [← BeamcProofs.RouteB.E2.lift_eq hifun] at this; simpa using this
  · rw [eargs]; simpa [ha2v] using hlv

/-- **`is_erlang_apply` returns `false` only when the MFA is not `erlang:apply/2,3`.** -/
private theorem is_erlang_apply_not {dm df : Str} {n : U32}
    (h : mach_verify.segprod.is_erlang_apply dm df n = ok false) :
    ¬ (dm.val = beamc_core.utf8Bytes "erlang" ∧ df.val = beamc_core.utf8Bytes "apply" ∧
      (n.val = 2 ∨ n.val = 3)) := by
  rintro ⟨hm, hf, hn⟩
  have hbytes_m : dm.val = [101#u8, 114#u8, 108#u8, 97#u8, 110#u8, 103#u8] := by
    rw [hm]; decide +kernel
  have hbytes_f : df.val = [97#u8, 112#u8, 112#u8, 108#u8, 121#u8] := by
    rw [hf]; decide +kernel
  have hcm : beam.keys.cmp_bytes dm (Array.to_slice
      (Array.make 6#usize [101#u8, 114#u8, 108#u8, 97#u8, 110#u8, 103#u8])) = ok 0#i32 := by
    have h0 := BeamcProofs.Sim.BeamToSsa.LiftBifSearch.cmpBytes_eq dm
      (Array.to_slice (Array.make 6#usize [101#u8, 114#u8, 108#u8, 97#u8, 110#u8, 103#u8]))
    have h1 : BeamcProofs.Sim.BeamToSsa.LiftBifSearch.cmpBytes dm.val
        (Array.to_slice (Array.make 6#usize [101#u8, 114#u8, 108#u8, 97#u8, 110#u8, 103#u8])).val = 0#i32 := by
      rw [hbytes_m]; decide +kernel
    rw [h1] at h0
    exact h0
  have hcf : beam.keys.cmp_bytes df (Array.to_slice
      (Array.make 5#usize [97#u8, 112#u8, 112#u8, 108#u8, 121#u8])) = ok 0#i32 := by
    have h0 := BeamcProofs.Sim.BeamToSsa.LiftBifSearch.cmpBytes_eq df
      (Array.to_slice (Array.make 5#usize [97#u8, 112#u8, 112#u8, 108#u8, 121#u8]))
    have h1 : BeamcProofs.Sim.BeamToSsa.LiftBifSearch.cmpBytes df.val
        (Array.to_slice (Array.make 5#usize [97#u8, 112#u8, 112#u8, 108#u8, 121#u8])).val = 0#i32 := by
      rw [hbytes_f]; decide +kernel
    rw [h1] at h0
    exact h0
  have as_b : ∀ {β : Type} (s : Str) (g : Slice U8 → Result β),
      (do let x ← BeamcCore.CertCheck.core.str.Str.as_bytes s; g x) = g s := by
    intro β s g
    unfold BeamcCore.CertCheck.core.str.Str.as_bytes
    exact bind_tc_ok (α := Slice U8) s g
  unfold mach_verify.segprod.is_erlang_apply at h
  rcases hn with hn | hn
  · have hn' : n = 2#u32 := UScalar.eq_of_val_eq hn
    subst hn'
    simp only [↓reduceIte, as_b, lift, bind_ok] at h
    rw [hcm] at h
    simp only [bind_ok, ↓reduceIte, as_b, lift] at h
    rw [hcf] at h
    simp only [bind_ok] at h
    have := Result.ok_injective h
    exact absurd this (by decide)
  · have hn' : n = 3#u32 := UScalar.eq_of_val_eq hn
    subst hn'
    simp only [show (3#u32 : U32) ≠ 2#u32 by decide, ↓reduceIte, as_b, lift, bind_ok] at h
    rw [hcm] at h
    simp only [bind_ok, ↓reduceIte, as_b, lift] at h
    rw [hcf] at h
    simp only [bind_ok] at h
    have := Result.ok_injective h
    exact absurd this (by decide)

/-- `packed_tail_apply_ok = ok true` excludes `erlang:apply/2` and `erlang:apply/3`. -/
private theorem not_erlang_apply_of_packed_tail {atoms : Slice String} {m fn nr : U32}
    {nm : Nat → String} (hat : ∀ i s, atoms.val[i]? = some s → nm i = s)
    (hpk : mach_verify.segprod.packed_tail_apply_ok atoms m fn nr = ok true) :
    ¬ (nm m.val = "erlang" ∧ nm fn.val = "apply" ∧ (nr.val = 2 ∨ nr.val = 3)) := by
  unfold mach_verify.segprod.packed_tail_apply_ok at hpk
  obtain ⟨i1, hi1, hpk⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hpk
  by_cases c1 : i1 >= Slice.len atoms
  · rw [if_pos c1] at hpk; simp at hpk
  rw [if_neg c1] at hpk
  obtain ⟨i2, hi2, hpk⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hpk
  by_cases c2 : i2 >= Slice.len atoms
  · rw [if_pos c2] at hpk; simp at hpk
  rw [if_neg c2] at hpk
  obtain ⟨i4, -, hpk⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hpk
  by_cases c3 : nr > i4
  · rw [if_pos c3] at hpk; simp at hpk
  rw [if_neg c3] at hpk
  obtain ⟨i5, hi5, hpk⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hpk
  have h5v : i5.val = m.val := BeamcProofs.SsaSym.Ext.cast_usize_val hi5
  obtain ⟨sm, hsm, hpk⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hpk
  obtain ⟨b0, hb0, hpk⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hpk
  have hsm' : atoms.val[m.val]? = some sm := by
    obtain ⟨l, e0⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hsm
    simp only [h5v] at l e0
    exact List.getElem?_eq_some_iff.mpr ⟨l, e0.symm⟩
  cases b0
  · rintro ⟨n1, -, -⟩
    have hsm_eq : sm = "erlang" := (hat m.val sm hsm').symm.trans n1
    have h' := Result.ok_injective hb0.symm
    have hbytes : beamc_core.utf8Bytes sm = (toStr "erlang").val := by
      rw [hsm_eq]; first | rfl | decide +kernel
    simpa [hbytes] using h'
  · rw [if_pos rfl] at hpk
    obtain ⟨i6, hi6, hpk⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hpk
    have h6v : i6.val = fn.val := BeamcProofs.SsaSym.Ext.cast_usize_val hi6
    obtain ⟨sf, hsf, hpk⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hpk
    obtain ⟨b1, hb1, hpk⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hpk
    have hsf' : atoms.val[fn.val]? = some sf := by
      obtain ⟨l, e0⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hsf
      simp only [h6v] at l e0
      exact List.getElem?_eq_some_iff.mpr ⟨l, e0.symm⟩
    cases b1
    · rintro ⟨-, n2, -⟩
      have hsf_eq : sf = "apply" := (hat fn.val sf hsf').symm.trans n2
      have h' := Result.ok_injective hb1.symm
      have hbytes : beamc_core.utf8Bytes sf = (toStr "apply").val := by
        rw [hsf_eq]; first | rfl | decide +kernel
      simpa [hbytes] using h'
    · rw [if_pos rfl] at hpk
      by_cases h2 : nr = 2#u32
      · rw [if_pos h2] at hpk; simp at hpk
      rw [if_neg h2] at hpk
      by_cases h3 : nr = 3#u32
      · rw [if_pos h3] at hpk; simp at hpk
      rw [if_neg h3] at hpk
      rintro ⟨-, -, h2' | h3'⟩
      · exact h2 (UScalar.eq_of_val_eq h2')
      · exact h3 (UScalar.eq_of_val_eq h3')

/-- **At a packed resolver's call the first x registers represent values**, as many as its key says. -/
theorem resolver_vals (A : CallAbi P mabi) (F : FnFacts P g) (S : FnStat P mabi sigs g)
    (arch : (P.X g).arch = P.arch) (h : AtBody P g s) (al8 : (s.m.regs P.arch.heapReg).toNat % 8 = 0)
    (hnc : ∀ a, s.proc.youngLo.toNat ≤ a → a + 8 ≤ (s.m.regs P.arch.heapReg).toNat →
      ∀ y, a ≤ y → y < a + 8 → s.proc.ctxAddrs y = false) {f k0 : U32}
    (hop : P.prog.opAt s.func s.m.pc = some (.CallFunc f k0))
    (hf : mach_verify.segprod.THUNK_APPLY_MFA_PACKED = ok f)
    (hbif : ∀ ci c j, ci.val < (P.X g).segs.val.length → (P.W g).C ci j = some c → c.pos.val = s.m.pc →
      ∀ op imm xs roots ws, c.r = .Ok (.Step (.Barrier op imm xs roots) ws) →
        op = mach_verify.segprod.B_CALL_BIF) :
    ∃ (c : Call (P.W g).mf (P.W g).sigs (P.W g).atoms) (a1 : U8) (k : U64) (m fn n : U32),
      s.func = g ∧ c.op = .CallFunc f k0 ∧ s.m.pc = c.pos.val ∧ c.pB.ri.args.val.map (·.val) = P.arch.cArgs ∧
      c.pB.ri.args.val[1]? = some a1 ∧ mach_verify.segprod.const_before (P.W g).mf c.pos a1 = ok (some k) ∧
      MfaDecode k m fn n ∧
      (Admitted (P.W g).atoms m fn n ∨
        mach_verify.segprod.packed_tail_apply_ok (P.W g).atoms m fn n = ok true) ∧
      ∃ vs, ArgsRepr (heapView P.arch P.prog s) ((List.range n.val).map (fun i => xWord mabi s i)) vs := by
  obtain ⟨ci, c, j, steps, a, pin, hg, hs, I, ne, hc, ha, hcop, hp, tl, hctx, -, -, vals⟩ := call_here F S arch h al8 hnc hop
  obtain ⟨a1, k, m, fn, n, barOp, imm, xs, ro, arX, ar1, h1, h2, h3, hx, gr, hk, -, hdisj, -⟩ :=
    resolver_step I ne hc hf hcop ha tl (hbif ci c j hs hc (hg ▸ hp.symm))
  have nb : barOp = mach_verify.segprod.B_CALL_BIF ∨ barOp = mach_verify.segprod.B_TAIL_APPLY :=
    hdisj.imp And.left And.left
  refine ⟨c, a1, k, m, fn, n, hg, hcop, hp, S.args ci j c hc, h1, h2, h3, hdisj.imp And.right And.right, ?_⟩
  rw [← (BeamcProofs.CertCheck.SegprodSound.xreg_words_writes hx).1]
  refine vals hk nb fun hres nn fa pre => ?_
  intro Zn E ρ φ coh e1 _
  exact BeamcProofs.CertCheck.SameArgs.resolver_words A.xr A.hoff hx hres nn fa.1 (gr.1.trans pre)
    (BeamcProofs.CertCheck.LiveWalk.ovf_of_grows gr S.room) fa.2.2.2.1 coh (e1.trans hctx)

/-- **At a producer's `CallFunc` on a native thunk** the thunk is the direct builtin call or the packed resolver: every
other id is refused. -/
theorem thunk_of_body (F : FnFacts P g) (S : FnStat P mabi sigs g) (arch : (P.X g).arch = P.arch) (h : AtBody P g s)
    (al8 : (s.m.regs P.arch.heapReg).toNat % 8 = 0)
    (hnc : ∀ a, s.proc.youngLo.toNat ≤ a → a + 8 ≤ (s.m.regs P.arch.heapReg).toNat →
      ∀ y, a ≤ y → y < a + 8 → s.proc.ctxAddrs y = false)
    {f k0 : U32} (hop : P.prog.opAt s.func s.m.pc = some (.CallFunc f k0)) (big : 4294967040 ≤ f.val) :
    mach_verify.segprod.THUNK_CALL_BIF_DIRECT = ok f ∨ mach_verify.segprod.THUNK_APPLY_MFA_PACKED = ok f := by
  obtain ⟨ci, c, j, steps, a, pin, -, -, I, ne, hc, -, hcop, -⟩ := call_here F S arch h al8 hnc hop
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
      ∀ y, a ≤ y → y < a + 8 → (τ.st n).proc.ctxAddrs y = false := fun a h1 h2 y hy1 hy2 => hm.sep.2.2.2.2.2 y (Nat.le_trans h1 hy1) (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hy2 h2) hm.sep.1)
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
    by_cases hbif : ∀ ci c j, ci.val < (P.X g).segs.val.length → (P.W g).C ci j = some c → c.pos.val = (τ.st n).m.pc →
        ∀ op imm xs roots ws, c.r = .Ok (.Step (.Barrier op imm xs roots) ws) →
          op = mach_verify.segprod.B_CALL_BIF
    · obtain ⟨cl, a1, k, m, fn, a, hfn, hcop, hp, hri, h2, h3, h4, hdisj, vs, hv⟩ :=
        resolver_vals S.call F SF arch body al8 hnc hop hf hbif
      have ha := arg1_at init hin run hfn F.code hp hcop hri
        (fun cal h => by rw [hc] at h; cases h; rw [S.prod.next _ (.inl rfl)]; exact fun e => by cases e) h2 h3
      have e : unpack (P.arch.arg (τ.st n).m 1) = some (m.val, fn.val, a.val) := by
        rw [ha, K.unpack, BeamcProofs.RouteB.E2.AdmittedF0.mfaDecode_vals h4]
      rcases hdisj with hadm | hpk_ok
      · have hpk : AtPacked P (τ.st n) :=
          ⟨hc, a1, k, m, fn, a, cl.pos, hp.symm,
            by
              obtain ⟨ci, c, j, steps2, a2, pin2, hfn2, -, hI2, hne2, hC, ha2, hcop', hp', -⟩ :=
                call_here F SF arch body al8 hnc hop
              have hri' := (hI2.ok _ _ hC).pb.2.ri
              have hri_c : c.pB.ri.args.val.map (·.val) = P.arch.cArgs := SF.args ci j c hC
              have hmap_eq : c.pB.ri.args.val.map (·.val) = cl.pB.ri.args.val.map (·.val) := hri_c.trans hri.symm
              have h1_eq : c.pB.ri.args.val[1]? = some a1 := by
                have := congrArg (·[1]?) hmap_eq
                rw [List.getElem?_map, List.getElem?_map, h2] at this
                cases hc1 : c.pB.ri.args.val[1]? with
                | none => simp [hc1] at this
                | some a1' =>
                  simp [hc1] at this
                  exact congrArg some (UScalar.eq_of_val_eq this)
              exact hfn ▸ (hri' ▸ h1_eq),
            hfn ▸ h3, h4, hfn ▸ hadm⟩
        obtain ⟨m', f', a', hu, hb⟩ := key_followed K S.prod init (fun g hg => (S.fn g hg).table)
          (fun g hg => (S.fn g hg).args) hin run so H hpk
        have e' := Option.some.inj (hu.symm.trans e)
        simp only [Prod.mk.injEq] at e'
        obtain ⟨rfl, rfl, ea⟩ := e'
        rw [K.sem]
        simp only [MachEv.RowSem.pre]
        refine ⟨m.val, fn.val, a', hu, fun _ => ⟨?_, fun _ => ⟨vs, by rw [ea]; exact hv⟩⟩⟩
        rintro ⟨n1, n2, h⟩
        rw [n1, n2] at hb
        rcases h with h | h <;> rw [h] at hb <;> exact absurd hb (by decide)
      · rw [K.sem]
        simp only [MachEv.RowSem.pre]
        exact ⟨m.val, fn.val, a.val, e, fun _ =>
          ⟨not_erlang_apply_of_packed_tail (K.atoms g hg) hpk_ok, fun _ => ⟨vs, hv⟩⟩⟩
    · push_neg at hbif
      obtain ⟨ci0, c0, j0, hs0, hC0, hpos0, op0, imm0, xs0, roots0, ws0, hr0, hne_op⟩ := hbif
      obtain ⟨ci, cl, j, steps, a0, pin, hfn, -, I, ne, hC, ha0, hcop, hp, tl, hctx, hrc, hrs, _⟩ :=
        call_here F SF arch body al8 hnc hop
      have hri_c : cl.pB.ri = (P.W g).p0.ri := (I.ok _ _ hC).pb.2.ri
      have hri_args : cl.pB.ri.args.val.map (·.val) = P.arch.cArgs := SF.args ci j cl hC
      have hna : ∀ sm sf dm df (m f a : U32),
          Slice.index_usize (P.W g).atoms (UScalar.cast .Usize m) = ok sm →
          Slice.index_usize (P.W g).atoms (UScalar.cast .Usize f) = ok sf →
          alloc.string.String.Insts.CoreOpsDerefDerefStr.deref sm = ok dm →
          alloc.string.String.Insts.CoreOpsDerefDerefStr.deref sf = ok df →
          mach_verify.segprod.is_erlang_apply dm df a = ok false →
          ¬ (P.prog.atomName m.val = "erlang" ∧ P.prog.atomName f.val = "apply" ∧ (a.val = 2 ∨ a.val = 3)) := by
        intro sm sf dm df m fn a hsm hsf hdm hdf hia
        have hm_name : P.prog.atomName m.val = sm :=
          K.atoms g hg m.val sm (by
            obtain ⟨lt, he⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hsm
            have hcv : (UScalar.cast .Usize m).val = m.val := by
              have hlt32 : m.val < 2 ^ 32 := m.hmax
              rcases System.Platform.numBits_eq with nb | nb <;>
                simp [UScalar.cast_val_eq, nb] <;> omega
            rw [List.getElem?_eq_getElem (by simpa [hcv] using lt)]
            exact congrArg some (by simpa [hcv] using he.symm))
        have hf_name : P.prog.atomName fn.val = sf :=
          K.atoms g hg fn.val sf (by
            obtain ⟨lt, he⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hsf
            have hcv : (UScalar.cast .Usize fn).val = fn.val := by
              have hlt32 : fn.val < 2 ^ 32 := fn.hmax
              rcases System.Platform.numBits_eq with nb | nb <;>
                simp [UScalar.cast_val_eq, nb] <;> omega
            rw [List.getElem?_eq_getElem (by simpa [hcv] using lt)]
            exact congrArg some (by simpa [hcv] using he.symm))
        have hdm_b : dm.val = beamc_core.utf8Bytes sm := by
          unfold alloc.string.String.Insts.CoreOpsDerefDerefStr.deref at hdm
          by_cases hl : (beamc_core.utf8Bytes sm).length ≤ Usize.max
          · rw [dif_pos hl] at hdm
            have e := Result.ok_injective hdm
            rw [← e]
            simp [Slice.from_val]
          · rw [dif_neg hl] at hdm
            exact absurd hdm (by simp [fail])
        have hdf_b : df.val = beamc_core.utf8Bytes sf := by
          unfold alloc.string.String.Insts.CoreOpsDerefDerefStr.deref at hdf
          by_cases hl : (beamc_core.utf8Bytes sf).length ≤ Usize.max
          · rw [dif_pos hl] at hdf
            have e := Result.ok_injective hdf
            rw [← e]
            simp [Slice.from_val]
          · rw [dif_neg hl] at hdf
            exact absurd hdf (by simp [fail])
        rintro ⟨em, ef, ea⟩
        exact is_erlang_apply_not hia ⟨by rw [hdm_b, ← hm_name, em], by rw [hdf_b, ← hf_name, ef], ea⟩
      have hcop0 : c0.op = .CallFunc f k0 := by
        have h1 : P.prog.opAt (τ.st n).func (τ.st n).m.pc = some c0.op :=
          call_opAt c0 (hfn ▸ F.code) hpos0.symm
        exact Option.some.inj (h1.symm.trans hop)
      obtain ⟨a1, k, m, fn, a, h2, h3, -, h4, hp0A, -, -, -, hbr⟩ :=
        BeamcProofs.RouteB.E2.one_op_applyMfaPacked_barrier_or_export hf
          (by rw [← hcop0, ← hr0]; exact c0.eq)
      rcases hbr with ⟨hb', -⟩ | ⟨eop, eimm, hm_lt, hf_lt, hexp, -⟩
      · exfalso
        exact absurd hb' hne_op
      · obtain ⟨-, eC', pin', c0', cm', ma', pw', σs', pi', ci', ar0', w0', y', psT', lits', tr', i',
          hb_inv, hA', ct', -, ht', hr', -⟩ := body
        obtain ⟨_, _, _, -, -, ⟨hctx', -⟩, -, -, -, tp'⟩ := id hb_inv
        obtain ⟨hs', c', I', hc', hcop', hp', htl', hseen', hrc', -⟩ :=
          current_call tp' (by rw [F.prog]; exact hop)
        have hlt' := I'.lt hc'
        have cap' := I'.cap
        have ha' := List.getElem?_eq_getElem hlt'
        obtain ⟨op', imm', xs', roots', ws', hr'c⟩ :
            ∃ op' imm' xs' roots' ws', c'.r = .Ok (.Step (.Barrier op' imm' xs' roots') ws') := by
          have e := c'.eq
          rcases EventTgt.rt_answer hc' (SF.table.noErr ci' hs') (.inr (.inr ⟨f, k0, hcop'⟩)) with
            ⟨kind', ws', hr'c⟩ | ⟨hr'c, -⟩
          · rw [hr'c, hcop'] at e
            obtain ⟨op', imm', xs', roots', rfl⟩ := callFunc_bar e kind' ws' rfl
            exact ⟨op', imm', xs', roots', ws', hr'c⟩
          · exfalso
            have e' := c'.eq
            rw [hr'c, hcop'] at e'
            obtain ⟨_, _, _, _, _, _, -, -, -, -, htm, -⟩ :=
              BeamcProofs.RouteB.E2.one_op_applyMfaPacked_tail hf e'
            obtain ⟨_, _, _, _, _, -, -, -, -, -, -, htm0, -⟩ :=
              BeamcProofs.RouteB.E2.one_op_applyMfaPacked_barrier_or_export hf
                (by rw [← hcop0, ← hr0]; exact c0.eq)
            have hp_eq : c'.pos = c0.pos := UScalar.eq_of_val_eq (hp'.symm.trans hpos0.symm)
            rw [hp_eq] at htm
            have hrb0 := ((SF.table.inv ci0 hs0).ok _ _ hC0).pb.2
            have hrc0 : BeamcProofs.CertCheck.SegprodTrace.Rest (P.W g).p0 c0.pA := by
              rw [hp0A]
              exact ⟨hrb0.ri, hrb0.labelPos, hrb0.isCut, hrb0.frame⟩
            have hrc' := (I'.ok _ _ hc').pb.2
            have hr0' : BeamcProofs.CertCheck.SegprodTrace.Rest c0.pA _ :=
              ⟨hrc'.ri.trans hrc0.ri.symm, hrc'.labelPos.trans hrc0.labelPos.symm,
               hrc'.isCut.trans hrc0.isCut.symm, hrc'.frame.trans hrc0.frame.symm⟩
            have h0 := (BeamcProofs.RouteB.Checker.MacroPred.tail_mfa_at_congr hr0' _ _).symm.trans htm
            rw [htm0] at h0
            cases Result.ok_injective h0
        have e_c' := c'.eq
        rw [hr'c, hcop'] at e_c'
        obtain ⟨a1', k', m', fn', a', h2', h3', -, h4', hpA', -, -, -, hbr'⟩ :=
          BeamcProofs.RouteB.E2.one_op_applyMfaPacked_barrier_or_export hf e_c'
        have hpA_steps : c'.pA.steps = c'.pB.steps := by rw [hpA']
        obtain ⟨hstep_k, gF', -⟩ := kind_of_step I' hc' ha' hr'c hpA_steps
        have hpre' := SF.grow i' pi' ci' ar0' w0' y' psT' lits' hA' ht'
        have hri' : c'.pB.ri.args.val.map (·.val) = P.arch.cArgs := SF.args ci' _ c' hc'
        have ha_c' := arg1_at init hin run hfn F.code hp' hcop' hri'
          (fun cal h => by rw [hc] at h; cases h; rw [S.prod.next _ (.inl rfl)]; exact fun e => by cases e)
          h2' h3'
        have hu' : unpack (P.arch.arg (τ.st n).m 1) = some (m'.val, fn'.val, a'.val) := by
          rw [ha_c', K.unpack, BeamcProofs.RouteB.E2.AdmittedF0.mfaDecode_vals h4']
        rcases hbr' with ⟨hb', -⟩ | ⟨eop', eimm', hm_lt', hf_lt', hexp', -⟩
        · obtain ⟨a1'', k'', m'', fn'', n'', barOp'', imm'', xs'', ro'', arX'', ar1'', h1'', h2'', h3'', hx'', gr'', hk'', -, hdisj'', -⟩ :=
            resolver_step I' (SF.table.noErr ci' hs') hc' hf hcop' ha' htl'
              (fun _ _ _ _ _ hr'' => by rw [hr'c] at hr''; cases hr''; exact hb')
          have hadm'' : Admitted (P.W g).atoms m'' fn'' n'' := by
            rcases hdisj'' with ⟨_, h⟩ | ⟨he, _⟩
            · exact h
            · exfalso
              have e_op : barOp'' = op' := by
                have := hstep_k.symm.trans hk''
                cases this
                rfl
              rw [e_op, hb'] at he
              unfold mach_verify.segprod.B_CALL_BIF mach_verify.segprod.B_TAIL_APPLY at he
              cases he
          have hpk : AtPacked P (τ.st n) :=
            ⟨hc, a1'', k'', m'', fn'', n'', c'.pos, hp'.symm,
              by exact hfn ▸ ((I'.ok _ _ hc').pb.2.ri ▸ h1''), hfn ▸ h2'', h3'', hfn ▸ hadm''⟩
          obtain ⟨m1, f1, a1_, hu1, hb1⟩ := key_followed K S.prod init (fun g hg => (S.fn g hg).table)
            (fun g hg => (S.fn g hg).args) hin run so H hpk
          have ha'' := arg1_at init hin run hfn F.code hp' hcop' hri'
            (fun cal h => by rw [hc] at h; cases h; rw [S.prod.next _ (.inl rfl)]; exact fun e => by cases e)
            h1'' h2''
          have e_u : unpack (P.arch.arg (τ.st n).m 1) = some (m''.val, fn''.val, n''.val) := by
            rw [ha'', K.unpack, BeamcProofs.RouteB.E2.AdmittedF0.mfaDecode_vals h3'']
          have e_eq := Option.some.inj (hu1.symm.trans e_u)
          simp only [Prod.mk.injEq] at e_eq
          obtain ⟨rfl, rfl, ea⟩ := e_eq
          obtain ⟨vs, hv⟩ := vals_here (Reads.ofState (τ.st n).m) hA' ct' ht' hr' hs' (by omega)
            hb_inv hseen' SF.call SF.edge.wf SF.edge.heap (by rw [arch]; exact al8) (by rw [arch]; exact hnc) ha' hk''
            (hdisj''.imp And.left And.left)
            (argWord := fun j => xWord abiReal (τ.st n) j)
            (fun hres nn fa pr _ _ _ _ coh h1 h2 =>
              BeamcProofs.CertCheck.SameArgs.resolver_words S.call.xr S.call.hoff hx'' hres nn fa.1
                (gr''.1.trans (hpre'.trans pr))
                (BeamcProofs.CertCheck.LiveWalk.ovf_of_grows gr'' SF.room) fa.2.2.2.1 coh (h1.trans hctx'))
          rw [K.sem]
          simp only [MachEv.RowSem.pre]
          refine ⟨m''.val, fn''.val, a1_, hu1, fun _ => ⟨?_, fun _ => ⟨vs, ?_⟩⟩⟩
          · rintro ⟨n1, n2, h⟩
            rw [n1, n2] at hb1
            rcases h with h | h <;> rw [h] at hb1 <;> exact absurd hb1 (by decide)
          · rw [ea, ← (BeamcProofs.CertCheck.SegprodSound.xreg_words_writes hx'').1]
            rw [arch, F.prog] at hv
            exact hv
        · obtain ⟨-, -, -, -, -, hinfo', -, m_val', f_val', m_enc', f_enc', ar1', ar2', ar3', xs_w',
            -, -, hm_imm', hf_imm', hx', hfull', hgr'⟩ :=
            packed_export_call_info hexp'
          obtain ⟨sm, sf, dm, df, hsm, hsf, hdm, hdf, hia, -⟩ := hinfo'
          have hna' := hna sm sf dm df m' fn' a' hsm hsf hdm hdf hia
          obtain ⟨vs, hv⟩ := vals_here_export (Reads.ofState (τ.st n).m) hA' ct' ht' hr' hs' (by omega)
            hb_inv hseen' SF.call SF.edge.wf SF.edge.heap (by rw [arch]; exact al8) (by rw [arch]; exact hnc) ha' (eop' ▸ hstep_k)
            (argWord := fun k =>
              if k = 0 then m_val'.bv
              else if k = 1 then f_val'.bv
              else xWord abiReal (τ.st n) (k - 2))
            (fun hres nn fa pr _ _ _ _ coh h1 h2 =>
              packed_export_words S.call.xr S.call.hoff hm_imm' hf_imm' hx' hfull' hres nn fa.1
                ((hgr'.trans gF').1.trans (hpre'.trans pr))
                (BeamcProofs.CertCheck.LiveWalk.ovf_of_grows (hgr'.trans gF') SF.room)
                fa.2.2.2.1 coh (h1.trans hctx'))
          rw [K.sem]
          simp only [MachEv.RowSem.pre]
          refine ⟨m'.val, fn'.val, a'.val, hu', fun _ => ⟨hna', fun _ => ⟨vs, ?_⟩⟩⟩
          have hxl : xs'.val.length - 2 = a'.val := by
            rw [hfull']
            simp [(BeamcProofs.CertCheck.SegprodSound.xreg_words_writes hx').1]
          rw [hxl] at hv
          rw [arch, F.prog] at hv
          simpa [show ∀ j, 2 + j ≠ 1 by intro j; omega] using hv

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
