import BeamcProofs.CertCheck.BarStepOnce
import BeamcProofs.RouteB.Checker.BranchHopOf
import BeamcProofs.RouteB.Checker.Callee
import BeamcProofs.RouteB.Checker.StubEdge

/-!
# `TgtPc` at the restart after an event, from the machine's hop (OPEN-SIDE, SEGPROD, P4)

`StayTgt.pc` (a `Gc` event) and `CallTgt.pc` (a paired barrier) ask for `TgtPc` where the walk restarts. The walk's
half is the producer's link from the event step's call `c` to the next step's (`StepTo.follows`); the machine's is
where the run is after `c`'s op, by what `c` calls:

* a runtime row that resumes at the next op (`tgtPc_row`: `GrowStack`, `CallRt`, a native thunk other than the
  `ApplyMfa` resolver). The run comes to the op over the absorbed ops (`to_call`), and its row's step is the rest of the
  macro step (`next_row`);
* a compiled function (`tgtPc_callee`): the run in the callee's frames (`within_run`) comes back to the op after the
  call (`back_within`), as the callee's contract says (`CalleeOk`, a named premise); `tgtPc_returns` takes the run as
  `Returns` has it;
* a cold stub (`tgtPc_stubGoto`; one that comes back at a cut: `StubEdge.tgtPc_stubEdge`), the run back at the label its
  stub jumps to (the stub's own run is a named premise).

An event step is the last one its call pushed (`lastOf_callee`, `lastOf_stub`), so the walk leaves the call. Not here:
the `ApplyMfa` resolver's call, whose macro step covers four ops.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.RouteB.Checker.OpenTgtOf

open BeamcCore.CertCheck
open BeamcProofs.CertCheck.BarStepOnce (SegFwd)
open BeamcProofs.CertCheck.CallMove (restart gc_event_kind)
open BeamcProofs.CertCheck.CutEndLabel
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.OpenTgt
open BeamcProofs.CertCheck.SegprodTrace
open BeamcProofs.RouteB.Checker.AbsorbedOf
open BeamcProofs.RouteB.Checker.BranchHopOf
open BeamcProofs.RouteB.Checker.CallContract
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.CutWholeRuns
open BeamcProofs.RouteB.Checker.MacroBounds
open BeamcProofs.RouteB.Checker.MacroPred
open BeamcProofs.RouteB.Checker.MidState (movePc)
open BeamcProofs.RouteB.Checker.Walk (WState Iter)
open BeamcProofs.RouteB.Checker.WalkPos (FnFacts)
open BeamcProofs.Top (Traj InLen)
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim

/-! ## The walk's half -/

/-- **The event step and where the walk goes on**: step `a` of call `c`, plain (a barrier or a collection), and its
`next`, a step of the segment. -/
structure StepTo (W : SegCalls) (ci : Usize) (s : opt_verify.seg.Segment) (y y' : WState) (a : SymStep)
    (c : Call W.mf W.sigs W.atoms) : Prop where
  at_ : s.steps.val[y.2.2.1.step.val]? = some a
  plain : BeamcProofs.CertCheck.ArmsReach.Plain a.kind
  next : y'.2.2.1.step = a.next
  lt : y'.2.2.1.step.val < s.steps.val.length
  call : W.C ci y.2.2.1.step.val = some c

/-- **An event the target side accepts gives it.** -/
theorem stepTo_of {W : SegCalls} {ci : Usize} {s : opt_verify.seg.Segment} {choices : Slice U32} {y : WState}
    {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena} {st st2 : certcheck_mach.MState} {cur cur2 : certcheck_mach.Cursor}
    {ev : certcheck_mach.Ev} {psT ps' : certcheck_mach.path_check.P} (hi : Iter s choices y (ar, st, cur, ev, false))
    (hte : certcheck_mach.path_check.tgt_event ar s st psT cur ev = ok ((opt_verify.VALID, none), ar2, st2, ps', cur2))
    (hev : (∃ step op imm args, ev = .Barrier step op imm args) ∨ ∃ k, ev = .Gc k)
    (lt : (restart ar2 st2 cur2).2.2.1.step.val < s.steps.val.length)
    {c : Call W.mf W.sigs W.atoms} (hc : W.C ci y.2.2.1.step.val = some c) :
    ∃ a, StepTo W ci s y (restart ar2 st2 cur2) a c := by
  obtain ⟨a, ha, hn⟩ := event_next hi hte hev
  refine ⟨a, ha, ?_, hn, lt, hc⟩
  rcases hev with ⟨step, op, imm, args, rfl⟩ | ⟨k, rfl⟩
  · have hr := BeamcProofs.RouteB.Checker.Walk.iter_running hi
    obtain ⟨ar0, st0, cur0, ev0, run⟩ := y
    simp only at hr
    subst hr
    unfold Iter at hi
    obtain ⟨-, -, stp, hs, hp⟩ := body_barrier hi rfl
    rw [ha] at hs
    cases hs
    exact hp
  · obtain ⟨stp, hs, ⟨_, _, _, _, hk⟩ | ⟨_, _, _, hk⟩⟩ := gc_event_kind hi <;>
      (rw [ha] at hs; cases hs; rw [hk]; trivial)

/-- **The event step is its call's last**: the call handed it back, or pushed nothing after it. -/
def LastOf {W : SegCalls} (c : Call W.mf W.sigs W.atoms) (j : Nat) : Prop :=
  c.pA.steps.val.length ≤ j + 1 ∧ ((∃ kind ws, c.r = .Ok (.Step kind ws)) → j = c.pA.steps.val.length)

/-- **After its call's last step the walk is at another call**, reached from where the first leaves the walk, and at
its first step. -/
theorem StepTo.follows {W : SegCalls} {ci : Usize} {s : opt_verify.seg.Segment} {y y' : WState} {a : SymStep}
    {c : Call W.mf W.sigs W.atoms} (S : StepTo W ci s y y' a c) (sf : SegFwd s)
    (I : Inv W.mf W.sigs W.atoms W.p0 s.steps.val W.arF (W.C ci)) (last : LastOf c y.2.2.1.step.val) :
    ∃ c', W.C ci y'.2.2.1.step.val = some c' ∧ c' ≠ c ∧ Follows W.p0 c c' ∧
      y'.2.2.1.step.val = c'.pB.steps.val.length := by
  have hne : y'.2.2.1.step ≠ opt_verify.seg.NONE := by
    intro e
    have h1 := S.lt
    have h2 := I.cap
    rw [e] at h1
    omega
  obtain ⟨c', hc', hf, hent⟩ := event_follows I ⟨a, S.at_, S.next⟩ hne S.call
  have fwd : y.2.2.1.step.val < y'.2.2.1.step.val := by
    rw [S.next]
    exact (sf _ _ S.at_).1 (.inl S.plain)
  have ne : c' ≠ c := by
    rintro rfl
    obtain ⟨c1, h1, o, -⟩ := I.get _ _ (List.getElem?_eq_getElem S.lt)
    rw [hc'] at h1
    cases h1
    cases o with
    | stepped hr hj _ _ =>
      have := last.2 ⟨_, _, hr⟩
      omega
    | inCall _ hb _ _ =>
      have := (List.getElem?_eq_some_iff.mp hb).1
      have := last.1
      omega
  exact ⟨c', hc', ne, hf, hent ne⟩

/-- **`TgtPc` at the restart after a call that handed its step back** (`Op::Step`), the machine back at the next op. -/
theorem tgtPc_stepped {World : Type} {X : CutCtx World} {W : SegCalls} {pin : EntryPin} {ci : Usize}
    {σt σt' : MachEv.State World} {y y' : WState} (ht : TgtPc X W pin ci σt y) (hs : ci.val < X.segs.val.length)
    {a : SymStep} {c : Call W.mf W.sigs W.atoms} (S : StepTo W ci X.segs.val[ci.val] y y' a c)
    (sf : SegFwd X.segs.val[ci.val]) (last : LastOf c y.2.2.1.step.val)
    (spR : c.pB.ri.sp.val = X.arch.spReg) (ctxR : c.pB.ri.ctx.val = X.arch.ctxReg)
    {kind : opt_verify.seg.StepKind} {ws : alloc.vec.Vec opt_verify.seg.Write} (hr : c.r = .Ok (.Step kind ws))
    (nEnd : ¬ EndOp c.op) (nE : ∀ f, c.op ≠ .FrameEnter f) (nX : ∀ f, c.op ≠ .FrameExit f)
    (back : BackAtPc X σt σt' c.sp (c.pos.val + 1)) : TgtPc X W pin ci σt' y' := by
  obtain ⟨-, _, _, _, -, I, -⟩ := id ht
  obtain ⟨c', hc', ne, hf, first⟩ := S.follows sf I last
  refine tgtPc_back ht S.call hc' spR ctxR nEnd (fun t => ?_) (fun t => ?_) (fun _ => first) fun d ab => ?_
  · have h := t.1
    rw [hr] at h
    cases h
  · have h := t.1
    rw [hr] at h
    cases h
  · exact back_follows hf ne (e := (c.pos.val + 1, c.sp')) (by unfold Call.exit; rw [hr])
      ((call_offset c hr).2.2 nE nX) back d ab

/-- **`BackAtPc` over two stretches of the run**: a call's op and what the machine does after it before the next
boundary (a resolver's check, a cold stub's jump back). -/
theorem _root_.BeamcProofs.CertCheck.OpenTgt.BackAtPc.trans {World : Type} {X : CutCtx World}
    {σ σ1 σ2 : MachEv.State World} {d : I64} {p q : Nat} (h1 : BackAtPc X σ σ1 d p) (h2 : BackAtPc X σ1 σ2 d q) :
    BackAtPc X σ σ2 d q :=
  ⟨h2.func.trans h1.func, h2.pc, h2.sp.trans h1.sp, h2.ctx.trans h1.ctx, fun e => h2.entered (h1.entered e),
    fun d0 e => (h1.fresh d0 e).elim (fun e1 => by rw [← h1.func]; exact h2.fresh d0 e1) .inr⟩

/-! ## An event step is its call's last -/

/-- A step at the `Float` a call pushed first is no event's. -/
theorem not_float {W : SegCalls} {c : Call W.mf W.sigs W.atoms} {a st b : SymStep} {j : Nat}
    (hp : BeamcProofs.CertCheck.ArmsReach.Plain a.kind)
    (hs : c.pA.steps.val[c.pB.steps.val.length]? = some st) (hk : st.kind = .Float)
    (hb : c.pA.steps.val[j]? = some b) (same : Same b a) : j ≠ c.pB.steps.val.length := by
  rintro rfl
  rw [hs] at hb
  cases hb
  have h := same.1
  rw [hk] at h
  generalize a.kind = k at h hp
  cases k <;> simp_all [skel, BeamcProofs.CertCheck.ArmsReach.Plain]

/-- A call that pushed nothing itself, or its `Float` alone, handed its event step back. -/
theorem lastOf_of {W : SegCalls} {ci : Usize} {s : opt_verify.seg.Segment} {y y' : WState} {a : SymStep}
    {c : Call W.mf W.sigs W.atoms} (S : StepTo W ci s y y' a c)
    (I : Inv W.mf W.sigs W.atoms W.p0 s.steps.val W.arF (W.C ci))
    (h : c.pA.steps.val.length = c.pB.steps.val.length ∨ (c.pA.steps.val.length = c.pB.steps.val.length + 1 ∧
      ∃ st, c.pA.steps.val[c.pB.steps.val.length]? = some st ∧ st.kind = .Float)) : LastOf c y.2.2.1.step.val := by
  obtain ⟨c1, h1, o, -⟩ := I.get _ _ S.at_
  rw [S.call] at h1
  cases h1
  cases o with
  | stepped _ hj _ _ => exact ⟨by omega, fun _ => hj⟩
  | inCall lo hb same _ =>
    exfalso
    have hlt := (List.getElem?_eq_some_iff.mp hb).1
    rcases h with h | ⟨h, st, hs, hk⟩
    · omega
    · have := not_float S.plain hs hk hb same
      omega

section Ops

open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.RouteB.E2

variable {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
  {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar : XA} {pos : Usize} {sp : I64} {start : Usize}
  {on_path : alloc.vec.Vec U32} {first prev : U32} {sub : alloc.vec.Vec mach_verify.segprod.Task}
  {p' : mach_verify.segprod.Prod} {ar' : XA} {sp' : I64} {on' : alloc.vec.Vec U32} {first' prev' : U32}
  {sub' : alloc.vec.Vec mach_verify.segprod.Task}

/-- `push_rt_clobbers` pushes one step. -/
theorem push_rt_clobbers_len {keep : Slice U32} {p1 : mach_verify.segprod.Prod} {first1 prev1 : U32}
    (h : mach_verify.segprod.push_rt_clobbers p first prev keep = ok (.Ok (), p1, first1, prev1)) :
    p1.steps.val.length = p.steps.val.length + 1 := by
  unfold mach_verify.segprod.push_rt_clobbers at h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨ws1, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨r, p0⟩, hps, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨cf, hcf, h⟩ := (bind_eq_ok _ _ _).mp h
  rcases BeamcProofs.RouteB.E2.branch_cases hcf with ⟨v, rfl, rfl⟩ | ⟨c, rfl, rfl⟩
  · dsimp only at h
    obtain ⟨⟨p2, f2⟩, hl, h⟩ := (bind_eq_ok _ _ _).mp h
    cases Result.ok_injective h
    obtain ⟨hst, -, -, -⟩ := BeamcProofs.RouteB.E2.push_step_ok hps
    rw [(link_mono hl).2.1, hst]
    simp
  · dsimp only at h
    obtain ⟨r1, hr, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨c', rfl⟩ := BeamcProofs.RouteB.E2.residual_err hr
    simp at h

/-- `CallRt GrowStack` goes to the runtime table, as a `RowSym` does (`E2.one_op_callRt_row`); it has no row there. -/
theorem one_op_callRt_growStack {k : U32} {r : core.result.Result mach_verify.segprod.Op U16}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.CallRt .GrowStack k) pos sp start on_path first prev sub =
      ok (r, p', ar', sp', on', first', prev', sub')) :
    mach_verify.segprod.rt_row_call p mf sigs ar pos sp .GrowStack = ok (r, p', ar') := by
  unfold mach_verify.segprod.one_op at h
  dsimp only at h
  obtain ⟨⟨r1, p1, ar1⟩, h1, h⟩ := (bind_eq_ok _ _ _).mp h
  have e := Result.ok_injective h
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl, rfl, -⟩ := e
  exact h1

/-- A `CallFunc` on a native thunk id other than the direct-BIF one and the resolver is refused. -/
theorem one_op_native_absurd {func k t1 t2 : U32} {o : mach_verify.segprod.Op}
    (ht1 : mach_verify.segprod.THUNK_CALL_BIF_DIRECT = ok t1) (ht2 : mach_verify.segprod.THUNK_APPLY_MFA_PACKED = ok t2)
    (n1 : func ≠ t1) (n2 : func ≠ t2) (big : 4294967040 ≤ func.val)
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.CallFunc func k) pos sp start on_path first prev sub =
      ok (.Ok o, p', ar', sp', on', first', prev', sub')) : False := by
  unfold mach_verify.segprod.one_op at h
  dsimp only at h
  obtain ⟨t1', ht1', h⟩ := (bind_eq_ok _ _ _).mp h
  rw [ht1] at ht1'
  cases Result.ok_injective ht1'
  rw [if_neg n1] at h
  obtain ⟨t2', ht2', h⟩ := (bind_eq_ok _ _ _).mp h
  rw [ht2] at ht2'
  cases Result.ok_injective ht2'
  rw [if_neg n2] at h
  split at h
  · simp at h
  · scalar_tac

end Ops

/-- **An event step of a runtime call or a compiled function's call is the step the call handed back.** `nres`: the
callee is no `ApplyMfa` resolver. -/
theorem lastOf_callee {W : SegCalls} {ci : Usize} {s : opt_verify.seg.Segment} {y y' : WState} {a : SymStep}
    {c : Call W.mf W.sigs W.atoms} (S : StepTo W ci s y y' a c)
    (I : Inv W.mf W.sigs W.atoms W.p0 s.steps.val W.arF (W.C ci)) {kind : opt_verify.seg.StepKind}
    {ws : alloc.vec.Vec opt_verify.seg.Write} (hr : c.r = .Ok (.Step kind ws))
    (ops : (∃ sym k, c.op = .CallRt sym k) ∨ (∃ n, c.op = .GrowStack n) ∨ ∃ f n, c.op = .CallFunc f n)
    (nres : ∀ f n t, c.op = .CallFunc f n → mach_verify.segprod.THUNK_APPLY_MFA_PACKED = ok t → f ≠ t) :
    LastOf c y.2.2.1.step.val := by
  have e := c.eq
  rw [hr] at e
  have rt : (∃ keep, mach_verify.segprod.push_rt_clobbers c.pB c.first c.prev keep =
      ok (.Ok (), c.pA, c.first', c.prev')) → LastOf c y.2.2.1.step.val := by
    rintro ⟨keep, h⟩
    obtain ⟨hv, -, st, hs, hk⟩ := BeamcProofs.RouteB.E2.push_rt_clobbers_ok h
    rw [hv] at hs
    exact lastOf_of S I (.inr ⟨push_rt_clobbers_len h, st, hs, hk⟩)
  have eq : c.pA = c.pB → LastOf c y.2.2.1.step.val := fun h => lastOf_of S I (.inl (by rw [h]))
  rcases ops with ⟨sym, k, hop⟩ | ⟨n, hop⟩ | ⟨f, n, hop⟩
  · rw [hop] at e
    have row : mach_verify.segprod.rt_row_call c.pB W.mf W.sigs c.arB c.pos c.sp sym =
        ok (.Ok (.Step kind ws), c.pA, c.arA) → LastOf c y.2.2.1.step.val := fun hs => by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, h⟩ :=
        BeamcProofs.RouteB.E2.rt_row_call_ok hs
      rcases h with ⟨-, h, -⟩ | ⟨-, h, -⟩ <;> exact eq h
    cases sym with
    | Yield => exact rt (BeamcProofs.RouteB.E2.one_op_yield_pair e).2
    | GcAlloc => exact rt (BeamcProofs.RouteB.E2.one_op_gcAlloc_pair e).2
    | Raise =>
      have h := (BeamcProofs.RouteB.E2.one_op_raise e).1
      cases h
    | Send => exact eq (BeamcProofs.RouteB.E2.one_op_send e).1
    | BifCmp => exact eq (BeamcProofs.RouteB.E2.one_op_bifCmp e).1
    | GrowStack => exact row (one_op_callRt_growStack e)
    | ApplyMfa => exact absurd rfl (apply_mfa_tail_nst (one_op_applyMfa e).1 _ _)
    | _ => exact row (BeamcProofs.RouteB.E2.one_op_callRt_row (by exact trivial) e).1
  · rw [hop] at e
    exact rt (BeamcProofs.RouteB.E2.one_op_growStack_pair e).2
  · rw [hop] at e
    by_cases direct : f.val < 4294967040
    · exact eq (BeamcProofs.RouteB.E2.one_op_callFunc direct e).1
    obtain ⟨t1, ht1⟩ : ∃ t, mach_verify.segprod.THUNK_CALL_BIF_DIRECT = ok t := by
      have h := e
      unfold mach_verify.segprod.one_op at h
      try dsimp only at h
      obtain ⟨t, ht, -⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      exact ⟨t, ht⟩
    by_cases n1 : f = t1
    · subst n1
      exact eq (BeamcProofs.RouteB.E2.one_op_callBifDirect ht1 e).1
    obtain ⟨t2, ht2⟩ : ∃ t, mach_verify.segprod.THUNK_APPLY_MFA_PACKED = ok t := by
      have h := e
      unfold mach_verify.segprod.one_op at h
      try dsimp only at h
      obtain ⟨t, ht, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      rw [ht1] at ht
      cases Result.ok_injective ht
      rw [if_neg n1] at h
      obtain ⟨t, ht, -⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      exact ⟨t, ht⟩
    exact (one_op_native_absurd ht1 ht2 n1 (nres f n t2 hop ht2) (by omega) e).elim

/-! ## A cold stub that comes back at no cut -/

set_option hygiene false in
/-- Peel a cold stub's `jcc`: a `Goto` leaf goes to the position of the stub's `back`. -/
macro "sgb_auto" : tactic => `(tactic| (
  repeat' (first
    | (have e := Result.ok_injective h
       simp only [Prod.mk.injEq] at e
       obtain ⟨rfl, rfl, -⟩ := e
       intro q hq
       first
         | (cases hq; done)
         | exact absurd hq (from_residual_ne ‹_› _)
         | (cases hq
            refine ⟨?_, by assumption⟩
            apply label_at_val <;> assumption))
    | (rw [BeamcProofs.Ssa.bind_eq_ok] at h
       obtain ⟨x, hx, h⟩ := h
       try simp only [uncurry_eq] at h)
    | (split at h <;> try subst_vars)
    | (simp only [uncurry_eq] at h)
    | (simp only at h)
    | (dsimp only at h))))

set_option maxHeartbeats 3000000 in
/-- **A cold stub's `Jcc` that pushes no edge goes on at the label its stub jumps back to.** -/
theorem jcc_stub_back {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction} {ar ar' : XA}
    {pos : Usize} {s : I64} {cond : beamc_core.mach.Cond} {label : U32} {onPath : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {stub : mach_verify.segprod.Stub}
    (hst : mach_verify.segprod.stub_at p mf label = ok (some stub))
    (h : mach_verify.segprod.jcc p mf ar pos s cond label onPath first prev sub =
      ok (r, p', ar', first', prev', sub')) :
    ∀ q, r = .Ok (.Goto q) → q.val = labelAt p' stub.back ∧ q ≠ mach_verify.segprod.NOPOS := by
  unfold mach_verify.segprod.jcc at h
  obtain ⟨o0, ho, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  rw [hst] at ho
  cases Result.ok_injective ho
  dsimp only at h
  sgb_auto

/-- `jcc_stub_back` of a call. -/
theorem call_stub_back {mf : BeamcCore.Mach.mach.PhysMachFunction} {sigs : Slice (U32 × U32)} {atoms : Slice String}
    (c : Call mf sigs atoms) {cond : beamc_core.mach.Cond} {l : U32} (ho : c.op = .Jcc cond l)
    {sb : mach_verify.segprod.Stub} (hst : mach_verify.segprod.stub_at c.pB mf l = ok (some sb)) {q : Usize}
    (hr : c.r = .Ok (.Goto q)) : q.val = labelAt c.pB sb.back ∧ q ≠ mach_verify.segprod.NOPOS := by
  have e := c.eq
  rw [hr, ho] at e
  unfold mach_verify.segprod.one_op at e
  dsimp only at e
  obtain ⟨⟨r1, p1, ar1, f1, pv1, s1⟩, h1, e⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp e
  have e' := Result.ok_injective e
  simp only [Prod.mk.injEq] at e'
  obtain ⟨rfl, -⟩ := e'
  obtain ⟨h2, h3⟩ := jcc_stub_back hst h1 q rfl
  exact ⟨h2.trans (labelAt_congr (jcc_ext h1).rest.labelPos _), h3⟩

/-- **A cold stub's `Gc` is the last step its call pushed**, when the call pushed no edge. -/
theorem lastOf_stub {W : SegCalls} {ci : Usize} {s : opt_verify.seg.Segment} {y y' : WState} {a : SymStep}
    {c : Call W.mf W.sigs W.atoms} (S : StepTo W ci s y y' a c)
    (I : Inv W.mf W.sigs W.atoms W.p0 s.steps.val W.arF (W.C ci)) {cond : beamc_core.mach.Cond} {l : U32}
    (ho : c.op = .Jcc cond l) {sb : mach_verify.segprod.Stub}
    (hst : mach_verify.segprod.stub_at c.pB W.mf l = ok (some sb)) {q : Usize} (hr : c.r = .Ok (.Goto q)) :
    LastOf c y.2.2.1.step.val := by
  have hk : ∃ sp roots lv room, BeamcProofs.CertCheck.JccSteps.kinds c.pA =
      BeamcProofs.CertCheck.JccSteps.kinds c.pB ++ [.Float, .Gc sp roots lv room] := by
    rcases BeamcProofs.CertCheck.JccSteps.call_shape c ho with ⟨-, -, hx, -⟩ | ⟨h, -⟩
    · obtain ⟨ks, k1, ⟨_, _, _, _, rfl⟩ | ⟨⟨_, h2⟩, -⟩⟩ := hx ⟨sb, hst⟩
      · exact ⟨_, _, _, _, k1⟩
      · rw [hr] at h2; cases h2
    · rw [hr] at h; cases h
  obtain ⟨_, _, _, _, k1⟩ := hk
  have hlen : c.pA.steps.val.length = c.pB.steps.val.length + 2 := by
    have := congrArg List.length k1
    simpa [BeamcProofs.CertCheck.JccSteps.kinds_length] using this
  obtain ⟨c1, h1, o, -⟩ := I.get _ _ S.at_
  rw [S.call] at h1
  cases h1
  cases o with
  | stepped h _ _ _ => rw [hr] at h; cases h
  | inCall lo hb same _ =>
    have hlt := (List.getElem?_eq_some_iff.mp hb).1
    have hs : c.pA.steps.val[c.pB.steps.val.length]? =
        some (c.pA.steps.val[c.pB.steps.val.length]'(by omega)) := List.getElem?_eq_getElem _
    have hf : (c.pA.steps.val[c.pB.steps.val.length]'(by omega)).kind = .Float := by
      have h2 := congrArg (fun k => k[c.pB.steps.val.length]?) k1
      simp only [BeamcProofs.CertCheck.JccSteps.kinds, List.getElem?_map, hs, Option.map_some] at h2
      rw [List.getElem?_append_right (by simp)] at h2
      simpa using h2
    have := not_float S.plain hs hf hb same
    exact ⟨by omega, fun ⟨_, _, h⟩ => by rw [hr] at h; cases h⟩

/-- **`TgtPc` at the restart behind a cold stub that comes back at no cut** (`StayTgt.pc` at a `Jcc`'s `Gc`): the run is
back at the label the stub jumps to (`back`, `at'`: the stub's own run, a named premise). -/
theorem tgtPc_stubGoto {World : Type} {P : WProg World} {g : Nat} (T : TableOf P g) (hX : (P.X g).func = g)
    {pin : EntryPin} {ci : Usize} {σt σt' : MachEv.State World} {y y' : WState}
    (ht : TgtPc (P.X g) (P.W g) pin ci σt y) (hs : ci.val < (P.X g).segs.val.length) {a : SymStep}
    {c : Call (P.W g).mf (P.W g).sigs (P.W g).atoms} (S : StepTo (P.W g) ci (P.X g).segs.val[ci.val] y y' a c)
    (sf : SegFwd (P.X g).segs.val[ci.val])
    (spR : c.pB.ri.sp.val = (P.X g).arch.spReg) (ctxR : c.pB.ri.ctx.val = (P.X g).arch.ctxReg)
    {cond : beamc_core.mach.Cond} {l : U32} (ho : c.op = .Jcc cond l) {sb : mach_verify.segprod.Stub}
    (stub : mach_verify.segprod.stub_at (P.W g).p0 (P.W g).mf l = ok (some sb)) {q : Usize}
    (hr : c.r = .Ok (.Goto q)) {p : Nat} (back : BackAtPc (P.X g) σt σt' c.sp p) (at' : AtBack P σt' sb) :
    TgtPc (P.X g) (P.W g) pin ci σt' y' := by
  obtain ⟨hf, _, _, _, -, I, -⟩ := id ht
  have ok' := I.ok _ _ S.call
  have hst : mach_verify.segprod.stub_at c.pB (P.W g).mf l = ok (some sb) :=
    (stub_at_congr ok'.pb.2 l).trans stub
  obtain ⟨hq, hne⟩ := call_stub_back c ho hst hr
  -- the machine's label is the producer's
  have hp : q.val = p := by
    have h := at'
    unfold AtBack opOf MachEv.Prog.opAt at h
    rw [back.func.trans (hf.trans hX), T.code, back.pc] at h
    have hl : LabelAt (P.W g).mf.ops.val sb.back p := h
    have hla := labelPosOK_of_lp ok'.pb.1 T.below sb.back (fun e => hne (UScalar.eq_of_val_eq (hq.trans e))) ⟨p, hl⟩
    rw [hq]
    exact T.uniq _ _ _ hla hl
  obtain ⟨c', hc', ne, hfo, first⟩ := S.follows sf I (lastOf_stub S I ho hst hr)
  refine tgtPc_back ht S.call hc' spR ctxR (by rw [ho]; simp [EndOp]) (fun t => ?_) (fun t => ?_) (fun _ => first)
    fun d ab => ?_
  · have h := t.1
    rw [hr] at h
    cases h
  · have h := t.1
    rw [hr] at h
    cases h
  · refine back_follows hfo ne (e := (q.val, c.sp')) (by unfold Call.exit; rw [hr]) (goto_offset c hr) ?_ d ab
    rw [hp]
    exact back

/-! ## The machine's half: to the call, and the row's step -/

variable {World : Type} {P : WProg World} {mabi : MachEv.Abi} {s0 : MachEv.State World}

/-- **What an op that calls the runtime is.** -/
theorem callee_op {g pc : Nat} {op : beamc_core.mach.MachOp} (hop : P.prog.opAt g pc = some op) {cal : MachEv.Callee}
    (h : P.tbl.calleeAt P.prog g pc = some cal) :
    (∃ sym k, op = .CallRt sym k) ∨ (∃ n, op = .GrowStack n) ∨ ∃ f n, op = .CallFunc f n := by
  unfold MachEv.AbiTable.calleeAt at h
  rw [hop] at h
  cases op <;> simp_all

/-- **Where the walk stands before an event**: the machine reaches the event step's call over absorbed ops. -/
theorem absorb_of {X : CutCtx World} {W : SegCalls} {pin : EntryPin} {ci : Usize} {σt : MachEv.State World} {y : WState}
    (ht : TgtPc X W pin ci σt y) {c : Call W.mf W.sigs W.atoms} (hc : W.C ci y.2.2.1.step.val = some c)
    (nD : c.r ≠ .Ok .Done) : ∃ d, Absorb W.mf W.sigs W.atoms W.p0 (σt.m.pc, d) c.entry := by
  obtain ⟨-, _, c0, d, -, -, hc0, ha, -⟩ := ht
  rw [hc] at hc0
  cases hc0
  rcases ha with ⟨h, -⟩ | h | h
  · exact ⟨d, h⟩
  · exact absurd h.1.1 nD
  · exact absurd h.1.1 nD

/-- **Just after a producer call is a boundary**: the run came to its op, no cold stub's and no resolver's, over
absorbed ops from the boundary `k`. -/
theorem b_after {st : Nat → MachEv.State World} {g : Nat} (hg : g < P.nfun) {ci : Usize}
    (hs : ci.val < (P.X g).segs.val.length) {j : Nat} (hj : j < (P.X g).segs.val[ci.val].steps.val.length)
    {c : Call (P.W g).mf (P.W g).sigs (P.W g).atoms} (hc : (P.W g).C ci j = some c) {k i : Nat} (R : BranchRun P st k)
    (hki : k ≤ i) (hf : (st i).func = g) (hp : (st i).m.pc = c.pos.val) (nl : ∀ l, c.op ≠ .Label l)
    (out : ¬ InRes P st i) (pass : ∀ m, k ≤ m → m < i → Passed P st m) (nstub : ∀ sb, ¬ AtStub P (st i) sb)
    (nres : ¬ AtResolver P (st i)) : B P st (i + 1) := by
  refine b_of_produced ?_ ?_ ?_
  · unfold Produced
    rw [hf]
    exact ⟨hg, ci, hs, j, c, hj, hc, hp.symm, nl⟩
  · rintro ⟨i0, sb, hi0, hat, nobk⟩
    rcases Nat.lt_or_ge i0 k with h | h
    · exact R.stub ⟨i0, sb, h, hat, fun m a b => nobk m a (by omega)⟩
    rcases Nat.lt_or_ge i0 i with h' | h'
    · exact onGoto_noStub (pass i0 h h').goto sb hat
    obtain rfl : i0 = i := by omega
    exact nstub sb hat
  · rintro ⟨i0, h1, h2, rs, -⟩
    rcases Nat.lt_or_ge i0 i with h | h
    · exact out ⟨i0, h, by omega, rs.1⟩
    · obtain rfl : i0 = i := by omega
      exact nres rs.1

section Run
variable {τ : Traj (edgeW P mabi) s0} (h0 : s0.frames = []) (hz : s0.m.pc = 0)
  (thunk : ∀ f, mach_verify.segprod.THUNK_APPLY_MFA_PACKED = ok f → P.tbl.thunkOf f.val = some .applyMfaPacked)
  {g : Nat} (T : TableOf P g)
include h0 hz thunk T

/-- **From a boundary the run comes to the walk's next call** before the next boundary, the pc alone moved. `out`: the
boundary is none of a resolver's ops. -/
theorem to_call_out (CL : CutLabels P g) {k k' : Nat} (hlt : k < k') (hin : InLen τ.len k') (hB : B P τ.st k')
    (R : BranchRun P τ.st k) (hf : (τ.st k).func = g) {d : I64} {c : Call (P.W g).mf (P.W g).sigs (P.W g).atoms}
    (a : Absorb (P.W g).mf (P.W g).sigs (P.W g).atoms (P.W g).p0 ((τ.st k).m.pc, d) c.entry)
    (nl : ∀ l, c.op ≠ .Label l) (out : ¬ InRes P τ.st k) :
    ∃ i, k ≤ i ∧ i < k' ∧ τ.st i = movePc (τ.st k) c.pos.val ∧ ¬ InRes P τ.st i ∧
      ∀ m, k ≤ m → m < i → Passed P τ.st m := by
  rcases run_absorbed h0 hz thunk T CL (k0 := k) hin a (fun l h => nl l (Option.some.inj (c.atOp.symm.trans h))) k
    (Nat.le_refl k) (Nat.le_of_lt hlt) (fun m h1 h2 => by omega) out (fun _ => R.unw) hf rfl with
    ⟨i, h1, h2, -, h4, h5, h6, -⟩ | h
  · refine ⟨i, h1, ?_, h4, h5, h6⟩
    rcases Nat.lt_or_eq_of_le h2 with h | h
    · exact h
    · rw [h] at h6
      exact absurd hB (notB_of_passed R hlt h6)
  · exact absurd hB (notB_of_passed R hlt h)

/-- `to_call_out` at a call that is no `FrameExit`. -/
theorem to_call (CL : CutLabels P g) {k k' : Nat} (hlt : k < k') (hin : InLen τ.len k') (hB : B P τ.st k')
    (R : BranchRun P τ.st k) (hf : (τ.st k).func = g) {d : I64} {c : Call (P.W g).mf (P.W g).sigs (P.W g).atoms}
    (a : Absorb (P.W g).mf (P.W g).sigs (P.W g).atoms (P.W g).p0 ((τ.st k).m.pc, d) c.entry)
    (nl : ∀ l, c.op ≠ .Label l) (nx : ∀ f, c.op ≠ .FrameExit f) :
    ∃ i, k ≤ i ∧ i < k' ∧ τ.st i = movePc (τ.st k) c.pos.val ∧ ¬ InRes P τ.st i ∧
      ∀ m, k ≤ m → m < i → Passed P τ.st m :=
  to_call_out h0 hz thunk T CL hlt hin hB R hf a nl (R.out hf T.code a nx)

/-- **The macro step at a runtime call** other than the resolver's is the absorbed ops and the row's step: the machine
is back at the next op. -/
theorem next_row (Sh : P.Shared) (CL : CutLabels P g) (hg : g < P.nfun) {k k' : Nat} (hlt : k < k')
    (hin : InLen τ.len k') (hB : B P τ.st k') (nB : ∀ j, k < j → j < k' → ¬ B P τ.st j) (R : BranchRun P τ.st k)
    (hf : (τ.st k).func = g) {ci : Usize} (hs : ci.val < (P.X g).segs.val.length) {j : Nat}
    (hj : j < (P.X g).segs.val[ci.val].steps.val.length) {c : Call (P.W g).mf (P.W g).sigs (P.W g).atoms}
    (hc : (P.W g).C ci j = some c) {d : I64}
    (a : Absorb (P.W g).mf (P.W g).sigs (P.W g).atoms (P.W g).p0 ((τ.st k).m.pc, d) c.entry) {cal : MachEv.Callee}
    (hcal : P.tbl.calleeAt P.prog g c.pos.val = some cal) (nres : ¬ CutWhole.ResolverCallee cal)
    (next : (P.tbl.row cal).resumes = .next) :
    BackAtPc (P.X g) (τ.st k) (τ.st k') c.sp (c.pos.val + 1) := by
  have hopc : P.prog.opAt g c.pos.val = some c.op := by
    unfold MachEv.Prog.opAt
    rw [T.code]
    exact c.atOp
  have ops := callee_op hopc hcal
  obtain ⟨i, hki, hik, hsi, out, pass⟩ := to_call h0 hz thunk T CL hlt hin hB R hf a
    (fun l h => by rcases ops with ⟨_, _, e⟩ | ⟨_, e⟩ | ⟨_, _, e⟩ <;> cases h.symm.trans e)
    (fun f h => by rcases ops with ⟨_, _, e⟩ | ⟨_, e⟩ | ⟨_, _, e⟩ <;> cases h.symm.trans e)
  have hfi : (τ.st i).func = g := by rw [hsi]; exact hf
  have hpi : (τ.st i).m.pc = c.pos.val := by rw [hsi]; rfl
  have hci : P.tbl.calleeAt P.prog (τ.st i).func (τ.st i).m.pc = some cal := by rw [hfi, hpi]; exact hcal
  have hB1 : B P τ.st (i + 1) := by
    refine b_after hg hs hj hc R hki hfi hpi
      (fun l h => by rcases ops with ⟨_, _, e⟩ | ⟨_, e⟩ | ⟨_, _, e⟩ <;> cases h.symm.trans e) out pass ?_ ?_
    · rintro sb ⟨cd, l, hop, -⟩
      unfold opOf at hop
      rw [hfi, hpi, hopc] at hop
      rcases ops with ⟨_, _, e⟩ | ⟨_, e⟩ | ⟨_, _, e⟩ <;> (rw [e] at hop; cases hop)
    · rintro ⟨⟨c1, h, hr⟩, -⟩
      rw [hci] at h
      cases h
      exact nres hr
  obtain rfl : k' = i + 1 := by
    rcases Nat.lt_or_ge (i + 1) k' with h | h
    · exact absurd hB1 (nB _ (by omega) h)
    · omega
  obtain ⟨-, hrow⟩ := BeamcProofs.Sim.F0.step_call' hci (τ.step i hin)
  obtain ⟨e1, e2, -, e4, -⟩ := Sh g hg
  rw [hsi] at hrow
  exact back_row (X := P.X g) (sig := P.tbl.signals) (abi := mabi) (tr := τ.ev i) c.sp
    (by rw [e1, e2, e4]; exact hrow) next

/-- **`TgtPc` at the restart after a runtime call** other than the resolver's (`StayTgt.pc` / `CallTgt.pc` at a
`GrowStack`, a `CallRt`, a native thunk). `next`: the row resumes at the next op (all but the receive wait's). -/
theorem tgtPc_row (Sh : P.Shared) (CL : CutLabels P g) (hg : g < P.nfun) {k k' : Nat} (hlt : k < k')
    (hin : InLen τ.len k') (hB : B P τ.st k') (nB : ∀ j, k < j → j < k' → ¬ B P τ.st j) (R : BranchRun P τ.st k)
    {pin : EntryPin} {ci : Usize} {y y' : WState} (hs : ci.val < (P.X g).segs.val.length)
    (ht : TgtPc (P.X g) (P.W g) pin ci (τ.st k) y) {a : SymStep} {c : Call (P.W g).mf (P.W g).sigs (P.W g).atoms}
    (S : StepTo (P.W g) ci (P.X g).segs.val[ci.val] y y' a c) (sf : SegFwd (P.X g).segs.val[ci.val])
    (spR : c.pB.ri.sp.val = (P.X g).arch.spReg) (ctxR : c.pB.ri.ctx.val = (P.X g).arch.ctxReg)
    {kind : opt_verify.seg.StepKind} {ws : alloc.vec.Vec opt_verify.seg.Write} (hr : c.r = .Ok (.Step kind ws))
    {cal : MachEv.Callee}
    (hcal : P.tbl.calleeAt P.prog g c.pos.val = some cal) (nres : ¬ CutWhole.ResolverCallee cal)
    (next : (P.tbl.row cal).resumes = .next) : TgtPc (P.X g) (P.W g) pin ci (τ.st k') y' := by
  have hopc : P.prog.opAt g c.pos.val = some c.op := by
    unfold MachEv.Prog.opAt
    rw [T.code]
    exact c.atOp
  have ops := callee_op hopc hcal
  have hf : (τ.st k).func = g := ht.1.trans (Sh g hg).2.2.2.2.2
  have last : LastOf c y.2.2.1.step.val := by
    refine lastOf_callee S (T.inv ci hs) hr ops fun f n t hop htt e => nres (.inl ?_)
    subst e
    unfold MachEv.AbiTable.calleeAt at hcal
    rw [hopc, hop] at hcal
    simp only [thunk _ htt, Option.map_some, Option.some.injEq] at hcal
    exact hcal.symm
  obtain ⟨d, ab⟩ := absorb_of ht S.call (by rw [hr]; simp)
  refine tgtPc_stepped ht hs S sf last spR ctxR hr ?_ (fun f h => ?_) (fun f h => ?_)
    (next_row h0 hz thunk T Sh CL hg hlt hin hB nB R hf hs (List.getElem?_eq_some_iff.mp S.at_).1 S.call ab hcal nres
      next)
  · rcases ops with ⟨_, _, e⟩ | ⟨_, e⟩ | ⟨_, _, e⟩ <;> (rw [e]; simp [EndOp])
  · rcases ops with ⟨_, _, e⟩ | ⟨_, e⟩ | ⟨_, _, e⟩ <;> cases h.symm.trans e
  · rcases ops with ⟨_, _, e⟩ | ⟨_, e⟩ | ⟨_, _, e⟩ <;> cases h.symm.trans e

end Run

/-! ## A compiled callee's run -/

/-- **The states of a run above a depth are a run in the callee's frames.** -/
theorem within_run (τ : Traj (edgeW P mabi) s0) {d : Nat} :
    ∀ n i, InLen τ.len (i + n) → (∀ j, i ≤ j → j < i + n → d < (τ.st j).frames.length) →
      ∃ tr, Within P.arch mabi P.prog P.tbl P.runtime d n (τ.st i) tr (τ.st (i + n))
  | 0, i, _, _ => ⟨_, .refl _⟩
  | n + 1, i, hin, h => by
    obtain ⟨tr, w⟩ := within_run τ n (i + 1) (by rw [show i + 1 + n = i + (n + 1) by omega]; exact hin)
      fun j a b => h j (by omega) (by omega)
    rw [show i + 1 + n = i + (n + 1) by omega] at w
    exact ⟨_, .step (h i (Nat.le_refl i) (by omega)) (τ.step i (hin.le (by omega))) w⟩

/-- **A run in a callee's frames that comes back to the caller's depth is back at the op after the call**: it popped
the frame the call pushed. `nr`: no row restarts the process (`.restart` empties the frames). -/
theorem back_within (nr : ∀ c, (P.tbl.row c).resumes ≠ .restart) {d n : Nat} {s t : MachEv.State World} {tr : Trace}
    (w : Within P.arch mabi P.prog P.tbl P.runtime d n s tr t) :
    ∀ {Y rest : List MachFrame} {fr : MachFrame}, s.frames = Y ++ fr :: rest → rest.length = d →
      t.frames.length = d → t.func = fr.func ∧ t.frames = rest ∧ t.m.pc = fr.retOp := by
  induction w with
  | refl s =>
    intro Y rest fr h1 h2 h3
    have := congrArg List.length h1
    simp only [List.length_append, List.length_cons] at this
    omega
  | @step n s tr s1 tr' t hd e rest' ih =>
    intro Y rest fr h1 h2 h3
    rcases Callee.frames_step e with h | ⟨x, h⟩ | ⟨x, h, hf, hp⟩ | ⟨-, -, c, -, h⟩
    · exact ih (h.trans h1) h2 h3
    · exact ih (Y := x :: Y) (by rw [h, h1]; rfl) h2 h3
    · rw [h1] at h
      cases Y with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at h
        obtain ⟨rfl, h⟩ := h
        cases rest' with
        | refl => exact ⟨hf, h.symm, hp⟩
        | step hd' _ _ =>
          rw [← h] at hd'
          omega
      | cons z Y =>
        simp only [List.cons_append, List.cons.injEq] at h
        exact ih h.2.symm h2 h3
    · exact absurd h (nr c)

/-- **The machine back from a compiled function**: from the call's op at `i` (reached over absorbed ops from `σ`) the
run is above the caller's depth until it is back at that depth at `kr`. `ok`: the callee's contract; `fr`: the call is
made where the frame is entered, or by a function that saves nothing (`OpenTgt.framed_of_roots`). -/
theorem callee_back (Sh : P.Shared) (nr : ∀ c, (P.tbl.row c).resumes ≠ .restart) {τ : Traj (edgeW P mabi) s0}
    {g : Nat} (hg : g < P.nfun) {σ : MachEv.State World} {row : MachEv.AbiRow} {i kr q : Nat} {d : I64}
    (hsi : τ.st i = movePc σ q) (site : Callee.CallSite P.prog P.tbl (τ.st i)) (hlt : i + 1 ≤ kr)
    (hin : InLen τ.len kr) (depth : (τ.st kr).frames.length = (τ.st i).frames.length)
    (deep : ∀ j, i < j → j < kr → (τ.st i).frames.length < (τ.st j).frames.length)
    (ok : CalleeOk P.arch mabi P.prog P.tbl P.runtime row (τ.st i))
    (fr : d.val ≠ 0 ∨ (P.X g).prog.saved (P.X g).arch σ.func = []) :
    BackAtPc (P.X g) σ (τ.st kr) d (q + 1) := by
  obtain ⟨n, rfl⟩ : ∃ n, kr = i + 1 + n := ⟨kr - (i + 1), by omega⟩
  obtain ⟨tr, w⟩ := within_run τ n (i + 1) hin fun j a b => deep j (by omega) b
  have e := τ.step i (hin.le (by omega))
  obtain ⟨he, sp, hfr⟩ := Callee.callSite_step site e
  obtain ⟨b1, b2, b3⟩ := back_within nr w (Y := []) hfr rfl depth
  rw [he] at e
  have hb := (ok n tr _ _ e w ⟨b1, b2, b3⟩).1
  obtain ⟨e1, e2, -⟩ := Sh g hg
  rw [hsi] at hb
  exact back_call (X := P.X g) (abi := mabi) (row := row) (by rw [e1, e2]; exact hb) fr

/-- **`TgtPc` at the restart after a direct call of a compiled function** (`CallTgt.pc` at a `B_CALL_DIRECT`): the
call's op at `i`, reached over absorbed ops from the boundary `k` (`to_call`), and the run back at `kr`. -/
theorem tgtPc_callee (Sh : P.Shared) (nr : ∀ c, (P.tbl.row c).resumes ≠ .restart) {τ : Traj (edgeW P mabi) s0}
    {g : Nat} (hg : g < P.nfun) {k i kr : Nat} {pin : EntryPin} {ci : Usize} {y y' : WState}
    (hs : ci.val < (P.X g).segs.val.length) (ht : TgtPc (P.X g) (P.W g) pin ci (τ.st k) y) {a : SymStep}
    {c : Call (P.W g).mf (P.W g).sigs (P.W g).atoms} (S : StepTo (P.W g) ci (P.X g).segs.val[ci.val] y y' a c)
    (sf : SegFwd (P.X g).segs.val[ci.val])
    (thunk : ∀ f, mach_verify.segprod.THUNK_APPLY_MFA_PACKED = ok f → P.tbl.thunkOf f.val = some .applyMfaPacked)
    (spR : c.pB.ri.sp.val = (P.X g).arch.spReg) (ctxR : c.pB.ri.ctx.val = (P.X g).arch.ctxReg)
    {kind : opt_verify.seg.StepKind} {ws : alloc.vec.Vec opt_verify.seg.Write} (hr : c.r = .Ok (.Step kind ws))
    {f n : U32}
    (hop : c.op = .CallFunc f n) (hth : P.tbl.thunkOf f.val = none)
    (hsi : τ.st i = movePc (τ.st k) c.pos.val)
    (hlt : i + 1 ≤ kr) (hin : InLen τ.len kr) (depth : (τ.st kr).frames.length = (τ.st i).frames.length)
    (deep : ∀ j, i < j → j < kr → (τ.st i).frames.length < (τ.st j).frames.length) {row : MachEv.AbiRow}
    (ok : CalleeOk P.arch mabi P.prog P.tbl P.runtime row (τ.st i))
    (fr : c.sp.val ≠ 0 ∨ (P.X g).prog.saved (P.X g).arch (P.X g).func = []) :
    TgtPc (P.X g) (P.W g) pin ci (τ.st kr) y' := by
  obtain ⟨hf, _, _, _, hfn, I, -⟩ := id ht
  have last : LastOf c y.2.2.1.step.val := by
    refine lastOf_callee S I hr (.inr (.inr ⟨f, n, hop⟩)) fun f' n' t h htt e => ?_
    rw [hop] at h
    cases h
    subst e
    rw [thunk _ htt] at hth
    cases hth
  have hf0 : (τ.st k).func = g := hf.trans (Sh g hg).2.2.2.2.2
  have site : Callee.CallSite P.prog P.tbl (τ.st i) := by
    refine .inl ⟨f, n, ?_, hth⟩
    refine (call_opAt c ?_ (by rw [hsi]; rfl)).trans (by rw [hop])
    rw [(Sh g hg).2.1, (Sh g hg).2.2.2.2.2] at hfn
    rw [hsi]
    show P.prog.funcs[(τ.st k).func]? = _
    rw [hf0]
    exact hfn
  refine tgtPc_stepped ht hs S sf last spR ctxR hr (by rw [hop]; simp [EndOp]) (fun _ h => by rw [hop] at h; cases h)
    (fun _ h => by rw [hop] at h; cases h) (callee_back Sh nr hg hsi site hlt hin depth deep ok ?_)
  rw [hf]
  exact fr

/-- **`tgtPc_callee` at a call that returns** (`MTrace.Returns` / `WRun.Returns`): from the boundary `k` the run stays
at its depth, at no boundary, up to `kc` (the ops absorbed before the call), and is deeper until it is back at the
boundary `kr`. Then `kc` is the call's op: before it the depth is the caller's, and just after it is a boundary. -/
theorem tgtPc_returns (Sh : P.Shared) (nr : ∀ c, (P.tbl.row c).resumes ≠ .restart) {τ : Traj (edgeW P mabi) s0}
    (h0 : s0.frames = []) (hz : s0.m.pc = 0)
    (thunk : ∀ f, mach_verify.segprod.THUNK_APPLY_MFA_PACKED = ok f → P.tbl.thunkOf f.val = some .applyMfaPacked)
    {g : Nat} (T : TableOf P g) (CL : CutLabels P g) (hg : g < P.nfun) {k kc kr : Nat} (hkc : k ≤ kc)
    (hlt : kc + 1 < kr) (hin : InLen τ.len kr) (hB : B P τ.st kr) (R : BranchRun P τ.st k)
    (depth : (τ.st kr).frames.length = (τ.st k).frames.length)
    (before : ∀ j, k < j → j ≤ kc → ¬ B P τ.st j)
    (deep : ∀ j, kc < j → j < kr → (τ.st k).frames.length < (τ.st j).frames.length)
    {pin : EntryPin} {ci : Usize} {y y' : WState} (hs : ci.val < (P.X g).segs.val.length)
    (ht : TgtPc (P.X g) (P.W g) pin ci (τ.st k) y) {a : SymStep}
    {c : Call (P.W g).mf (P.W g).sigs (P.W g).atoms} (S : StepTo (P.W g) ci (P.X g).segs.val[ci.val] y y' a c)
    (sf : SegFwd (P.X g).segs.val[ci.val])
    (spR : c.pB.ri.sp.val = (P.X g).arch.spReg) (ctxR : c.pB.ri.ctx.val = (P.X g).arch.ctxReg)
    {kind : opt_verify.seg.StepKind} {ws : alloc.vec.Vec opt_verify.seg.Write} (hr : c.r = .Ok (.Step kind ws))
    {f n : U32}
    (hop : c.op = .CallFunc f n) (hth : P.tbl.thunkOf f.val = none) {row : MachEv.AbiRow}
    (ok : CalleeOk P.arch mabi P.prog P.tbl P.runtime row (τ.st kc))
    (fr : c.sp.val ≠ 0 ∨ (P.X g).prog.saved (P.X g).arch (P.X g).func = []) :
    TgtPc (P.X g) (P.W g) pin ci (τ.st kr) y' := by
  have hf : (τ.st k).func = g := ht.1.trans (Sh g hg).2.2.2.2.2
  obtain ⟨d, ab⟩ := absorb_of ht S.call (by rw [hr]; simp)
  have nl : ∀ l, c.op ≠ .Label l := fun l h => by rw [hop] at h; cases h
  obtain ⟨i, hki, hik, hsi, out, pass⟩ := to_call h0 hz thunk T CL (by omega) hin hB R hf ab nl
    (fun l h => by rw [hop] at h; cases h)
  have hdi : (τ.st i).frames.length = (τ.st k).frames.length := by rw [hsi]
  have hfi : (τ.st i).func = g := by rw [hsi]; exact hf
  have hpi : (τ.st i).m.pc = c.pos.val := by rw [hsi]; rfl
  have hopi : P.prog.opAt (τ.st i).func (τ.st i).m.pc = some (.CallFunc f n) :=
    (call_opAt c (by rw [hfi]; exact T.code) hpi).trans (by rw [hop])
  have hB1 : B P τ.st (i + 1) := by
    refine b_after hg hs (List.getElem?_eq_some_iff.mp S.at_).1 S.call R hki hfi hpi nl out pass ?_ ?_
    · rintro sb ⟨cd, l, h, -⟩
      cases hopi.symm.trans h
    · rintro ⟨h, -⟩
      simp [MachEv.AbiTable.calleeAt, hopi, hth] at h
  obtain rfl : i = kc := by
    rcases Nat.lt_trichotomy i kc with h | h | h
    · exact absurd hB1 (before _ (by omega) h)
    · exact h
    · have := deep i h hik
      omega
  exact tgtPc_callee Sh nr hg hs ht S sf thunk spR ctxR hr hop hth hsi (by omega) hin (depth.trans hdi.symm)
    (fun j a b => by rw [hdi]; exact deep j a b) ok fr

end BeamcProofs.RouteB.Checker.OpenTgtOf
