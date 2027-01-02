import BeamcProofs.CertCheck.ArithFrom
import BeamcProofs.CertCheck.CallRet
import BeamcProofs.CertCheck.CallStops
import BeamcProofs.CertCheck.NoFresh
import BeamcProofs.RouteB.Checker.EmptyCall
import BeamcProofs.RouteB.Checker.OpenTgtOf
import BeamcProofs.RouteB.Checker.TailArm

/-!
# What a caller resumes with (`ResumeOk`; CUT-P-CALLEE, WHOLE-STACK; LV)

At a call of a compiled function the caller's `Kont` promises its `resume` contract for the return: `resume_ok`,
from the invariant at the call and no fact of the callee.

* `call_onlyR`: the call's segment step gives a value to the return register alone;
* `same_step`: every accepted run of the step is at the same producer call;
* `noArithAt_of`: they stop at no arithmetic barrier, when that call is no arithmetic one (`NotArith`);
* `resume_ok`: `ResumeOk` at the continuation the source pushed (`callCont`).

`ResumeOk` speaks of any return, a callee that raised included. `term`: a compiled callee has one result, a term, so
`RetRepr` always speaks of the returned word, a call without a destination included. `tgt` is the target's half there
(`CallRuns.tgt`: BAR-TGT), under `TgtBack` and what `ResumeOk` says of the returned word (`RetRepr`: the walk's result
register holds the returned value; a callee that raised hands back the non-value, which is no term). Other named
premises: `homes` (the words at the callee-saved registers' homes are the entry words at the call: `csr_homes_ok`,
CSR-HOMES-HELD), `one` (the producer's signature table has at most one result: `sigr`), `rets0` (the ABI table).
-/

namespace BeamcProofs.RouteB.Checker.CallResume

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.CertCheck
open BeamcProofs.CertCheck.BarRetReg (OnlyRets)
open BeamcProofs.CertCheck.BarStepOnce (SegFwd)
open BeamcProofs.CertCheck.CallMove
open BeamcProofs.CertCheck.CallRet
open BeamcProofs.CertCheck.CallVals (callCont packed_ne)
open BeamcProofs.CertCheck.CutChecked
open BeamcProofs.CertCheck.CutShape (choiceAt run_prefix_det)
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.RetWord (pwOf)
open BeamcProofs.CertCheck.SegprodTrace
open BeamcProofs.CertCheck.Walk (Facts Grow)
open BeamcProofs.RouteB.Checker.AbsorbedOf
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.EmptyCall
open BeamcProofs.RouteB.Checker.OpenTgtOf
open BeamcProofs.RouteB.Checker.RetSiteOf (hands_barrier)
open BeamcProofs.RouteB.Checker.Walk (WState Iter)
open BeamcProofs.RouteB.Checker.WalkPos (FnFacts)
open BeamcProofs.Opt.Extracted.CoreToFullSsa (slot blockPc)
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.SsaSym (TyIs)
open BeamcProofs.SsaSym.W (Reads)
open BeamcProofs.SsaSym.Ext (ResVia Quiet AtBarrier ProcKeep)
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim

/-! ## The call's one return register -/

/-- **`ret_regs`' registers** are among the first `n` return registers. -/
theorem retRegs_mem {p : mach_verify.segprod.Prod} {n : U32} {out : alloc.vec.Vec U32}
    (h : mach_verify.segprod.ret_regs p n = ok (.Ok out)) :
    ∀ r ∈ out.val, ∃ (j : Nat) (hj : j < p.ri.rets.val.length), j < n.val ∧ r.val = p.ri.rets.val[j].val := by
  unfold mach_verify.segprod.ret_regs at h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  dsimp only at h
  split at h
  · cases Result.ok_injective h
  obtain ⟨y, hy, h⟩ := (bind_eq_ok _ _ _).mp h
  cases Result.ok_injective h
  unfold mach_verify.segprod.ret_regs_loop at hy
  have hn : (UScalar.cast .Usize n : Usize).val = n.val :=
    UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
  refine BeamcProofs.Opt.Escape.loop_success
    (fun (x : alloc.vec.Vec U32 × Usize) => mach_verify.segprod.ret_regs_loop.body p.ri.rets n x.1 x.2)
    (fun x => ∀ r ∈ x.1.val, ∃ (j : Nat) (hj : j < p.ri.rets.val.length), j < n.val ∧ r.val = p.ri.rets.val[j].val)
    (fun y => ∀ r ∈ y.val, ∃ (j : Nat) (hj : j < p.ri.rets.val.length), j < n.val ∧ r.val = p.ri.rets.val[j].val)
    ?_ ?_ (alloc.vec.Vec.new U32, 0#usize) out (fun r hr => by simp at hr) hy
  · rintro ⟨u, k⟩ y' ih hb
    unfold mach_verify.segprod.ret_regs_loop.body at hb
    obtain ⟨n1, hn1, hb⟩ := (bind_eq_ok _ _ _).mp hb
    simp only [lift] at hn1
    obtain rfl := Result.ok_injective hn1
    split at hb
    · next hk =>
      obtain ⟨x, hx, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨x1, hx1, hb⟩ := (bind_eq_ok _ _ _).mp hb
      simp only [lift] at hx1
      obtain rfl := Result.ok_injective hx1
      obtain ⟨o1, ho, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨k1, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
      have e := Result.ok_injective hb
      simp only [ControlFlow.cont.injEq] at e
      subst e
      obtain ⟨hlt, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hx
      intro r hr
      rw [BeamcProofs.Ssa.push_ok _ _ _ ho] at hr
      rcases List.mem_append.mp hr with hr | hr
      · exact ih r hr
      · rw [List.mem_singleton.mp hr]
        refine ⟨k.val, hlt, ?_, UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)⟩
        have : k.val < (UScalar.cast .Usize n : Usize).val := hk
        omega
    · cases Result.ok_injective hb
  · rintro ⟨u, k⟩ y' ih hb
    unfold mach_verify.segprod.ret_regs_loop.body at hb
    obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
    split at hb
    · obtain ⟨x, hx, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨o1, ho, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨k1, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
      cases Result.ok_injective hb
    · have e := Result.ok_injective hb
      simp only [ControlFlow.done.injEq] at e
      subst e
      exact ih

/-- **The segment step of a call of a compiled function gives a value to the return register alone.** -/
theorem call_onlyR {W : SegCalls} {ci : Usize} {steps : List opt_verify.seg.SymStep} {rr : Nat}
    (I : Inv W.mf W.sigs W.atoms W.p0 steps W.arF (W.C ci)) (ne : NoErr (W.C ci)) {j : Nat}
    {cl : Call W.mf W.sigs W.atoms} (hc : W.C ci j = some cl) {f n : U32} (hop : cl.op = .CallFunc f n)
    (direct : f.val < 4294967040) (one : ∀ np nr, W.sigs.val[f.val]? = some (np, nr) → nr.val ≤ 1)
    (rets0 : ∃ r, cl.pB.ri.rets.val[0]? = some r ∧ r.val = rr) :
    ∃ cret : U32, cret.val = rr ∧ ∀ stp, steps[j]? = some stp → OnlyRets [cret] stp.writes.val := by
  obtain ⟨r0, hr0, hv0⟩ := rets0
  refine ⟨UScalar.cast .U32 r0, (UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)).trans hv0,
    fun a ha => ?_⟩
  obtain ⟨hp, op0, imm0, xs, roots, ws, hr⟩ := hands_barrier hc ne (.inr ⟨f, n, hop, packed_ne direct⟩)
  have e := cl.eq
  rw [hop, hr] at e
  obtain ⟨-, -, np, nr, hsig, args0, ar1, -, rets, hrets, ws0, ar2, roots0, imm1, hcc, -, -, ho⟩ :=
    BeamcProofs.RouteB.E2.one_op_callFunc direct e
  simp only [mach_verify.segprod.Op.Step.injEq] at ho
  obtain ⟨-, rfl⟩ := ho
  obtain ⟨c1, hc1, o, -⟩ := I.get _ a ha
  rw [hc] at hc1
  cases hc1
  cases o with
  | inCall lo hb _ _ =>
    have := (List.getElem?_eq_some_iff.mp hb).1
    rw [hp] at this
    exact absurd lo (by omega)
  | stepped hr' _ same pre =>
    rw [hr] at hr'
    cases hr'
    have hw : ws = a.writes := same.2.1
    rw [← hw]
    intro w hm hn
    obtain ⟨r, hm', hl⟩ := BeamcProofs.CertCheck.BarRetReg.callClobbers_onlyRets hcc w hm hn
    rw [BeamcProofs.Ssa.deref_val] at hm'
    refine ⟨r, List.mem_singleton.mpr ?_, hl⟩
    obtain ⟨k, hk, hkn, hrv⟩ := retRegs_mem hrets r hm'
    obtain rfl : k = 0 := by have := one np nr hsig; omega
    rw [List.getElem?_eq_getElem hk] at hr0
    cases hr0
    exact UScalar.eq_of_val_eq (hrv.trans (UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)).symm)

/-- **The segment step of a call of a compiled function has barrier opcode `B_CALL_DIRECT` (`≠ B_PRIM`).** -/
theorem call_op_ne_prim {W : SegCalls} {ci : Usize} {steps : List opt_verify.seg.SymStep}
    (I : Inv W.mf W.sigs W.atoms W.p0 steps W.arF (W.C ci)) (ne : NoErr (W.C ci)) {j : Nat}
    {cl : Call W.mf W.sigs W.atoms} (hc : W.C ci j = some cl) {f n : U32} (hop : cl.op = .CallFunc f n)
    (direct : f.val < 4294967040) {stp : opt_verify.seg.SymStep} (ha : steps[j]? = some stp) :
    ∃ imm' args' ro', stp.kind = .Barrier mach_verify.segprod.B_CALL_DIRECT imm' args' ro' := by
  obtain ⟨hp, op0, imm0, xs, roots, ws, hr⟩ := hands_barrier hc ne (.inr ⟨f, n, hop, packed_ne direct⟩)
  have e := cl.eq
  rw [hop, hr] at e
  obtain ⟨-, -, np, nr, hsig, args0, ar1, -, rets, hrets, ws0, ar2, roots0, imm1, hcc, -, -, ho⟩ :=
    BeamcProofs.RouteB.E2.one_op_callFunc direct e
  simp only [mach_verify.segprod.Op.Step.injEq] at ho
  obtain ⟨hkind, -⟩ := ho
  have hop_eq : op0 = mach_verify.segprod.B_CALL_DIRECT := by
    injection hkind
  subst hop_eq
  obtain ⟨c1, hc1, o, -⟩ := I.get _ stp ha
  rw [hc] at hc1
  cases hc1
  cases o with
  | inCall lo hb _ _ =>
    have := (List.getElem?_eq_some_iff.mp hb).1
    rw [hp] at this
    exact absurd lo (by omega)
  | stepped hr' _ same _ =>
    rw [hr] at hr'
    cases hr'
    have hs := same.1
    cases hk : stp.kind <;> simp [skel, fresh, hk] at hs
    obtain ⟨rfl, -⟩ := hs
    exact ⟨_, _, _, rfl⟩

/-! ## The accepted runs at the call -/

section Runs
variable {World : Type} {X : CutCtx World} {c : Nat} {π' : Nat → Nat} {i : Nat}

/-- **Two accepted runs of one step stand at the same segment step.** -/
theorem same_step {pi ci pi0 ci0 : Usize} {ar0 ar1 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 w1 : U64}
    {tr tr0 : List (Nat × Nat)} (h : RunAt X c π' i pi ci ar0 w0 tr) (h0 : RunAt X c π' i pi0 ci0 ar1 w1 tr0)
    {n ch n0 ch0 : Nat} (hn : tr[i]? = some (n, ch)) (hn0 : tr0[i]? = some (n0, ch0)) : ci = ci0 ∧ n = n0 := by
  obtain ⟨hc, -, ⟨_, hs, r⟩, hl, hch⟩ := h
  obtain ⟨hc0, -, ⟨_, hs0, r0⟩, hl0, hch0⟩ := h0
  obtain rfl : ci = ci0 := UScalar.eq_of_val_eq (hc.trans hc0.symm)
  refine ⟨rfl, ?_⟩
  have e := (run_prefix_det r r0 (i := i) (by omega) (by omega)
    (fun j hj => (hch j (by omega)).trans (hch0 j (by omega)).symm)).1
  rw [List.getElem?_eq_getElem (by omega)] at hn hn0
  rw [Option.some.inj hn, Option.some.inj hn0] at e
  exact congrArg Prod.fst e

/-- **The arena an event leaves is well formed**, before the path's last step. -/
theorem facts_next {pi ci : Usize} {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : U64} {tr : List (Nat × Nat)}
    (hr : RunAt X c π' i pi ci ar0 w0 tr) (hpc : pi.val < X.cert.cut.paths.val.length)
    (hsg : ci.val < X.segs.val.length) {y : WState} {psT ps' : certcheck_mach.path_check.P} {lits : certcheck_word.Lits}
    {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena} {st st2 : certcheck_mach.MState} {cur cur2 : certcheck_mach.Cursor}
    {ev : certcheck_mach.Ev} (ht : TgtAt X pi ci ar0 w0 i y psT lits)
    (hi : Iter X.segs.val[ci.val] (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y (ar, st, cur, ev, false))
    (hte : certcheck_mach.path_check.tgt_event ar X.segs.val[ci.val] st psT cur ev =
      ok ((opt_verify.VALID, none), ar2, st2, ps', cur2)) : Facts y.1 ∧ BeamcProofs.CertCheck.Walk.ValUniq y.1 ∧
      Facts ar2 := by
  obtain ⟨y0, p0, l0, ht0, hr0, fa0, vu0⟩ := BeamcProofs.RouteB.Checker.WalkPos.tgtAt_facts hr.2.1 hr.2.2.1 i
    (by have := hr.2.2.2.1; omega)
  obtain ⟨y', ps1, lits1, ht', hr', fa', -⟩ := BeamcProofs.RouteB.Checker.WalkPos.tgtAt_facts hr.2.1 hr.2.2.1 (i + 1)
    hr.2.2.2.1
  obtain ⟨x0, ps0, h0, w, w'⟩ := BeamcProofs.CertCheck.RetWord.tgtAt_same hpc hsg ht ht'
  obtain ⟨rfl, -⟩ := BeamcProofs.CertCheck.RetWord.walkRun_det h0 (i + 1) _ _ _ _ ((w.iter hi).event hte) w' rfl hr'
  obtain ⟨x1, ps1, h1, z, z'⟩ := BeamcProofs.CertCheck.RetWord.tgtAt_same hpc hsg ht ht0
  obtain ⟨rfl, -⟩ := BeamcProofs.CertCheck.RetWord.walkRun_det h1 i _ _ _ _ z z'
    (BeamcProofs.RouteB.Checker.Walk.iter_running hi) hr0
  exact ⟨fa0, vu0, fa'⟩

/-- **The target's half of `CallRuns`**, at every accepted run of the call's step, the machine back at `σt'`. -/
def TgtRuns (X : CutCtx World) (entryCsr entryCsr' : Nat → BitVec 64) (pin : EntryPin) (c : Nat)
    (cm : Usize → BeamcProofs.CertCheck.PendPin.PathCm) (ma : Usize → BeamcProofs.CertCheck.PendPin.PathMa)
    (pw : Usize → BeamcProofs.CertCheck.PendPin.PathRets) (W : SegCalls) (π' : Nat → Nat) (i : Nat)
    (σs : State World) (σt σt' : MachEv.State World) : Prop :=
  ∀ pi ci ar0 w0 tr, RunAt X c π' i pi ci ar0 w0 tr →
    ∀ (hpc : pi.val < X.cert.cut.paths.val.length) (hs : ci.val < X.segs.val.length) y psT lits ar st cur
      step op imm args ps' ar2 st2 cur2, TgtAt X pi ci ar0 w0 i y psT lits →
    InvBody X entryCsr pin c cm ma pw W σs σt pi ci ar0 w0 y psT →
    Iter X.segs.val[ci.val] (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y
      (ar, st, cur, .Barrier step op imm args, false) →
    certcheck_mach.path_check.tgt_event ar X.segs.val[ci.val] st psT cur (.Barrier step op imm args) =
      ok ((opt_verify.VALID, none), ar2, st2, ps', cur2) → Facts ar2 →
    CallTgt X entryCsr entryCsr' pin c cm ma pw W σs σt σt' pi ci ar0 w0 X.segs.val[ci.val] y psT ps' ar st cur step
      ar2 st2 cur2 ∧
    ∃ RR H, pw pi = pwOf X RR H ci pi ∧ H (i + 1) = MachEv.heapView X.arch X.prog σt' ∧
      RR ar0 w0 (i + 1) = Reads.ofState (seen X W ci σt' (restart ar2 st2 cur2)).m

/-- **The last step of a call that hands its barrier back** is the barrier's. -/
theorem lastOf_back {W : SegCalls} {ci : Usize} {s : opt_verify.seg.Segment} {y y' : WState} {a : SymStep}
    {cl : Call W.mf W.sigs W.atoms} (S : StepTo W ci s y y' a cl)
    (I : Inv W.mf W.sigs W.atoms W.p0 s.steps.val W.arF (W.C ci)) {kind : opt_verify.seg.StepKind}
    {ws : alloc.vec.Vec opt_verify.seg.Write} (hr : cl.r = .Ok (.Step kind ws)) (hop : RetSiteOf.CallOp cl.op) :
    LastOf cl y.2.2.1.step.val := by
  refine lastOf_callee S I hr ?_ fun f n t h ht e => ?_
  · rcases hop with ⟨sym, k, h, -⟩ | ⟨f, n, h, -⟩
    · exact .inl ⟨sym, k, h⟩
    · exact .inr (.inr ⟨f, n, h⟩)
  · rcases hop with ⟨_, _, h', -⟩ | ⟨_, _, h', np⟩ <;> rw [h'] at h <;> cases h
    subst e
    exact np ht

/-- **After a call that hands its barrier back the walk reads the machine itself** (a tail resolver alone is read
otherwise). -/
theorem seen_back {W : SegCalls} {pin : EntryPin} {ci : Usize} (hs : ci.val < X.segs.val.length)
    (I : Inv W.mf W.sigs W.atoms W.p0 X.segs.val[ci.val].steps.val W.arF (W.C ci)) (ne : NoErr (W.C ci))
    (sf : SegFwd X.segs.val[ci.val]) {y : WState} {arms : Slice U32} {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st st2 : certcheck_mach.MState} {cur cur2 : certcheck_mach.Cursor} {psT ps' : certcheck_mach.path_check.P}
    {step op imm args} (hi : Iter X.segs.val[ci.val] arms y (ar, st, cur, .Barrier step op imm args, false))
    (hte : certcheck_mach.path_check.tgt_event ar X.segs.val[ci.val] st psT cur (.Barrier step op imm args) =
      ok ((opt_verify.VALID, none), ar2, st2, ps', cur2)) {cl : Call W.mf W.sigs W.atoms}
    (hc : W.C ci y.2.2.1.step.val = some cl) (hop : RetSiteOf.CallOp cl.op)
    {σt' : MachEv.State World} (pc : TgtPc X W pin ci σt' (restart ar2 st2 cur2)) :
    seen X W ci σt' (restart ar2 st2 cur2) = σt' := by
  obtain ⟨-, _, c2, _, -, -, hc2, -⟩ := pc
  obtain ⟨a, S⟩ := stepTo_of hi hte (.inl ⟨_, _, _, _, rfl⟩) (I.lt hc2) hc
  obtain ⟨-, op0, imm0, xs, roots, ws, hr⟩ := hands_barrier hc ne hop
  have last := lastOf_back S I hr hop
  obtain ⟨c', hc', -, -, first⟩ := S.follows sf I last
  unfold seen
  rw [if_neg]
  rintro ⟨c3, hc3, -, past⟩
  rw [hc'] at hc3
  cases hc3
  omega

/-- `seen_back` at a `CallFunc`. -/
theorem seen_func {W : SegCalls} {pin : EntryPin} {ci : Usize} (hs : ci.val < X.segs.val.length)
    (I : Inv W.mf W.sigs W.atoms W.p0 X.segs.val[ci.val].steps.val W.arF (W.C ci)) (ne : NoErr (W.C ci))
    (sf : SegFwd X.segs.val[ci.val]) {y : WState} {arms : Slice U32} {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st st2 : certcheck_mach.MState} {cur cur2 : certcheck_mach.Cursor} {psT ps' : certcheck_mach.path_check.P}
    {step op imm args} (hi : Iter X.segs.val[ci.val] arms y (ar, st, cur, .Barrier step op imm args, false))
    (hte : certcheck_mach.path_check.tgt_event ar X.segs.val[ci.val] st psT cur (.Barrier step op imm args) =
      ok ((opt_verify.VALID, none), ar2, st2, ps', cur2)) {cl : Call W.mf W.sigs W.atoms}
    (hc : W.C ci y.2.2.1.step.val = some cl) {f n : U32} (hop : cl.op = .CallFunc f n)
    (np : mach_verify.segprod.THUNK_APPLY_MFA_PACKED ≠ ok f)
    {σt' : MachEv.State World} (pc : TgtPc X W pin ci σt' (restart ar2 st2 cur2)) :
    seen X W ci σt' (restart ar2 st2 cur2) = σt' :=
  seen_back hs I ne sf hi hte hc (.inr ⟨f, n, hop, np⟩) pc

/-- `seen_func` at a call of a compiled function. -/
theorem seen_call {W : SegCalls} {pin : EntryPin} {ci : Usize} (hs : ci.val < X.segs.val.length)
    (I : Inv W.mf W.sigs W.atoms W.p0 X.segs.val[ci.val].steps.val W.arF (W.C ci)) (ne : NoErr (W.C ci))
    (sf : SegFwd X.segs.val[ci.val]) {y : WState} {arms : Slice U32} {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st st2 : certcheck_mach.MState} {cur cur2 : certcheck_mach.Cursor} {psT ps' : certcheck_mach.path_check.P}
    {step op imm args} (hi : Iter X.segs.val[ci.val] arms y (ar, st, cur, .Barrier step op imm args, false))
    (hte : certcheck_mach.path_check.tgt_event ar X.segs.val[ci.val] st psT cur (.Barrier step op imm args) =
      ok ((opt_verify.VALID, none), ar2, st2, ps', cur2)) {cl : Call W.mf W.sigs W.atoms}
    (hc : W.C ci y.2.2.1.step.val = some cl) {f n : U32} (hop : cl.op = .CallFunc f n)
    (direct : f.val < 4294967040)
    {σt' : MachEv.State World} (pc : TgtPc X W pin ci σt' (restart ar2 st2 cur2)) :
    seen X W ci σt' (restart ar2 st2 cur2) = σt' :=
  seen_func hs I ne sf hi hte hc hop (packed_ne direct) pc

end Runs

/-! ## The resume -/

variable {World : Type} {P : WProg World} {mabi : MachEv.Abi} {R : WRun P mabi}

/-- **The producer's call is not the runtime's addition or subtraction.** -/
def NotArith {mf : BeamcCore.Mach.mach.PhysMachFunction} {sigs : Slice (U32 × U32)} {atoms : Slice String}
    (cl : Call mf sigs atoms) : Prop :=
  ∀ s n, cl.op = .CallRt s n → s ≠ .BifAdd ∧ s ≠ .BifSub ∧ s ≠ .BifMul

theorem notArith_func {mf : BeamcCore.Mach.mach.PhysMachFunction} {sigs : Slice (U32 × U32)} {atoms : Slice String}
    {cl : Call mf sigs atoms} {f n : U32} (h : cl.op = .CallFunc f n) : NotArith cl := by
  intro s n' h'
  rw [h] at h'
  cases h'

/-- **The producer's call is not an `IsFunctionArity` primitive (`CallRt Prim` with descriptor code `2`).** -/
def NotFunArity {mf : BeamcCore.Mach.mach.PhysMachFunction} {sigs : Slice (U32 × U32)} {atoms : Slice String}
    (cl : Call mf sigs atoms) : Prop :=
  ∀ n0 r1 key, cl.op = .CallRt .Prim n0 → cl.pB.ri.args.val[1]? = some r1 →
    mach_verify.segprod.prim_desc_before mf cl.pos r1 = ok (some (2#u32, key)) → False

theorem notFunArity_func {mf : BeamcCore.Mach.mach.PhysMachFunction} {sigs : Slice (U32 × U32)} {atoms : Slice String}
    {cl : Call mf sigs atoms} {f n : U32} (h : cl.op = .CallFunc f n) : NotFunArity cl := by
  intro n0 _ _ h' _ _
  rw [h] at h'
  cases h'

theorem notFunArity_of_ne_prim {mf : BeamcCore.Mach.mach.PhysMachFunction} {sigs : Slice (U32 × U32)} {atoms : Slice String}
    {cl : Call mf sigs atoms} {s : beamc_core.mach.RtSym} {n : U32}
    (h : cl.op = .CallRt s n) (hs : s ≠ .Prim) : NotFunArity cl := by
  intro n0 _ _ h' _ _
  rw [h] at h'
  cases h'
  exact hs rfl

/-- **The producer's call is not a `NifStart` primitive (`CallRt Prim` with descriptor code `49`).** -/
def NotNifStart {mf : BeamcCore.Mach.mach.PhysMachFunction} {sigs : Slice (U32 × U32)} {atoms : Slice String}
    (cl : Call mf sigs atoms) : Prop :=
  ∀ n0 r1 key, cl.op = .CallRt .Prim n0 → cl.pB.ri.args.val[1]? = some r1 →
    mach_verify.segprod.prim_desc_before mf cl.pos r1 = ok (some (49#u32, key)) → False

theorem notNifStart_func {mf : BeamcCore.Mach.mach.PhysMachFunction} {sigs : Slice (U32 × U32)} {atoms : Slice String}
    {cl : Call mf sigs atoms} {f n : U32} (h : cl.op = .CallFunc f n) : NotNifStart cl := by
  intro n0 _ _ h' _ _
  rw [h] at h'
  cases h'

theorem notNifStart_of_ne_prim {mf : BeamcCore.Mach.mach.PhysMachFunction} {sigs : Slice (U32 × U32)} {atoms : Slice String}
    {cl : Call mf sigs atoms} {s : beamc_core.mach.RtSym} {n : U32}
    (h : cl.op = .CallRt s n) (hs : s ≠ .Prim) : NotNifStart cl := by
  intro n0 _ _ h' _ _
  rw [h] at h'
  cases h'
  exact hs rfl

set_option maxHeartbeats 2000000 in
/-- **Only `Prim` has barrier `B_PRIM` (`7`) in `RT_ENTRIES`.** -/
private theorem row_prim {nt : BeamcCore.Mach.abi_names.native_thunk.NativeThunk}
    {r : BeamcCore.Verify.mach_verify.linear.table.RtEntry} (h : mach_verify.linear.table.rt_row nt = ok (some r))
    (hr : r.barrier = certcheck_mach.path_check.B_PRIM) : nt = .Prim := by
  obtain ⟨a, ha, hmem, hkey⟩ := BeamcProofs.RouteB.E2.rt_row_sound h
  unfold mach_verify.linear.table.RT_ENTRIES at ha
  simp [BeamcProofs.RouteB.E2.ctx_exc, BeamcProofs.RouteB.E2.ctx_stack_limit, BeamcProofs.RouteB.E2.ctx_saved_sp,
    lift] at ha
  subst ha
  simp [Std.Array.make] at hmem
  unfold certcheck_mach.path_check.B_PRIM at hr
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl <;> first
    | exact hkey.symm
    | (exfalso
       simp only [mach_verify.linear.table.BAR_MAKE_FUN, mach_verify.linear.table.BAR_CALL_FUN,
         mach_verify.linear.table.BAR_PRIM, mach_verify.linear.table.BAR_CALL_APPLY,
         mach_verify.linear.table.BAR_ADD, mach_verify.linear.table.BAR_SUB,
         mach_verify.linear.table.BAR_MUL] at hr
       exact absurd hr (by decide))

set_option maxHeartbeats 2000000 in
/-- **Only `Prim` has `r.result = .PrimDispatch` in `RT_ENTRIES`.** -/
private theorem row_prim_dispatch {nt : BeamcCore.Mach.abi_names.native_thunk.NativeThunk}
    {r : BeamcCore.Verify.mach_verify.linear.table.RtEntry} (h : mach_verify.linear.table.rt_row nt = ok (some r))
    (hr : r.result = .PrimDispatch) : nt = .Prim := by
  obtain ⟨a, ha, hmem, hkey⟩ := BeamcProofs.RouteB.E2.rt_row_sound h
  unfold mach_verify.linear.table.RT_ENTRIES at ha
  simp [BeamcProofs.RouteB.E2.ctx_exc, BeamcProofs.RouteB.E2.ctx_stack_limit, BeamcProofs.RouteB.E2.ctx_saved_sp,
    lift] at ha
  subst ha
  simp [Std.Array.make] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl <;> first | exact hkey.symm | cases hr

/-- **No accepted step of a `TableOf` producer stops at an `IsFunctionArity` barrier** when its call satisfies
`NotFunArity`. -/
private theorem notFunArity_from {W : SegCalls} {ci : Usize} {steps : List SymStep}
    (I : BeamcProofs.CertCheck.SegprodTrace.Inv W.mf W.sigs W.atoms W.p0 steps W.arF (W.C ci))
    {j : Nat} {a : SymStep} (ha : steps[j]? = some a)
    {b : U32} {imm : alloc.vec.Vec U64} {args : alloc.vec.Vec U32} {roots : alloc.vec.Vec opt_verify.seg.Loc}
    (hk : a.kind = .Barrier b imm args roots)
    (nc : ∀ c : Call W.mf W.sigs W.atoms, W.C ci j = some c → ∀ cond l, c.op ≠ .Jcc cond l)
    (nfa : ∀ c : Call W.mf W.sigs W.atoms, W.C ci j = some c → NotFunArity c) :
    ¬ BeamcProofs.CertCheck.CutWalk.IsFunArity b imm := by
  rintro ⟨hb, h0, h2⟩
  obtain ⟨c, hc, o, -⟩ := I.get j a ha
  have ops := BeamcProofs.CertCheck.SegprodTrace.bar_from I ha hk hc (nc c hc)
  have e := c.eq
  have neB : BeamcProofs.CertCheck.SegprodTrace.New BeamcProofs.CertCheck.SegprodTrace.BifOnly c.pB c.pA := by
    rcases ops with ⟨f, n, h⟩ | ⟨s, n, h⟩ <;> rw [h] at e
    · exact BeamcProofs.CertCheck.SegprodTrace.opBifOnly_CallFunc e
    · exact BeamcProofs.CertCheck.SegprodTrace.opBifOnly_CallRt e
  cases o with
  | @stepped kind ws hr hj same pre =>
    have s : BeamcProofs.CertCheck.SegprodTrace.skel kind = BeamcProofs.CertCheck.SegprodTrace.skel a.kind := same.1
    rw [hk] at s
    have h1 : kind = .Barrier b imm args roots :=
      BeamcProofs.CertCheck.SegprodTrace.kind_of_skel s.symm fun _ _ _ h => by cases h
    subst h1
    rw [hr] at e
    rcases ops with ⟨f, n, h⟩ | ⟨sym, n, h⟩ <;> rw [h] at e
    · rcases BeamcProofs.CertCheck.SegprodTrace.step_func_bar e with rfl | rfl | rfl
      · exact absurd hb (by unfold certcheck_mach.path_check.B_PRIM mach_verify.segprod.B_CALL_DIRECT; decide)
      · exact absurd hb (by unfold certcheck_mach.path_check.B_PRIM mach_verify.segprod.B_CALL_BIF; decide)
      · exact absurd hb (by unfold certcheck_mach.path_check.B_PRIM mach_verify.segprod.B_CALL_APPLY; decide)
    · by_cases hrm : BeamcProofs.CertCheck.SegprodBifCmp.RowSym' sym
      · have hrc := BeamcProofs.CertCheck.SegprodBifCmp.one_op_callRt_row' hrm e
        obtain ⟨nt, r, hnt, hrow, -, -, -, -, hres⟩ := BeamcProofs.RouteB.E2.rt_row_call_ok hrc
        have hntP : nt = .Prim := by
          rcases hres with ⟨_, _, -, -, ⟨-, -, -, _, _, -, -, -, _, _, -, _, _, _, _, -, -, -, ho⟩ |
            ⟨hpd, -, _, _, _, _, _, _, _, _, -, -, hp, -, -, -, -, -, hq⟩⟩ | ⟨-, -, ha'⟩
          · exact row_prim hrow ((BeamcProofs.CertCheck.SegprodBifCmp.bar_op_eq ho) ▸ hb)
          · exact row_prim_dispatch hrow hpd
          · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, -, -, -, -, -, -, -, ho⟩ :=
              BeamcProofs.RouteB.E2.arith_call_ok ha'
            exact row_prim hrow ((BeamcProofs.CertCheck.SegprodBifCmp.bar_op_eq ho) ▸ hb)
        have hsymP : sym = .Prim := by
          unfold abi_names.native_thunk.NativeThunk.from_rt at hnt
          cases sym <;> simp only [Result.ok.injEq] at hnt <;> subst hnt <;> cases hntP <;> rfl
        subst hsymP
        rcases hres with ⟨_, _, -, -, ⟨hfr, -⟩ |
          ⟨-, -, r1, code, key, prow, _, _, _, _, hr1, hdesc, hprow, -, -, -, -, -, hq⟩⟩ | ⟨harith, -, ha'⟩
        · exfalso
          have := BeamcProofs.RouteB.E2.rt_row_sound hrow
          obtain ⟨a0, ha0, hmem0, hkey0⟩ := this
          unfold mach_verify.linear.table.RT_ENTRIES at ha0
          simp [BeamcProofs.RouteB.E2.ctx_exc, BeamcProofs.RouteB.E2.ctx_stack_limit,
            BeamcProofs.RouteB.E2.ctx_saved_sp, lift] at ha0
          subst ha0
          simp [Std.Array.make] at hmem0
          rcases hmem0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
            rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact absurd hkey0 (by decide) | (simp_all; try decide)
        · obtain ⟨args', roots', ws', ho'⟩ := BeamcProofs.RouteB.E2.prim_row_call_bar hprow hq
          obtain ⟨-, -, hcode_cases⟩ := BeamcProofs.SsaSym.Ext.prim_row_ok hprow prow rfl
          obtain ⟨_, _, pd, -, -, -, hpk, -⟩ := BeamcProofs.RouteB.E2.prim_desc_before_sound hdesc
          have hkey_head : key.val[0]? = some (UScalar.cast .U64 code) := by
            unfold encode.prim_key at hpk
            obtain ⟨⟨cc, payload⟩, -, hpk⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hpk
            try dsimp only at hpk
            obtain ⟨i0, hi0, hpk⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hpk
            obtain ⟨k0, hk0, hpk⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hpk
            obtain ⟨k1, hk1, hpk⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hpk
            have ee := Prod.mk.inj (Result.ok_injective hpk)
            rw [← ee.1, ← ee.2, Result.ok_injective hi0]
            unfold encode.prim_key_loop at hk1
            refine BeamcProofs.Opt.Escape.loop_success _
              (fun x : alloc.vec.Vec U64 × Usize => x.1.val[0]? = some i0)
              (fun y : alloc.vec.Vec U64 => y.val[0]? = some i0) ?_ ?_ (k0, 0#usize) k1 ?_ hk1
            · rintro ⟨kk, qq⟩ x' inv step
              dsimp only at inv step
              unfold encode.prim_key_loop.body at step
              dsimp only at step
              split at step
              · obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
                obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
                obtain ⟨k2, hk2, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
                obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
                have e := ControlFlow.cont.inj (Result.ok_injective step)
                subst e
                show k2.val[0]? = some i0
                rw [BeamcProofs.CertCheck.SubstMemo.vec_push_ok hk2,
                  List.getElem?_append_left (List.getElem?_eq_some_iff.mp inv).1]
                exact inv
              · cases Result.ok_injective step
            · rintro ⟨kk, qq⟩ y inv step
              dsimp only at inv step
              unfold encode.prim_key_loop.body at step
              dsimp only at step
              split at step
              · obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
                obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
                obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
                obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
                cases Result.ok_injective step
              · have e := ControlFlow.done.inj (Result.ok_injective step)
                subst e
                exact inv
            · show k0.val[0]? = some i0
              rw [BeamcProofs.CertCheck.SubstMemo.vec_push_ok hk0]
              simp
          have hbar_eq : imm = key := by
            have := ho'
            cases this
            rfl
          subst hbar_eq
          rw [List.getElem?_eq_getElem h0] at hkey_head
          have e0 := Option.some.inj hkey_head
          rw [e0] at h2
          rcases hcode_cases with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
          · exact nfa c hc n r1 imm h hr1 hdesc
          all_goals exact absurd h2 (by decide)
        · exfalso
          obtain ⟨a0, ha0, hmem0, hkey0⟩ := BeamcProofs.RouteB.E2.rt_row_sound hrow
          unfold mach_verify.linear.table.RT_ENTRIES at ha0
          simp [BeamcProofs.RouteB.E2.ctx_exc, BeamcProofs.RouteB.E2.ctx_stack_limit,
            BeamcProofs.RouteB.E2.ctx_saved_sp, lift] at ha0
          subst ha0
          simp [Std.Array.make] at hmem0
          rcases hmem0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
            rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all
      · cases sym <;> simp [BeamcProofs.CertCheck.SegprodBifCmp.RowSym', BeamcProofs.RouteB.E2.RowSym] at hrm
        case Yield =>
          obtain ⟨_, _, -, -, -, hk', -⟩ :=
            BeamcProofs.CertCheck.SegprodGcInline.one_op_callRtGc (sym := .Yield) trivial e
          cases hk'
        case GcAlloc =>
          obtain ⟨_, _, -, -, -, hk', -⟩ :=
            BeamcProofs.CertCheck.SegprodGcInline.one_op_callRtGc (sym := .GcAlloc) trivial e
          cases hk'
        case Raise =>
          obtain ⟨ho, -⟩ := BeamcProofs.RouteB.E2.one_op_raise e
          cases ho
        case ApplyMfa =>
          obtain ⟨-, -, -, -, _, _, ho⟩ := BeamcProofs.CertCheck.SegprodTrace.one_op_applyMfa_step e
          have := BeamcProofs.CertCheck.SegprodBifCmp.bar_op_eq ho
          rw [this] at hb
          exact absurd hb (by unfold certcheck_mach.path_check.B_PRIM mach_verify.segprod.B_CALL_APPLY; decide)
        case ApplyFun =>
          obtain ⟨-, -, -, -, _, _, ho⟩ := BeamcProofs.CertCheck.SegprodTrace.one_op_applyFun_step e
          have := BeamcProofs.CertCheck.SegprodBifCmp.bar_op_eq ho
          rw [this] at hb
          exact absurd hb (by unfold certcheck_mach.path_check.B_PRIM mach_verify.segprod.B_CALL_FUN; decide)
        case BifCmp =>
          obtain ⟨-, -, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, -, -, -, -, -, -, -, -, _, -, -, -, -,
            _, -, -, -, ho⟩ := BeamcProofs.RouteB.E2.one_op_bifCmp e
          have := BeamcProofs.CertCheck.SegprodBifCmp.bar_op_eq ho
          rw [this] at hb
          exact absurd hb (by unfold certcheck_mach.path_check.B_PRIM mach_verify.segprod.B_BIFCMP; decide)
        case Send =>
          obtain ⟨-, -, _, _, _, _, _, _, _, _, _, _, -, -, -, -, -, -, -, ho⟩ := BeamcProofs.RouteB.E2.one_op_send e
          have := BeamcProofs.CertCheck.SegprodBifCmp.bar_op_eq ho
          rw [this] at hb
          exact absurd hb (by unfold certcheck_mach.path_check.B_PRIM mach_verify.segprod.B_SEND; decide)
        case BsStartMatch =>
          unfold mach_verify.segprod.one_op at e
          obtain ⟨⟨_, _⟩, h1, e⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp e
          have e' := Result.ok_injective e; simp only [Prod.mk.injEq] at e'; rw [e'.1] at h1
          have := BeamcProofs.CertCheck.SegprodTrace.bs_call_bar_op h1
          rw [this] at hb
          exact absurd hb (by unfold certcheck_mach.path_check.B_PRIM mach_verify.segprod.B_BS_START; decide)
        case BsMatch =>
          unfold mach_verify.segprod.one_op at e
          obtain ⟨⟨_, _⟩, h1, e⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp e
          have e' := Result.ok_injective e; simp only [Prod.mk.injEq] at e'; rw [e'.1] at h1
          have := BeamcProofs.CertCheck.SegprodTrace.bs_call_bar_op h1
          rw [this] at hb
          exact absurd hb (by unfold certcheck_mach.path_check.B_PRIM mach_verify.segprod.B_BS_MATCH; decide)
  | @inCall lo b' hb' same pre =>
    have s := same.1
    rw [hk] at s
    have q := (neB.new j b' lo hb').2
    rw [s] at q
    rcases q with q | q | q
    · rw [q] at hb; exact absurd hb (by unfold certcheck_mach.path_check.B_PRIM mach_verify.segprod.B_CALL_BIF; decide)
    · rw [q] at hb; exact absurd hb (by unfold certcheck_mach.path_check.B_PRIM mach_verify.segprod.B_TAIL_APPLY; decide)
    · rw [q] at hb; exact absurd hb (by unfold certcheck_mach.path_check.B_PRIM mach_verify.segprod.B_TAIL_FUN; decide)

set_option maxHeartbeats 2000000 in
/-- **No row in `RT_ENTRIES` has barrier `B_BS_START`.** -/
private theorem row_ne_bsStart {r : BeamcCore.Verify.mach_verify.linear.table.RtEntry}
    {nt : BeamcCore.Mach.abi_names.native_thunk.NativeThunk}
    (h : mach_verify.linear.table.rt_row nt = ok (some r)) :
    r.barrier ≠ mach_verify.segprod.B_BS_START := by
  intro hr
  obtain ⟨a, ha, hmem, _⟩ := BeamcProofs.RouteB.E2.rt_row_sound h
  unfold mach_verify.linear.table.RT_ENTRIES at ha
  simp [BeamcProofs.RouteB.E2.ctx_exc, BeamcProofs.RouteB.E2.ctx_stack_limit, BeamcProofs.RouteB.E2.ctx_saved_sp,
    lift] at ha
  subst ha
  simp [Std.Array.make] at hmem
  unfold mach_verify.segprod.B_BS_START at hr
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl <;>
    (simp only [mach_verify.linear.table.BAR_MAKE_FUN, mach_verify.linear.table.BAR_CALL_FUN,
        mach_verify.linear.table.BAR_PRIM, mach_verify.linear.table.BAR_CALL_APPLY,
        mach_verify.linear.table.BAR_ADD, mach_verify.linear.table.BAR_SUB,
        mach_verify.linear.table.BAR_MUL] at hr; exact absurd hr (by decide))

/-- **A barrier step is not `B_BS_START` unless the call producing it is `CallRt BsStartMatch`.** -/
theorem notBsStart_from {W : SegCalls} {ci : Usize} {steps : List opt_verify.seg.SymStep} {j : Nat}
    {a : opt_verify.seg.SymStep} {b : U32} {imm : alloc.vec.Vec U64} {args : alloc.vec.Vec U32}
    {roots : alloc.vec.Vec opt_verify.seg.Loc}
    (I : BeamcProofs.CertCheck.SegprodTrace.Inv W.mf W.sigs W.atoms W.p0 steps W.arF (W.C ci))
    (ha : steps[j]? = some a) (hk : a.kind = .Barrier b imm args roots)
    (nc : ∀ c : Call W.mf W.sigs W.atoms, W.C ci j = some c → ∀ cond l, c.op ≠ .Jcc cond l)
    (nbs : ∀ c : Call W.mf W.sigs W.atoms, W.C ci j = some c → ∀ n, c.op ≠ .CallRt .BsStartMatch n) :
    b ≠ mach_verify.segprod.B_BS_START := by
  intro hb
  obtain ⟨c, hc, o, -⟩ := I.get j a ha
  have ops := BeamcProofs.CertCheck.SegprodTrace.bar_from I ha hk hc (nc c hc)
  have e := c.eq
  have neB : BeamcProofs.CertCheck.SegprodTrace.New BeamcProofs.CertCheck.SegprodTrace.BifOnly c.pB c.pA := by
    rcases ops with ⟨f, n, h⟩ | ⟨s, n, h⟩ <;> rw [h] at e
    · exact BeamcProofs.CertCheck.SegprodTrace.opBifOnly_CallFunc e
    · exact BeamcProofs.CertCheck.SegprodTrace.opBifOnly_CallRt e
  cases o with
  | @stepped kind ws hr hj same pre =>
    have s : BeamcProofs.CertCheck.SegprodTrace.skel kind = BeamcProofs.CertCheck.SegprodTrace.skel a.kind := same.1
    rw [hk] at s
    have h1 : kind = .Barrier b imm args roots :=
      BeamcProofs.CertCheck.SegprodTrace.kind_of_skel s.symm fun _ _ _ h => by cases h
    subst h1
    rw [hr] at e
    rcases ops with ⟨f, n, h⟩ | ⟨sym, n, h⟩ <;> rw [h] at e
    · rcases BeamcProofs.CertCheck.SegprodTrace.step_func_bar e with rfl | rfl | rfl
      · exact absurd hb (by unfold mach_verify.segprod.B_BS_START mach_verify.segprod.B_CALL_DIRECT; decide)
      · exact absurd hb (by unfold mach_verify.segprod.B_BS_START mach_verify.segprod.B_CALL_BIF; decide)
      · exact absurd hb (by unfold mach_verify.segprod.B_BS_START mach_verify.segprod.B_CALL_APPLY; decide)
    · by_cases hrm : BeamcProofs.CertCheck.SegprodBifCmp.RowSym' sym
      · have hrc := BeamcProofs.CertCheck.SegprodBifCmp.one_op_callRt_row' hrm e
        obtain ⟨nt, r, _, hrow, -, -, -, -, hres⟩ := BeamcProofs.RouteB.E2.rt_row_call_ok hrc
        rcases hres with ⟨_, _, -, -, ⟨-, -, -, _, _, -, -, -, _, _, -, _, _, _, _, -, -, -, ho⟩ |
          ⟨-, -, _, _, _, _, _, _, _, _, -, -, hprow, -, -, -, -, -, ho⟩⟩ | ⟨-, -, ha'⟩
        · exact row_ne_bsStart hrow (BeamcProofs.CertCheck.SegprodBifCmp.bar_op_eq ho ▸ hb)
        · obtain ⟨_, _, _, ho'⟩ := BeamcProofs.RouteB.E2.prim_row_call_bar hprow ho
          exact absurd (BeamcProofs.CertCheck.SegprodBifCmp.bar_op_eq ho' ▸ hb)
            (by unfold mach_verify.segprod.B_BS_START; decide)
        · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, -, -, -, -, -, -, -, ho⟩ :=
            BeamcProofs.RouteB.E2.arith_call_ok ha'
          exact row_ne_bsStart hrow (BeamcProofs.CertCheck.SegprodBifCmp.bar_op_eq ho ▸ hb)
      · cases sym <;> simp [BeamcProofs.CertCheck.SegprodBifCmp.RowSym', BeamcProofs.RouteB.E2.RowSym] at hrm
        case Yield =>
          obtain ⟨_, _, -, -, -, hk', -⟩ :=
            BeamcProofs.CertCheck.SegprodGcInline.one_op_callRtGc (sym := .Yield) trivial e
          cases hk'
        case GcAlloc =>
          obtain ⟨_, _, -, -, -, hk', -⟩ :=
            BeamcProofs.CertCheck.SegprodGcInline.one_op_callRtGc (sym := .GcAlloc) trivial e
          cases hk'
        case Raise =>
          obtain ⟨ho, -⟩ := BeamcProofs.RouteB.E2.one_op_raise e
          cases ho
        case ApplyMfa =>
          obtain ⟨-, -, -, -, _, _, ho⟩ := BeamcProofs.CertCheck.SegprodTrace.one_op_applyMfa_step e
          exact absurd (BeamcProofs.CertCheck.SegprodBifCmp.bar_op_eq ho ▸ hb)
            (by unfold mach_verify.segprod.B_BS_START mach_verify.segprod.B_CALL_APPLY; decide)
        case ApplyFun =>
          obtain ⟨-, -, -, -, _, _, ho⟩ := BeamcProofs.CertCheck.SegprodTrace.one_op_applyFun_step e
          exact absurd (BeamcProofs.CertCheck.SegprodBifCmp.bar_op_eq ho ▸ hb)
            (by unfold mach_verify.segprod.B_BS_START mach_verify.segprod.B_CALL_FUN; decide)
        case BifCmp =>
          obtain ⟨-, -, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, -, -, -, -, -, -, -, -, _, -, -, -, -,
            _, -, -, -, ho⟩ := BeamcProofs.RouteB.E2.one_op_bifCmp e
          exact absurd (BeamcProofs.CertCheck.SegprodBifCmp.bar_op_eq ho ▸ hb)
            (by unfold mach_verify.segprod.B_BS_START mach_verify.segprod.B_BIFCMP; decide)
        case Send =>
          obtain ⟨-, -, _, _, _, _, _, _, _, _, _, _, -, -, -, -, -, -, -, ho⟩ := BeamcProofs.RouteB.E2.one_op_send e
          exact absurd (BeamcProofs.CertCheck.SegprodBifCmp.bar_op_eq ho ▸ hb)
            (by unfold mach_verify.segprod.B_BS_START mach_verify.segprod.B_SEND; decide)
        case BsStartMatch => exact nbs c hc n h
        case BsMatch =>
          unfold mach_verify.segprod.one_op at e
          obtain ⟨⟨_, _⟩, h1, e⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp e
          have e' := Result.ok_injective e; simp only [Prod.mk.injEq] at e'; rw [e'.1] at h1
          exact absurd (BeamcProofs.CertCheck.SegprodTrace.bs_call_bar_op h1 ▸ hb)
            (by unfold mach_verify.segprod.B_BS_START mach_verify.segprod.B_BS_MATCH; decide)
  | @inCall lo b' hb' same pre =>
    have s := same.1; rw [hk] at s
    have q := (neB.new j b' lo hb').2; rw [s] at q
    rcases q with q | q | q
    · exact absurd (q ▸ hb) (by unfold mach_verify.segprod.B_BS_START mach_verify.segprod.B_CALL_BIF; decide)
    · exact absurd (q ▸ hb) (by unfold mach_verify.segprod.B_BS_START mach_verify.segprod.B_TAIL_APPLY; decide)
    · exact absurd (q ▸ hb) (by unfold mach_verify.segprod.B_BS_START mach_verify.segprod.B_TAIL_FUN; decide)

/-- **At a call that is no arithmetic one no accepted run of the step stops at an arithmetic barrier** (`arith_from`). -/
theorem noArithAt_of {g : Nat} (T : TableOf P g) {c : Nat} {π' : Nat → Nat} {i : Nat} {pi0 ci0 : Usize}
    {ar1 : BeamcCore.Opt.ssa_sym.sym.Arena} {w1 : U64} {tr0 : List (Nat × Nat)}
    (h0 : RunAt (P.X g) c π' i pi0 ci0 ar1 w1 tr0) {n0 ch0 : Nat} (hn0 : tr0[i]? = some (n0, ch0))
    {cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms} (hc0 : (P.W g).C ci0 n0 = some cl)
    (na : NotArith cl) (nfa : NotFunArity cl)
    (nbs : ∀ n, cl.op ≠ .CallRt .BsStartMatch n := by first | (intro _ h; simp [*] at h) | exact fun _ _ => nomatch ‹_›) :
    NoArithAt (P.X g) c π' i := by
  intro pi ci ar0 w0 tr hr hpc hs y psT lits ar st cur step op imm args ht hi
  have I := T.inv ci hs
  have hy := BeamcProofs.RouteB.Checker.Walk.iter_running hi
  obtain ⟨stp, imm', args', roots', hstp, hk⟩ := BeamcProofs.CertCheck.CutEndLabel.barrierEv_step hi
  have hst : step = y.2.2.1.step := by
    obtain ⟨ary, sty, cury, evy, ry⟩ := y
    simp only at hy
    subst hy
    unfold Iter at hi
    exact (BeamcProofs.CertCheck.CutEndLabel.body_barrier hi rfl).1
  rw [hst] at hstp
  have hlt := (List.getElem?_eq_some_iff.mp hstp).1
  obtain ⟨ch, hn⟩ := (BeamcProofs.RouteB.Checker.EmptyMoved.step_of_trace ht hr.2.2.1 hy).resolve_right (by
    have := I.cap
    omega)
  obtain ⟨e1, e2⟩ := same_step hr h0 hn hn0
  have not_any : ¬ BeamcProofs.CertCheck.ArithStep.IsAnyArith op := fun hb => by
    obtain ⟨c', s, n, hc', hop, hs', -⟩ := BeamcProofs.CertCheck.SegprodTrace.arith_from_any I hstp hk
      (fun c hc cond l hop => BeamcProofs.RouteB.Checker.EmptyArrive.jcc_notBarrier (W := P.W g) I hop hstp hc _ _ _ _ hk)
      hb
    rw [e1, e2, hc0] at hc'
    obtain rfl := Option.some.inj hc'
    obtain ⟨a, b, m⟩ := na s n hop
    exact hs'.elim a (fun h => h.elim b m)
  have not_bs : op ≠ mach_verify.segprod.B_BS_START :=
    notBsStart_from I hstp hk
      (fun c hc cond l hop => BeamcProofs.RouteB.Checker.EmptyArrive.jcc_notBarrier (W := P.W g) I hop hstp hc _ _ _ _ hk)
      (fun c hc => by rw [e1, e2, hc0] at hc; obtain rfl := Option.some.inj hc; exact nbs)
  refine ⟨fun h => not_any (.inl h), fun h => not_any (.inr h), ?_, not_bs⟩
  rintro ⟨hb, h0, h2⟩
  have himm : imm.val = imm'.val := by
    have hi' := hi
    unfold Iter at hi'
    obtain ⟨ary, sty, cury, evy, ry⟩ := y
    simp only at hy; subst hy
    unfold certcheck_mach.next_event_loop.body at hi'
    simp only [↓reduceIte] at hi'
    split at hi'
    · simp at hi'
    obtain ⟨_, -, hi'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hi'
    split at hi'
    · simp at hi'
    obtain ⟨i2, hi2, hi'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hi'
    obtain ⟨stp0, hstp0, hi'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hi'
    have hs0 := BeamcProofs.CertCheck.CutWalk.step_at hi2 hstp0
    rw [hstp] at hs0
    cases hs0
    rw [hk] at hi'
    simp only at hi'
    obtain ⟨bbar, hbbar, hi'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hi'
    cases bbar with
    | true =>
      simp only [↓reduceIte] at hi'
      exfalso
      rw [BeamcProofs.CertCheck.BarrierRow.barrier_is_boundary_eq, hb] at hbbar
      unfold certcheck_mach.path_check.B_PRIM mach_verify.segprod.B_BIFCMP at hbbar
      simp at hbbar
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hi'
      obtain ⟨⟨wa, war1, wst1⟩, -, hi'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hi'
      obtain ⟨wb1, -, hi'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hi'
      cases wb1 with
      | true => simp at hi'
      | false =>
        obtain ⟨wb2, -, hi'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hi'
        cases wb2 with
        | true => simp at hi'
        | false =>
          obtain ⟨immc, himmc, hi'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hi'
          have := Result.ok_injective hi'
          simp only [ControlFlow.cont.injEq, Prod.mk.injEq, certcheck_mach.Ev.Barrier.injEq] at this
          have hc : immc = imm := this.2.2.2.1.2.2.1
          subst hc
          unfold alloc.vec.CloneVec.clone at himmc
          obtain ⟨s, hs, himmc⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp himmc
          have sp := Slice.clone_spec (clone := core.clone.CloneU64.clone) (s := imm'.slice) (fun _ _ => rfl)
          rw [hs] at sp
          have e := (Aeneas.Std.WP.spec_ok _).mp sp
          subst e
          rw [← Result.ok_injective himmc]
  have hnf : BeamcProofs.CertCheck.CutWalk.IsFunArity op imm' :=
    ⟨hb, by rw [← himm]; exact h0, by simpa [himm] using h2⟩
  exact notFunArity_from I hstp hk
    (fun c hc cond l hop => BeamcProofs.RouteB.Checker.EmptyArrive.jcc_notBarrier (W := P.W g) I hop hstp hc _ _ _ _ hk)
    (fun c hc => by rw [e1, e2, hc0] at hc; obtain rfl := Option.some.inj hc; exact nfa)
    hnf

/-- **`ResumeOk` at a call of a compiled function**: once the callee has returned, on both sides, the caller's invariant
holds at its next step. `σ1` is the source's `CallDirect` row (`CallVals.call_vals`), `hr0` … `hc0` one accepted run of
the step, at the producer's call `cl`. -/
theorem resume_ok (R0 : Reads) (gcG : GcGrows) (Sh : P.Shared) {row : MachEv.AbiRow} {g c k0 i : Nat} (hg : g < P.nfun)
    (F : FnFacts P g) (T : TableOf P g) (S : CallStat (P.X g)) {π : Nat → Nat} {p : CPath} (hp : p ∈ P.paths g)
    (hx : Extends p c π i) (hl : i + 1 < p.shape.len) (hk : P.kind g p i = .call) (hsrc : p.shape.src i = true)
    {k : Nat × Nat} {eC : Nat → BitVec 64} {pin : EntryPin} {σs σ1 : State World}
    (hI : BeamcProofs.CertCheck.CutWalk.Inv (P.X g) eC pin (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g) c π i σs
      (R.T.st k.1))
    -- the source's row
    {tr1 : Trace} (run : ResVia (Quiet (P.X g).f (P.X g).base (P.X g).m) (P.X g).runtime (P.X g).code σs tr1 σ1)
    (stop : AtBarrier (P.X g).f (P.X g).base σ1) {b j : Nat} {sb : BeamcCore.Opt.ssa.SsaBlock}
    (hb : (P.X g).f.blocks.val[b]? = some sb) (pc : σ1.frame.point.pc = blockPc (P.X g).f (P.X g).base b + j)
    {ds : alloc.vec.Vec BeamcCore.Opt.ssa.ValId} {f : U32} {us : alloc.vec.Vec BeamcCore.Opt.ssa.ValId}
    {fail : Option BeamcCore.Opt.ssa.BlockId}
    (hins : sb.instrs.val[j]? = some (.CallDirect ds f us fail))
    -- the producer's call
    {pi0 ci0 : Usize} {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : U64} {tr0 : List (Nat × Nat)}
    (hr0 : RunAt (P.X g) c (push π i (p.choice i)) i pi0 ci0 ar0 w0 tr0) {n0 ch0 : Nat}
    (hn0 : tr0[i]? = some (n0, ch0)) {cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms}
    (hc0 : (P.W g).C ci0 n0 = some cl) {n : U32} (hop : cl.op = .CallFunc f n) (direct : f.val < 4294967040)
    (one : ∀ np nr, (P.W g).sigs.val[f.val]? = some (np, nr) → nr.val ≤ 1)
    (rets0 : ∃ r, cl.pB.ri.rets.val[0]? = some r ∧ r.val = P.arch.retReg) {call : MachEv.State World}
    (homes : ∀ r ∈ P.arch.csrs, Callee.homeCsr P.arch P.prog call r = eC r)
    -- a compiled function returns one term
    (term : ∀ ts, List.Forall₂ (BeamcProofs.SsaSym.TyIs (P.X g).f) ds.val ts → ts = [.Term])
    -- the target's half at each return
    (tgt : ∀ kr, R.Returns k kr → R.Trav g c k0 (i + 1) (kr, 0) →
      TgtBack P mabi row ⟨g, c, chOf p (i + 1), eC, pin, k0, k, call, callCont σ1 (ds.val.map (slot (P.X g).entry))⟩
        (R.T.st kr) →
      ∀ ts vs, ResTys P ⟨g, c, chOf p (i + 1), eC, pin, k0, k, call, callCont σ1 (ds.val.map (slot (P.X g).entry))⟩ ts →
      ts = [.Term] →
      (RetRepr (MachEv.heapView P.arch P.prog (R.T.st kr)) ((R.T.st kr).m.regs P.arch.retReg) ts vs ∨
        ((R.T.st kr).m.regs P.arch.retReg = MachEv.theNonValue ∧
          BeamcProofs.RouteB.Checker.CutUnwind.LocalCheck P g call.m.pc)) →
      TgtRuns (P.X g) eC (Callee.homeCsr P.arch P.prog (R.T.st kr)) pin c (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g)
        (push π i (p.choice i)) i σs (R.T.st k.1) (R.T.st kr))
    (opens : ∀ k', R.ATrav k0 (i + 1) k' →
      SlotOpens (P.X g) c (P.cm g k0) (push π i (p.choice i)) i (R.T.st k'.1)) :
    ResumeOk P mabi R row
      ⟨g, c, chOf p (i + 1), eC, pin, k0, k, call, callCont σ1 (ds.val.map (slot (P.X g).entry))⟩ := by
  have nt : ¬ AtTail (P.X g) σ1 := by
    rintro ⟨b', sb', hb', pc', -⟩
    have hlt := (List.getElem?_eq_some_iff.mp hins).1
    obtain ⟨rfl, h⟩ := pos_uniq hb hb' (Nat.le_of_lt hlt) (Nat.le_refl _) (pc.symm.trans pc')
    omega
  have same : ∀ m < i + 1, shiftCh (chOf p (i + 1)) (fun _ => 0) m = push π i (p.choice i) m := by
    intro m hm
    rw [shiftCh_chOf hm]
    unfold push
    split
    · next h => rw [h]
    · exact hx.2.2 m (by omega)
  have ln : LeftNone (P.X g) c (push π i (p.choice i)) (i + 1) := by
    obtain ⟨σ2, tr2, run2, -, stop2, -, -, h⟩ := call_stops R0 gcG S F.paths F.acc hp hx hl hsrc hI
      (noArithAt_of T hr0 hn0 hc0 (notArith_func hop) (notFunArity_func hop))
    obtain ⟨rfl, -⟩ := BeamcProofs.RouteB.Cut.Word.sil_det run2 run stop2 stop
    exact h nt
  obtain ⟨e1, e2, -, e4, e5, -⟩ := Sh g hg
  unfold ResumeOk
  simp only [chOf_length]
  refine ⟨by have := mem_resumes hg hp (by omega : i < p.shape.len) (.inl hk); rwa [hx.1] at this,
    leftNone_congr ln same, homes, ?_, fun xh hxh => by simp [callCont] at hxh⟩
  intro kr hret trav rest ts vs σs' back safe tb rt repr
  have tT : ts = [.Term] := by
    obtain ⟨ds', -, hds, tys⟩ := rt
    obtain rfl : ds.val = ds' := dests_uniq hds
    exact term ts tys
  have TG := tgt kr hret trav tb ts vs rt tT (.inl repr)
  obtain ⟨regs, hw, hframe, -⟩ := back
  obtain ⟨ds', one', hds, tys⟩ := rt
  obtain rfl : ds.val = ds' := dests_uniq hds
  have runs : CallRuns (P.X g) eC (Callee.homeCsr P.arch P.prog (R.T.st kr)) pin c (P.cm g k0) (P.ma g k0) (P.pw g k0)
      (P.W g) (push π i (p.choice i)) i σs (R.T.st k.1) (R.T.st kr) (fun _ σ' => σ' = σs') := by
    refine ⟨noArithAt_of T hr0 hn0 hc0 (notArith_func hop) (notFunArity_func hop), TG, fun σ2 tr2 run2 stop2 _ => ⟨σs', rfl, ?_⟩⟩
    obtain ⟨rfl, -⟩ := BeamcProofs.RouteB.Cut.Word.sil_det run2 run stop2 stop
    intro pi ci ar0 w0 tr hr hpc hs y psT lits ar st cur step op imm args ps' ar2 st2 cur2 ht hi hte bar hbar
    obtain ⟨fa, vu, fa2⟩ := facts_next hr hpc hs ht hi hte
    have hy := BeamcProofs.RouteB.Checker.Walk.iter_running hi
    have ib := hI pi ci ar0 w0 tr hr.1 hr.2.1 hr.2.2.1 (by have := hr.2.2.2.1; omega)
      (fun j hj => (hr.2.2.2.2 j (by omega)).trans (by unfold push; rw [if_neg (by omega)])) y psT lits ht fa vu hy
    have I := T.inv ci hs
    -- the run is at the producer's call
    have hc : (P.W g).C ci y.2.2.1.step.val = some cl := by
      have hstep := (BeamcProofs.RouteB.Checker.EmptyMoved.step_of_trace ht hr.2.2.1 hy).resolve_right (by
        obtain ⟨_, _, _, _, _, _, _, _, _, -, _, c1, _, -, -, hc1, -⟩ := ib
        have := I.lt hc1
        have := I.cap
        omega)
      obtain ⟨ch, hn⟩ := hstep
      obtain ⟨rfl, e⟩ := same_step hr hr0 hn hn0
      rw [e]
      exact hc0
    have ct := (TG pi ci ar0 w0 tr hr hpc hs y psT lits ar st cur step op imm args ps' ar2 st2 cur2 ht ib hi hte fa2).1
    have hseen := seen_call hs I (T.noErr ci hs) (S.fwd _ hs) hi hte hc hop direct ct.pc
    obtain ⟨cret, hcr, onlyR⟩ := call_onlyR I (T.noErr ci hs) hc hop direct one rets0
    obtain ⟨Zn, vn, npin, coh, -, -, -, ⟨pf, al⟩, src, -⟩ := ib
    have gEv : Grow (ar, st) (ar2, st2) := tgt_event_grow (barGrows gcG) hte
    have faR : Facts ar := BeamcProofs.CertCheck.Walk.facts_back' (a := (ar, st)) (b := (ar2, st2)) gEv fa2
    have ba := (stop_coh (BeamcProofs.CertCheck.Walk.frameStable_walkEnvS _ _ _ _ _ _ _ _ _) hi faR
      (BeamcProofs.CertCheck.NoNewValue.event_noNew R0 hr.2.1 hr.2.2.1 hr.2.2.2.1 ht hpc hs hi hte).1 coh).1
    have hst : step = y.2.2.1.step := by
      obtain ⟨ary, sty, cury, evy, ry⟩ := y
      simp only at hy
      subst hy
      unfold Iter at hi
      exact (BeamcProofs.CertCheck.CutEndLabel.body_barrier hi rfl).1
    rw [hseen]
    have hheld := call_held R0 gcG hr.2.2.1 ht hpc hs (S.fwd _ hs) hi hte fa2 ba (pendFree_stop R0 hi coh.1 pf)
      (cret := cret) (fun stp h => onlyR stp (by rwa [hst] at h))
      (R' := Reads.ofState (R.T.st kr).m) (ret := (R.T.st kr).m.regs P.arch.retReg) (by rw [hcr]; rfl) hbar (by
        refine BeamcProofs.CertCheck.NoFresh.noFresh_of_accepted_notMap R0 gcG hr.2.2.1 hr.2.1 ht hpc hs (S.fwd _ hs)
          hi hte fa2 ?_
          (hnoBs := by
            intro hopBs
            have hlt_stp := I.lt hc
            have ha : (P.X g).segs.val[ci.val].steps.val[y.2.2.1.step.val]? =
                some ((P.X g).segs.val[ci.val].steps.val[y.2.2.1.step.val]'hlt_stp) :=
              List.getElem?_eq_getElem hlt_stp
            obtain ⟨imm', args', ro', hk'⟩ := call_op_ne_prim I (T.noErr ci hs) hc hop direct ha
            have eop := BeamcProofs.CertCheck.CutEndLabel.barrierEv_op hi (by rwa [hst]) hk'
            rw [← eop] at hopBs
            exact absurd hopBs (by unfold mach_verify.segprod.B_CALL_DIRECT certcheck_mach.path_check.B_BS_START; decide))
        intro ⟨hopB, _⟩
        have hlt_stp := I.lt hc
        have ha : (P.X g).segs.val[ci.val].steps.val[y.2.2.1.step.val]? =
            some ((P.X g).segs.val[ci.val].steps.val[y.2.2.1.step.val]'hlt_stp) :=
          List.getElem?_eq_getElem hlt_stp
        obtain ⟨imm', args', ro', hk'⟩ := call_op_ne_prim I (T.noErr ci hs) hc hop direct ha
        have eop := BeamcProofs.CertCheck.CutEndLabel.barrierEv_op hi (by rwa [hst]) hk'
        rw [← eop] at hopB
        have : mach_verify.segprod.B_CALL_DIRECT ≠ certcheck_mach.path_check.B_PRIM := by
          unfold mach_verify.segprod.B_CALL_DIRECT certcheck_mach.path_check.B_PRIM
          decide
        exact this hopB)
    exact .inl ⟨.inl (callBack_callDirect (ret := (R.T.st kr).m.regs P.arch.retReg) hb pc hins one' tys hw hframe
      (by rw [e4, e5]; exact safe) (by rw [e1, e2]; exact repr) hheld (.inr tT)), fun r hr =>
      BeamcProofs.CertCheck.RetWord.result_held hs hpc ht hi hte fa2 ba
        (fun stp h => (onlyR stp (by rwa [hst] at h)).noMem) hbar (by rw [hr]; simp)⟩
  obtain ⟨σ2, tr2, σ', -, -, -, rfl, -, -, inv⟩ :=
    inv_call R0 gcG gcG.2 S F.link F.lits F.paths F.acc hp hx hl hsrc hI runs (opens (kr, 0) trav.1)
  exact inv_congr inv same

end BeamcProofs.RouteB.Checker.CallResume
