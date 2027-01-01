import BeamcProofs.CertCheck.RaiseVals
import BeamcProofs.RouteB.Checker.BarTgtRun
import BeamcProofs.RouteB.Checker.CallersRun
import BeamcProofs.RouteB.Checker.CmpOperandsRun
import BeamcProofs.RouteB.Checker.EventTgt
import BeamcProofs.RouteB.Checker.GuardPreRun
import BeamcProofs.RouteB.Checker.HopLimit
import BeamcProofs.RouteB.Checker.MakeFunPreRun
import BeamcProofs.RouteB.Checker.PidRun
import BeamcProofs.RouteB.Checker.RaiseHere
import BeamcProofs.RouteB.Checker.RaisingRun
import BeamcProofs.RouteB.Checker.PrimPreRun
import BeamcProofs.RouteB.Checker.RtOutApplyEnter
import BeamcProofs.RouteB.Checker.RtOutApplyMfa
import BeamcProofs.RouteB.Checker.RtOutApplyFun
import BeamcProofs.RouteB.Checker.RtOutExc
import BeamcProofs.RouteB.Checker.RtOutArith
import BeamcProofs.RouteB.Checker.RtOutMakeFun
import BeamcProofs.RouteB.Checker.RtOutResolver
import BeamcProofs.RouteB.Checker.RtOutRun
import BeamcProofs.RouteB.Checker.RtOutMul
import BeamcProofs.RouteB.Checker.RtOutSend
import BeamcProofs.RouteB.Checker.RtcallClause
import BeamcProofs.RouteB.Checker.SendPreRun
import BeamcProofs.RouteB.Checker.StayRunsOf
import BeamcProofs.RouteB.Checker.StepSites
import BeamcProofs.RouteB.Checker.StepsRun
import BeamcProofs.RouteB.Checker.StubStaysRun
import BeamcProofs.RouteB.E2.T14MakeFun

/-!
# `RunsOwe.steps`: what every step of a followed run owes (WHOLE-STEP; LV, x86-64)

`steps_owed` is `FollowRun.StepsOwe` of a run with its own prophecies, from what is known of the run so far (`SoFar`)
and the static facts of the program; `StubRun.runsOwe_of` takes it as `steps`. By field:

* `keep`: `StepsRun.keep_run`;
* `ExitFacts`: `runs` is `StayRunsOf.runs_of`, `stub` is `StubStaysRun.stubStays_run`, `next` is `PlainLand.next_run`,
  `regions` is `StepsRun.regions_run`;
* `StepFacts`: `homes` is `StepsRun`'s, `site` is `StepSites.site_of_run`, `raise` is `StepsRun.raise_run`,
  `raiseLand` is `RaiseHere.unwStacked_raise`,
  `resume` is `BarTgtRun.resume_run`, `out` at a direct builtin call is `RtOutRun.out_direct`, at a
  packed resolver's `RtOutResolver.out_resolver`, at a `MakeFun` `RtOutMakeFun.out_makeFun`, at a `Send`
  `RtOutSend.out_send`, at an `ApplyMfa` `RtOutApplyEnter.out_applyMfa`, and at a `Prim` `RtOutExc.out_prim`.

Named premises: the static facts per function (`MoveStat`, `StubStat`, `BifStat`, `SegStat`); `prop`
(RAISE-PROP-CODE: `CutPropCode.raise_code`); `CallersStat`, what the frames below a raise ask of the program
(`CutCallers.callersStat_of`); `BifLink`, `BifKeys` and `Keys` (BIF-KEY); `MakeFunOk`, what the image says of every
`MakeFun` call (MAKEFUN-CALL-RUN: `CutMakeFun.makeFunOk_wprog`); `SendCode`, the check after every `send`
(RAISE-PROP-CODE: `BifLinkOf.sendCode_of`); `ApplyOk`, what the image and the source's export
table say of a dynamic apply, where there is one (TAIL-APPLY-RUN: `ApplyLinkOf.applyLink_inst`); `PrimOk`, what the
image says of every `Prim` call (PRIM-OF-IMAGE: `CutPrim.primOk_wprog`); and `ops`, the runtime entries the program
calls.

`RtOps`: of a program whose `CallRt`s are `Yield`, `GcAlloc`, `Raise`, `GrowStack`, `BifCmp`, `MakeFun`, `ApplyMfa`,
`Prim` and `Send`, the only entries called at a `.rtcall` step beside `Yield` and `GcAlloc` are the last four (`rt_owed`): the
producer ends a segment at a `Raise`, so its step is no barrier (`raise_new_end`), refuses `CallRt GrowStack`
(`grow_refused`), and gives `BifCmp`'s call the barrier `B_BIFCMP`, whose step is a `.plain` one. The guard's condition
at a `CallRt` row (`rtPre_of`, GUARD-PRE's `RtPre`): `Yield`, `GcAlloc` and `Raise` have none, a followed run is at no
`CallRt GrowStack`, at `BifCmp`, whose operands must be terms, it is `CmpOperandsRun.rtPre_bifCmp`
(TERMCMP-OPERAND-WORDS), at `MakeFun`, whose arguments must name a closure of the image, it is
`MakeFunPreRun.rtPre_makeFun`, at `Send`, whose destination and message must be terms, it is `SendPreRun.rtPre_send`,
at `ApplyMfa`, whose module, function and arguments must be terms, it is
`ApplyMfaPreRun.rtPre_applyMfa`, at `ApplyFun` it is `ApplyFunPreRun.rtPre_applyFun`, and at `Prim`, whose
exception must be pending or its raw stack trace there, it is `PrimPreRun.rtPre_prim`.
-/

namespace BeamcProofs.RouteB.Checker.RtOps

open Aeneas Aeneas.Std Result ControlFlow
open BeamcProofs.Ssa (bind_eq_ok)

variable {World : Type}

/-! ## The step a `Raise` pushes -/

section Checker
open BeamcCore.CertCheck
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.RaiseVals (raise_pushed)
open BeamcProofs.CertCheck.RetAt
open BeamcProofs.CertCheck.SegprodTrace
open BeamcProofs.RouteB.Checker
open BeamcProofs.RouteB.Checker.AbsorbedOf (TableOf)
open BeamcProofs.RouteB.Checker.CutWhole (WProg)
open BeamcProofs.RouteB.Checker.RtcallClause (RtAt)
open BeamcProofs.RouteB.E2 (branch_cases)
open BeamcProofs.Sim

/-- A step whose kind is `End` up to `next` is an `End`. -/
theorem end_of_skel {k : opt_verify.seg.StepKind} (h : skel .End = skel k) : k = .End := by
  cases k <;> simp_all [skel]

/-- **The step `one_op`'s end cases push** (`end_tail_at`'s tail) is an `End`. -/
theorem end_tail_kind {p p' : mach_verify.segprod.Prod} {e : opt_verify.seg.SegEnd} {first prev first' prev' : U32}
    {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {sp sp' : I64} {on_path on' : alloc.vec.Vec U32}
    {sub sub' : alloc.vec.Vec mach_verify.segprod.Task} {r : core.result.Result mach_verify.segprod.Op U16}
    (h : (do
      let (r, p1) ← mach_verify.segprod.push_end p e
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let (p2, first1) ← mach_verify.segprod.link p1 first prev val
        ok (core.result.Result.Ok mach_verify.segprod.Op.Done, p2, ar, sp, on_path, first1, prev,
          sub)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          mach_verify.segprod.Op (core.convert.FromSame Std.U16) residual
        ok (r1, p1, ar, sp, on_path, first, prev, sub)) =
      ok (r, p', ar', sp', on', first', prev', sub')) :
    ∀ b, p'.steps.val[p.steps.val.length]? = some b → b.kind = .End := by
  obtain ⟨⟨r0, p1⟩, hp, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨cf, hcf, h⟩ := (bind_eq_ok _ _ _).mp h
  rcases branch_cases hcf with ⟨v, rfl, rfl⟩ | ⟨c, rfl, rfl⟩
  · obtain ⟨⟨p2, f1⟩, hl, h⟩ := (bind_eq_ok _ _ _).mp h
    have e1 := Result.ok_injective h
    simp only [Prod.mk.injEq] at e1
    obtain ⟨rfl, rfl, rfl, -⟩ := e1
    intro b hb
    obtain ⟨mono, -, -, -⟩ := link_mono hl
    rcases push_end_ok hp with ⟨hn, -⟩ | ⟨i, -, hi, hs, -, he⟩
    · exact absurd rfl (hn v)
    · obtain ⟨b', hb', same⟩ := mono.get p.steps.val.length (fresh .End (alloc.vec.Vec.new _)) (by rw [hs]; simp)
      obtain rfl := Option.some.inj (hb'.symm.trans hb)
      exact end_of_skel same.1
  · obtain ⟨r1, hr, h⟩ := (bind_eq_ok _ _ _).mp h
    have e1 := Result.ok_injective h
    simp only [Prod.mk.injEq] at e1
    obtain ⟨rfl, rfl, rfl, -⟩ := e1
    intro b hb
    rcases push_end_ok hp with ⟨-, rfl⟩ | ⟨i, hi, -⟩
    · exact absurd (List.getElem?_eq_some_iff.mp hb).1 (Nat.lt_irrefl _)
    · cases hi

section Producer
variable {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
  {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {pos start : Usize}
  {sp sp' : I64} {on_path on' : alloc.vec.Vec U32} {first prev first' prev' : U32}
  {sub sub' : alloc.vec.Vec mach_verify.segprod.Task} {r : core.result.Result mach_verify.segprod.Op U16}

/-- **A `CallRt Raise`'s call** pushes an `End`. -/
theorem raise_new_end {k : U32}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.CallRt .Raise k) pos sp start on_path first prev sub =
      ok (r, p', ar', sp', on', first', prev', sub')) :
    ∀ b, p'.steps.val[p.steps.val.length]? = some b → b.kind = .End := by
  unfold mach_verify.segprod.one_op at h
  try dsimp only at h
  obtain ⟨leaves, -, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  swap
  · have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, -⟩ := e
    exact fun b hb => absurd (List.getElem?_eq_some_iff.mp hb).1 (Nat.lt_irrefl _)
  obtain ⟨a1, ha1, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨c1, hc1, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨n1, hn1, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨cls, ar1⟩, hcls, h⟩ := (bind_eq_ok _ _ _).mp h
  try dsimp only at h
  obtain ⟨a2, ha2, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨c2, hc2, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨n2, hn2, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨rsn, ar2⟩, hrsn, h⟩ := (bind_eq_ok _ _ _).mp h
  try dsimp only at h
  exact end_tail_kind h

/-- **The producer refuses `CallRt GrowStack`**: its row is one with its own rule. -/
theorem grow_refused {k : U32} {o : mach_verify.segprod.Op}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.CallRt .GrowStack k) pos sp start on_path first prev sub =
      ok (.Ok o, p', ar', sp', on', first', prev', sub')) : False := by
  obtain ⟨nt, r, hnt, hr, -, -, -, -, ho⟩ :=
    BeamcProofs.RouteB.E2.rt_row_call_ok (OpenTgtOf.one_op_callRt_growStack h)
  unfold abi_names.native_thunk.NativeThunk.from_rt at hnt
  obtain rfl := (Result.ok_injective hnt).symm
  have own : r.result = .Own := by
    obtain ⟨a, ha, hmem, hkey⟩ := BeamcProofs.RouteB.E2.rt_row_sound hr
    unfold mach_verify.linear.table.RT_ENTRIES at ha
    simp [BeamcProofs.RouteB.E2.ctx_exc, BeamcProofs.RouteB.E2.ctx_stack_limit, BeamcProofs.RouteB.E2.ctx_saved_sp,
      lift] at ha
    subst ha
    simp [Std.Array.make] at hmem
    rcases hmem with h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 |
      h0 | h0 | h0 | h0 <;> simp_all
  rcases ho with ⟨_, _, -, -, ⟨h1, -⟩ | ⟨h1, -⟩⟩ | ⟨h1, -⟩ <;> · rw [own] at h1; cases h1

end Producer

/-! ## The `.rtcall` step -/

/-- **The runtime entry called at a `.rtcall` step, if neither `Yield`, `GcAlloc`, `BifAdd`, nor `BifSub`, is `MakeFun`,
`Send`, `ApplyMfa` or `Prim`**, in a program whose `CallRt`s are `Yield`, `GcAlloc`, `Raise`, `GrowStack`, `BifCmp`, `MakeFun`,
`ApplyMfa`, `Prim`, `BifAdd`, `BifSub` and `Send`. -/
theorem rt_owed {P : WProg World} {g : Nat} (T : TableOf P g) {pin : EntryPin}
    {σt : BeamcProofs.Sim.MachEv.State World} {ci : Usize} {y : BeamcProofs.RouteB.Checker.Walk.WState}
    {cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms} (A : RtAt P g pin σt ci y cl)
    (na : BeamcProofs.RouteB.Checker.CallResume.NotArith cl)
    (ops : ∀ f pc s sp, (P.X g).prog.opAt f pc = some (.CallRt s sp) →
      s = .Yield ∨ s = .GcAlloc ∨ s = .Raise ∨ s = .GrowStack ∨ s = .BifCmp ∨ s = .MakeFun ∨
        s = .ApplyMfa ∨ s = .Prim ∨ s = .BifAdd ∨ s = .BifSub ∨ s = .BifMul ∨ s = .Send ∨ s = .ApplyFun)
    {sym : beamc_core.mach.RtSym} {n : U32} (hop : cl.op = .CallRt sym n) (hY : sym ≠ .Yield)
    (hG : sym ≠ .GcAlloc) : sym = .MakeFun ∨ sym = .Send ∨ sym = .ApplyMfa ∨ sym = .Prim ∨ sym = .ApplyFun := by
  obtain ⟨hs, a, b, imm, args, roots, ha, hk, -, nb⟩ := A.bar
  obtain ⟨-, _, _, _, hfn, hI, -⟩ := A.pos
  have hat : (P.X g).prog.opAt (P.X g).func cl.pos.val = some (.CallRt sym n) := by
    simp only [BeamcProofs.Sim.MachEv.Prog.opAt, hfn, Option.bind_eq_bind, Option.bind_some]
    exact hop ▸ cl.atOp
  have eq := cl.eq
  rw [hop] at eq
  rcases ops _ _ _ _ hat with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd rfl hY
  · exact absurd rfl hG
  · exfalso
    obtain ⟨c', hc', o, -⟩ := hI.get _ a ha
    have ec : cl = c' := Option.some.inj (A.call.symm.trans hc')
    rw [← ec] at o
    obtain ⟨np, push⟩ := raise_pushed eq
    cases o with
    | stepped hr _ _ _ => exact np _ _ hr
    | @inCall lo b' hb same _ =>
      have lt := (List.getElem?_eq_some_iff.mp hb).1
      obtain ⟨_, _, _, _, _, -, -, -, -, i, -, hl, -⟩ := push (by omega)
      have ej : y.2.2.1.step.val = cl.pB.steps.val.length := by omega
      rw [ej] at hb
      have h1 := same.1
      rw [raise_new_end eq b' hb] at h1
      have h2 := end_of_skel h1
      rw [hk] at h2
      cases h2
  · exfalso
    rcases EventTgt.rt_answer A.call (T.noErr ci hs) (.inl ⟨.GrowStack, n, hop, by nofun⟩) with
      ⟨kind, ws, hr⟩ | ⟨-, ho⟩
    · rw [hr] at eq
      exact grow_refused eq
    · rw [hop] at ho
      exact ho.callRt.elim (fun h => by cases h) (fun h => by cases h)
  · exfalso
    obtain ⟨o, hr⟩ : ∃ o, cl.r = .Ok o := by
      rcases EventTgt.rt_answer A.call (T.noErr ci hs) (.inl ⟨.BifCmp, n, hop, by nofun⟩) with ⟨kind, ws, h⟩ | ⟨h, -⟩
      · exact ⟨_, h⟩
      · exact ⟨_, h⟩
    rw [hr] at eq
    obtain ⟨_, _, _, _, rfl, hp, -⟩ := BeamcProofs.CertCheck.CmpOperands.bifcmp_args eq
    obtain ⟨hk', -, -⟩ := GuardPreRun.kind_of_step hI A.call ha hr (by rw [hp])
    rw [hk] at hk'
    injection hk' with e
    exact nb e
  · exact .inl rfl
  · exact .inr (.inr (.inl rfl))
  · exact .inr (.inr (.inr (.inl rfl)))
  · exact absurd rfl (na .BifAdd n hop).1
  · exact absurd rfl (na .BifSub n hop).2.1
  · exact absurd rfl (na .BifMul n hop).2.2
  · exact .inr (.inl rfl)
  · exact .inr (.inr (.inr (.inr rfl)))

end Checker

end BeamcProofs.RouteB.Checker.RtOps

namespace BeamcProofs.RouteB.Checker.RtOps

open Aeneas Aeneas.Std Result ControlFlow
open BeamcProofs.Ssa (bind_eq_ok)

variable {World : Type}

/-! ## The guard at the runtime entries -/

section Guard
open BeamcCore.CertCheck
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.SegprodTrace
open BeamcProofs.RouteB.Checker
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.CutWholeRuns
open BeamcProofs.RouteB.Checker.FollowRun
open BeamcProofs.RouteB.Checker.FollowStub
open BeamcProofs.RouteB.Checker.GuardPreRun (RtPre)
open BeamcProofs.RouteB.Checker.HeapMovesRun (here_followed)
open BeamcProofs.RouteB.Checker.MacroBounds
open BeamcProofs.RouteB.Checker.MacroWindow (window_state)
open BeamcProofs.RouteB.Checker.RunPos (noCall_of_prop)
open BeamcProofs.RouteB.Checker.StoreRun (opAt_of)
open BeamcProofs.RouteB.Checker.Walk (WState)
open BeamcProofs.RouteB.Checker.WalkPos (running_of_step)
open BeamcProofs.RouteB.Checker.WholeStep
open BeamcProofs.Sim
open BeamcProofs.Sim.F0.AbiWitness (abiReal)
open BeamcProofs.SsaSym (Sigs)
open BeamcProofs.Spec FullMachine
open BeamcProofs.Top (Traj InLen)

/-- **At a `CallRt GrowStack` the machine is at the walk's current call** (`GuardPreRun.current_call`'s case for this
op): the ops the producer absorbs, a tail resolver's exit and a cut's `Label` are no `CallRt`. -/
theorem current_grow {X : CutCtx World} {W : SegCalls} {pin : EntryPin} {ci : Usize}
    {σt : BeamcProofs.Sim.MachEv.State World} {y : WState} (h : TgtPc X W pin ci σt y) {k : U32}
    (hop : X.prog.opAt σt.func σt.m.pc = some (.CallRt .GrowStack k)) :
    ∃ (_ : ci.val < X.segs.val.length) (c : Call W.mf W.sigs W.atoms),
      W.C ci y.2.2.1.step.val = some c ∧ c.op = .CallRt .GrowStack k := by
  obtain ⟨hf, hs, c, d, hfn, hI, hc, ha, -⟩ := h
  have hfn' : X.prog.funcs[σt.func]? = some W.mf.ops.val := by rw [hf]; exact hfn
  have hop' : W.mf.ops.val[σt.m.pc]? = some (.CallRt .GrowStack k) := by rw [← opAt_of hfn']; exact hop
  have at_op : ∀ c' : Call W.mf W.sigs W.atoms, σt.m.pc = c'.pos.val → c'.op = .CallRt .GrowStack k :=
    fun c' hp => by
      have e := c'.atOp
      rw [← hp, hop'] at e
      exact (Option.some.inj e).symm
  rcases ha with ⟨ha, -, -⟩ | tl | ed
  · generalize hx : (σt.m.pc, d) = x at ha
    cases ha with
    | refl => exact ⟨hs, c, hc, at_op c (congrArg Prod.fst hx)⟩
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

/-- **GUARD-PRE at the runtime entries** (`GuardPreRun.RtPre`) of a program whose `CallRt`s are `Yield`, `GcAlloc`,
`Raise`, `GrowStack`, `BifCmp`, `MakeFun`, `ApplyMfa`, `Prim`, `BifAdd`, `Send` and `BifSub`: `BifCmp`'s operands are terms
(`CmpOperandsRun.rtPre_bifCmp`), `BifAdd` / `BifSub`'s are terms (`RtOutArith.rtPre_arith`), `MakeFun`'s arguments name
a closure of the image over captures that are values (`MakeFunPreRun.rtPre_makeFun`), `Send`'s are terms
(`SendPreRun.rtPre_send`), `ApplyMfa`'s are terms (`ApplyMfaPreRun.rtPre_applyMfa`), an exception is pending at `GetException` and a raw stack trace and a reason are
there at `ReRaise` (`PrimPreRun.rtPre_prim`), a followed run is at no
`CallRt GrowStack`, and the other three rows
have no condition. -/
theorem rtPre_of {P : WProg World} {s0 : BeamcProofs.Sim.MachEv.State World} {σ0 : State World} {cert : MachRel.Cert}
    {row : BeamcProofs.Sim.MachEv.AbiRow} {sigs : Sigs} (b : Boot P abiReal cert s0 σ0)
    (S : ProgStat P abiReal row sigs) (x86 : P.arch = BeamcProofs.Sim.MachEv.Arch.x86)
    (MF : RtOutMakeFun.MakeFunOk P abiReal) (ML : MakeFunPreRun.MakeFunLinked P) (PO : RtOutPrim.PrimOk P)
    (ops : ∀ f pc s sp, P.prog.opAt f pc = some (.CallRt s sp) →
      s = .Yield ∨ s = .GcAlloc ∨ s = .Raise ∨ s = .GrowStack ∨ s = .BifCmp ∨ s = .MakeFun ∨
        s = .ApplyMfa ∨ s = .Prim ∨ s = .BifAdd ∨ s = .BifSub ∨ s = .BifMul ∨ s = .Send ∨ s = .ApplyFun) :
    RtPre P σ0 s0 := by
  intro τ n hin run so H sym nY nG nR _ _ hc
  obtain ⟨k, hop⟩ : ∃ k, P.prog.opAt (τ.st n).func (τ.st n).m.pc = some (.CallRt sym k) := by
    have h := hc
    unfold BeamcProofs.Sim.MachEv.AbiTable.calleeAt at h
    split at h
    · rename_i sym' k e
      cases h
      exact ⟨k, e⟩
    · cases h
    · rename_i f x e
      cases ht : P.tbl.thunkOf f.val with
      | none => rw [ht] at h; cases h
      | some t => rw [ht] at h; cases h
    · cases h
  rcases ops _ _ _ _ hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd rfl nY
  · exact absurd rfl nG
  · exact absurd rfl nR
  swap
  · exact CmpOperandsRun.rtPre_bifCmp b S x86 hin run so H hc
  swap
  · exact MakeFunPreRun.rtPre_makeFun b S x86 MF ML hin run so H hc
  swap
  · exact ApplyMfaPreRun.rtPre_applyMfa b S x86 hin run so H hc
  swap
  · exact PrimPreRun.rtPre_prim b S x86 PO hin run so H hc
  swap
  · exact RtOutArith.rtPre_arith b S x86 (.inl rfl) hin run so H hc
  swap
  · exact RtOutArith.rtPre_arith b S x86 (.inr rfl) hin run so H hc
  swap
  · exact x86 ▸ RtOutMul.rtPre_mul (BeamcProofs.SsaSym.W.Reads.ofState (τ.st n).m) b S x86 hin run so H hc
  swap
  · exact SendPreRun.rtPre_send b S x86 hin run so H hc
  swap
  · exact ApplyFunPreRun.rtPre_applyFun b S x86 hin run so H hc
  exfalso
  obtain ⟨f0, _, _, _, init, -⟩ := b.boot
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
    rcases hs.2.2.2.2.2 _ _ rfl with h | h <;> cases h
  have nW : ¬ InWindow P τ.st n := fun h => by
    rw [(window_state S.prod hin h).2] at hc
    cases hc
  rcases here_followed b S hin (Nat.le_refl n) runs H nS nW with ⟨g, body⟩ | hp
  swap
  · rw [noCall_of_prop hp] at hc
    cases hc
  have F := S.facts g body.1
  have SF := S.fn g body.1
  obtain ⟨-, eC, pin, c0, cm, ma, pw, σs, pi, ci, ar0, w0, y, psT, lits, tr, i, hb, -⟩ := body
  obtain ⟨_, _, _, -, -, -, -, -, -, tp⟩ := id hb
  obtain ⟨hs, c, hcall, hcop⟩ := current_grow tp (by rw [F.prog]; exact hop)
  rcases EventTgt.rt_answer hcall (SF.table.noErr ci hs) (.inl ⟨.GrowStack, k, hcop, by nofun⟩) with
    ⟨kind, ws, hr⟩ | ⟨-, ho⟩
  · have e := c.eq
    rw [hr, hcop] at e
    exact grow_refused e
  · rw [hcop] at ho
    exact ho.callRt.elim (fun h => by cases h) (fun h => by cases h)

end Guard

end BeamcProofs.RouteB.Checker.RtOps
