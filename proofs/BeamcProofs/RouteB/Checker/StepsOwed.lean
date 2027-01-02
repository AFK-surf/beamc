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
import BeamcProofs.RouteB.Checker.RtOutFunArity
import BeamcProofs.RouteB.Checker.RtOutNifStart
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

namespace BeamcProofs.RouteB.Checker.StepsOwed

open Aeneas Aeneas.Std Result
open BeamcCore.CertCheck
open BeamcProofs.CertCheck.CutChecked
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.RouteB.Checker.BarTgtRun (SafeCalls resume_run retsOpen_self)
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.CutWholeBootRun
open BeamcProofs.RouteB.Checker.CutWholeRuns
open BeamcProofs.RouteB.Checker.FollowRun
open BeamcProofs.RouteB.Checker.FollowStub
open BeamcProofs.RouteB.Checker.GcBifRun (BifStat)
open BeamcProofs.RouteB.Checker.GcRun (epochOpens_self)
open BeamcProofs.RouteB.Checker.GcStubRun (StubStat)
open BeamcProofs.RouteB.Checker.HeapMovesRun (MoveStat)
open BeamcProofs.RouteB.Checker.HopLimit (hopRun_of)
open BeamcProofs.RouteB.Checker.HopMachOf (SegStat)
open BeamcProofs.RouteB.Checker.MidState (movePc)
open BeamcProofs.RouteB.Checker.RtcallClause (RtAt RtOut)
open BeamcProofs.RouteB.Checker.RunGuard (CodeStatic)
open BeamcProofs.RouteB.Checker.StackRun
open BeamcProofs.RouteB.Checker.StepsRun
open BeamcProofs.RouteB.Checker.StoreRun (RunHere StubStore hereAll)
open BeamcProofs.RouteB.Checker.StubRun (stubStore_of)
open BeamcProofs.RouteB.Checker.WholeStep
open BeamcProofs.Sim.F0.AbiWitness (abiReal)
open BeamcProofs.Opt.FullPassSound (eraseInternalEvents)
open BeamcProofs.SsaSym (Sigs)
open BeamcProofs.SsaSym.Ext (ResVia Quiet AtBarrier ProcKeep)
open BeamcProofs.SsaSym.W (Reads)
open BeamcProofs.Top (Traj InLen)
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim

variable {World : Type}

variable {P : WProg World} {s0 : MachEv.State World} {σ0 : State World} {row : MachEv.AbiRow} {sigs : Sigs}
  {dep : Nat → Nat → Bool} {fl : Nat → Nat → beamc_core.mach.Cond → Bool} {cert : MachRel.Cert}

/-- **`RunsOwe.steps`** at a run `τ` of which it is known what its steps did. -/
theorem steps_owed (R0 : Reads) (S : ∀ cm ma pw, ProgStat (withProph P cm ma pw) abiReal row sigs)
    (b : Boot P abiReal cert s0 σ0) (G : ∀ g, g < P.nfun → MoveStat P g) (H : ∀ g, g < P.nfun → StubStat P g)
    (B : ∀ g, g < P.nfun → BifStat P g) (SS : ∀ g, g < P.nfun → SegStat P g) (cs : CodeStatic P.prog P.tbl dep fl)
    (x86 : P.arch = MachEv.Arch.x86) (frame : ∀ g, g < P.nfun → P.prog.frameSize g = (P.W g).mf.frame_size.val)
    (prop : ∀ g, g < P.nfun → ∀ ci m (cl : BeamcProofs.CertCheck.SegprodTrace.Call (P.W g).mf (P.W g).sigs
        (P.W g).atoms), (P.W g).C ci m = some cl → ∀ n, cl.op = .CallRt .Raise n →
      ∃ (ops : List beamc_core.mach.MachOp) (pcs : List Nat) (l : U32), pcs.length ∈ P.ulens ∧
        P.prog.funcs[g]? = some ops ∧ CutUnwind.PropCode P.arch P.prog g ops pcs ∧ pcs[0]? = some (cl.pos.val + 1) ∧
        ops[cl.pos.val + 1]? = some (.Jmp l))
    {τ : Traj (edgeW P abiReal) s0} (so : SoFar σ0 τ)
    (CS : CallersRun.CallersStat P) {names : List String}
    (BL : RtOutRun.BifLink P names σ0.process.pid) (SC : RtOutSend.SendCode P) (BK : GuardPreRun.BifKeys P)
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
    StepsOwe (selfRun τ) row := by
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
  -- the static facts read none of the prophecies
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
    ⟨BL.atoms, BL.rtNames, BL.exports, BL.notApply, BL.apart, BL.code, BL.res, BL.xret0⟩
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
    CallersRun.callers_run S0 CS init.2.2.1 init.2.1 (fun k hk => by
      obtain ⟨_, _, _, h⟩ := so.before k hk
      exact h k (Nat.le_refl k)) so.stub (fun i hi hr hp nt => so.xret i hi hr hp (.inl nt)) hin hc nq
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
  -- what a plain step owes, whether or not the source waits at a tail BIF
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
          intro _ pi ci ar0 w0 t y psT ps' lits ar ar2 st st2 cur cur2 step op imm args cl f n hCall ct kr ret trav' back
            ts vs _ one hretW
          have hin_kr : InLen τ.len kr := fun m hm => by
            have := ret.2.1
            have := ret.2.2.2.2.2 (kr - 1) (by omega) m hm
            omega
          have hkr := here kr hin_kr back.2.1.running
          have hopP : (selfProg τ).prog.opAt g cl.pos.val = some (.CallFunc f n) := by
            simp only [MachEv.Prog.opAt, (S1.fn g hg).table.code, Option.bind_eq_bind, Option.bind_some]
            exact cl.atOp.trans (congrArg some hCall.isCall)
          have hdep_kr : dep g (τ.st kr).m.pc = true := by
            have hpc_kr : (τ.st kr).m.pc = cl.pos.val + 1 := back.2.1.pc
            rw [hpc_kr]
            exact (cs.run.depth.next g cl.pos.val _ hopP (by unfold BeamcProofs.Top.DepthKeeping; simp)).trans
              (cs.run.depth.callFunc g cl.pos.val f n hopP)
          have hst_lim := BeamcProofs.RouteB.Checker.BarTgtRun.stack_between (R := selfRun τ) (m := k.1)
            (show k.1 ≤ kr by have := ret.2.1; omega) hin_kr
          have hsp_kr : (τ.st kr).m.regs MachEv.Arch.x86.spReg = (τ.st k.1).m.regs MachEv.Arch.x86.spReg := by
            have hsp0 : (τ.st kr).m.regs P.arch.spReg = (τ.st k.1).m.regs P.arch.spReg := back.2.1.sp
            rwa [x86] at hsp0
          have hfk_kr : (τ.st kr).func = g := back.2.1.func.trans hf
          have hstOk : BeamcProofs.RouteB.Checker.BarTgtRun.BarStackOk (selfProg τ) g cl.pos.val (τ.st k.1) := by
            have hfl := hkr.probe.floor
            have hen := hkr.probe.entry
            have ht := hkr.frames.chain.top
            unfold BeamcProofs.RouteB.Checker.RunFrames.entrySlot at hen ht
            rw [hfk_kr, hdep_kr, ite_eq_left rfl] at hen ht
            have hfit := cs.probe.fits g
            refine ⟨?_, ?_⟩
            · have hlo : (τ.st k.1).stackLo = (τ.st kr).stackLo := hst_lim.2.symm
              change (τ.st k.1).stackLo.toNat ≤ ((τ.st k.1).m.regs MachEv.Arch.x86.spReg).toNat
              rw [hlo, ← hsp_kr]; omega
            · intro off hoff
              have hhi : (τ.st k.1).stackTop = (τ.st kr).stackTop := hst_lim.1.symm
              cases hr : (selfProg τ).prog.stackRoots g (cl.pos.val + 1) with
              | none => simp [hr] at hoff
              | some l =>
                rw [hr] at hoff
                have hle := S1.ret.fc.slots g (cl.pos.val + 1) l hr _ hoff _ rfl
                change ((τ.st k.1).m.regs MachEv.Arch.x86.spReg).toNat + off + 8 ≤ (τ.st k.1).stackTop.toNat
                rw [hhi, ← hsp_kr]
                change _ + _ ≤ _ at hle
                have hq : (selfProg τ).prog.frameSize g = P.prog.frameSize g := rfl
                rw [hq] at hle
                omega
          exact resume_run R0 CutStepGlue.gcGrows S1 rs x86 hg (G1 g hg) (B1 g hg) (H1 g hg).mf (frame g hg)
            safeC (epochOpens_self R0 τ) (retsOpen_self τ) hCall ret trav' back one hretW hstOk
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
          RaiseHere.unwStacked_raise S1 rs x86 hg (frame g hg) cs here1 hop A he br stack hs.2.1 hs.2.2 run pk hsafe at_ read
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
        funArity := fun hk ci y cl A hnfa he next_of ra => by
          have hl : i + 1 < p.shape.len := by
            have h1 := hx.2.1
            by_contra h
            exact (lastNoCall_of S1.trace g p hp).2 (by rw [show p.shape.len - 1 = i by omega]; exact hk)
          exact RtOutFunArity.out_funArity R0 S1 rs x86 hg (G1 g hg) (B1 g hg) (H1 g hg).mf (frame g hg) cs
            (epochOpens_self R0 τ) (retsOpen_self τ) PO1 init0 here1 hop trav ep hI hp hx hl hk arm stack
            hs.2.1 hs.2.2 A hnfa he next_of ra hsafe
        out := fun hk ci y cl σ1 tr1 A hna hnfa he ra run er1 stop pk => by
          have hl : i + 1 < p.shape.len := by
            have h1 := hx.2.1
            by_contra h
            exact (lastNoCall_of S1.trace g p hp).2 (by rw [show p.shape.len - 1 = i by omega]; exact hk)
          by_cases hnns : BeamcProofs.RouteB.Checker.CallResume.NotNifStart cl
          swap
          · exact RtOutNifStart.out_nifStart R0 S1 rs x86 hg (G1 g hg) (B1 g hg) (H1 g hg).mf (frame g hg) cs
              (epochOpens_self R0 τ) (retsOpen_self τ) PO1
              (fun m hin => by
                change P.runtime.FetchApart (τ.st m).proc.pid P.prog.f0Adm
                rw [pids m hin, MachEv.Prog.f0Adm_eq_link BL.atoms]
                exact BL.apart)
              init0 here1 hop trav ep hI hp hx hl hk arm stack
              A hnns he ra run stop pk
          have hl : i + 1 < p.shape.len := by
            have h1 := hx.2.1
            by_contra h
            exact (lastNoCall_of S1.trace g p hp).2 (by rw [show p.shape.len - 1 = i by omega]; exact hk)
          rcases A.op with ⟨f, n, e⟩ | ⟨sym, n, e, h1, h2⟩
          swap
          · rcases RtOps.rt_owed (S1.fn g hg).table A hna (fun f pc s sp h => by
              rw [(S1.shared g hg).2.1] at h
              exact ops f pc s sp h) e h1 h2 with rfl | rfl | rfl | rfl | rfl
            · exact RtOutMakeFun.out_makeFun R0 S1 rs x86 hg (G1 g hg) (B1 g hg) (H1 g hg).mf (frame g hg) cs
                (epochOpens_self R0 τ) (retsOpen_self τ) MF1 init0 here1 hop trav ep hI hp hx hl hk arm stack A he ra
                run stop pk e
            · exact RtOutSend.out_send R0 S1 rs x86 hg (G1 g hg) (B1 g hg) (H1 g hg).mf (frame g hg) cs
                (epochOpens_self R0 τ) (retsOpen_self τ) BL1 SC1 pids here1 callers hop trav ep hI hp hx hl hk arm
                stack hs.2.1 hs.2.2 A he ra run stop pk e
            · have hopP : P.prog.opAt g cl.pos.val = some (.CallRt .ApplyMfa n) := by
                simp only [MachEv.Prog.opAt, (S0.fn g hg).table.code, Option.bind_eq_bind, Option.bind_some]
                exact e ▸ cl.atOp
              have AL0 := AL g cl.pos.val n (.inl hopP)
              have AL1 : RtOutApplyMfa.ApplyLink (selfProg τ) exportOf :=
                ⟨AL0.nonzero, AL0.function, AL0.missing, AL0.applies, AL0.code0, AL0.lambda, AL0.code, AL0.rows,
                  AL0.codeFun, AL0.rowsFun, AL0.codePacked, AL0.rowsPacked⟩
              exact RtOutApplyEnter.out_applyMfa R0 S1 rs x86 hg (G1 g hg) (B1 g hg) (H1 g hg).mf (frame g hg) cs
                (epochOpens_self R0 τ) (retsOpen_self τ) BL1 pids K1 AL1 init0 here1 callers hop trav ep hI hp hx hl hk
                arm stack A he ra run stop pk e er1 hs.2.1 hs.2.2
                (fun f hf' fn pc r => regions_run rfl b S0 G cs x86 frame stub so hin' hf' fn pc r)
                fun r n h => by
                  rcases CS.ind g (cl.pos.val + 3) r n h with ⟨-, f', n', h0, -⟩ | ⟨_, ⟨q, l, hq, hck⟩, -⟩
                  · rw [show cl.pos.val + 3 - 3 = cl.pos.val by omega] at h0
                    rw [hopP] at h0; cases h0
                  · rw [← hq]; exact BeamcProofs.RouteB.Checker.OwnCheck.not_localCheck_of_checkAt hck
            · exact RtOutExc.out_prim R0 S1 rs x86 hg (G1 g hg) (B1 g hg) (H1 g hg).mf (frame g hg) (CS.next g hg) cs
                (epochOpens_self R0 τ) (retsOpen_self τ) PO1 init0 callers here1 hop trav ep hI hp hx hl hk arm stack
                hs.2.1 hs.2.2 A he ra run stop pk e hnfa hnns
            · have hopP : P.prog.opAt g cl.pos.val = some (.CallRt .ApplyFun n) := by
                simp only [MachEv.Prog.opAt, (S0.fn g hg).table.code, Option.bind_eq_bind, Option.bind_some]
                exact e ▸ cl.atOp
              have AL0 := AL g cl.pos.val n (.inr (.inl hopP))
              have AL1 : RtOutApplyMfa.ApplyLink (selfProg τ) exportOf :=
                ⟨AL0.nonzero, AL0.function, AL0.missing, AL0.applies, AL0.code0, AL0.lambda, AL0.code, AL0.rows,
                  AL0.codeFun, AL0.rowsFun, AL0.codePacked, AL0.rowsPacked⟩
              exact RtOutApplyFun.out_applyFun R0 S1 rs x86 hg (G1 g hg) (B1 g hg) (H1 g hg).mf (frame g hg) cs
                (epochOpens_self R0 τ) (retsOpen_self τ) BL1 pids K1 AL1 init0 here1 callers hop trav ep hI hp hx hl hk
                arm stack A he ra run stop pk e er1 hs.2.1 hs.2.2
                (fun f hf' fn pc r => regions_run rfl b S0 G cs x86 frame stub so hin' hf' fn pc r)
                fun r n h => by
                  rcases CS.ind g (cl.pos.val + 3) r n h with ⟨-, f', n', h0, -⟩ | ⟨_, ⟨q, l, hq, hck⟩, -⟩
                  · rw [show cl.pos.val + 3 - 3 = cl.pos.val by omega] at h0
                    rw [hopP] at h0; cases h0
                  · rw [← hq]; exact BeamcProofs.RouteB.Checker.OwnCheck.not_localCheck_of_checkAt hck
          rcases RtOutRun.thunk_of_call S1 hg (G1 g hg) A e with h | h
          · exact RtOutRun.out_direct R0 S1 rs x86 hg (G1 g hg) (B1 g hg) (H1 g hg).mf (frame g hg) cs
              (epochOpens_self R0 τ) (retsOpen_self τ) BL1 pids BK1 init0 here1 callers hop trav ep hI hp hx hl hk arm
              stack hs.2.1 hs.2.2 A he ra run stop pk e h
          · by_cases hbif : ∀ op imm xs roots ws, cl.r = .Ok (.Step (.Barrier op imm xs roots) ws) →
                op = mach_verify.segprod.B_CALL_BIF
            · obtain ⟨hs0, a, barOp, imm0, xs, ro, ha, hk_bar, -⟩ := A.bar
              by_cases hcb : barOp = mach_verify.segprod.B_CALL_BIF
              · exact RtOutResolver.out_resolver R0 S1 rs x86 hg (G1 g hg) (B1 g hg) (H1 g hg).mf (frame g hg) cs
                  (epochOpens_self R0 τ) (retsOpen_self τ) BL1 pids K1 init0 here1 callers hop trav ep hI hp hx hl hk arm
                  stack hs.2.1 hs.2.2 A he ra run stop pk e h hbif (by
                    intro a' barOp' imm' xs' ro' hst' hk'
                    simp [List.getElem?_eq_getElem hs0, ha] at hst'
                    rw [← hst', hk_bar] at hk'
                    cases hk'
                    exact hcb)
              · have hopP : P.prog.opAt g cl.pos.val = some (.CallFunc f n) := by
                  simp only [MachEv.Prog.opAt, (S0.fn g hg).table.code, Option.bind_eq_bind, Option.bind_some]
                  exact e ▸ cl.atOp
                have AL0 := AL g cl.pos.val n (.inr (.inr (.inr ⟨f, hopP, S1.thunk f h⟩)))
                have AL1 : RtOutApplyMfa.ApplyLink (selfProg τ) exportOf :=
                  ⟨AL0.nonzero, AL0.function, AL0.missing, AL0.applies, AL0.code0, AL0.lambda, AL0.code, AL0.rows,
                    AL0.codeFun, AL0.rowsFun, AL0.codePacked, AL0.rowsPacked⟩
                exact RtOutApplyMfa.out_staticTail R0 S1 rs x86 hg (G1 g hg) (B1 g hg) (H1 g hg).mf (frame g hg) cs
                  (epochOpens_self R0 τ) (retsOpen_self τ) BL1 pids K1 AL1 init0 here1 callers hop trav ep hI hp hx hl hk arm
                  stack hs.2.1 hs.2.2 A he ra run stop pk e h hbif (by
                    intro a' barOp' imm' xs' ro' hst' hk'
                    simp [List.getElem?_eq_getElem hs0, ha] at hst'
                    rw [← hst', hk_bar] at hk'
                    cases hk'
                    exact hcb)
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
              have AL0 := AL g cl.pos.val n (.inr (.inr (.inl ⟨hg, ci, _, cl, _, n, op, imm, xs, roots, ws,
                A.call, rfl, e, h, hr, hexp⟩)))
              have AL1 : RtOutApplyMfa.ApplyLink (selfProg τ) exportOf :=
                ⟨AL0.nonzero, AL0.function, AL0.missing, AL0.applies, AL0.code0, AL0.lambda, AL0.code, AL0.rows,
                  AL0.codeFun, AL0.rowsFun, AL0.codePacked, AL0.rowsPacked⟩
              have eop := cl.eq
              rw [hr, e] at eop
              obtain ⟨_, _, _, _, _, -, -, -, -, -, -, hrc, -, ⟨tramp, htr, himm⟩, -⟩ :=
                BeamcProofs.RouteB.E2.one_op_applyMfaPacked_export_barrier h eop hexp
              have hrest := (((S0.fn g hg).table.inv ci A.bar.1).ok _ _ A.call).pb.2.trans (one_op_ext cl.eq).rest
              have hrc_p0 : mach_verify.segprod.resolver_call_at (P.W g).p0 (P.W g).mf cl.pos = ok true :=
                BeamcProofs.RouteB.Checker.AbsorbedOf.resolver_call_at_congr hrest hrc
              have htr_p0 : mach_verify.segprod.resolver_tramp_at (P.W g).p0 (P.W g).mf cl.pos = ok tramp :=
                (BeamcProofs.RouteB.Checker.AbsorbedOf.resolver_tramp_at_congr hrest).symm.trans htr
              exact RtOutApplyEnter.out_packedExport R0 S1 rs x86 hg (G1 g hg) (B1 g hg) (H1 g hg).mf (frame g hg) cs
                (epochOpens_self R0 τ) (retsOpen_self τ) BL1 pids K1 AL1 init0 here1 callers hop trav ep hI hp hx hl hk
                arm stack A he ra run stop pk e h hr hexp er1 hs.2.1 hs.2.2
                (fun f hf' fn pc r => regions_run rfl b S0 G cs x86 frame stub so hin' hf' fn pc r)
                (fun hnoTramp r n hopI => by
                  have htr_f : tramp = false := by cases tramp <;> simp_all
                  subst htr_f
                  rcases CS.ind g (cl.pos.val + 3) r n hopI with ⟨-, -, -, -, l_rerr, hlr, hne_pb⟩ | ⟨_, ⟨q, l, hq, hck⟩, -⟩
                  · have hj : (P.W g).mf.ops.val[cl.pos.val + 2]? = some (.Jcc .Eq l_rerr) := by
                      simp only [MachEv.Prog.opAt, (S0.fn g hg).table.code, Option.bind_eq_bind, Option.bind_some] at hlr
                      simpa [show cl.pos.val + 3 - 1 = cl.pos.val + 2 by omega] using hlr
                    rcases BeamcProofs.RouteB.Checker.ResolverTgt.resolver_prop hrc_p0 hj with hpb | htr_t
                    · exact absurd hpb hne_pb
                    · exact absurd (htr_p0.symm.trans htr_t) (by decide)
                  · rw [← hq]; exact BeamcProofs.RouteB.Checker.OwnCheck.not_localCheck_of_checkAt hck)
                (fun hTramp r n hopI => by
                  have htr_t : tramp = true := by cases tramp <;> simp_all
                  subst htr_t
                  rcases CS.ind g (cl.pos.val + 3) r n hopI with ⟨hlc, -⟩ | ⟨_, ⟨q, l, hq, hck⟩, -⟩
                  · exact hlc
                  · obtain ⟨_, l_chk, _, _, _, _, _, o4, -⟩ :=
                      BeamcProofs.RouteB.Checker.MacroWindow.tramp_ops htr_p0
                    obtain ⟨_, _, o1, -⟩ := hck.cmp
                    rw [hq] at o1
                    rw [o1] at o4; cases o4) }
  · intro g eC pin c π i σs k ev k' ks k0 hg trav ep hI hleft hs hop p hp hx arm
    obtain ⟨_, stack, -⟩ := hs.1
    exact exits g eC pin c π i σs k ev k' ks k0 _ hg trav ep hI stack hop p hp hx arm

end BeamcProofs.RouteB.Checker.StepsOwed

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
