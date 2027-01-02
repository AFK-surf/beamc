import BeamcProofs.RouteB.Checker.CallResume
import BeamcProofs.RouteB.Checker.MacroWindow
import BeamcProofs.RouteB.Checker.OwnCheck
import BeamcProofs.RouteB.Checker.UnwindHandler

/-!
# The exception-return arm of `ResumeOk` (STEP-RAISED; LV)

`UnwindHandler.unw_ret_step` proves the target and stack side of returning from propagation code
into a caller `K` whose pending call carries a handler (`K.cont.callHandler = some xh`): the source
steps to `RaiseFrom.landed K.cont xh e`, the machine lands at `K.call.m.pc + 1` keeping `e`
(`MachEv.ExcOf`), and `CutWhole.Stacked` holds at `UnwindHandler.StackRL`.

What remained at the end of `UnwindHandler.lean` is the caller's `CutWalk.Inv` at that state —
the exception arm of `CutWhole.ResumeOk`:

* `ResumeExcOk`: `CutWhole.ResumeOk` for a caller whose pending call carries a handler
  (`k.cont.callHandler = some xh`) and whose callee returned with `THE_NON_VALUE` and a pending
  exception `e` (`e.stacktrace = .nil`, `MachEv.ExcOf`).
* `ResumeExcOk.of_noHandler`: trivially holds for any call with `callHandler = none`.
* `unw_ret_step_inv`: composes `UnwindHandler.unw_ret_step` with `ResumeExcOk` to deliver both
  `Stacked` at `StackRL` and the caller's `CutWalk.Inv` at `landed K.cont xh e` and
  `R.T.st (n + 1)`.
* `resumeExcOk_of_inv_call`: discharges `ResumeExcOk` from `CutWalk.Inv` at the call site via
  `CallMove.inv_call` and the caller's `CallRuns` at the raised edge (parameterizing the
  `CallDirect ... (some t)` raised-edge `CallEnd` premise until `try` admission lands in `main`).

This file is purely additive: it does not modify `CutWhole.ResumeOk`, `UnwindHandler`,
`CallResume`, or any extracted slice.
-/

namespace BeamcProofs.RouteB.Checker.ResumeExc

open Aeneas Aeneas.Std Result
open BeamcProofs.CertCheck.CallMove (CallRuns CallStat inv_call)
open BeamcProofs.CertCheck.CutChecked (inv_congr)
open BeamcProofs.CertCheck.CutWalk (Inv SlotOpens)
open BeamcProofs.RouteB.Checker (CPath Extends)
open BeamcProofs.RouteB.Checker.Callee (AtCall)
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.MacroBounds (AtFail InProp LocalCheck Raising opOf)
open BeamcProofs.RouteB.Checker.MacroWindow (ProducerOf resolver_ops tail_ops)
open BeamcProofs.RouteB.Checker.RaiseFrom (RaisesFrom landed)
open BeamcProofs.RouteB.Checker.RetClause (RetAbi)
open BeamcProofs.RouteB.Checker.UnwindHandler (StackRL unw_ret_step)
open BeamcProofs.RouteB.Checker.WalkPos (FnFacts)
open BeamcProofs.SsaSym.W (Reads)
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim
open BeamcProofs.Top (SafeFrom)

variable {World : Type} {P : WProg World} {mabi : MachEv.Abi} {R : WRun P mabi} {row : MachEv.AbiRow}

/-! ## The exception-return contract for one pending call -/

/-- **The exception-return arm of `CutWhole.ResumeOk`**: if `k`'s pending call carries a handler
`xh` and the callee unwinds into it with exception `e` (trace erased, `THE_NON_VALUE` in the return
register, `MachEv.ExcOf` pending at the caller's resume state), then the caller's `CutWalk.Inv`
holds at `⟨landed k.cont xh e, rest, pr⟩` and `R.T.st kr`. -/
def ResumeExcOk (P : WProg World) (mabi : MachEv.Abi) (R : WRun P mabi) (row : MachEv.AbiRow)
    (k : Kont World) : Prop :=
  ∀ xh, k.cont.callHandler = some xh →
  ∀ kr, R.Returns k.kc kr → R.Trav k.g k.c k.k0 k.ch.length (kr, 0) →
  ∀ rest e pr,
    TgtBack P mabi row k (R.T.st kr) →
    SafeFrom (FullSsa.step P.runtime P.code) ⟨landed k.cont xh e, rest, pr⟩ →
    (R.T.st kr).m.pc = k.call.m.pc + 1 →
    (R.T.st kr).m.regs P.arch.retReg = MachEv.theNonValue →
    MachEv.ExcOf P.arch mabi P.prog (R.T.st kr) e →
    e.stacktrace = .nil →
    Inv (P.X k.g) (Callee.homeCsr P.arch P.prog (R.T.st kr)) k.pin (P.cm k.g k.k0)
      (P.ma k.g k.k0) (P.pw k.g k.k0) (P.W k.g) k.c (shiftCh k.ch (fun _ => 0)) k.ch.length
      ⟨landed k.cont xh e, rest, pr⟩ (R.T.st kr)

/-- A call with no handler satisfies `ResumeExcOk` vacuously. -/
theorem ResumeExcOk.of_noHandler {k : Kont World} (h : k.cont.callHandler = none) :
    ResumeExcOk P mabi R row k := by
  intro xh hxh
  rw [h] at hxh
  cases hxh

/-! ## Composing `unw_ret_step` with `ResumeExcOk` -/

/-- **`UnwindHandler.unw_ret_step` with the caller's `Inv` on the handler arm**:
if `K.cont.callHandler = none`, the source stays and `UnwStacked` holds at `StackRL`;
if `K.cont.callHandler = some xh`, the source steps to `landed K.cont xh e`, the machine returns
to `K.call.m.pc + 1` with `THE_NON_VALUE` and `ExcOf`, `Stacked` holds at `StackRL`, **and**
the caller's `CutWalk.Inv` holds at `⟨landed K.cont xh e, rest, g.process⟩` and `R.T.st (n + 1)`. -/
theorem unw_ret_step_inv (ab : RetAbi P row) (hRB : R.B = MacroBounds.B P R.T.st)
    {n x x' : Nat} {σs g : State World} {pre : Trace} {e : Exception}
    {K : Kont World} {ks : List (Kont World)} {eC : Nat → BitVec 64} {ev : List (semM P mabi).Ev}
    (hr : opOf P (R.T.st n) = some .Ret) (hop : R.T.hop R.B R.E (n, x) ev (n + 1, x'))
    (run' : (R.T.st (n + 1)).outcome = .running)
    (rf : RaisesFrom P.runtime P.code σs pre e g) (nil : e.stacktrace = .nil)
    (safe : SafeFrom (FullSsa.step P.runtime P.code) σs)
    (st : StackRL P mabi R row (K :: ks) g (R.T.st n))
    (ent : EntryCsr P mabi eC (K :: ks) (R.T.st n)) (pend : Pend P R (K :: ks) n)
    (fr : UnwFrame P eC K.call (R.T.st n))
    (nv : (R.T.st n).m.regs P.arch.retReg = MachEv.theNonValue)
    (rexc : ResumeExcOk P mabi R row K)
    (hret : K.cont.callHandler.isSome → R.Returns K.kc (n + 1))
    (htrav : K.cont.callHandler.isSome → R.Trav K.g K.c K.k0 K.ch.length (n + 1, 0))
    (hsafe : ∀ xh rest, K.cont.callHandler = some xh → g.stack = K.cont :: rest →
      SafeFrom (FullSsa.step P.runtime P.code) ⟨landed K.cont xh e, rest, g.process⟩) :
    (K.cont.callHandler = none → UnwStacked P mabi R (StackRL P mabi R row) σs (n + 1)) ∧
    (∀ xh, K.cont.callHandler = some xh → MachEv.ExcOf P.arch mabi P.prog (R.T.st n) e →
      ∃ rest, g.stack = K.cont :: rest ∧
        CutCompose.low P.runtime P.code σs = .next pre ⟨landed K.cont xh e, rest, g.process⟩ ∧
        ev = [] ∧ (R.T.st (n + 1)).m.pc = K.call.m.pc + 1 ∧
        (R.T.st (n + 1)).m.regs P.arch.retReg = MachEv.theNonValue ∧
        MachEv.ExcOf P.arch mabi P.prog (R.T.st (n + 1)) e ∧
        Stacked P mabi R (StackRL P mabi R row) (Callee.homeCsr P.arch P.prog (R.T.st (n + 1))) ks
          ⟨landed K.cont xh e, rest, g.process⟩ (n + 1, 0) ∧
        (∀ K2 ∈ ks.head?, AtCall P.arch P.prog K2.call (R.T.st (n + 1))) ∧
        Inv (P.X K.g) (Callee.homeCsr P.arch P.prog (R.T.st (n + 1))) K.pin (P.cm K.g K.k0)
          (P.ma K.g K.k0) (P.pw K.g K.k0) (P.W K.g) K.c (shiftCh K.ch (fun _ => 0)) K.ch.length
          ⟨landed K.cont xh e, rest, g.process⟩ (R.T.st (n + 1))) := by
  have ⟨hnone, hsome⟩ := unw_ret_step ab hRB hr hop run' rf nil safe st ent pend fr
  refine ⟨hnone, fun xh hch exc => ?_⟩
  obtain ⟨rest, hgs, hlow, hev, hpc, hreg, hexc, htb, hstk, hat⟩ := hsome xh hch exc
  have hnv' : (R.T.st (n + 1)).m.regs P.arch.retReg = MachEv.theNonValue := hreg.trans nv
  have hsomeB : K.cont.callHandler.isSome = true := by rw [hch]; rfl
  have hinv := rexc xh hch (n + 1) (hret hsomeB) (htrav hsomeB) rest e g.process
    htb (hsafe xh rest hch hgs) hpc hnv' hexc nil
  exact ⟨rest, hgs, hlow, hev, hpc, hnv', hexc, hstk, hat, hinv⟩

/-! ## Discharging `ResumeExcOk` via `CallMove.inv_call` -/

/-- **`ResumeExcOk` from `CallMove.inv_call`**: given the caller's `CutWalk.Inv` at the call
step, `SlotOpens` at the return index, and the raised-edge `CallRuns` premise matching
`⟨landed k.cont xh e, rest, pr⟩`, the caller's `Inv` holds at `k.ch.length` for any handler
landing. The `runs` argument isolates the exact `CallDirect ... (some t)` raised-edge `CallEnd`
lemma that `try` admission will discharge. -/
theorem resumeExcOk_of_inv_call (R0 : Reads) (gcG : BeamcProofs.CertCheck.CutWalk.GcGrows)
    {g c k0 i : Nat} (F : FnFacts P g) (S : CallStat (P.X g))
    {π : Nat → Nat} {p : CPath} (hp : p ∈ P.paths g) (hx : Extends p c π i)
    (hl : i + 1 < p.shape.len) (hsrc : p.shape.src i = true)
    {k : Kont World} (hkg : k.g = g) (hkc : k.c = c) (hkk0 : k.k0 = k0)
    (hch_len : k.ch.length = i + 1)
    (same : ∀ m < i + 1, shiftCh k.ch (fun _ => 0) m = push π i (p.choice i) m)
    {σs : State World}
    (hI : Inv (P.X g) k.entryCsr k.pin (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g) c π i σs
      (R.T.st k.kc.1))
    (opens : ∀ kr, R.Returns k.kc kr → R.Trav g c k0 (i + 1) (kr, 0) →
      SlotOpens (P.X g) c (P.cm g k0) (push π i (p.choice i)) i (R.T.st kr))
    (runs : ∀ xh, k.cont.callHandler = some xh →
      ∀ kr, R.Returns k.kc kr → R.Trav g c k0 (i + 1) (kr, 0) →
      ∀ rest e pr,
        TgtBack P mabi row k (R.T.st kr) →
        SafeFrom (FullSsa.step P.runtime P.code) ⟨landed k.cont xh e, rest, pr⟩ →
        (R.T.st kr).m.pc = k.call.m.pc + 1 →
        (R.T.st kr).m.regs P.arch.retReg = MachEv.theNonValue →
        MachEv.ExcOf P.arch mabi P.prog (R.T.st kr) e →
        e.stacktrace = .nil →
        CallRuns (P.X g) k.entryCsr (Callee.homeCsr P.arch P.prog (R.T.st kr)) k.pin c
          (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g) (push π i (p.choice i)) i σs
          (R.T.st k.kc.1) (R.T.st kr) (fun _ σ' => σ' = ⟨landed k.cont xh e, rest, pr⟩)) :
    ResumeExcOk P mabi R row k := by
  subst hkg
  subst hkc
  subst hkk0
  intro xh hxh kr hret htrav rest e pr hback hsafe hpc hnv hexc hnil
  have htrav' : R.Trav k.g k.c k.k0 (i + 1) (kr, 0) := by rwa [← hch_len]
  have hr := runs xh hxh kr hret htrav' rest e pr hback hsafe hpc hnv hexc hnil
  obtain ⟨_, _, _, -, -, -, rfl, -, -, hinv⟩ :=
    inv_call R0 gcG gcG.2 S F.link F.lits F.paths F.acc hp hx hl hsrc hI hr
      (opens kr hret htrav')
  rw [hch_len]
  exact inv_congr hinv same

/-! ## Ruling out `Raising` after a `Ret` into a call with a local handler check -/

/-- A `Ret` step cannot leave position `n + 1` in propagation code (`InProp`), because `RunOp`
(after dropping the unconditional `Ret` disjunct) accepts neither `Ret` as a step nor a resolver
call landing at `Ret`. -/
theorem not_inProp_of_ret (hP : ProducerOf P) {n : Nat}
    (hin : BeamcProofs.Top.InLen R.T.len (n + 1)) (hr : opOf P (R.T.st n) = some .Ret) :
    ¬ InProp P R.T.st (n + 1) := by
  have hr_at : P.prog.opAt (R.T.st n).func (R.T.st n).m.pc = some .Ret := hr
  rintro (⟨i, hi, hu, hrun⟩ | ⟨i, hi, hle, hres, -⟩)
  · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | h_eq
    · obtain ⟨ops, hops, -, hro⟩ := hrun n hlt (Nat.lt_succ_self n)
      have hop : ops[(R.T.st n).m.pc]? = some .Ret := by
        simpa [MachEv.Prog.opAt, hops] using hr_at
      rcases hro with hprop | ⟨op, ho, hw, -⟩
      · generalize (R.T.st n).m.pc = pc0 at hop hprop
        generalize (R.T.st (n + 1)).m.pc = pc1 at hprop
        cases hprop with
        | cmp h _ _ | jcc h _ _ | label h | jmp h _ _ | movNV h _ _ | frameExit h _ _ =>
          rw [hop] at h; cases h
      · rw [hop] at ho
        cases ho
        cases hw
    · subst i
      rcases hu with (⟨l, ho, -, -⟩ | ⟨l, p, sp, ho, -, -⟩) | ⟨c, hcal, -⟩
      · have : P.prog.opAt (R.T.st n).func (R.T.st n).m.pc = some (.Jcc .Eq l) := ho
        rw [hr_at] at this
        cases this
      · have : P.prog.opAt (R.T.st n).func (R.T.st n).m.pc = some (.Jmp l) := ho
        rw [hr_at] at this
        cases this
      · simp [MachEv.AbiTable.calleeAt, hr_at] at hcal
  · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | h_eq
    · obtain rfl : n = i + 1 := by omega
      obtain ⟨⟨c, hcal, hcr⟩, q, hq, hshape⟩ := hres
      obtain ⟨-, hrow⟩ := BeamcProofs.Sim.F0.step_call' hcal (R.T.step i (hin.le (Nat.le_succ (i + 1))))
      unfold MachEv.RowSat at hrow
      obtain ⟨hstep, -⟩ := hrow
      rw [hP.next c hcr] at hstep
      obtain ⟨hpc, hfn, -⟩ := hstep
      obtain ⟨ops, hops⟩ : ∃ ops, P.prog.funcs[(R.T.st i).func]? = some ops := by
        cases hf : P.prog.funcs[(R.T.st i).func]? with
        | some ops => exact ⟨ops, rfl⟩
        | none => simp [MachEv.AbiTable.calleeAt, MachEv.Prog.opAt, hf] at hcal
      have hmf := hP.ops _ _ hops
      subst hmf
      have hcmp : (P.W (R.T.st i).func).mf.ops.val[q.val + 1]? =
          some (.CmpRI (P.W (R.T.st i).func).p0.ri.cret 0#i32) := by
        rcases hshape with h | h
        · obtain ⟨_, _, hc, -, -⟩ := resolver_ops h; exact hc
        · obtain ⟨_, _, hc, -, -, -⟩ := tail_ops h; exact hc
      have hret' : (P.W (R.T.st i).func).mf.ops.val[q.val + 1]? = some .Ret := by
        have := hr_at
        rw [hfn, hpc, hq] at this
        simpa [MachEv.Prog.opAt, hops] using this
      rw [hcmp] at hret'
      cases hret'
    · subst i
      obtain ⟨⟨c, hcal, -⟩, -⟩ := hres
      simp [MachEv.AbiTable.calleeAt, hr_at] at hcal

/-- A state at `pc + 1` where the call at `pc` has a local handler check (`LocalCheck`) is not
`AtFail` (its branch does not jump to a propagation block). -/
theorem not_atFail_of_localCheck (hP : ProducerOf P) {s : MachEv.State World} {pc : Nat}
    (hlc : LocalCheck P s.func pc) (hpc : s.m.pc = pc + 1) : ¬ AtFail P s := by
  rintro ⟨-, q, l, imm, (K | ⟨rfl, -, -⟩), hq, hop, -⟩
  · have heq : q.val = pc := by omega
    rw [← heq] at hlc
    exact OwnCheck.not_localCheck_of_checkAt K hlc
  · rcases hlc with ⟨q', -, hq', ho, -, -⟩ | ⟨r, n, l_chk, q1, l', _, hlbl, _, _, _, _⟩
    · obtain ⟨op1, -, -, h1, -, hcmp, -, -⟩ := BeamcProofs.Top.CutCallProp.ownCheckAt_inv ho
      rw [BeamcProofs.Ssa.deref_val] at h1
      unfold opOf MachEv.Prog.opAt at hop
      cases hops : P.prog.funcs[s.func]? with
      | none => simp [hops] at hop
      | some ops =>
        have hmf := hP.ops _ _ hops
        subst hmf
        rw [hops] at hop
        change (P.W s.func).mf.ops.val[s.m.pc]? = some (.CmpRI (P.W s.func).p0.ri.cret 0#i32) at hop
        have hop' : (P.W s.func).mf.ops.val[q'.val + 1]? = some (.CmpRI (P.W s.func).p0.ri.cret 0#i32) := by
          rw [hq', show pc + 1 = s.m.pc from hpc.symm]; exact hop
        rw [hop'] at h1
        cases Option.some.inj h1
        unfold BeamcCore.CertCheck.mach_verify.segprod.is_cmp_value
          BeamcCore.CertCheck.abi.TERM_THE_NON_VALUE at hcmp
        simp only [↓reduceIte, Aeneas.Std.lift, Std.bind_ok, Aeneas.Std.IScalar.cast,
          Aeneas.Std.IScalar.hcast, Aeneas.Std.Result.ok.injEq] at hcmp
        exact absurd hcmp (by decide)
    · unfold opOf MachEv.Prog.opAt at hop
      cases hops : P.prog.funcs[s.func]? with
      | none => simp [hops] at hop
      | some ops =>
        have hmf := hP.ops _ _ hops
        subst hmf
        rw [hops] at hop
        change (P.W s.func).mf.ops.val[s.m.pc]? = some (.CmpRI (P.W s.func).p0.ri.cret 0#i32) at hop
        rw [hpc] at hop
        rw [hlbl] at hop
        cases hop

/-- After a `Ret` step, `Raising` holds at `n + 1` only if `AtFail` holds there. -/
theorem not_raising_of_ret (hP : ProducerOf P) {n : Nat}
    (hin : BeamcProofs.Top.InLen R.T.len (n + 1)) (hr : opOf P (R.T.st n) = some .Ret)
    (hnf : ¬ AtFail P (R.T.st (n + 1))) : ¬ Raising P R.T.st (n + 1) := by
  rintro (hprop | haf | ⟨m, hm, h⟩)
  · exact not_inProp_of_ret hP hin hr hprop
  · exact hnf haf
  · obtain rfl : n = m := by omega
    rcases h with ⟨-, _, _, _, -, -, ho, -⟩ | ⟨sp, ho⟩
    · rw [hr] at ho
      cases ho
    · rw [hr] at ho
      cases ho

/-- Returning from propagation code (`Ret`) into a call with a local handler check (`LocalCheck`)
lands outside `Raising`. -/
theorem not_raising_of_ret_local (hP : ProducerOf P) {n pc : Nat}
    (hin : BeamcProofs.Top.InLen R.T.len (n + 1)) (hr : opOf P (R.T.st n) = some .Ret)
    (hlc : LocalCheck P (R.T.st (n + 1)).func pc) (hpc : (R.T.st (n + 1)).m.pc = pc + 1) :
    ¬ Raising P R.T.st (n + 1) :=
  not_raising_of_ret hP hin hr (not_atFail_of_localCheck hP hlc hpc)

end BeamcProofs.RouteB.Checker.ResumeExc
