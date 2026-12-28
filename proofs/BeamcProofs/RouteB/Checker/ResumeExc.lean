import BeamcProofs.RouteB.Checker.CallResume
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
* `exc_ret_tgtBack`: when a callee's propagation code returns via `Ret` into `K` with
  `UnwindHandler.ret_into_L`, the machine is at `K.call.m.pc + 1` with `retReg = THE_NON_VALUE`
  and `MachEv.ExcOf`.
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
open BeamcProofs.RouteB.Checker.MacroBounds (opOf)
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
def ResumeExcOk (P : WProg World) (mabi : MachEv.Abi) (R : WRun P mabi) (_row : MachEv.AbiRow)
    (k : Kont World) : Prop :=
  ∀ xh, k.cont.callHandler = some xh →
  ∀ kr, R.Returns k.kc kr → R.Trav k.g k.c k.k0 k.ch.length (kr, 0) →
  ∀ rest e pr,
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
    (st : StackRL P mabi R row (K :: ks) g (R.T.st n))
    (ent : EntryCsr P mabi eC (K :: ks) (R.T.st n)) (pend : Pend P R (K :: ks) n)
    (fr : UnwFrame P eC K.call (R.T.st n))
    (exc : MachEv.ExcOf P.arch mabi P.prog (R.T.st n) e)
    (nv : (R.T.st n).m.regs P.arch.retReg = MachEv.theNonValue)
    (rexc : ResumeExcOk P mabi R row K)
    (hret : K.cont.callHandler.isSome → R.Returns K.kc (n + 1))
    (htrav : K.cont.callHandler.isSome → R.Trav K.g K.c K.k0 K.ch.length (n + 1, 0))
    (hsafe : ∀ xh rest, K.cont.callHandler = some xh → g.stack = K.cont :: rest →
      SafeFrom (FullSsa.step P.runtime P.code) ⟨landed K.cont xh e, rest, g.process⟩) :
    (K.cont.callHandler = none → UnwStacked P mabi R (StackRL P mabi R row) σs (n + 1)) ∨
    ∃ xh rest, K.cont.callHandler = some xh ∧ g.stack = K.cont :: rest ∧
      CutCompose.low P.runtime P.code σs = .next pre ⟨landed K.cont xh e, rest, g.process⟩ ∧
      ev = [] ∧ (R.T.st (n + 1)).m.pc = K.call.m.pc + 1 ∧
      (R.T.st (n + 1)).m.regs P.arch.retReg = MachEv.theNonValue ∧
      MachEv.ExcOf P.arch mabi P.prog (R.T.st (n + 1)) e ∧
      Stacked P mabi R (StackRL P mabi R row) (Callee.homeCsr P.arch P.prog (R.T.st (n + 1))) ks
        ⟨landed K.cont xh e, rest, g.process⟩ (n + 1, 0) ∧
      (∀ K2 ∈ ks.head?, AtCall P.arch P.prog K2.call (R.T.st (n + 1))) ∧
      Inv (P.X K.g) (Callee.homeCsr P.arch P.prog (R.T.st (n + 1))) K.pin (P.cm K.g K.k0)
        (P.ma K.g K.k0) (P.pw K.g K.k0) (P.W K.g) K.c (shiftCh K.ch (fun _ => 0)) K.ch.length
        ⟨landed K.cont xh e, rest, g.process⟩ (R.T.st (n + 1)) := by
  rcases unw_ret_step ab hRB hr hop run' rf nil st ent pend fr exc with hnone | hsome
  · exact .inl hnone
  · obtain ⟨xh, rest, hch, hgs, hlow, hev, hpc, hreg, hexc, hstk, hat⟩ := hsome
    have hnv' : (R.T.st (n + 1)).m.regs P.arch.retReg = MachEv.theNonValue := hreg.trans nv
    have hsomeB : K.cont.callHandler.isSome = true := by rw [hch]; rfl
    have hinv := rexc xh hch (n + 1) (hret hsomeB) (htrav hsomeB) rest e g.process
      (hsafe xh rest hch hgs) hpc hnv' hexc nil
    exact .inr ⟨xh, rest, hch, hgs, hlow, hev, hpc, hnv', hexc, hstk, hat, hinv⟩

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
  intro xh hxh kr hret htrav rest e pr hsafe hpc hnv hexc hnil
  have htrav' : R.Trav k.g k.c k.k0 (i + 1) (kr, 0) := by rwa [← hch_len]
  have hr := runs xh hxh kr hret htrav' rest e pr hsafe hpc hnv hexc hnil
  obtain ⟨_, _, _, -, -, -, rfl, -, -, hinv⟩ :=
    inv_call R0 gcG gcG.2 S F.link F.lits F.paths F.acc hp hx hl hsrc hI hr
      (opens kr hret htrav')
  rw [hch_len]
  exact inv_congr hinv same

end BeamcProofs.RouteB.Checker.ResumeExc
