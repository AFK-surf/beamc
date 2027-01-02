import BeamcProofs.RouteB.Checker.RaiseLand
import BeamcProofs.RouteB.Checker.UnwindStack

/-!
# Landing in a caller's handler when an exception unwinds across frames (STEP-RAISED; LV)

`UnwindStack.unw_ret` returns through a call with no handler (`StackRun.StackR` carries
`CutUnwindEntry.NoHandlers`). When `try` is admitted, a pending call may carry a handler
(`c.callHandler = some x`), and the stack relation keeps `RaiseLand.StackLand` instead of
`NoHandlers`:

* `StackRL`: `StackRun.StackR` with `RaiseLand.StackLand P.code σs` in place of `NoHandlers σs`;
  `StackRL.of_stackR` is the case with no handler.
* `ret_exc`: a `Ret` into a caller keeps the pending exception (`MachEv.ExcOf`) and restores the
  callee-saved registers to `eC`.
* `unw_ret_step`: at the propagation code's `Ret` into a caller `K` with `StackRL`, either:
  - `K.cont.callHandler = none`: the source stays, the machine pops one frame, and
    `CutWhole.UnwStacked` holds at `StackRL` for `n + 1` (generalizing `UnwindStack.unw_ret`);
  - `K.cont.callHandler = some x`: the source takes the one step to `RaiseFrom.landed K.cont x e`
    (`RaisesFrom.lands`), the machine returns to `K.call.m.pc + 1` keeping `e` and restoring `eC`
    in the callee-saved registers, and `Stacked` at `StackRL` holds there (including
    `RaiseLand.held_lands`, `WorldAhead.Ahead`, `RetChain`, `EntryCsr`, `Pend`, and `AtCall` for
    the caller below).

What remains for the `try` admission PR is `ResumeOk`'s exception arm: showing the caller's `Inv`
holds at `landed K.cont x e` and `R.T.st (n + 1)` at `K.call.m.pc + 1`.
-/

namespace BeamcProofs.RouteB.Checker.UnwindHandler

open Aeneas Aeneas.Std Result
open BeamcProofs.CertCheck.CaughtPos (Held)
open BeamcProofs.RouteB.Checker.Callee
open BeamcProofs.RouteB.Checker.CutUnwind
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.MacroBounds (opOf)
open BeamcProofs.RouteB.Checker.Pending
open BeamcProofs.RouteB.Checker.RaiseFrom (RaisesFrom landed)
open BeamcProofs.RouteB.Checker.RaiseLand (StackLand held_lands)
open BeamcProofs.RouteB.Checker.RetClause (RetAbi)
open BeamcProofs.RouteB.Checker.StackRun (StackR)
open BeamcProofs.RouteB.Checker.UnwindStack (regs_ret)
open BeamcProofs.Top (InLen)
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim

variable {World : Type} {P : WProg World} {mabi : MachEv.Abi} {R : WRun P mabi} {row : MachEv.AbiRow}

/-! ## The stack relation allowing pending handlers -/

/-- **`StackRun.StackR` with `RaiseLand.StackLand` in place of `NoHandlers`**: pending calls may
carry exception handlers, each ahead of its landing (`CaughtPos.LandPos`). -/
def StackRL (P : WProg World) (mabi : MachEv.Abi) (R : WRun P mabi) (row : MachEv.AbiRow)
    (ks : List (Kont World)) (σs : State World) (σt : MachEv.State World) : Prop :=
  (σt.outcome = .running ∧ σt.proc.pendingExit = none) ∧
    CalleeRun.StackK P mabi R row (CalleeRun.SiteOk P.arch mabi P.prog) (AtCall P.arch P.prog) ks σs σt ∧
    BeamcProofs.CertCheck.WorldAhead.Ahead P.runtime P.arch P.prog σs σt ∧ RetChain P ks σt.func ∧
    StackLand P.code σs ∧ Held P.arch mabi P.prog P.code σs σt

/-- Every state under `StackR` satisfies `StackRL`. -/
theorem StackRL.of_stackR {ks : List (Kont World)} {σs : State World} {σt : MachEv.State World}
    (h : StackR P mabi R row ks σs σt) : StackRL P mabi R row ks σs σt :=
  h

/-- A state under `StackRL` is running with no pending exit. -/
theorem StackRL.running {ks : List (Kont World)} {σs : State World} {σt : MachEv.State World}
    (h : StackRL P mabi R row ks σs σt) : σt.outcome = .running ∧ σt.proc.pendingExit = none :=
  h.1

/-! ## `Ret` keeps the pending exception -/

/-- A `Ret` into a caller keeps the pending exception (`MachEv.ExcOf`), its memory, its heap
register and its process. -/
theorem ret_exc (rk : RetKeeps P.arch) {s s' : MachEv.State World} {tr : Trace}
    (hop : P.prog.opAt s.func s.m.pc = some .Ret)
    (e : MachEvStep P.arch mabi P.prog P.tbl P.runtime s tr s')
    {fr : MachFrame} {rest : List MachFrame} (_hfr : s.frames = fr :: rest)
    (run' : s'.outcome = .running) :
    s'.m.mem = s.m.mem ∧ s'.m.regs P.arch.heapReg = s.m.regs P.arch.heapReg ∧ s'.proc = s.proc ∧
      ∀ ex, MachEv.ExcOf P.arch mabi P.prog s ex → MachEv.ExcOf P.arch mabi P.prog s' ex := by
  have hproc := AheadStay.proc_off e (RetMach.ret_off hop)
  obtain ⟨-, h1⟩ := PProp.step_ret e hop
  rcases h1 with ⟨fr', rest', hf, -, -, post⟩ | ⟨hf0, out⟩
  · have hh := rk P.arch.heapReg (.inr (.inr rfl))
    have hmem : s'.m.mem = s.m.mem := post.2.2.1
    have hheap : s'.m.regs P.arch.heapReg = s.m.regs P.arch.heapReg := post.2.1 _ hh.1 hh.2.1
    exact ⟨hmem, hheap, hproc, fun _ hex => (excOf_congr hmem hheap hproc).2 hex⟩
  · rw [out] at run'
    cases run'

/-! ## Returning from a propagation code into a caller with or without a handler -/

section Ret
variable (ab : RetAbi P row) (hRB : R.B = MacroBounds.B P R.T.st)
include ab hRB

/-- The helper shared by both branches: `RetMach.ret_into` over `StackRL`. -/
private theorem ret_into_L {σt s' : MachEv.State World} {tr : Trace}
    (hop : P.prog.opAt σt.func σt.m.pc = some .Ret)
    (e : MachEvStep P.arch mabi P.prog P.tbl P.runtime σt tr s')
    {K : Kont World} {ks : List (Kont World)} {σs : State World}
    (h : StackRL P mabi R row (K :: ks) σs σt) {eC : Nat → BitVec 64}
    (ent : EntryHalf P.arch mabi P.prog eC K.call σt)
    (back : ∀ r ∈ P.arch.csrs, σt.m.regs r = eC r) :
    tr = [] ∧ RetMach.RetInto P mabi row K σt s' (σt.m.regs P.arch.retReg) := by
  have fr : σt.frames = CalleeRun.frameOf P.arch K.call :: K.call.frames := by
    cases h.2.1.2.1 with
    | cons top _ _ _ => exact top.frames
  have hproc := AheadStay.proc_off e (RetMach.ret_off hop)
  have lims := Callee.stack_step e
  obtain ⟨rfl, h1⟩ := PProp.step_ret e hop
  rcases h1 with ⟨f, rest, hf, hf', -, post⟩ | ⟨-, out⟩
  · have hh := ab.rk P.arch.heapReg (.inr (.inr rfl))
    have hmem : s'.m.mem = σt.m.mem := post.2.2.1
    have hheap : s'.m.regs P.arch.heapReg = σt.m.regs P.arch.heapReg := post.2.1 _ hh.1 hh.2.1
    have hret : s'.m.regs P.arch.retReg = σt.m.regs P.arch.retReg := post.2.1 _ ab.rh ab.rs.symm
    rw [fr] at hf
    cases hf
    have hpc : s'.m.pc = K.call.m.pc + 1 := post.2.2.2.1
    refine ⟨rfl, lims, fun kp st => ?_, fun _ kp ss at_ st cb sl lm => ?_, hf', hproc, ?_, hret⟩
    · exact CalleeRun.kept_exit_site ab.row ab.fc ab.rk ab.rs st kp
        ⟨ent.keep, ent.root, ent.move.congr fun _ _ _ _ => rfl⟩ back e hf' hpc
    · exact CalleeRun.kept_call_site ab.row.collects ab.row.noSlots ab.lay ab.fc ss kp at_ st cb sl lm
    · exact MachEv.heapView_congr hmem hproc hheap
  · exfalso
    cases e with
    | retTop _ _ h0 => rw [fr] at h0; cases h0
    | ret _ _ _ _ _ _ => rw [h.1.1] at out; cases out
    | rtCall _ hc => rw [RetMach.ret_off hop] at hc; cases hc
    | _ => simp_all

/-- **The propagation code's `Ret` into a caller `K`**, under `StackRL`:
- if `K.cont.callHandler = none`, the source stays and `CutWhole.UnwStacked` holds at `StackRL` for
  `n + 1`;
- if `K.cont.callHandler = some x`, the source takes the one step to `landed K.cont x e`, the
  machine lands at `K.call.m.pc + 1` keeping `e`, and `Stacked` at `StackRL` holds there (with
  `Held` via `RaiseLand.held_lands`, `WorldAhead.Ahead`, `RetChain`, `EntryCsr`, `Pend`, and
  `AtCall` for the caller below). -/
theorem unw_ret_step {n x x' : Nat} {σs g : State World} {pre : Trace} {e : Exception}
    {K : Kont World} {ks : List (Kont World)} {eC : Nat → BitVec 64} {ev : List (semM P mabi).Ev}
    (hr : opOf P (R.T.st n) = some .Ret) (hop : R.T.hop R.B R.E (n, x) ev (n + 1, x'))
    (run' : (R.T.st (n + 1)).outcome = .running)
    (rf : RaisesFrom P.runtime P.code σs pre e g) (nil : e.stacktrace = .nil)
    (safe : BeamcProofs.Top.SafeFrom (FullSsa.step P.runtime P.code) σs)
    (st : StackRL P mabi R row (K :: ks) g (R.T.st n))
    (ent : EntryCsr P mabi eC (K :: ks) (R.T.st n)) (pend : Pend P R (K :: ks) n)
    (fr : UnwFrame P eC K.call (R.T.st n)) :
    (K.cont.callHandler = none → UnwStacked P mabi R (StackRL P mabi R row) σs (n + 1)) ∧
    (∀ xh, K.cont.callHandler = some xh → MachEv.ExcOf P.arch mabi P.prog (R.T.st n) e →
      ∃ rest, g.stack = K.cont :: rest ∧
        CutCompose.low P.runtime P.code σs = .next pre ⟨landed K.cont xh e, rest, g.process⟩ ∧
        ev = [] ∧ (R.T.st (n + 1)).m.pc = K.call.m.pc + 1 ∧
        (R.T.st (n + 1)).m.regs P.arch.retReg = (R.T.st n).m.regs P.arch.retReg ∧
        MachEv.ExcOf P.arch mabi P.prog (R.T.st (n + 1)) e ∧
        TgtBack P mabi row K (R.T.st (n + 1)) ∧
        Stacked P mabi R (StackRL P mabi R row) (homeCsr P.arch P.prog (R.T.st (n + 1))) ks
          ⟨landed K.cont xh e, rest, g.process⟩ (n + 1, 0) ∧
        TgtBack P mabi row K (R.T.st (n + 1)) ∧
        ∀ K2 ∈ ks.head?, AtCall P.arch P.prog K2.call (R.T.st (n + 1))) := by
  have hin : InLen R.T.len (n + 1) := (WTrace.hop_in hop).2
  have hstep := R.T.step n hin
  have hopR : P.prog.opAt (R.T.st n).func (R.T.st n).m.pc = some .Ret := hr
  have he : x = R.E n := by
    rcases id hop with ⟨-, h, -⟩ | ⟨h, -⟩
    · have := congrArg Prod.fst h
      simp at this
    · exact h
  have hfr : (R.T.st n).frames = CalleeRun.frameOf P.arch K.call :: K.call.frames := by
    cases st.2.1.2.1 with
    | cons top _ _ _ => exact top.frames
  have back : ∀ r ∈ P.arch.csrs, (R.T.st n).m.regs r = eC r := by
    intro r hrc
    rcases fr with ⟨at_, home⟩ | ⟨-, regs⟩
    · rw [← home r hrc]
      exact (regs_ret ab.fc hstep hopR hfr at_ r).symm
    · exact regs r hrc
  obtain ⟨htr, m⟩ := ret_into_L ab hRB hopR hstep st ent.1 back
  obtain ⟨-, -, -, pend'⟩ := pend_ret ab.nr hRB (k := (n, x)) hop he (congrArg List.length m.frames) pend
  obtain ⟨-, -, -, exc'⟩ := ret_exc ab.rk hopR hstep hfr run'
  obtain ⟨⟨run, np⟩, sk, ahead, rc, sl, hd⟩ := st
  obtain ⟨cts, h0⟩ : ∃ cts, g.stack = K.cont :: cts := by
    have h := sk.1
    unfold StackW at h
    generalize (R.T.st n).frames = fs at h
    generalize g.stack = cs at h ⊢
    cases h with
    | cons _ _ _ e _ _ => exact ⟨_, by rw [e]⟩
  have hmem : K.cont ∈ g.stack := by rw [h0]; exact List.mem_cons_self
  have hpc' : (R.T.st (n + 1)).m.pc = K.call.m.pc + 1 := by
    have htop := (CalleeRun.stackK_pop (σs' := ⟨K.cont.frame, cts, g.process⟩) sk h0 m.lims m.exit m.call).1
    exact htop.1.2.2
  have hev_nil : ev = [] := by
    rcases id hop with ⟨hlt, -⟩ | ⟨-, -, -, -, -, -, hev⟩
    · dsimp only at hlt
      omega
    · dsimp only at hev
      rw [hev, show n + 1 - n = 1 by omega]
      simp only [WTrace.evs, htr]
      rfl
  have lims : (R.T.st (n + 1)).stackTop = K.call.stackTop := by
    cases sk.2.1 with
    | cons top _ _ _ => exact m.lims.1.trans top.lims.1
  have atCaller : ∀ K2 ∈ ks.head?, AtCall P.arch P.prog K2.call (R.T.st (n + 1)) := by
    intro K2 hK2
    have htb := (CalleeRun.stackK_pop (σs' := ⟨K.cont.frame, cts, g.process⟩) sk h0 m.lims m.exit m.call).1
    have at2 : AtCall P.arch P.prog K2.call K.call := by
      cases sk.2.1 with
      | cons _ _ at_ _ =>
        refine at_ _ ?_
        cases ks with
        | nil => cases hK2
        | cons K3 ks =>
          cases hK2
          rfl
    refine ⟨?_, ?_, lims.trans at2.top⟩
    · rcases at2.up with h | h
      · exact .inl (htb.2.1.entered h)
      · exact .inr (by rw [htb.2.1.func]; exact h)
    · rw [htb.2.1.sp, htb.2.1.func]
      exact at2.sp
  refine ⟨fun hch => ?_, fun xh hch exc => ?_⟩
  · obtain ⟨tb, -, sk', hent⟩ := CalleeRun.stackK_pop (σs' := ⟨K.cont.frame, cts, g.process⟩) sk h0 m.lims m.exit m.call
    refine ⟨pre, e, ⟨K.cont.frame, cts, g.process⟩, ks, homeCsr P.arch P.prog (R.T.st (n + 1)),
      rf.pop h0 hch (sl.below _ hmem).1, nil, ⟨⟨⟨run', by rw [m.proc]; exact np⟩, sk', ?_, ?_, sl.pop h0, ?_⟩,
      hent ent.2, pend'⟩, fun K2 hK2 => .inl ⟨atCaller K2 hK2, fun _ _ => rfl⟩, safe⟩
    · exact ahead.keep rfl rfl rfl (by rw [m.proc]) (by rw [m.proc]) (by rw [m.proc])
        (by rw [m.view]; exact BeamcProofs.CertCheck.CutWalk.viewLe_refl _)
    · show RetChain P ks (R.T.st (n + 1)).func
      rw [tb.1.1]
      exact rc.2
    · exact .of_none (hd.clear _ hmem) fun q hq => hd.clear q (by rw [h0]; exact List.mem_cons_of_mem _ hq)
  · have hexc' := exc' e exc
    obtain ⟨tb, -, sk', hent⟩ :=
      CalleeRun.stackK_pop (σs' := ⟨landed K.cont xh e, cts, g.process⟩) sk h0 m.lims m.exit m.call
    refine ⟨cts, h0, rf.lands h0 hch, hev_nil, hpc', m.ret, hexc', tb,
      ⟨⟨⟨run', by rw [m.proc]; exact np⟩, sk', ?_, ?_, sl.lands h0 xh e,
        held_lands sl hd.clear h0 hch hexc' nil⟩, hent ent.2, pend'⟩, tb, atCaller⟩
    · exact ahead.keep rfl rfl rfl (by rw [m.proc]) (by rw [m.proc]) (by rw [m.proc])
        (by rw [m.view]; exact BeamcProofs.CertCheck.CutWalk.viewLe_refl _)
    · show RetChain P ks (R.T.st (n + 1)).func
      rw [tb.1.1]
      exact rc.2

end Ret

end BeamcProofs.RouteB.Checker.UnwindHandler
