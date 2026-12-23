import BeamcProofs.RouteB.Checker.AheadStay
import BeamcProofs.RouteB.Checker.CalleeKept
import BeamcProofs.RouteB.Checker.PProp
import BeamcProofs.RouteB.Checker.RetArm
import BeamcProofs.RouteB.Checker.RowStep

/-!
# The machine's `Ret` in `StepW`'s `.ret` clause (CUT-P-ENDS, WHOLE-STACK; LV)

`RetArm.ret_return` and `ret_stop` ask what the machine's `Ret` does. Here that is read off the step itself:

* `ret_hop`: the macro step at a `Ret` ends right after it, at a boundary;
* `ret_into`: with a caller, everything `ret_return` asks of the machine, from the callee's registers at the `Ret`
  (`csrBack`: the saved registers hold what they held at the call; the end check's, `EndReady.ExitCsr`);
* `ret_out`: in the outermost function the run ends with the return register;
* `ret_caller`, `ret_last`: `StepW`'s `.ret` clause over these.

Named premises: that the hop is the caller's return (`back`; WHOLE-STACK) and that the source's silent run keeps its
stack (`hst`).
-/

namespace BeamcProofs.RouteB.Checker.RetMach

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.CertCheck
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.SegprodTrace
open BeamcProofs.RouteB.Checker.AbsorbedOf
open BeamcProofs.RouteB.Checker.BranchHopOf
open BeamcProofs.RouteB.Checker.CallContract
open BeamcProofs.RouteB.Checker.Callee (FrameCert KeptSoFar RetKeeps SaveLayout frameView)
open BeamcProofs.RouteB.Checker.CalleeRun (CalleeRow)
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.EmptySteps (CutAt)
open BeamcProofs.RouteB.Checker.MacroBounds
open BeamcProofs.RouteB.Checker.MidState (movePc)
open BeamcProofs.RouteB.Checker.OpenTgtOf
open BeamcProofs.RouteB.Checker.RowStep
open BeamcProofs.RouteB.Checker.StackRun
open BeamcProofs.Top (InLen)
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim

variable {World : Type} {P : WProg World} {mabi : MachEv.Abi}

/-- **Moving the pc keeps what is kept of the caller.** -/
theorem kept_move {arch : MachEv.Arch} {prog : MachEv.Prog} {s t : MachEv.State World} {q : Nat}
    (h : CalleeRun.Kept arch mabi prog s t) : CalleeRun.Kept arch mabi prog s (movePc t q) := by
  refine ⟨h.frames, ?_, h.lims⟩
  have sf := h.soFar
  show KeptSoFar arch mabi prog s (frameView (CalleeRun.upOf arch s t) (movePc t q))
  cases hu : CalleeRun.upOf arch s t <;> rw [hu] at sf <;>
    exact ⟨sf.ctx, sf.ctxAddr, sf.stack, sf.roots, sf.procs, sf.slim⟩

/-- **The macro step at a `Ret`** ends right after it. -/
theorem ret_hop {R : WRun P mabi} (hRB : R.B = B P R.T.st) (h0 : (R.T.st 0).frames = []) (hz : (R.T.st 0).m.pc = 0)
    (thunk : ∀ f, mach_verify.segprod.THUNK_APPLY_MFA_PACKED = ok f → P.tbl.thunkOf f.val = some .applyMfaPacked)
    {g : Nat} (T : TableOf P g) (CL : CutLabels P g) {k k' : Nat × Nat} {ev : List (semM P mabi).Ev}
    (hop : R.T.hop R.B R.E k ev k') (he : k.2 = R.E k.1) (run : BranchRun P R.T.st k.1) (hf : (R.T.st k.1).func = g)
    {c : Call (P.W g).mf (P.W g).sigs (P.W g).atoms} {d : I64}
    (a : Absorb (P.W g).mf (P.W g).sigs (P.W g).atoms (P.W g).p0 ((R.T.st k.1).m.pc, d) c.entry)
    (hc : c.op = .Ret) :
    ∃ i, k' = (i + 1, 0) ∧ ev = R.T.ev i ∧ R.T.st i = movePc (R.T.st k.1) c.pos.val ∧
      P.prog.opAt (R.T.st i).func (R.T.st i).m.pc = some .Ret ∧
      MachEvStep P.arch mabi P.prog P.tbl P.runtime (R.T.st i) (R.T.ev i) (R.T.st (i + 1)) := by
  have opi : ∀ {i}, R.T.st i = movePc (R.T.st k.1) c.pos.val →
      P.prog.opAt (R.T.st i).func (R.T.st i).m.pc = some .Ret := fun {i} hsi => by
    have h : opOf P (R.T.st i) = some c.op := call_opAt c (by rw [hsi]; exact hf ▸ T.code) (by rw [hsi]; rfl)
    rw [hc] at h
    exact h
  obtain ⟨i, -, hk', hev, hin, hsi, -⟩ := op_step hRB h0 hz thunk T CL hop he run hf a
    (fun l h => by cases hc.symm.trans h) (fun l h => by cases hc.symm.trans h)
    fun i _ _ hsi _ _ _ => b_of_end ⟨_, opi hsi, trivial⟩
  exact ⟨i, hk', hev, hsi, opi hsi, R.T.step i hin⟩

/-- A `Ret` calls nothing. -/
theorem ret_off {g pc : Nat} (hop : P.prog.opAt g pc = some .Ret) : P.tbl.calleeAt P.prog g pc = none := by
  cases h : P.tbl.calleeAt P.prog g pc with
  | none => rfl
  | some c => rcases callee_op hop h with ⟨_, _, e⟩ | ⟨_, e⟩ | ⟨_, _, e⟩ <;> cases e

/-- **What `RetArm.ret_return` asks of the machine's `Ret`** at `s`, `σt` with its pc moved. -/
structure RetInto (P : WProg World) (mabi : MachEv.Abi) (row : MachEv.AbiRow) (K : Kont World)
    (σt s' : MachEv.State World) : Prop where
  lims : s'.stackTop = σt.stackTop ∧ s'.stackLo = σt.stackLo
  exit : CalleeRun.Kept P.arch mabi P.prog K.call σt → CalleeRun.SiteOk P.arch mabi P.prog K.call →
    CallBack P.arch mabi P.prog row K.call s' ∧ StackLim mabi K.call s'
  call : ∀ s, CalleeRun.Kept P.arch mabi P.prog s K.call → CalleeRun.SiteOk P.arch mabi P.prog s →
    Callee.AtCall P.arch P.prog s K.call → CalleeRun.SiteOk P.arch mabi P.prog K.call →
    CallBack P.arch mabi P.prog row K.call s' → StackLim mabi K.call s' →
    s'.stackTop = K.call.stackTop ∧ s'.stackLo = K.call.stackLo → CalleeRun.Kept P.arch mabi P.prog s s'
  proc : s'.proc = σt.proc
  view : MachEv.heapView P.arch P.prog s' = MachEv.heapView P.arch P.prog σt
  ret : s'.m.regs P.arch.retReg = σt.m.regs P.arch.retReg

/-- **A `Ret` into the caller.** -/
theorem ret_into {row : MachEv.AbiRow} (hr : CalleeRow row) (lay : SaveLayout P.arch) (fc : FrameCert P.arch P.prog)
    (rk : RetKeeps P.arch) (rs : P.arch.spReg ≠ P.arch.retReg) (rh : P.arch.retReg ∉ P.arch.havoc)
    {σt s s' : MachEv.State World} {q : Nat} {tr : Trace} (hs : s = movePc σt q)
    (hop : P.prog.opAt s.func s.m.pc = some .Ret) (e : MachEvStep P.arch mabi P.prog P.tbl P.runtime s tr s')
    {K : Kont World} {ks : List (Kont World)} {σs : State World} (h : StackR P mabi row (K :: ks) σs σt)
    (csrBack : ∀ r ∈ P.arch.csrs,
      MachEv.Loc.reg r ∉ MachEv.machRoots P.arch mabi P.prog K.call (K.call.m.pc + 1) 0 (fun _ => true) →
        σt.m.regs r = K.call.m.regs r) :
    tr = [] ∧ RetInto P mabi row K σt s' := by
  have fr : σt.frames = CalleeRun.frameOf P.arch K.call :: K.call.frames := by
    have k := h.2.1.2
    cases k with
    | cons top _ _ _ => exact top.frames
  have hproc := AheadStay.proc_off e (ret_off hop)
  have lims := Callee.stack_step e
  obtain ⟨rfl, h1⟩ := PProp.step_ret e hop
  subst hs
  rcases h1 with ⟨f, rest, hf, hf', -, post⟩ | ⟨-, out⟩
  swap
  · exfalso
    cases e with
    | retTop _ _ h0 => rw [show (movePc σt q).frames = σt.frames from rfl, fr] at h0; cases h0
    | ret _ _ _ _ _ _ => rw [show (movePc σt q).outcome = σt.outcome from rfl, h.1.1] at out; cases out
    | rtCall _ hc => rw [ret_off hop] at hc; cases hc
    | _ => simp_all
  have hf : σt.frames = f :: rest := hf
  rw [fr] at hf
  cases hf
  have hpc : s'.m.pc = K.call.m.pc + 1 := post.2.2.2.1
  refine ⟨rfl, lims, fun kp st => ?_, fun _ kp ss at_ st cb sl lm => ?_, hproc, ?_, ?_⟩
  · exact CalleeRun.kept_exit_site hr fc rk rs st (kept_move (q := q) kp) csrBack e hf' hpc
  · exact CalleeRun.kept_call_site hr.collects hr.noSlots lay fc ss kp at_ st cb sl lm
  · have hh := rk P.arch.heapReg (.inr (.inr rfl))
    exact MachEv.heapView_congr post.2.2.1 hproc (post.2.1 _ hh.1 hh.2.1)
  · exact post.2.1 _ rh rs.symm

/-- **A `Ret` of the outermost function** ends the run with the return register. -/
theorem ret_out {row : MachEv.AbiRow} {σt s s' : MachEv.State World} {q : Nat} {tr : Trace} (hs : s = movePc σt q)
    (hop : P.prog.opAt s.func s.m.pc = some .Ret) (e : MachEvStep P.arch mabi P.prog P.tbl P.runtime s tr s')
    {σs : State World} (h : StackR P mabi row [] σs σt) :
    tr = [] ∧ s'.outcome = .returned (σt.m.regs P.arch.retReg) ∧ s'.frames = σt.frames ∧
      MachEv.heapView P.arch P.prog s' = MachEv.heapView P.arch P.prog σt := by
  have h0 : σt.frames = [] := by
    have k := h.2.1.1
    unfold StackW at k
    generalize σt.frames = fs at k ⊢
    generalize σs.stack = cs at k
    cases k
    rfl
  subst hs
  obtain ⟨rfl, rfl⟩ := (F0.step_retTop (running_of_step e) hop h0).1 _ _ e
  exact ⟨rfl, rfl, rfl, rfl⟩

/-! ## The clause -/

section Clause
variable {R : WRun P mabi}

/-- **`StepW`'s `.ret` clause where the function has a caller**, from the walk's position at the `Ret` (`a`) and what
`RetVals.ret_vals` gives there: `run` … `csrs`. `back`: the hop is the caller's return, and no propagation code
follows it. -/
theorem ret_caller (Sh : P.Shared) (hRB : R.B = B P R.T.st) (h0 : (R.T.st 0).frames = [])
    (hz : (R.T.st 0).m.pc = 0)
    (thunk : ∀ f, mach_verify.segprod.THUNK_APPLY_MFA_PACKED = ok f → P.tbl.thunkOf f.val = some .applyMfaPacked)
    {row : MachEv.AbiRow} (hr : CalleeRow row) (lay : SaveLayout P.arch) (fc : FrameCert P.arch P.prog)
    (rk : RetKeeps P.arch) (rs : P.arch.spReg ≠ P.arch.retReg) (rh : P.arch.retReg ∉ P.arch.havoc)
    (nr : ∀ c, (P.tbl.row c).resumes ≠ .restart) (tro : P.TraceOk) (hC : R.Cut = CutAt P R.T.st)
    {g : Nat} (hg : g < P.nfun) (T : TableOf P g) (CL : CutLabels P g) {k k' : Nat × Nat}
    {ev : List (semM P mabi).Ev} (hop : R.T.hop R.B R.E k ev k') (he : k.2 = R.E k.1) (br : BranchRun P R.T.st k.1)
    (hf : (R.T.st k.1).func = g) {c : Call (P.W g).mf (P.W g).sigs (P.W g).atoms} {d : I64}
    (a : Absorb (P.W g).mf (P.W g).sigs (P.W g).atoms (P.W g).p0 ((R.T.st k.1).m.pc, d) c.entry)
    (hc : c.op = .Ret) {K : Kont World} (segs : EmptyCall.SegsOk P K.g) (TK : TableOf P K.g)
    (sf : ∀ (ci : Usize) (hs : ci.val < (P.X K.g).segs.val.length),
      BeamcProofs.CertCheck.BarStepOnce.SegFwd (P.X K.g).segs.val[ci.val])
    (trav : R.Trav K.g K.c K.k0 (K.ch.length - 1) K.kc)
    (back : ∀ kr, k' = (kr, 0) → R.Returns K.kc kr ∧ ¬ InProp P R.T.st kr)
    {eC : Nat → BitVec 64} {ks : List (Kont World)} {σs σ1 : State World} {vs : List FullVal}
    (hs : Stacked P mabi (StackR P mabi row) eC (K :: ks) σs (R.T.st k.1)) {Q : State World → Prop} {tr1 : Trace}
    (run : BeamcProofs.SsaSym.Ext.ResVia Q (P.X g).runtime (P.X g).code σs tr1 σ1)
    (er : BeamcProofs.Opt.FullPassSound.eraseInternalEvents tr1 = [])
    (pk : BeamcProofs.SsaSym.Ext.ProcKeep σs σ1) (hst : σ1.stack = σs.stack)
    (step : FullSsa.step (P.X g).runtime (P.X g).code σ1 = returnValues σ1 vs) (ns : returnValues σ1 vs ≠ .stuck)
    (hv : RetRepr (MachEv.heapView P.arch P.prog (R.T.st k.1)) ((R.T.st k.1).m.regs P.arch.retReg)
      (P.X g).f.ret_types.val vs)
    (csrs : ∀ r ∈ P.arch.csrs, (R.T.st k.1).m.regs r = eC r) :
    ∃ σs' evs, (semW P mabi R).SrcPlus σs evs σs' ∧
      ∃ w ∈ resumes P, (wholeChecked P mabi R (StackR P mabi row)).Contract (wc w) σs' k' ∧
        (semW P mabi R).erase evs = (semW P mabi R).erase ev := by
  obtain ⟨hs, hcsr, ent⟩ := hs
  obtain ⟨i, rfl, rfl, hsi, hopi, e⟩ := ret_hop hRB h0 hz thunk T CL hop he br hf a hc
  obtain ⟨hev, m⟩ := ret_into hr lay fc rk rs rh hsi hopi e hs fun r hr hn => (csrs r hr).trans (hcsr r hr hn)
  obtain ⟨ret, np⟩ := back _ rfl
  exact RetArm.ret_return Sh hg nr tro hC segs TK sf trav ret np (by rw [hev]; rfl) hs ent hf run er pk hst step ns
    (by rw [m.view, m.ret]; exact hv) m.lims m.exit m.call (by rw [m.proc]; exact hs.1.2) (by rw [m.proc])
    (by rw [m.proc]) (by rw [m.proc]) (by rw [m.view]; exact viewLe_refl _)

/-- **`StepW`'s `.ret` clause in the run's outermost function.** -/
theorem ret_last (Sh : P.Shared) (hRB : R.B = B P R.T.st) (h0 : (R.T.st 0).frames = []) (hz : (R.T.st 0).m.pc = 0)
    (thunk : ∀ f, mach_verify.segprod.THUNK_APPLY_MFA_PACKED = ok f → P.tbl.thunkOf f.val = some .applyMfaPacked)
    {row : MachEv.AbiRow} {g : Nat} (hg : g < P.nfun) (T : TableOf P g) (CL : CutLabels P g) {k k' : Nat × Nat}
    {ev : List (semM P mabi).Ev} (hop : R.T.hop R.B R.E k ev k') (he : k.2 = R.E k.1) (br : BranchRun P R.T.st k.1)
    (hf : (R.T.st k.1).func = g) {c : Call (P.W g).mf (P.W g).sigs (P.W g).atoms} {d : I64}
    (a : Absorb (P.W g).mf (P.W g).sigs (P.W g).atoms (P.W g).p0 ((R.T.st k.1).m.pc, d) c.entry)
    (hc : c.op = .Ret) {eC : Nat → BitVec 64} {σs σ1 : State World} {vs : List FullVal}
    (hs : Stacked P mabi (StackR P mabi row) eC [] σs (R.T.st k.1)) {Q : State World → Prop} {tr1 : Trace}
    (run : BeamcProofs.SsaSym.Ext.ResVia Q (P.X g).runtime (P.X g).code σs tr1 σ1)
    (er : BeamcProofs.Opt.FullPassSound.eraseInternalEvents tr1 = []) (hst : σ1.stack = σs.stack)
    (step : FullSsa.step (P.X g).runtime (P.X g).code σ1 = returnValues σ1 vs)
    (hv : RetRepr (MachEv.heapView P.arch P.prog (R.T.st k.1)) ((R.T.st k.1).m.regs P.arch.retReg)
      (P.X g).f.ret_types.val vs) :
    ∃ σs' evs, ((semW P mabi R).SrcPlus σs evs σs' ∨ (σs' = σs ∧ evs = [] ∧ wdepthT R k' < wdepthT R k)) ∧
      (wholeChecked P mabi R (StackR P mabi row)).Exit σs' k' ∧
      BeamcProofs.Opt.FullPassSound.eraseInternalEvents (ev : Trace) =
        BeamcProofs.Opt.FullPassSound.eraseInternalEvents (List.append evs (preOf P σs')) := by
  obtain ⟨i, rfl, rfl, hsi, hopi, e⟩ := ret_hop hRB h0 hz thunk T CL hop he br hf a hc
  obtain ⟨hev, out, fr, view⟩ := ret_out hsi hopi e hs.1
  exact RetArm.ret_stop Sh hg (by rw [hev]; rfl) hs.1 hf run er hst step (by rw [view]; exact hv) out fr

end Clause

end BeamcProofs.RouteB.Checker.RetMach
