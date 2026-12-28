import BeamcProofs.RouteB.Checker.StackRun
import BeamcProofs.RouteB.Checker.StepArm

/-!
# `StepW`'s `.ret` clause (CUT-P-ENDS, WHOLE-STACK; LV)

At a `Ret` the source runs silently to its own `Return` (`RetVals.ret_vals`: the run, and that the machine's return
register represents the values it gives back) and both sides leave the function:

* `ret_return`: into the caller, whose `resume` contract holds (`StepArm.return_arm`), from the stack relation without
  the caller (`stack_back`);
* `ret_stop`: in the run's outermost function the source stays at its `Return`, whose step ends the run with the value
  the machine stops with (`exit_of`).

`LeftArm`'s returns after a tail BIF are the same two over `stack_back` and `exit_of`. Named premises: the machine's
`Ret` (`lims`, `exit`, `call`: the callee kept its caller, as `CalleeRun.stackK_pop`'s; `noexit`, `world`, `mbox`,
`pid`, `view`: it touches no process and no heap value).
-/

namespace BeamcProofs.RouteB.Checker.RetArm

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.CertCheck
open BeamcProofs.CertCheck.BarStepOnce (SegFwd)
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.RouteB.Checker.AbsorbedOf
open BeamcProofs.RouteB.Checker.CallContract
open BeamcProofs.RouteB.Checker.CutCompose (low)
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.EmptyCall
open BeamcProofs.RouteB.Checker.EmptySteps
open BeamcProofs.RouteB.Checker.MacroBounds
open BeamcProofs.RouteB.Checker.StackRun
open BeamcProofs.SsaSym.Ext (ResVia ProcKeep)
open BeamcProofs.Opt.FullPassSound (eraseInternalEvents eraseInternalEvents_append)
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim

variable {World : Type} {P : WProg World} {mabi : MachEv.Abi} {R : WRun P mabi}

/-! ## The source's side -/

theorem low_next (Sh : P.Shared) {g : Nat} (hg : g < P.nfun) {σ σ' : State World} {evs : Trace}
    (h : FullSsa.step (P.X g).runtime (P.X g).code σ = .next evs σ') : low P.runtime P.code σ = .next evs σ' := by
  obtain ⟨-, -, -, e1, e2, -⟩ := Sh g hg
  rw [e1, e2] at h
  exact BeamcProofs.Top.resumeStep_next h

theorem low_done (Sh : P.Shared) {g : Nat} (hg : g < P.nfun) {σ : State World} {evs : Trace} {fin : Final}
    (h : FullSsa.step (P.X g).runtime (P.X g).code σ = .done evs fin) : low P.runtime P.code σ = .done evs fin := by
  obtain ⟨-, -, -, e1, e2, -⟩ := Sh g hg
  rw [e1, e2] at h
  exact BeamcProofs.Top.resumeStep_done h

theorem srcSteps_of {Q : State World → Prop} {σs σ1 : State World} {tr : Trace}
    (run : ResVia Q P.runtime P.code σs tr σ1) : (semW P mabi R).SrcSteps σs tr σ1 := by
  induction run with
  | refl s => exact .refl _
  | step _ h1 _ ih => exact Sem.SrcSteps.step (S := semW P mabi R) h1 ih

/-- A run and one step more. -/
theorem srcPlus_snoc {Q : State World → Prop} {σs σ1 σ' : State World} {tr e : Trace}
    (run : ResVia Q P.runtime P.code σs tr σ1) (h : low P.runtime P.code σ1 = .next e σ') :
    (semW P mabi R).SrcPlus σs (List.append tr e) σ' := by
  induction run with
  | refl s => exact ⟨σ', e, [], h, .refl _, (List.append_nil _).symm⟩
  | step _ h1 _ ih => exact ⟨_, _, _, h1, (ih h).steps, List.append_assoc _ _ _⟩

/-! ## The stack without the caller -/

/-- **A return pops the caller on both sides.** The stack relation is at `σ0`; the source returns from `σ1`, which has
its stack, world, mailbox and pid. -/
theorem stack_back {row : MachEv.AbiRow} {K : Kont World} {ks : List (Kont World)} {σ0 σ1 : State World}
    {σt σt' : MachEv.State World} {vs : List FullVal} (hs : StackR P mabi R row (K :: ks) σ0 σt)
    (sw : σ1.process.world = σ0.process.world) (sm : σ1.process.mailbox = σ0.process.mailbox)
    (sp : σ1.process.pid = σ0.process.pid) (ss : σ1.stack = σ0.stack) (ns : returnValues σ1 vs ≠ .stuck)
    (lims : σt'.stackTop = σt.stackTop ∧ σt'.stackLo = σt.stackLo)
    (exit : CalleeRun.Kept P.arch mabi P.prog K.call σt → CalleeRun.SiteOk P.arch mabi P.prog K.call →
      CallBack P.arch mabi P.prog row K.call σt' ∧ StackLim mabi K.call σt')
    (call : ∀ s, CalleeRun.Kept P.arch mabi P.prog s K.call → CalleeRun.SiteOk P.arch mabi P.prog s →
      Callee.AtCall P.arch P.prog s K.call → CalleeRun.SiteOk P.arch mabi P.prog K.call →
      CallBack P.arch mabi P.prog row K.call σt' → StackLim mabi K.call σt' →
      σt'.stackTop = K.call.stackTop ∧ σt'.stackLo = K.call.stackLo →
        CalleeRun.Kept P.arch mabi P.prog s σt' ∧ CalleeRun.EntryBack P.arch mabi P.prog s K.call σt')
    (noexit : σt'.proc.pendingExit = none) (world : σt'.proc.world = σt.proc.world)
    (mbox : σt'.proc.mbox = σt.proc.mbox) (pid : σt'.proc.pid = σt.proc.pid)
    (view : (MachEv.heapView P.arch P.prog σt).Le (MachEv.heapView P.arch P.prog σt')) :
    ∃ σ' rest, returnValues σ1 vs = .next [] σ' ∧ SrcBack K rest vs σ' ∧ TgtBack P mabi row K σt' ∧
      ResTys P K (P.X σt.func).f.ret_types.val ∧ ResumeOk P mabi R row K ∧ StackR P mabi R row ks σ' σt' ∧
      (EntryCsr P mabi K.entryCsr ks K.call → EntryCsr P mabi (Callee.homeCsr P.arch P.prog σt') ks σt') := by
  obtain ⟨-, sk, ahead, rc, nh, hd⟩ := hs
  obtain ⟨cts, h0⟩ : ∃ cts, σ0.stack = K.cont :: cts := by
    have h := sk.1
    unfold StackW at h
    generalize σt.frames = fs at h
    generalize σ0.stack = cs at h ⊢
    cases h with
    | cons _ _ _ e _ _ => exact ⟨_, by rw [e]⟩
  have h1 : σ1.stack = K.cont :: cts := ss.trans h0
  unfold returnValues at ns ⊢
  rw [h1] at ns ⊢
  simp only at ns ⊢
  cases hregs : K.cont.frame.regs.writeMany (K.cont.workerDsts.getD [K.cont.dst]) vs with
  | none => rw [hregs] at ns; exact absurd rfl ns
  | some regs =>
    obtain ⟨tb, res, sk', hent⟩ := CalleeRun.stackK_pop (σs' := ⟨{ K.cont.frame with regs }, cts, σ1.process⟩) sk h0
      lims exit
      call
    exact ⟨_, cts, rfl, ⟨regs, hregs, rfl, rfl⟩, tb, rc.1, res, ⟨⟨tb.2.1.running, noexit⟩, sk',
      ahead.keep sw sm sp world mbox pid view, by rw [tb.1.1]; exact rc.2,
      ⟨(nh.below K.cont (by rw [h0]; exact List.mem_cons_self)).1,
        fun q hq => nh.below q (by rw [h0]; exact List.mem_cons_of_mem _ hq)⟩,
      .of_none (hd.clear K.cont (by rw [h0]; exact List.mem_cons_self))
        fun q hq => hd.clear q (by rw [h0]; exact List.mem_cons_of_mem _ hq)⟩, hent⟩

/-- **The run's end**: the source's next step ends the run with `v`, and the machine has stopped with a word that
represents it. -/
theorem exit_of {σs : State World} {σt : MachEv.State World} {evs : Trace} {v : FullVal} {w : BitVec 64}
    (h : low P.runtime P.code σs = .done (evs ++ [.evReturn v]) (.returned v)) (out : σt.outcome = .returned w)
    (hw : FullRepr (MachEv.heapView P.arch P.prog σt) w v) : ExitM P mabi σs σt ∧ preOf P σs = evs := by
  have hpre : preOf P σs = evs := by
    unfold preOf
    rw [h]
    simp only [List.dropLast_concat]
  have land : MachEv.LandingVal P.arch mabi P.prog σt := by
    intro w' h' _
    rw [out] at h'
    cases h'
    exact ⟨fun _ => ⟨v, hw⟩, fun e _ => absurd (e ▸ hw) FullRepr.not_theNonValue⟩
  refine ⟨⟨by rw [out]; simp, land, fun output final he => ?_⟩, hpre⟩
  have key : output = [.evReturn v] ∧ final = .returned v := by
    cases he with
    | returned h1 _ h2 =>
      rw [out] at h1
      cases h1
      obtain rfl := FullRepr.functional h2 hw
      exact ⟨rfl, rfl⟩
    | uncaught h1 _ _ _ =>
      rw [out] at h1
      cases h1
      exact absurd hw FullRepr.not_theNonValue
    | nonValueNormal h1 _ _ =>
      rw [out] at h1
      cases h1
      exact absurd hw FullRepr.not_theNonValue
  obtain ⟨rfl, rfl⟩ := key
  exact ⟨0, [], σs, _, .nil σs, BeamcProofs.Top.EndsUpTo.exact h, by rw [hpre, List.nil_append]⟩

/-! ## The clause -/

/-- **`StepW`'s `.ret` clause where the function has a caller**: `run`, `er`, `pk`, `step`, `safe`, `hv` are
`RetVals.ret_vals`'s, `hv` in the view after the `Ret`. -/
theorem ret_return (Sh : P.Shared) {g : Nat} (hg : g < P.nfun) {row : MachEv.AbiRow}
    (nr : ∀ c, (P.tbl.row c).resumes ≠ .restart) (tr : P.TraceOk) (hC : R.Cut = CutAt P R.T.st)
    (hU : R.U = Raising P R.T.st) {K : Kont World}
    (segs : SegsOk P K.g) (T : TableOf P K.g)
    (sf : ∀ (ci : Usize) (hs : ci.val < (P.X K.g).segs.val.length), SegFwd (P.X K.g).segs.val[ci.val])
    (trav : R.Trav K.g K.c K.k0 (K.ch.length - 1) K.kc) {k : Nat × Nat} {kr : Nat} (ret : R.Returns K.kc kr)
    (np : ¬ Raising P R.T.st kr) {ks : List (Kont World)} {σs σ1 : State World} {vs : List FullVal}
    {ev : List (semM P mabi).Ev} (quiet : eraseInternalEvents (ev : Trace) = [])
    (hs : StackR P mabi R row (K :: ks) σs (R.T.st k.1)) (ent : EntryCsr P mabi K.entryCsr ks K.call)
    (pend : Pend P R ks kr)
    (hf : (R.T.st k.1).func = g) {Q : State World → Prop}
    {tr1 : Trace} (run : ResVia Q (P.X g).runtime (P.X g).code σs tr1 σ1) (er : eraseInternalEvents tr1 = [])
    (pk : ProcKeep σs σ1)
    (step : FullSsa.step (P.X g).runtime (P.X g).code σ1 = returnValues σ1 vs)
    (safe : BeamcProofs.Top.SafeFrom (FullSsa.step (P.X g).runtime (P.X g).code) σ1)
    (hv : RetRepr (MachEv.heapView P.arch P.prog (R.T.st kr)) ((R.T.st kr).m.regs P.arch.retReg)
      (P.X g).f.ret_types.val vs)
    (lims : (R.T.st kr).stackTop = (R.T.st k.1).stackTop ∧ (R.T.st kr).stackLo = (R.T.st k.1).stackLo)
    (exit : CalleeRun.Kept P.arch mabi P.prog K.call (R.T.st k.1) → CalleeRun.SiteOk P.arch mabi P.prog K.call →
      CallBack P.arch mabi P.prog row K.call (R.T.st kr) ∧ StackLim mabi K.call (R.T.st kr))
    (call : ∀ s, CalleeRun.Kept P.arch mabi P.prog s K.call → CalleeRun.SiteOk P.arch mabi P.prog s →
      Callee.AtCall P.arch P.prog s K.call → CalleeRun.SiteOk P.arch mabi P.prog K.call →
      CallBack P.arch mabi P.prog row K.call (R.T.st kr) → StackLim mabi K.call (R.T.st kr) →
      (R.T.st kr).stackTop = K.call.stackTop ∧ (R.T.st kr).stackLo = K.call.stackLo →
        CalleeRun.Kept P.arch mabi P.prog s (R.T.st kr) ∧ CalleeRun.EntryBack P.arch mabi P.prog s K.call (R.T.st kr))
    (noexit : (R.T.st kr).proc.pendingExit = none) (world : (R.T.st kr).proc.world = (R.T.st k.1).proc.world)
    (mbox : (R.T.st kr).proc.mbox = (R.T.st k.1).proc.mbox) (pid : (R.T.st kr).proc.pid = (R.T.st k.1).proc.pid)
    (view : (MachEv.heapView P.arch P.prog (R.T.st k.1)).Le (MachEv.heapView P.arch P.prog (R.T.st kr))) :
    ∃ σs' evs, (semW P mabi R).SrcPlus σs evs σs' ∧
      ∃ w ∈ resumes P, (wholeChecked P mabi R (StackR P mabi R row)).Contract (wc w) σs' (kr, 0) ∧
        (semW P mabi R).erase evs = (semW P mabi R).erase ev := by
  have ns : returnValues σ1 vs ≠ .stuck := fun h => BeamcProofs.SsaSym.Ext.safeFrom_now safe (step.trans h)
  obtain ⟨σ', rest, hr, sb, tb, rty, res, st, hent⟩ := stack_back hs pk.world pk.mailbox pk.pid pk.stack ns
    lims exit call noexit world mbox pid view
  rw [hf] at rty
  have hlow := low_next Sh hg (step.trans hr)
  have safe' := BeamcProofs.SsaSym.Ext.safeFrom_next safe (BeamcProofs.Top.resumeStep_next (step.trans hr))
  obtain ⟨-, -, -, e1, e2, -⟩ := Sh g hg
  rw [e1, e2] at run safe'
  refine ⟨σ', _, srcPlus_snoc run hlow, _, res.1,
    StepArm.return_arm nr tr hC hU res segs T sf trav ret np sb safe' rty tb hv st (hent ent) pend, ?_⟩
  show eraseInternalEvents (List.append tr1 []) = eraseInternalEvents (ev : Trace)
  exact (eraseInternalEvents_append tr1 []).trans (by rw [er, quiet]; rfl)

/-- **`StepW`'s `.ret` clause in the run's outermost function**: the source runs to its `Return` and stays there; its
next step ends the run with the value the machine stopped with. -/
theorem ret_stop (Sh : P.Shared) {g : Nat} (hg : g < P.nfun) {row : MachEv.AbiRow} {k k' : Nat × Nat}
    {σs σ1 : State World} {vs : List FullVal} {w : BitVec 64} {ev : List (semM P mabi).Ev}
    (quiet : eraseInternalEvents (ev : Trace) = []) (hs : StackR P mabi R row [] σs (R.T.st k.1))
    (hf : (R.T.st k.1).func = g) {Q : State World → Prop} {tr1 : Trace}
    (run : ResVia Q (P.X g).runtime (P.X g).code σs tr1 σ1) (er : eraseInternalEvents tr1 = [])
    (pk : ProcKeep σs σ1) (step : FullSsa.step (P.X g).runtime (P.X g).code σ1 = returnValues σ1 vs)
    (hv : RetRepr (MachEv.heapView P.arch P.prog (R.T.st k'.1)) w (P.X g).f.ret_types.val vs)
    (out : (R.T.st k'.1).outcome = .returned w) (fr : (R.T.st k'.1).frames = (R.T.st k.1).frames) :
    ∃ σs' evs, ((semW P mabi R).SrcPlus σs evs σs' ∨ (σs' = σs ∧ evs = [] ∧ wdepthT R k' < wdepthT R k)) ∧
      (wholeChecked P mabi R (StackR P mabi R row)).Exit σs' k' ∧
      eraseInternalEvents (ev : Trace) = eraseInternalEvents (List.append evs (preOf P σs')) := by
  obtain ⟨⟨runT, -⟩, sk, -, rc, -⟩ := hs
  have h0 : σs.stack = [] := by
    have h := sk.1
    unfold StackW at h
    generalize (R.T.st k.1).frames = fs at h
    generalize σs.stack = cs at h ⊢
    cases h
    rfl
  rw [hf] at rc
  have rt : (P.X g).f.ret_types.val = [.Term] := rc
  rw [rt] at hv
  obtain ⟨v, rfl, hw⟩ : ∃ v, vs = [v] ∧ FullRepr (MachEv.heapView P.arch P.prog (R.T.st k'.1)) w v := by
    unfold RetRepr at hv
    cases hv with
    | cons h t => cases t; exact ⟨_, rfl, h⟩
  have hd : FullSsa.step (P.X g).runtime (P.X g).code σ1 = .done ([] ++ [.evReturn v]) (.returned v) := by
    rw [step]
    unfold returnValues
    rw [pk.stack, h0]
    rfl
  obtain ⟨hex, hpre⟩ := exit_of (P := P) (mabi := mabi) (low_done Sh hg hd) out hw
  have hdep : wdepthT R k' < wdepthT R k := by
    unfold wdepthT wdepth
    rw [fr, runT, out]
    simp
  obtain ⟨-, -, -, e1, e2, -⟩ := Sh g hg
  rw [e1, e2] at run
  refine ⟨σ1, tr1, ?_, hex, ?_⟩
  · cases run with
    | refl s => exact .inr ⟨rfl, rfl, hdep⟩
    | step _ h1 rest => exact .inl ⟨_, _, _, h1, srcSteps_of rest, rfl⟩
  · rw [hpre, quiet]
    exact ((eraseInternalEvents_append tr1 []).trans (by rw [er]; rfl)).symm

end BeamcProofs.RouteB.Checker.RetArm
