import BeamcProofs.CertCheck.LeftVals
import BeamcProofs.RouteB.Checker.LeftArm
import BeamcProofs.RouteB.Checker.RetClause

/-!
# `StepL`'s `.ret` clause, assembled (TAIL-BIF-LAST, WHOLE-STEP; LV)

The source waits at a tail BIF's row and the path is at its `End` (`RetClause.end_here`), pushed by a `Ret` or a tail
resolver's call (`EndKind.op_ret`; no accepted run comes to a `Trap`). The word the machine hands back represents the
builtin's answer (`LeftVals.left_ret_vals`, `left_xret_vals`), and the machine's return is the one of `StepW`'s clause
(`RetMach.ret_into`, `ret_out`; `XretMach.xret_into`, `xret_out`). So the source makes its owed step: both sides are
back in the caller, or the run ends (`LeftArm.left_return`, `left_stop`).

Named premises: `RetClause.ret_clause`'s, and `rt` of `left_return` (a function that ends in a tail BIF returns one
`Term`, `DynamicTailsBoxed`).
-/

namespace BeamcProofs.RouteB.Checker.LeftClause

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.CertCheck
open BeamcProofs.CertCheck.BarStepOnce (SegFwd)
open BeamcProofs.CertCheck.CutChecked (EmptyPos)
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.SegprodTrace
open BeamcProofs.RouteB.Checker.AbsorbedOf (TableOf)
open BeamcProofs.RouteB.Checker.BranchHopOf (BranchRun CutLabels)
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.EdgeArm (EdgeStat)
open BeamcProofs.RouteB.Checker.EmptyCall (SegsOk)
open BeamcProofs.RouteB.Checker.EmptySteps
open BeamcProofs.RouteB.Checker.EndKind
open BeamcProofs.RouteB.Checker.MacroBounds
open BeamcProofs.RouteB.Checker.Pending
open BeamcProofs.RouteB.Checker.RetClause
open BeamcProofs.RouteB.Checker.RetMach
open BeamcProofs.RouteB.Checker.StackRun
open BeamcProofs.RouteB.Checker.WalkPos (FnFacts)
open BeamcProofs.RouteB.Checker.WalkReach (AbsorbedAt)
open BeamcProofs.RouteB.Checker.XretMach
open BeamcProofs.SsaSym.W (Reads)
open BeamcProofs.Opt.FullPassSound (eraseInternalEvents)
open BeamcProofs.Top (InLen)
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim

variable {World : Type} {P : WProg World} {mabi : MachEv.Abi} {R : WRun P mabi}

/-- **What `StepL` asks of a `.ret` step.** -/
def LeftGoal (P : WProg World) (mabi : MachEv.Abi) (R : WRun P mabi)
    (Stack : List (Kont World) → State World → MachEv.State World → Prop) (σs : State World) (k : Nat × Nat)
    (ev : List (semM P mabi).Ev) (k' : Nat × Nat) : Prop :=
  ∃ σs' evs, ((semW P mabi R).SrcPlus σs evs σs' ∨ (σs' = σs ∧ evs = [] ∧ wdepthT R k' < wdepthT R k)) ∧
    (((wholeChecked P mabi R Stack).Exit σs' k' ∧
        eraseInternalEvents (List.append (oweL P σs) ev) =
          eraseInternalEvents (List.append evs (preOf P σs'))) ∨
      ∃ w ∈ resumes P, (wholeChecked P mabi R Stack).Contract (wc w) σs' k' ∧
        eraseInternalEvents (List.append (oweL P σs) ev) = eraseInternalEvents (evs : Trace))

/-- The outermost function's return: `LeftArm.left_stop` as the clause's exit. -/
theorem goal_stop (Sh : P.Shared) {g : Nat} (hg : g < P.nfun) {row : MachEv.AbiRow} {k k' : Nat × Nat}
    {σs : State World} {v : FullVal} {w : BitVec 64} {ev : List (semM P mabi).Ev} (hev : ev = [])
    (hs : StackL P (StackR P mabi R row) [] σs (R.T.st k.1)) (gone : SrcGone (P.X g) σs v)
    (out : (R.T.st k'.1).outcome = .returned w) (fr : (R.T.st k'.1).frames = (R.T.st k.1).frames)
    (view : MachEv.heapView P.arch P.prog (R.T.st k'.1) = MachEv.heapView P.arch P.prog (R.T.st k.1))
    (hw : FullRepr (MachEv.heapView P.arch P.prog (R.T.st k.1)) w v) :
    LeftGoal P mabi R (StackR P mabi R row) σs k ev k' := by
  obtain ⟨hd, hx, he⟩ := LeftArm.left_stop (ev := ev) Sh hg (by subst hev; rfl) hs gone out fr (by rw [view]; exact hw)
  exact ⟨σs, [], .inr ⟨rfl, rfl, hd⟩, .inl ⟨hx, he⟩⟩

/-- The return into the caller: `LeftArm.left_return` from what the machine's return leaves (`RetInto`). -/
theorem goal_return (Sh : P.Shared) {g : Nat} (hg : g < P.nfun) {row : MachEv.AbiRow} (A : RetAbi P row)
    (tr : P.TraceOk) (hC : R.Cut = CutAt P R.T.st)
    (hU : R.U = Raising P R.T.st) {K : Kont World} (segs : SegsOk P K.g) (T : TableOf P K.g)
    (sf : ∀ (ci : Usize) (hs : ci.val < (P.X K.g).segs.val.length), SegFwd (P.X K.g).segs.val[ci.val])
    (trav : R.Trav K.g K.c K.k0 (K.ch.length - 1) K.kc) {k : Nat × Nat} {kr : Nat}
    (ret : R.Returns K.kc kr) (np : ¬ Raising P R.T.st kr) {eC : Nat → BitVec 64} {ks : List (Kont World)}
    {σs : State World} {v : FullVal} {w : BitVec 64} {ev : List (semM P mabi).Ev} (hev : ev = [])
    (hs : Stacked P mabi R (StackL P (StackR P mabi R row)) eC (K :: ks) σs k) (pend : Pend P R ks kr)
    (safe : BeamcProofs.Top.SafeFrom (FullSsa.step P.runtime P.code) σs) (gone : SrcGone (P.X g) σs v)
    (hv : FullRepr (MachEv.heapView P.arch P.prog (R.T.st k.1)) w v) (hf : (R.T.st k.1).func = g)
    (rt : (P.X g).f.ret_types.val = [.Term]) (m : RetInto P mabi row K (R.T.st k.1) (R.T.st kr) w) :
    LeftGoal P mabi R (StackR P mabi R row) σs k ev (kr, 0) := by
  obtain ⟨hs, ⟨-, ent⟩, -⟩ := hs
  obtain ⟨σs', evs, h1, h2⟩ := LeftArm.left_return (ev := ev) Sh hg A.nr tr hC hU segs T sf trav ret np
    (by subst hev; rfl) hs ent pend safe gone (by rw [m.view, m.ret]; exact hv) hf rt m.lims m.exit m.call
    (by rw [m.proc]; obtain ⟨_, h, -⟩ := hs; exact h.1.2) (by rw [m.proc]) (by rw [m.proc]) (by rw [m.proc])
    (by rw [m.view]; exact viewLe_refl _)
  exact ⟨σs', evs, .inl h1, .inr h2⟩

/-- **`StepL`'s `.ret` clause** at `StackR`. -/
theorem left_clause (R0 : Reads) (gcG : GcGrows) (fn : ∀ g, g < P.nfun → FnFacts P g) (hRB : R.B = B P R.T.st)
    (hC : R.Cut = CutAt P R.T.st)
    (hU : R.U = Raising P R.T.st) (hE : R.E = E P R.T.st R.T.len) (h0 : (R.T.st 0).frames = [])
    (hz : (R.T.st 0).m.pc = 0)
    (thunk : ∀ f, mach_verify.segprod.THUNK_APPLY_MFA_PACKED = ok f → P.tbl.thunkOf f.val = some .applyMfaPacked)
    (abs : ∀ g, g < P.nfun → ∀ i, InLen R.T.len (i + 1) → ¬ B P R.T.st (i + 1) → AbsorbedAt P R.T.st g i)
    (Sh : P.Shared) (tr : P.TraceOk) {row : MachEv.AbiRow} (A : RetAbi P row)
    (prog : ∀ g, g < P.nfun → TableOf P g ∧ SegsOk P g ∧
      ∀ (ci : Usize) (hs : ci.val < (P.X g).segs.val.length), SegFwd (P.X g).segs.val[ci.val])
    {g : Nat} (hg : g < P.nfun) (CL : CutLabels P g) (lk : (P.X g).LinkOk) (lf : (P.X g).LitFacts)
    {sigs : BeamcProofs.SsaSym.Sigs} (S : EdgeStat (P.X g) sigs) (no : (P.W g).arF.overflow = false)
    (rets0 : ∀ ci n (cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms), (P.W g).C ci n = some cl →
      ∃ r, cl.pB.ri.rets.val[0]? = some r ∧ r.val = P.arch.retReg ∧ r ≠ cl.pB.ri.ctx ∧ r ≠ cl.pB.ri.sp)
    (mb : (P.X g).mabi = mabi) (noEntry : P.prog.funcAt P.prog.xret = none)
    {k k' : Nat × Nat} {ev : List (semM P mabi).Ev} (hop : R.T.hop R.B R.E k ev k') {k0 c i : Nat}
    (stubB : AtCut P (R.T.st k.1) → ¬ InStub P R.T.st k.1) (trav : R.Trav g c k0 i k) {π : Nat → Nat}
    (ep : EmptyPos (P.X g) (P.W g) R.Cut c π i k) {eC : Nat → BitVec 64} {pin : EntryPin} {σs : State World}
    (hI : BeamcProofs.CertCheck.CutWalk.Inv (P.X g) eC pin (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g) c π i σs
      (R.T.st k.1)) (la : LeftAll (P.X g) c π i)
    (pre : ∀ pi ci ar0 w0 y psT lits, Accepted (P.X g) pi ci ar0 w0 → TgtAt (P.X g) pi ci ar0 w0 i y psT lits →
      (P.W g).arF.nodes.val <+: y.1.nodes.val)
    (br : k.2 = R.E k.1 → BranchRun P R.T.st k.1) {p : CPath} (hp : p ∈ P.paths g) (hx : Extends p c π i)
    (hk : P.kind g p i = .ret) (al8 : ((R.T.st k.1).m.regs P.arch.heapReg).toNat % 8 = 0)
    (rt : (P.X g).f.ret_types.val = [.Term]) {ks : List (Kont World)}
    (hs : Stacked P mabi R (StackL P (StackR P mabi R row)) eC ks σs k)
    (xr : (R.T.st k.1).func = g → ∀ cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms, CallOk (P.W g).p0 cl →
      TailRes (P.W g) cl → (R.T.st k.1).m.pc = cl.pos.val + 4 → (R.T.st k.1).m.regs cl.pB.ri.cret.val = P.prog.xret)
    (vsafe : RetSafe P R) :
    LeftGoal P mabi R (StackR P mabi R row) σs k ev k' := by
  have F := fn g hg
  obtain ⟨T, segs, sf⟩ := prog g hg
  obtain ⟨pi, ci, ar0, w0, t, y, psT, lits, ar, st, stp, e, a, cl, H⟩ := end_here F T tr segs hI hp hx (.inl hk)
  rw [hk] at H
  have en := F.ends ci H.hs
  obtain ⟨e1, e2, -, e4, e5, e6⟩ := Sh g hg
  have hfn : (R.T.st k.1).func = g := H.pos.1.trans e6
  rcases op_ret (T.inv ci H.hs) en H.step H.isEnd H.call H.kind with hret | ⟨f, n, hf⟩ | ht
  rotate_left
  · obtain ⟨tl, last⟩ := tailRes_end (T.inv ci H.hs) (T.noErr ci H.hs) H.step H.isEnd H.call hf
    have nop : ∀ {o : beamc_core.mach.MachOp}, cl.op = o → o ≠ .CallFunc f n → False :=
      fun h hn => hn (h.symm.trans hf)
    have he : k.2 = R.E k.1 := StepArm.macro_at fn hRB hC hE abs hg CL stubB sf trav hop hI ep H.path H.here H.call
      (fun _ h => nop h nofun) (fun _ _ h => nop h nofun) fun h => EmptySel.lead_notTail h tl
    obtain ⟨v, gone, safe, hv, hcsr⟩ := BeamcProofs.CertCheck.LeftVals.left_xret_vals R0 gcG H.path.2.1 H.tgt H.hpc
      H.hs H.iter H.body (H.left la) H.facts H.run lk lf S.heap S.ret (by rw [e1]; exact al8) (T.inv ci H.hs) en no
      (pre _ _ _ _ _ _ _ H.path.2.1 H.tgt) H.pos H.call tl last (by rw [e1]; exact rets0 _ _ _ H.call)
      (by rw [e1]; exact A.csrs)
    rw [e1, e2, mb] at hv
    rw [e1] at hcsr
    rw [e4, e5] at safe
    have at_ := atXret_of T hfn noEntry (xr hfn cl) ((T.inv ci H.hs).ok _ _ H.call) tl
      (BeamcProofs.CertCheck.XretVals.xret_at H.pos H.call tl last).1
    obtain ⟨rfl, rfl, hst⟩ := xret_hop hRB hop he at_.op
    cases ks with
    | nil =>
      obtain ⟨_, hs0, -⟩ := hs.1
      obtain ⟨hev, out, fr, view⟩ := xret_out at_ hst hs0
      exact goal_stop Sh hg hev hs.1 gone out fr view hv
    | cons K ks =>
      have hKg : K.g < P.nfun := hs.2.2.1.1
      obtain ⟨TK, segsK, sfK⟩ := prog K.g hKg
      obtain ⟨_, hs0, -⟩ := hs.1
      obtain ⟨hev, m⟩ := xret_into A.row A.lay A.fc A.rk A.rs A.rh at_ hst hs0
        fun r hr hn => (hcsr r hr).trans (hs.2.1.1 r hr hn)
      obtain ⟨-, hKt, ret, pend⟩ := pend_ret A.nr hRB hop he (congrArg List.length m.frames) hs.2.2
      have np := raising_ret hRB hop he (br he).prop (xret_off at_.op) (fun l h => by cases at_.op.symm.trans h)
        (fun l h => by cases at_.op.symm.trans h) (fun _ _ h => by cases at_.op.symm.trans h)
        (vsafe.lands (WTrace.hop_in hop).2 (.inr ⟨_, at_.op⟩) m.ret hv)
      exact goal_return Sh hg A tr hC hU segsK TK sfK hKt ret np hev hs pend safe gone hv hfn rt m
  · exact (BeamcProofs.CertCheck.CutWalk.no_trap_call R0 gcG H.path.2.1 H.tgt H.run H.body H.facts (F.ends ci) lk lf
      S.stat cl H.call ht).elim
  have nop : ∀ {o : beamc_core.mach.MachOp}, cl.op = o → o ≠ .Ret → False := fun h hn => hn (h.symm.trans hret)
  have he : k.2 = R.E k.1 := StepArm.macro_at fn hRB hC hE abs hg CL stubB sf trav hop hI ep H.path H.here H.call
    (fun _ h => nop h nofun) (fun _ _ h => nop h nofun) fun h => by
      rcases h with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, _, h, -⟩ <;> exact nop h nofun
  obtain ⟨d, ab⟩ := absorb_here H.pos H.call (fun _ _ h => nop h nofun) fun _ _ h => nop h nofun
  obtain ⟨v, gone, safe, hv, hcsr⟩ := BeamcProofs.CertCheck.LeftVals.left_ret_vals R0 gcG H.path.2.1 H.tgt H.hpc H.hs
    H.iter H.body (H.left la) H.facts H.run lk lf S.heap S.ret (by rw [e1]; exact al8) (T.inv ci H.hs) en no
    (pre _ _ _ _ _ _ _ H.path.2.1 H.tgt) H.pos H.call hret
    (by rw [e1]; exact (rets0 _ _ _ H.call).imp fun _ h => ⟨h.1, h.2.1⟩) (by rw [e1]; exact A.csrs)
  rw [e1, e2] at hv
  rw [e1] at hcsr
  rw [e4, e5] at safe
  obtain ⟨j, rfl, rfl, hsj, hopj, hst⟩ := ret_hop hRB h0 hz thunk T CL hop he (br he) hfn ab hret
  cases ks with
  | nil =>
    obtain ⟨_, hs0, -⟩ := hs.1
    obtain ⟨hev, out, fr, view⟩ := ret_out hsj hopj hst hs0
    exact goal_stop Sh hg hev hs.1 gone out fr view hv
  | cons K ks =>
    have hKg : K.g < P.nfun := hs.2.2.1.1
    obtain ⟨TK, segsK, sfK⟩ := prog K.g hKg
    obtain ⟨_, hs0, -⟩ := hs.1
    obtain ⟨hev, m⟩ := ret_into A.row A.lay A.fc A.rk A.rs A.rh hsj hopj hst hs0
      fun r hr hn => (hcsr r hr).trans (hs.2.1.1 r hr hn)
    obtain ⟨-, hKt, ret, pend⟩ := pend_ret A.nr hRB hop he (congrArg List.length m.frames) hs.2.2
    have np := raising_ret hRB hop he (br he).prop (ret_off hopj) (fun l h => by cases hopj.symm.trans h)
      (fun l h => by cases hopj.symm.trans h) (fun _ _ h => by cases hopj.symm.trans h)
      (vsafe.lands (WTrace.hop_in hop).2 (.inl hopj) m.ret hv)
    exact goal_return Sh hg A tr hC hU segsK TK sfK hKt ret np hev hs pend safe gone hv hfn rt m

end BeamcProofs.RouteB.Checker.LeftClause
