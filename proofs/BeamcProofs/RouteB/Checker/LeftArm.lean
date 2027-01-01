import BeamcProofs.CertCheck.BifReturn
import BeamcProofs.CertCheck.CallAt
import BeamcProofs.RouteB.Checker.EnterStay
import BeamcProofs.RouteB.Checker.LeftEnd
import BeamcProofs.RouteB.Checker.PlainStay
import BeamcProofs.RouteB.Checker.RetArm
import BeamcProofs.RouteB.Checker.StepArm

/-!
# The steps around a tail BIF's wait (TAIL-BIF-LAST; LV)

The target calls the builtin of a `TailCallBif`, runs its frame's exit and returns; the source does all of it in one
step, at the target's return. Between, it waits at its row (`WCut.left`).

* `left_arm`: `StepW`'s `.rtcall` clause at a tail BIF's call that returned: the source has run silently to the row
  (`CallAt.inv_call`; `left_move`), the call's events are owed (`oweL_of`), and the `left` contract holds;
* `plain_left`: `StepL`'s `.plain` clause: `PlainStay.stay_next`, at the process the owed step leads to;
* `left_return`, `left_stop`: `StepL`'s `.ret` clause: the source makes its step and is back in the caller's
  continuation, or its step ends the run, where it stays and the target stops.

Named premises, beside those of `stay_next` and `StepArm.return_arm`: the machine's `Ret` (`exit`, `call`, `lims`: the
callee kept its caller, as `CalleeRun.stackK_pop`'s; `noexit`, `world`, `mbox`, `pid`, `view`: it touches no process and
no heap value), that the returned word represents the builtin's answer (`hv`, `hw`; CUT-P-ENDS), and that a function
ending in a `TailCallBif` returns one `Term` (`rt`: `CutRetTypes.wprog_ret`; WHOLE-STACK).
-/

namespace BeamcProofs.RouteB.Checker.LeftArm

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.CertCheck
open BeamcProofs.CertCheck.BarStepOnce (SegFwd)
open BeamcProofs.CertCheck.CallMove (StayRuns leftAll_stay)
open BeamcProofs.CertCheck.CutChecked (EmptyPos OnArm RunAt inv_congr)
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.SegprodTrace
open BeamcProofs.CertCheck.WorldAhead (Ahead)
open BeamcProofs.RouteB.Checker.AbsorbedOf
open BeamcProofs.RouteB.Checker.AheadStay
open BeamcProofs.RouteB.Checker.BranchHopOf
open BeamcProofs.RouteB.Checker.CallContract
open BeamcProofs.RouteB.Checker.CutCompose (low)
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.EmptyCall
open BeamcProofs.RouteB.Checker.EmptySteps
open BeamcProofs.RouteB.Checker.LeftEnd
open BeamcProofs.RouteB.Checker.MacroBounds
open BeamcProofs.RouteB.Checker.MacroWindow (ProducerOf)
open BeamcProofs.RouteB.Checker.Pending
open BeamcProofs.RouteB.Checker.RetArm
open BeamcProofs.RouteB.Checker.StackRun
open BeamcProofs.RouteB.Checker.WalkPos (FnFacts)
open BeamcProofs.RouteB.Checker.WalkReach (AbsorbedAt)
open BeamcProofs.SsaSym.Ext (ResVia)
open BeamcProofs.SsaSym.W (Reads)
open BeamcProofs.Opt.FullPassSound (eraseInternalEvents eraseInternalEvents_append)
open BeamcProofs.Top (InLen)
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim

variable {World : Type} {P : WProg World} {mabi : MachEv.Abi} {R : WRun P mabi}

/-! ## The owed step -/

/-- **A tail BIF's step** at `σ`, from `BifReturn.tailBif_both`: to the caller at the process `pr`, or the run's end;
its events, the end's left out, are the call's (`tr`). -/
def TailStep (X : CutCtx World) (σ : State World) (pr : Process World) (tr : Trace) : Prop :=
  (∃ evs σ', FullSsa.step X.runtime X.code σ = .next evs σ' ∧ σ'.process = pr ∧
      eraseInternalEvents evs = eraseInternalEvents tr) ∨
    (σ.stack = [] ∧ ∃ evs v, FullSsa.step X.runtime X.code σ = .done (evs ++ [.evReturn v]) (.returned v) ∧
      eraseInternalEvents evs = eraseInternalEvents tr)

/-- **What the source owes at the row is the builtin's call.** -/
theorem oweL_of (Sh : P.Shared) {g : Nat} (hg : g < P.nfun) {σ : State World} {pr : Process World} {tr : Trace}
    (h : TailStep (P.X g) σ pr tr) : eraseInternalEvents (oweL P σ) = eraseInternalEvents tr := by
  unfold oweL
  rcases h with ⟨evs, σ', h, -, e⟩ | ⟨-, evs, v, h, e⟩
  · rw [low_next Sh hg h]
    exact e
  · rw [low_done Sh hg h]
    simp only [List.dropLast_concat]
    exact e

/-- **The waiting stack relation at the row**, from the stack relation at the call's process. -/
theorem stackL_of (Sh : P.Shared) {g : Nat} (hg : g < P.nfun)
    {Stack : List (Kont World) → State World → MachEv.State World → Prop} {ks : List (Kont World)} {σ : State World}
    {pr : Process World} {tr : Trace} {σt : MachEv.State World} (h : TailStep (P.X g) σ pr tr)
    (hs : Stack ks { σ with process := pr } σt) (w : TailW P mabi σ σt) : StackL P mabi Stack ks σ σt := by
  refine ⟨pr, hs, fun tr' σ1 h1 => ?_, w⟩
  rcases h with ⟨evs, σ', h, e, -⟩ | ⟨-, evs, v, h, -⟩
  · rw [low_next Sh hg h] at h1
    cases h1
    exact e
  · rw [low_done Sh hg h] at h1
    cases h1

/-- A source whose owed step returns enters no function. -/
theorem gone_low (Sh : P.Shared) {g : Nat} (hg : g < P.nfun) {σ : State World} {v : FullVal}
    (gone : SrcGone (P.X g) σ v) {evs : Trace} {m pc : Nat} {vs : List FullVal} :
    low P.runtime P.code σ ≠ .next evs (BeamcProofs.CertCheck.TailVals.entered P.runtime σ m pc vs) := by
  intro h
  obtain ⟨-, -, -, e, -⟩ := Sh _ hg
  rcases id gone with ⟨_, _, _, hs, -, -⟩ | ⟨-, _, hs⟩
  · obtain ⟨rfl, rfl⟩ := TracedStep.next.inj ((low_next Sh hg hs).symm.trans h)
    exact gone.not_enters ⟨_, hs.trans (congrArg (fun r => TracedStep.next _
      (BeamcProofs.CertCheck.TailVals.entered r σ m pc vs)) e.symm)⟩
  · cases (low_done Sh hg hs).symm.trans h

/-- **At a tail BIF's row nothing is asked of the machine's exit**: the owed step returns. -/
theorem tailW_gone (Sh : P.Shared) {g : Nat} (hg : g < P.nfun) {σ : State World} {v : FullVal}
    (gone : SrcGone (P.X g) σ v) {σt : MachEv.State World} (hf : σt.func = g) (na : ¬ AtApply (P.X g) σ) :
    TailW P mabi σ σt := by
  subst hf
  exact ⟨fun evs m pc vs h => absurd h (gone_low Sh hg gone), fun h => absurd h na⟩

/-! ## The call -/

/-- **The source's silent run to the row** is a move (`b`), or no step at all. -/
theorem left_move {Q : State World → Prop} {σs σ1 : State World} {tr : Trace}
    (run : ResVia Q P.runtime P.code σs tr σ1) (er : eraseInternalEvents tr = []) {k k' : Nat × Nat}
    (hd : wdepthT R k' ≤ wdepthT R k) :
    ∃ b evs, ((b = true ∧ (semW P mabi R).SrcPlus σs evs σ1) ∨
        (b = false ∧ σ1 = σs ∧ evs = [] ∧ wdepthT R k' ≤ wdepthT R k)) ∧
      eraseInternalEvents (evs : Trace) = [] := by
  cases run with
  | refl s => exact ⟨false, [], .inr ⟨rfl, rfl, rfl, hd⟩, rfl⟩
  | step _ h1 rest => exact ⟨true, _, .inl ⟨rfl, _, _, _, h1, srcSteps_of rest, rfl⟩, er⟩

/-- **`StepW`'s `.rtcall` clause at a tail BIF's call that returned**: the source waits at the row (`left`), the call's
events owed. `run`, `hI`, `la`: `CallAt.inv_call`'s; `step`: `BifReturn.tailBif_both`'s. -/
theorem left_arm (R0 : Reads) (gcG : GcGrows) (Sh : P.Shared) {g c k0 i : Nat} (hg : g < P.nfun) (F : FnFacts P g)
    (T : TableOf P g) (tr : P.TraceOk) (segs : SegsOk P g) {π : Nat → Nat} {p : CPath} (hp : p ∈ P.paths g)
    (hx : Extends p c π i) (hl : i + 1 < p.shape.len) (hk : P.kind g p i = .rtcall) {k k' : Nat × Nat}
    {ev : List (semM P mabi).Ev} (trav : R.Trav g c k0 i k) (hop : R.T.hop R.B R.E k ev k')
    (nx : (¬ R.Cut k' ∧ (R.T.st k'.1).frames.length = (R.T.st k.1).frames.length ∧ ¬ R.U k'.1) ∧
      EmptyPos (P.X g) (P.W g) R.Cut c (push π i (p.choice i)) (i + 1) k')
    (running : (R.T.st k.1).outcome = .running) {eC : Nat → BitVec 64} {pin : EntryPin} {ks : List (Kont World)}
    {σs σ1 : State World} {Q : State World → Prop} {tr1 trc : Trace}
    {Stack : List (Kont World) → State World → MachEv.State World → Prop}
    (run : ResVia Q P.runtime P.code σs tr1 σ1) (er : eraseInternalEvents tr1 = [])
    (hI : BeamcProofs.CertCheck.CutWalk.Inv (P.X g) eC pin (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g) c
      (push π i (p.choice i)) (i + 1) σ1 (R.T.st k'.1))
    (la : LeftAll (P.X g) c (push π i (p.choice i)) (i + 1)) {pr : Process World} (step : TailStep (P.X g) σ1 pr trc)
    (hev : eraseInternalEvents (ev : Trace) = eraseInternalEvents trc)
    (hs : Stack ks { σ1 with process := pr } (R.T.st k'.1))
    (tw : TailW P mabi σ1 (R.T.st k'.1)) (ent : EntryCsr P mabi eC ks (R.T.st k'.1))
    (pend : Pend P R ks k'.1) :
    ∃ b σs' evs, ((b = true ∧ (semW P mabi R).SrcPlus σs evs σs') ∨
        (b = false ∧ σs' = σs ∧ evs = [] ∧ wdepthT R k' ≤ wdepthT R k)) ∧
      eraseInternalEvents (ev : Trace) = eraseInternalEvents (List.append evs (oweL P σs')) ∧
      (wholeChecked P mabi R Stack).Contract (wc (.left g c (chOf p (i + 1)) b)) σs' k' := by
  have hd : wdepthT R k' ≤ wdepthT R k := by
    unfold wdepthT wdepth
    rw [nx.1.2.1, running]
    split <;> omega
  obtain ⟨b, evs, mv, e0⟩ := left_move (R := R) run er hd
  refine ⟨b, σ1, evs, mv, ?_, ?_⟩
  · refine hev.trans ((oweL_of Sh hg step).symm.trans ?_)
    exact ((eraseInternalEvents_append evs (oweL P σ1)).trans (by rw [e0, List.nil_append])).symm
  obtain ⟨-, h2, h3⟩ := rtcall_next hg hp hx hk trav hop nx
  have hx' : Extends p c (push π i (p.choice i)) (i + 1) := by
    refine ⟨hx.1, hl, fun j hj => ?_⟩
    unfold push
    split
    · next h => rw [h]
    · exact hx.2.2 j (by omega)
  have hret := left_ret R0 gcG F T tr segs hp hx' la
  have same : ∀ j < i + 1, shiftCh (chOf p (i + 1)) (fun _ => 0) j = push π i (p.choice i) j := by
    intro j hj
    rw [shiftCh_chOf hj]
    exact hx'.2.2 j hj
  show WContract P R Stack (wc (.left g c (chOf p (i + 1)) b)) σ1 k'
  simp only [WContract, dec_wc]
  refine ⟨mem_lefts.mpr ⟨g, hg, p, hp, i + 1, ?_, by omega, hret, b, by rw [hx.1]⟩, k0, eC, pin, ks, h2, h3, ?_,
    ⟨stackL_of Sh hg step hs tw, ent, pend⟩, ?_⟩
  · exact List.mem_cons_of_mem _ (List.mem_map.mpr
      ⟨i, List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), by simp [hk]⟩, rfl⟩)
  · rw [chOf_length]
    exact inv_congr hI same
  · rw [chOf_length]
    exact leftAll_congr la same

/-! ## The frame's exit -/

/-- **`StepL`'s `.plain` clause**: the source stays at its row, the machine a step nearer to its return. -/
theorem plain_left (R0 : Reads) (gcG : GcGrows) (tro : P.TraceOk) (UA : CutUnwind.UnwArch P.arch P.prog)
    (all : ∀ g ops, P.prog.funcs[g]? = some ops → g < P.nfun)
    (entry : ∀ f, f < P.nfun → P.entry f < (P.X f).cert.cut.cuts.val.length ∧ cutPc (P.X f) (P.entry f) = 0)
    (fn : ∀ g, g < P.nfun → FnFacts P g)
    (hRB : R.B = B P R.T.st) (hC : R.Cut = CutAt P R.T.st)
    (hU : R.U = Raising P R.T.st) (hE : R.E = E P R.T.st R.T.len)
    (h0 : (R.T.st 0).frames = []) (hz : (R.T.st 0).m.pc = 0)
    (thunk : ∀ f, mach_verify.segprod.THUNK_APPLY_MFA_PACKED = ok f → P.tbl.thunkOf f.val = some .applyMfaPacked)
    {thunkOf : Nat → Option MachEv.ThunkKind} {unpack : BitVec 64 → Option (Nat × Nat × Nat)}
    {exportOf : Nat → Nat → Nat → Option (BitVec 64)}
    (htbl : P.tbl = MachEv.abiTable P.arch thunkOf unpack exportOf)
    (abs : ∀ g, g < P.nfun → ∀ i, InLen R.T.len (i + 1) → ¬ B P R.T.st (i + 1) → AbsorbedAt P R.T.st g i)
    (hP : ProducerOf P) (Sh : P.Shared) {g : Nat} (hg : g < P.nfun) (T : TableOf P g) (E0 : EntryLabel P g)
    (no : (P.W g).arF.overflow = false) (lk : (P.X g).LinkOk) (lf : (P.X g).LitFacts)
    (sf : ∀ (ci : Usize) (hs : ci.val < (P.X g).segs.val.length), SegFwd (P.X g).segs.val[ci.val])
    {k k' : Nat × Nat} {ev : List (semM P mabi).Ev} (hop : R.T.hop R.B R.E k ev k') {k0 c i : Nat}
    (stubB : AtCut P (R.T.st k.1) → ¬ InStub P R.T.st k.1) (trav : R.Trav g c k0 i k) {π : Nat → Nat}
    (ep : EmptyPos (P.X g) (P.W g) R.Cut c π i k) {eC eC' : Nat → BitVec 64} {pin : EntryPin} {σs : State World}
    (hI : BeamcProofs.CertCheck.CutWalk.Inv (P.X g) eC pin (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g) c π i σs
      (R.T.st k.1))
    (pre : ∀ pi ci ar0 w0 y psT lits, Accepted (P.X g) pi ci ar0 w0 → TgtAt (P.X g) pi ci ar0 w0 i y psT lits →
      (P.W g).arF.nodes.val <+: y.1.nodes.val)
    {p : CPath} (hp : p ∈ P.paths g) (hx : Extends p c π i) (hk : P.kind g p i = .plain)
    (arm : k.2 = R.E k.1 → OnArm (P.X g) eC pin c π i p (R.T.st k.1))
    (runs : StayRuns (P.X g) eC eC' pin c (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g) (push π i (p.choice i)) i σs
      (R.T.st k.1) (R.T.st k'.1))
    (opens : ∀ k', R.ATrav k0 (i + 1) k' →
      SlotOpens (P.X g) c (P.cm g k0) (push π i (p.choice i)) i (R.T.st k'.1))
    (stub : StubStays R k.1)
    (mac : k.2 = R.E k.1 → BranchRun P R.T.st k.1 ∧ ¬ InStub P R.T.st k'.1 ∧ (R.T.st k'.1).func = g ∧
      ¬ Raising P R.T.st k'.1 ∧ ¬ InWindow P R.T.st k'.1)
    (segs : SegsOk P g) (la : LeftAll (P.X g) c π i)
    {row : MachEv.AbiRow} {ks : List (Kont World)} (stack : StackL P mabi (StackR P mabi R row) ks σs (R.T.st k.1))
    (ent : EntryCsr P mabi eC' ks (R.T.st k'.1)) (pend : Pend P R ks k.1)
    (keep : ∀ m, InLen R.T.len (m + 1) → StaysAt P (R.T.st m) (R.T.st (m + 1)) →
      KeepsCallers P mabi (R.T.st m) (R.T.st (m + 1)))
    (ncl : ∀ ci (cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms) y,
      TgtPc (P.X g) (P.W g) pin ci (R.T.st k.1) y → (P.W g).C ci y.2.2.1.step.val = some cl →
        ¬ HandlerClobStep (P.W g) cl y.2.2.1.step.val)
    (nha : k.2 < R.E k.1 → ¬ HandlerClobArr P R.T.st k.1)
    (nclE : k.2 < R.E k.1 → ∀ pi ci ar0 w0 tr, RunAt (P.X g) c (push π i (p.choice i)) i pi ci ar0 w0 tr → ∀ n ch cl,
      tr[i]? = some (n, ch) → (P.W g).C ci n = some cl → ¬ HandlerClobStep (P.W g) cl n) :
    P.kind g p (nextEnd P g p i) = .ret ∧
    (semW P mabi R).erase ev = [] ∧ wdepthT R k' ≤ wdepthT R k ∧
      (¬ R.Cut k' ∧ (R.T.st k'.1).frames.length = (R.T.st k.1).frames.length ∧ ¬ R.U k'.1) ∧
      EmptyPos (P.X g) (P.W g) R.Cut c (push π i (p.choice i)) (i + 1) k' ∧
      LeftAll (P.X g) c (push π i (p.choice i)) (i + 1) ∧
      ∃ eC' pin', BeamcProofs.CertCheck.CutWalk.Inv (P.X g) eC' pin' (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g) c
          (push π i (p.choice i)) (i + 1) σs (R.T.st k'.1) ∧
        Stacked P mabi R (StackL P mabi (StackR P mabi R row)) eC' ks σs k' := by
  have F := fn g hg
  have hret := left_ret R0 gcG F T tro segs hp hx la
  have hl : i + 1 < p.shape.len := by
    have hi := hx.2.1
    rcases nextEnd_spec P g p (s := i) (by omega) with ⟨a, b, -, -⟩ | ⟨a, d⟩
    · rcases Nat.lt_or_ge i (nextEnd P g p i) with h | h
      · omega
      · rw [show nextEnd P g p i = i by omega, hk] at hret
        cases hret
    · rw [d _ (by omega) (by omega)] at hret
      cases hret
  have hsrc := src_plain F tro segs hp hl hk
  obtain ⟨pr, st, hpr, tw⟩ := stack
  obtain ⟨q, hd, n1, n2, hI', st', hfn⟩ := PlainStay.stay_next fn hRB hC hU hE h0 hz thunk htbl abs hP Sh hg T E0 no lk
    lf sf
    hop stubB trav ep hI pre hp hx hl hsrc arm runs opens stub mac st keep ncl nha nclE
  exact ⟨hret, q, hd, n1, n2, leftAll_stay F.paths hp hx hsrc la, eC', pin, hI', ⟨pr, st', hpr,
      EnterStay.tailW_next hRB hC hP UA all entry hop (fun he => (mac he).1.stub) hfn n1.1 n1.2.1 st'.1.1 tw⟩, ent,
    pend_hop (noRestart htbl) hRB hop n1.2.1.ge pend⟩

/-! ## The return -/

/-- **The source's owed step returns to the caller**, and the machine is back there too: `SrcBack`, `TgtBack`, and the
stack relation without the caller. -/
theorem left_back (Sh : P.Shared) {g : Nat} (hg : g < P.nfun) {row : MachEv.AbiRow} {K : Kont World}
    {ks : List (Kont World)} {σs : State World} {σt σt' : MachEv.State World} {v : FullVal}
    (hs : StackL P mabi (StackR P mabi R row) (K :: ks) σs σt) (gone : SrcGone (P.X g) σs v)
    (hf : σt.func = g) (rt : (P.X g).f.ret_types.val = [.Term])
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
    ∃ evs σ' rest, low P.runtime P.code σs = .next evs σ' ∧ oweL P σs = evs ∧ SrcBack K rest [v] σ' ∧
      TgtBack P mabi row K σt' ∧ ResTys P K [.Term] ∧ ResumeOk P mabi R row K ∧ StackR P mabi R row ks σ' σt' ∧
      (EntryCsr P mabi K.entryCsr ks K.call → EntryCsr P mabi (Callee.homeCsr P.arch P.prog σt') ks σt') := by
  obtain ⟨pr, hs, hpr, -⟩ := hs
  rcases gone with ⟨evs, σ0, σ', h, hs0, hr⟩ | ⟨h, -⟩
  swap
  · have h1 := hs.2.1.1
    unfold StackW at h1
    simp only [h] at h1
    generalize σt.frames = fs at h1
    cases h1
  have hlow := low_next Sh hg h
  have hp := hpr _ _ hlow
  have h0 : σ0.process = pr := by
    unfold returnValue returnValues at hr
    rw [← hp]
    split at hr
    · split at hr <;> cases hr
    · split at hr
      · cases hr; rfl
      · cases hr
  obtain ⟨σ2, rest, h2, sb, tb, rty, res, st, hent⟩ := stack_back (σ1 := σ0) (vs := [v]) hs
    (by rw [h0]) (by rw [h0]) (by rw [h0]) hs0 (by rw [show returnValues σ0 [v] = _ from hr]; exact nofun)
    lims exit call noexit world mbox pid view
  cases (show returnValues σ0 [v] = _ from hr).symm.trans h2
  rw [hf, rt] at rty
  refine ⟨evs, _, rest, hlow, ?_, sb, tb, rty, res, st, hent⟩
  unfold oweL
  rw [hlow]

/-- **`StepL`'s `.ret` clause where the function has a caller**: the source makes its step, and both sides are at the
caller's resume point (`StepArm.return_arm`). -/
theorem left_return (Sh : P.Shared) {g : Nat} (hg : g < P.nfun) {row : MachEv.AbiRow}
    (nr : ∀ c, (P.tbl.row c).resumes ≠ .restart) (tr : P.TraceOk) (hC : R.Cut = CutAt P R.T.st)
    (hU : R.U = Raising P R.T.st) {K : Kont World}
    (segs : SegsOk P K.g) (T : TableOf P K.g)
    (sf : ∀ (ci : Usize) (hs : ci.val < (P.X K.g).segs.val.length), SegFwd (P.X K.g).segs.val[ci.val])
    (trav : R.Trav K.g K.c K.k0 (K.ch.length - 1) K.kc) {k : Nat × Nat} {kr : Nat} (ret : R.Returns K.kc kr)
    (np : ¬ Raising P R.T.st kr) {ks : List (Kont World)} {σs : State World} {v : FullVal}
    {ev : List (semM P mabi).Ev} (quiet : eraseInternalEvents (ev : Trace) = [])
    (hs : StackL P mabi (StackR P mabi R row) (K :: ks) σs (R.T.st k.1)) (ent : EntryCsr P mabi K.entryCsr ks K.call)
    (pend : Pend P R ks kr)
    (safe : BeamcProofs.Top.SafeFrom (FullSsa.step P.runtime P.code) σs) (gone : SrcGone (P.X g) σs v)
    (hv : FullRepr (MachEv.heapView P.arch P.prog (R.T.st kr)) ((R.T.st kr).m.regs P.arch.retReg) v)
    (hf : (R.T.st k.1).func = g) (rt : (P.X g).f.ret_types.val = [.Term])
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
        eraseInternalEvents (List.append (oweL P σs) ev) = eraseInternalEvents (evs : Trace) := by
  obtain ⟨evs, σ', rest, hlow, ho, sb, tb, rty, res, st, hent⟩ := left_back Sh hg hs gone hf rt lims exit call
    noexit world mbox pid view
  refine ⟨σ', evs, ⟨σ', evs, [], hlow, .refl _, (List.append_nil _).symm⟩, _, res.1,
    StepArm.return_arm nr tr hC hU res segs T sf trav ret np sb (BeamcProofs.SsaSym.Ext.safeFrom_next safe hlow) rty tb
      (.cons hv .nil) st (hent ent) pend, ?_⟩
  exact (eraseInternalEvents_append (oweL P σs) ev).trans (by rw [quiet, List.append_nil, ho])

/-- **`StepL`'s `.ret` clause in the run's outermost function**: the source's step ends the run with the value the
machine stops with; the source stays, and nothing more is owed than that end's own events. -/
theorem left_stop (Sh : P.Shared) {g : Nat} (hg : g < P.nfun) {row : MachEv.AbiRow} {k k' : Nat × Nat}
    {σs : State World} {v : FullVal} {w : BitVec 64} {ev : List (semM P mabi).Ev}
    (quiet : eraseInternalEvents (ev : Trace) = []) (hs : StackL P mabi (StackR P mabi R row) [] σs (R.T.st k.1))
    (gone : SrcGone (P.X g) σs v) (out : (R.T.st k'.1).outcome = .returned w)
    (fr : (R.T.st k'.1).frames = (R.T.st k.1).frames)
    (hw : FullRepr (MachEv.heapView P.arch P.prog (R.T.st k'.1)) w v) :
    wdepthT R k' < wdepthT R k ∧ (wholeChecked P mabi R (StackR P mabi R row)).Exit σs k' ∧
      eraseInternalEvents (List.append (oweL P σs) ev) =
        eraseInternalEvents (List.append ([] : Trace) (preOf P σs)) := by
  obtain ⟨pr, ⟨⟨run, -⟩, sk, -, -⟩, -⟩ := hs
  have hst : σs.stack = [] := by
    have h := sk.1
    unfold StackW at h
    simp only at h
    generalize σt : (R.T.st k.1).frames = fs at h
    generalize σs.stack = cs at h ⊢
    cases h
    rfl
  rcases gone with ⟨evs, σ0, σ', h, hs0, hr⟩ | ⟨-, evs, h⟩
  · unfold returnValue returnValues at hr
    rw [hs0, hst] at hr
    cases hr
  have hlow := low_done Sh hg h
  obtain ⟨hex, hpre⟩ := exit_of (P := P) (mabi := mabi) hlow out hw
  have howe : oweL P σs = evs := by
    unfold oweL
    rw [hlow]
    simp only [List.dropLast_concat]
  refine ⟨?_, hex, ?_⟩
  · unfold wdepthT wdepth
    rw [fr, run, out]
    simp
  · rw [hpre, howe]
    exact (eraseInternalEvents_append evs ev).trans (by rw [quiet, List.append_nil]; rfl)

end BeamcProofs.RouteB.Checker.LeftArm
