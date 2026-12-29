import BeamcProofs.RouteB.Checker.AheadStay
import BeamcProofs.RouteB.Checker.EnterStay
import BeamcProofs.RouteB.Checker.RetArm
import BeamcProofs.RouteB.Checker.TailClause
import BeamcProofs.RouteB.Checker.XEnter

/-!
# A tail resolver found an export: both sides enter it (TAIL-MFA; A1)

The source waits at its `TailCallApply`, whose step enters an exported function, and the machine is at the `TailJmpInd`
of the tail resolver's exit with that function's x-entry in the return register (`TailW`, `EnterW`). The jump runs the
x-entry stub and is at the function's entry cut, whose contract holds (`XEnter.xentered_contract`), in the place of the
function that made the call.

* `XEntryAbi`: the register roles of the stub; `Enterable`: what is known of a function that may be entered so;
* `xreg_keep`, `xreg_out`, `xreg_apart`: the stub leaves the kept registers, and its words are apart from the young
  generation and from each other;
* `enter_left`: `StepL`'s `.ret` clause at such an answer.
-/

namespace BeamcProofs.RouteB.Checker.EnterArm

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.CertCheck
open BeamcProofs.CertCheck.CutArgLoc (ctxOffXRegs)
open BeamcProofs.CertCheck.CutFrame (cutFrame_entry cutHeap_of)
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.TailVals (entered)
open BeamcProofs.Opt.FullPassSound (eraseInternalEvents eraseInternalEvents_append)
open BeamcProofs.RouteB.Checker.AheadStay (KeepsCallers SlotsStay StaysAt)
open BeamcProofs.RouteB.Checker.BranchHopOf (BranchRun)
open BeamcProofs.RouteB.Checker.CutBoot
open BeamcProofs.RouteB.Checker.CutCompose (low)
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.EmptySteps
open BeamcProofs.RouteB.Checker.EmptyWire (trajOf)
open BeamcProofs.RouteB.Checker.EnterStay
open BeamcProofs.RouteB.Checker.EntryCsrOf
open BeamcProofs.RouteB.Checker.MacroBounds
open BeamcProofs.RouteB.Checker.MacroWindow (ProducerOf)
open BeamcProofs.RouteB.Checker.Pending
open BeamcProofs.RouteB.Checker.StackRun
open BeamcProofs.RouteB.Checker.TailArm (EntryCut retChain_of)
open BeamcProofs.RouteB.Checker.TailClause (TailAbi)
open BeamcProofs.RouteB.Checker.XretMach (xret_hop xret_off)
open BeamcProofs.SsaSym (Sigs WfTyped)
open BeamcProofs.Top (InLen)
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim

variable {World : Type} {P : WProg World} {mabi : MachEv.Abi}

/-! ## What is asked of the program -/

/-- **The register roles of an x-entry stub**: the 16 x registers of `ctx` are real, and no register a tail jump keeps
is one the stub loads or its scratch. -/
structure XEntryAbi (P : WProg World) (mabi : MachEv.Abi) : Prop where
  x16 : 16 ≤ mabi.xRegs
  keeps : ∀ r, (r ∈ P.arch.csrs ∨ r = P.arch.ctxReg ∨ r = P.arch.heapReg) →
    r ∉ P.arch.cArgs ∧ r ≠ P.arch.xScratch ∧ r ≠ P.arch.xScratch2

/-- **A function that may be entered by its x-entry**: its entry cut, its entry's static facts, its types, and that the
stub loads one argument per parameter, all of them in the argument registers and the x registers of `ctx`. -/
structure Enterable (P : WProg World) (mabi : MachEv.Abi) (sigs : Sigs) (f : Nat) : Prop where
  cut : EntryCut (P.X f) (P.entry f)
  abi : EntryAbiCtx (P.X f) mabi
  typed : WfTyped sigs (P.X f).f
  params : P.prog.nparams f = (P.X f).f.param_types.val.length
  fit : (P.X f).f.param_types.val.length ≤ P.arch.cArgs.length + 16

/-! ## The stub -/

section Stub
variable {arch : MachEv.Arch} {abi : MachEv.Abi}

/-- The stub leaves a register it neither loads nor uses. -/
theorem xreg_keep {ctxA xeA : BitVec 64} {xW : Nat → BitVec 64} {n : Nat} {m m' : MState}
    (post : MachEv.XEntryPost arch abi ctxA xeA xW n m m') {r : Nat}
    (h : r ∉ arch.cArgs ∧ r ≠ arch.xScratch ∧ r ≠ arch.xScratch2) : m'.regs r = m.regs r :=
  post.2.2.1 r (fun h1 => h.1 (List.mem_of_mem_take h1)) (fun _ => h.2.1) fun _ => h.2.2

/-- An x register of `ctx` is apart from the young generation below the heap register. -/
theorem xreg_out {s : MachEv.State World} (sep : MachEv.Separated arch abi s) (h16 : 16 ≤ abi.xRegs)
    {xeA : BitVec 64} {j : Nat} (hj : j < 16) :
    (MachEv.xAddr abi s.proc.ctxAddr xeA j).toNat + 8 ≤ 2 ^ 64 ∧
      ((MachEv.xAddr abi s.proc.ctxAddr xeA j).toNat + 8 ≤ s.proc.youngLo.toNat ∨
        (s.m.regs arch.heapReg).toNat ≤ (MachEv.xAddr abi s.proc.ctxAddr xeA j).toNat) := by
  have hx : j < abi.xRegs := by omega
  unfold MachEv.xAddr
  rw [if_pos hx]
  obtain ⟨nw, h, -⟩ := sep.2.2.1 (.xReg j) hx
  exact ⟨nw, h.imp_right fun h => Nat.le_trans sep.1 h⟩

/-- Two x registers of `ctx` do not overlap. -/
theorem xreg_apart (hoff : ∀ i, i < 16 → abi.ctxOff (.xReg i) = ctxOffXRegs + 8 * i) (h16 : 16 ≤ abi.xRegs)
    {ctxA xeA : BitVec 64} : ∀ i < 16, ∀ j < 16, i ≠ j →
      BeamcProofs.Sim.F0.Apart8 (MachEv.xAddr abi ctxA xeA i) (MachEv.xAddr abi ctxA xeA j) := by
  intro i hi j hj hij
  unfold MachEv.xAddr
  rw [if_pos (by omega), if_pos (by omega), hoff i hi, hoff j hj]
  have e : ctxA + BitVec.ofNat 64 (ctxOffXRegs + 8 * i) - (ctxA + BitVec.ofNat 64 (ctxOffXRegs + 8 * j)) =
      BitVec.ofNat 64 (8 * i) - BitVec.ofNat 64 (8 * j) := by
    rw [BitVec.ofNat_add, BitVec.ofNat_add]
    generalize BitVec.ofNat 64 ctxOffXRegs = a
    generalize BitVec.ofNat 64 (8 * i) = b
    generalize BitVec.ofNat 64 (8 * j) = c
    bv_omega
  unfold BeamcProofs.Sim.F0.Apart8
  rw [e, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := 8 * i) (by omega),
    Nat.mod_eq_of_lt (a := 8 * j) (by omega)]
  omega

end Stub

/-! ## The clause -/

variable {R : WRun P mabi}

/-- **`StepL`'s `.ret` clause where the owed step enters an exported function**: the machine is at the `TailJmpInd` of a
tail resolver's exit (`opk`, `nd`), and both sides are at the function's entry cut after it. `keep`, `slots`: what a
step that stays keeps of the pending callers (`WholeStep.RunStat`'s). -/
theorem enter_left (Sh : P.Shared) (hRB : R.B = B P R.T.st) (hC : R.Cut = CutAt P R.T.st)
    (hU : R.U = Raising P R.T.st) (hP : ProducerOf P) {row : MachEv.AbiRow} (A : TailAbi P mabi) (XA : XEntryAbi P mabi)
    (nr : ∀ c, (P.tbl.row c).resumes ≠ .restart) {sigs : Sigs} (enter : ∀ f, f < P.nfun → Enterable P mabi sigs f)
    (one : ∀ f, f < P.nfun → (P.X f).f.ret_types.val = [.Term])
    (keep : ∀ m, InLen R.T.len (m + 1) → StaysAt P (R.T.st m) (R.T.st (m + 1)) →
      KeepsCallers P mabi (R.T.st m) (R.T.st (m + 1))) (slots : SlotsStay R)
    (noEntry : P.prog.funcAt P.prog.xret = none) {k k' : Nat × Nat} {ev : List (semM P mabi).Ev}
    (hop : R.T.hop R.B R.E k ev k') (he : k.2 = R.E k.1) (br : BranchRun P R.T.st k.1)
    (hg : (R.T.st k.1).func < P.nfun) {r : U8}
    (opk : P.prog.opAt (R.T.st k.1).func (R.T.st k.1).m.pc = some (.TailJmpInd r)) (hr : r.val = P.arch.retReg)
    (nd : P.prog.denseAt (R.T.st k.1).func (R.T.st k.1).m.pc = none) {rs : List U8}
    (hrs : rs.map (·.val) = P.arch.cArgs) {eC : Nat → BitVec 64} {ks : List (Kont World)} {σs : State World}
    (hs : Stacked P mabi R (StackL P mabi (StackR P mabi R row)) eC ks σs k)
    (hcx : (R.T.st k.1).m.regs P.arch.ctxReg = (R.T.st k.1).proc.ctxAddr)
    (safe : BeamcProofs.Top.SafeFrom (FullSsa.step P.runtime P.code) σs) {evs : Trace} {m pc : Nat} {vs : List FullVal}
    (src : low P.runtime P.code σs = .next evs (entered P.runtime σs m pc vs))
    (csrs : ∀ r ∈ P.arch.csrs, (R.T.st k.1).m.regs r = eC r) (sep : MachEv.Separated P.arch mabi (R.T.st k.1))
    (hrg : ∀ f, f < P.nfun → (R.T.st k'.1).func = f → (R.T.st k'.1).m.pc = 0 → (R.T.st k'.1).outcome = .running →
      EntryRegions (P.X f) (R.T.st k'.1) ((R.T.st k'.1).m.regs P.arch.spReg) (R.T.st k'.1).proc.ctxAddr)
    (heap : MachEv.Separated P.arch mabi (R.T.st k'.1) ∧ MachEv.OffSeparated mabi P.prog (R.T.st k'.1) ∧
      MachEv.OffInMem P.prog (R.T.st k'.1)) :
    ∃ σs' evs', (semW P mabi R).SrcPlus σs evs' σs' ∧
      ∃ w ∈ lands P, (wholeChecked P mabi R (StackR P mabi R row)).Contract (wc w) σs' k' ∧
        eraseInternalEvents (List.append (oweL P σs) ev) = eraseInternalEvents (evs' : Trace) := by
  obtain ⟨⟨pr, stack, hpr, tw⟩, hcs, pend⟩ := hs
  obtain ⟨-, h, hh, hfa, rfl, rfl, hlen, repr⟩ := tw.1 _ _ _ _ src
  obtain ⟨rfl, hev, hst⟩ := xret_hop hRB hop he opk
  obtain ⟨tr0, ans⟩ := step_jump hst opk nd
  have E := enter h hh
  rcases ans with ⟨f, J⟩ | ⟨hx, -⟩
  swap
  · rw [← hr, hx, noEntry] at hfa
    cases hfa
  obtain rfl : f = h := by
    have e := J.entry
    rw [hr, hfa] at e
    exact (Option.some.inj e).symm
  obtain ⟨m₁, tp, xp⟩ := J.post
  obtain ⟨j1, j2, j3⟩ := J.pc
  have hst' := J.state
  have hin := (WTrace.hop_in hop).1
  have hin' := (WTrace.hop_in hop).2
  have run : (R.T.st k.1).outcome = .running := stack.1.1
  -- a cut point
  have hcut : R.Cut (k.1 + 1, 0) := by
    rw [hC]
    refine cutAt_xentered (τ := trajOf R) hP hin opk br.stub (Nat.le_of_eq (congrArg List.length j3).symm)
      ⟨?_, P.entry f, ?_⟩
    · show (R.T.st (k.1 + 1)).func < _
      rw [j1]
      exact hh
    · show _ ∧ (R.T.st (k.1 + 1)).m.pc = _
      rw [show ((trajOf R).st (k.1 + 1)).func = f from j1, j2]
      exact ⟨E.cut.lt, E.cut.pc0.symm⟩
  have np : ¬ Raising P R.T.st (k.1 + 1) := by
    refine raising_ret hRB hop he br.prop (xret_off opk) (fun l h => by cases opk.symm.trans h)
      (fun l h => by cases opk.symm.trans h) (fun _ _ h => by cases opk.symm.trans h) ?_
    rintro ⟨-, q, _, _, -, h, -⟩
    omega
  -- the machine's side
  have hn : P.prog.nparams f ≤ P.arch.cArgs.length + 16 := by rw [E.params]; exact E.fit
  have hproc : (R.T.st (k.1 + 1)).proc = (R.T.st k.1).proc := by rw [hst']
  have hout : (R.T.st (k.1 + 1)).outcome = (R.T.st k.1).outcome := by rw [hst']
  have hent : (R.T.st (k.1 + 1)).entered = false := by rw [hst']
  have hmem : (R.T.st (k.1 + 1)).m.mem = MachEv.xentryMem P.arch mabi (R.T.st k.1).proc.ctxAddr
      (MachEv.ctxWord mabi (R.T.st k.1) .xExtra) (fun i => MachEv.xWord mabi (R.T.st k.1) i) (P.prog.nparams f)
      (R.T.st k.1).m.mem := by
    rw [xp.2.2.2.2.1, tp.2.1]
  have hreg : ∀ r, (r ∈ P.arch.csrs ∨ r = P.arch.ctxReg ∨ r = P.arch.heapReg) →
      (R.T.st (k.1 + 1)).m.regs r = (R.T.st k.1).m.regs r := fun r hr =>
    (xreg_keep xp (XA.keeps r hr)).trans (tp.1 r (A.ck r hr).1)
  have hview : MachEv.heapView P.arch P.prog (R.T.st (k.1 + 1)) = MachEv.heapView P.arch P.prog (R.T.st k.1) :=
    XEnter.heapView_xentry hmem hproc (hreg _ (.inr (.inr rfl))) fun j hj => xreg_out sep XA.x16 (by omega)
  have view : (MachEv.heapView P.arch P.prog (R.T.st k.1)).Le (MachEv.heapView P.arch P.prog (R.T.st (k.1 + 1))) := by
    rw [hview]
    exact BeamcProofs.Sim.HeapView.Le.refl _
  have stays : StaysAt P (R.T.st k.1) (R.T.st (k.1 + 1)) := .inl ⟨xret_off opk, j3, hout, view⟩
  have nomove : AheadStay.NoMove P (R.T.st k.1) := fun cal hc => by
    rw [xret_off opk] at hc
    cases hc
  obtain ⟨x1, x2, -, x4, x5, x6⟩ := Sh f hh
  have hpr' := hpr _ _ src
  have safe' := BeamcProofs.SsaSym.Ext.safeFrom_next safe src
  obtain ⟨⟨-, noexit⟩, sk, ahead, rc, nh, hd⟩ := stack
  refine ⟨_, evs, ⟨_, evs, [], src, .refl _, (List.append_nil _).symm⟩, .cut f (P.entry f),
    List.mem_append_right _ (List.mem_map.mpr ⟨f, List.mem_range.mpr hh, rfl⟩), ?_, ?_⟩
  swap
  · have ho : oweL P σs = evs := by
      unfold oweL
      rw [src]
    rw [hev, tr0, ho]
    exact congrArg eraseInternalEvents (List.append_nil evs)
  show WContract P R (StackR P mabi R row) (wc (.cut f (P.entry f))) _ (k.1 + 1, 0)
  simp only [WContract, dec_wc]
  refine ⟨hh, ⟨hcut, by rw [hU]; exact np⟩, fun r => (R.T.st (k.1 + 1)).m.regs r,
    ⟨(R.T.st (k.1 + 1)).m.regs (P.X f).arch.spReg, (R.T.st (k.1 + 1)).proc.ctxAddr,
      MachEv.heapView (P.X f).arch (P.X f).prog (R.T.st (k.1 + 1))⟩, ks, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, safe'⟩
  · exact XEnter.xentered_contract (rs := rs) (xeA := MachEv.ctxWord mabi (R.T.st k.1) .xExtra)
      (xW := fun i => MachEv.xWord mabi (R.T.st k.1) i) (n := P.prog.nparams f) (m := m₁) E.cut E.abi E.typed x4
      (by rw [x1]; exact hrs) A.hoff XA.x16 (by rw [x1, hproc]; exact xp) E.params.symm hlen
      (by
        have := congrArg List.length hrs
        rw [List.length_map] at this
        have := E.fit
        omega)
      (xreg_apart A.hoff XA.x16) (hv := MachEv.heapView P.arch P.prog (R.T.st k.1)) (by rw [x1, x2]; exact hview) repr
      (j1.trans x6.symm) j2 (by rw [x4, x5]; exact safe') (by rw [x1]; exact hrg f hh j1 j2 (hout.trans run))
  · exact cutFrame_entry (List.getElem?_eq_getElem E.cut.lt) (E.cut.pc _)
      (by rw [x1]; exact (hreg _ (.inr (.inl rfl))).trans (hcx.trans (by rw [hproc]))) rfl hent
  · rw [x1, x2]
    exact cutHeap_of heap.1 heap.2.1 heap.2.2
  · refine ⟨⟨hout.trans run, by rw [hproc]; exact noexit⟩, ⟨stackW_keep sk.1 rfl j3, ?_, sk.2.2⟩, ?_, ?_, ⟨rfl, nh.2⟩, .of_none rfl fun q hq => hd.clear q hq⟩
    · cases ks with
      | nil => exact .nil _
      | cons K ks =>
        cases sk.2.1 with
        | cons top site at_ rest => exact .cons ((keep k.1 hin' stays).own _ site top) site at_ rest
    · exact ahead.keep (by rw [hpr']) (by rw [hpr']) (by rw [hpr']) (by rw [hproc]) (by rw [hproc]) (by rw [hproc]) view
    · rw [j1]
      exact retChain_of ((one _ hg).trans (one f hh).symm) rc
  · refine entryCsr_congr (t := R.T.st k.1) (fun r hr => (hreg r (.inl hr)).trans (csrs r hr)) A.fc view
      (fun K hK => ?_) hcs
    cases ks with
    | nil => cases hK
    | cons K0 ks =>
      cases hK
      cases sk.2.1 with
      | cons top site at_ rest => exact slots k.1 hin' stays nomove _ site top
  · exact pend_hop nr hRB hop (Nat.le_of_eq (congrArg List.length j3).symm) pend

end BeamcProofs.RouteB.Checker.EnterArm
