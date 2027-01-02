import BeamcProofs.RouteB.Checker.AheadStay
import BeamcProofs.RouteB.Checker.CutArmSel
import BeamcProofs.RouteB.Checker.EmptyArm
import BeamcProofs.RouteB.Checker.EmptyWire

/-!
# The listed path on the machine's arm, along the run (WHOLE-STEP's `arm`, CUT-SELHOP; LV)

`StepW` and `StepL` pick the listed path a step follows. `arm_path` gives it: among the listed paths that extend the
position, one is on the machine's arm (`OnArm`).

* At a macro step it is `CutArmSel.onArm_select`'s, whose condition is defined there: the machine runs the branch's
  `Jcc` in this step, and the absorbed ops before it keep the flags (`cond_defined`).
* At an empty step the walk is at no `Branch`, so any path that extends the position is (`EmptyArm.armTaken_empty`).

Named premise: `run`, the boundary a macro step starts at (`BranchRun`).
-/

namespace BeamcProofs.RouteB.Checker.ArmPath

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.CertCheck
open BeamcProofs.CertCheck.BarStepOnce (SegFwd)
open BeamcProofs.CertCheck.CutChecked (EmptyPos OnArm)
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.SegprodTrace
open BeamcProofs.CertCheck.TgtCover (CutGood)
open BeamcProofs.RouteB.Checker.AbsorbedOf
open BeamcProofs.RouteB.Checker.BranchHopOf
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.CutWholeRuns
open BeamcProofs.RouteB.Checker.EmptySteps
open BeamcProofs.RouteB.Checker.EmptyWire
open BeamcProofs.RouteB.Checker.MacroBounds
open BeamcProofs.RouteB.Checker.MidState (movePc)
open BeamcProofs.RouteB.Checker.OpenTgtOf
open BeamcProofs.RouteB.Checker.Walk (WState)
open BeamcProofs.RouteB.Checker.WalkPos (FnFacts)
open BeamcProofs.RouteB.Checker.WalkReach (AbsorbedAt)
open BeamcProofs.Top (InLen)
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim

variable {World : Type} {P : WProg World} {mabi : MachEv.Abi} {R : WRun P mabi}

/-- **The condition of a `Branch` the macro step takes is defined** where the step starts. -/
theorem cond_defined (hRB : R.B = B P R.T.st) (h0 : (R.T.st 0).frames = []) (hz : (R.T.st 0).m.pc = 0)
    (thunk : ∀ f, mach_verify.segprod.THUNK_APPLY_MFA_PACKED = ok f → P.tbl.thunkOf f.val = some .applyMfaPacked)
    {g : Nat} (F : FnFacts P g) (T : TableOf P g) (CL : CutLabels P g) {k k' : Nat × Nat} {ev : List (semM P mabi).Ev}
    (hop : R.T.hop R.B R.E k ev k') (he : k.2 = R.E k.1) (run : BranchRun P R.T.st k.1) {pin : EntryPin} {ci : Usize}
    {y : WState} (ht : TgtPc (P.X g) (P.W g) pin ci (R.T.st k.1) y) (hs : ci.val < (P.X g).segs.val.length)
    {a : opt_verify.seg.SymStep} (ha : (P.X g).segs.val[ci.val].steps.val[y.2.2.1.step.val]? = some a) {cd th el : U32}
    (hk : a.kind = .Branch cd th el) {c : Call (P.W g).mf (P.W g).sigs (P.W g).atoms}
    (hc : (P.W g).C ci y.2.2.1.step.val = some c) {cond : beamc_core.mach.Cond} {l : U32} (hj : c.op = .Jcc cond l) :
    ∃ b, (R.T.st k.1).m.condition cond = some b := by
  have hf : (R.T.st k.1).func = g := ht.1.trans F.func
  obtain ⟨c1, hc1, o, -⟩ := (T.inv ci hs).get _ _ ha
  rw [hc] at hc1
  cases hc1
  obtain ⟨_, _, b0, _, _, -, -, hb0, bk⟩ := branch_call o hk
  -- the walk is on its way to the `Jcc`
  obtain ⟨d, ab⟩ : ∃ d,
      Absorb (P.W g).mf (P.W g).sigs (P.W g).atoms (P.W g).p0 ((R.T.st k.1).m.pc, d) c.entry := by
    obtain ⟨-, _, c0, d, -, -, hc0, hpos, -⟩ := id ht
    rw [hc] at hc0
    cases hc0
    rcases hpos with ⟨h, -⟩ | ⟨⟨-, h, -⟩, -⟩ | ⟨hE | hCl, -⟩
    · exact ⟨d, h⟩
    · exact (h.ne_jcc _ _ hj).elim
    · obtain ⟨-, -, b1, hb1, hk1⟩ := hE
      rw [hb0] at hb1
      cases hb1
      rw [bk] at hk1
      cases hk1
    · obtain ⟨-, -, -, b1, -, hb1, hk1, -⟩ := hCl
      rw [hb0] at hb1
      cases hb1
      rw [bk] at hk1
      cases hk1
  have hopc : P.prog.opAt g c.pos.val = some (.Jcc cond l) := by
    unfold MachEv.Prog.opAt
    rw [T.code, ← hj]
    exact c.atOp
  obtain ⟨k, e⟩ := k
  obtain ⟨k', e'⟩ := k'
  rcases hop with ⟨h, -⟩ | ⟨-, h2, hlt, hB, nB, hlen, hev⟩
  · exact absurd he (Nat.ne_of_lt h)
  have hlt : k < k' := hlt
  have hin : InLen R.T.len k' := fun n h => by
    have := hlen (k' - 1) (by show k' - 1 < k'; omega) n h
    omega
  rw [hRB] at hB
  obtain ⟨i, -, hik, hsi, -, -⟩ := to_call (τ := trajOf R) h0 hz thunk T CL hlt hin hB run hf ab
    (fun l' h => by rw [hj] at h; cases h) (fun f h => by rw [hj] at h; cases h)
  have hsi : R.T.st i = movePc (R.T.st k) c.pos.val := hsi
  have hik : i < k' := hik
  have hfi : (R.T.st i).func = g := by rw [hsi]; exact hf
  have hopi : P.prog.opAt (R.T.st i).func (R.T.st i).m.pc = some (.Jcc cond l) := by rw [hsi]; exact hf ▸ hopc
  have hfni : P.prog.funcs[(R.T.st i).func]? = some (P.W g).mf.ops.val := by rw [hfi]; exact T.code
  have hstep : MachEvStep P.arch mabi P.prog P.tbl P.runtime (R.T.st i) (R.T.ev i) (R.T.st (i + 1)) :=
    R.T.step i (hin.le (by omega))
  obtain ⟨b, hb⟩ := step_jccDefined hfni hopi hstep
  rw [hsi] at hb
  exact ⟨b, hb⟩

/-- **The listed path the step follows** (`StepW`'s and `StepL`'s choice): it extends the position and is on the
machine's arm. -/
theorem arm_path (fn : ∀ g, g < P.nfun → FnFacts P g)
    (hops : ∀ g ops, P.prog.funcs[g]? = some ops → ops = (P.W g).mf.ops.val) (hRB : R.B = B P R.T.st) (hC : R.Cut = CutAt P R.T.st)
    (hE : R.E = E P R.T.st R.T.len) (h0 : (R.T.st 0).frames = []) (hz : (R.T.st 0).m.pc = 0)
    (thunk : ∀ f, mach_verify.segprod.THUNK_APPLY_MFA_PACKED = ok f → P.tbl.thunkOf f.val = some .applyMfaPacked)
    (abs : ∀ g, g < P.nfun → ∀ i, InLen R.T.len (i + 1) → ¬ B P R.T.st (i + 1) → AbsorbedAt P R.T.st g i)
    (hnd : ∀ i, InLen R.T.len (i + 1) → AtHandlerResolver P (R.T.st i) →
      (R.T.st (i + 1)).m.regs P.arch.retReg = 0 →
      (InLen R.T.len (i + 8) → HandlerJump P (R.T.st (i + 8))) ∧
      ∀ m, InLen R.T.len m → i < m → m ≤ i + 8 → ¬ LeadOp P (R.T.st m))
    (htr : ∀ i, InLen R.T.len (i + 1) → WalkReach.TrampolineJump P (R.T.st i) →
      ∃ i0, i0 + 2 = i ∧ AtHandlerResolver P (R.T.st i0) ∧ (R.T.st (i0 + 1)).m.regs P.arch.retReg = 0)
    {g : Nat} (hg : g < P.nfun) (T : TableOf P g) (CL : CutLabels P g) (no : (P.W g).arF.overflow = false)
    (good : ∀ ci, ci < (P.X g).segs.val.length → CutGood (P.X g).segs (P.X g).cert.cut ci)
    (sf : ∀ (ci : Usize) (hs : ci.val < (P.X g).segs.val.length), SegFwd (P.X g).segs.val[ci.val])
    {k k' : Nat × Nat} {ev : List (semM P mabi).Ev} (hop : R.T.hop R.B R.E k ev k')
    (run : k.2 = R.E k.1 → BranchRun P R.T.st k.1) {k0 c i : Nat} (trav : R.Trav g c k0 i k) {π : Nat → Nat}
    {eC : Nat → BitVec 64} {pin : EntryPin} {σs : State World}
    (hI : BeamcProofs.CertCheck.CutWalk.Inv (P.X g) eC pin (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g) c π i σs
      (R.T.st k.1))
    (pre : ∀ pi ci ar0 w0 y psT lits, Accepted (P.X g) pi ci ar0 w0 → TgtAt (P.X g) pi ci ar0 w0 i y psT lits →
      (P.W g).arF.nodes.val <+: y.1.nodes.val) (hpx : ∃ p ∈ P.paths g, Extends p c π i) :
    ∃ p ∈ P.paths g, Extends p c π i ∧ OnArm (P.X g) eC pin c π i p (R.T.st k.1) := by
  obtain ⟨p, hp, hx⟩ := hpx
  by_cases he : k.2 = R.E k.1
  · refine CutArmSel.onArm_select (fn g hg).paths good sf (fun ci hs => T.inv ci hs) no hp hx pre ?_
    intro pi ci ar0 w0 tr ⟨hci, hA, hT, hlt, hcs⟩ hs y psT lits ht hr stp cd th el hstp hk cl cond l hC' hj
    obtain ⟨fa, vu⟩ := facts_at hA hT hlt ht hr
    obtain ⟨_, _, _, -, -, -, -, -, -, hpc⟩ := (hI pi ci ar0 w0 tr hci hA hT hlt hcs y psT lits ht fa vu hr).1
    exact cond_defined hRB h0 hz thunk (fn g hg) T CL hop he (run he) hpc hs hstp hk hC' hj
  · have hlt : k.2 < R.E k.1 := by
      rcases hop with ⟨h, -⟩ | ⟨h, -⟩
      · exact h
      · exact absurd h he
    refine ⟨p, hp, hx, ?_⟩
    intro pi ci ar0 w0 tr ⟨hci, hA, hT, hlt', hcs⟩ hpc hs y psT lits ht hr
    have hi : i < tr.length := by omega
    have hcs' : ∀ j < i, BeamcProofs.CertCheck.CutShape.choiceAt tr j = π j := fun j hj => by
      rw [hcs j (by omega)]
      unfold push
      rw [if_neg (by omega)]
    obtain ⟨fa, vu⟩ := facts_at hA hT hi ht hr
    have hb := (hI pi ci ar0 w0 tr hci hA hT hi hcs' y psT lits ht fa vu hr).1
    subst hci
    exact EmptyArm.armTaken_empty fn hops hRB hC hE abs hnd htr hlt CL no (sf ci)
      ⟨hg, k0, eC, pi, ar0, w0, tr, i, psT, lits, σs, trav, hA, hT, hi, ht, hr, fa, hb⟩ hs
      (pre pi ci ar0 w0 y psT lits hA ht) eC _

end BeamcProofs.RouteB.Checker.ArmPath
