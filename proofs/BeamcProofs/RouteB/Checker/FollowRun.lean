import BeamcProofs.RouteB.Checker.RunProph

/-!
# Every run of the whole program is followed (COMPOSE-CUT-TRACE's `follow`; LV)

`CutWholeRuns.runFacts_whole` asks that every run `τ` from a boot state be followed (`Followed`), at `MacroBounds`'
boundaries (`MacroFacts.FollowedAt`). `follow_of` builds it: the boundaries, cut points, empty steps and propagation
codes are `MacroBounds`' and `EmptySteps`' of `τ`'s own states, the prophecies `RunProph`'s of the same run
(`selfRun`), the stack relation `StackRun.StackR`, and the obligations `WholeRun.whole_of`.

Premises:

* `S` (`ProgStat`): the program, at any prophecies (`Top/CutProg.progStat_of` gives it at any `RunData`);
* `RunOwes`: what is asked of the run `selfRun τ`: `start`, the preamble's reads (START-NODES);
  `step`, `left`, `stepW_of`'s and `stepL_of`'s premises; `abs`, `stub`, `mem` and `xret`, `RunStat`'s four that
  are no definition;
* `Boot`: the boot state, its contract (`CutWholeBoot.BootX`), and the relation of the worlds (CUT-WORLD-AHEAD).
-/

namespace BeamcProofs.RouteB.Checker.FollowRun

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.CertCheck
open BeamcProofs.CertCheck.CutChecked
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.CutWholeBoot (BootX)
open BeamcProofs.RouteB.Checker.CutWholeBootRun
open BeamcProofs.RouteB.Checker.CutWholeRuns
open BeamcProofs.RouteB.Checker.EmptySteps
open BeamcProofs.RouteB.Checker.AheadStay (KeepsCallers KeepsSlots NoMove SlotsStay StaysAt)
open BeamcProofs.RouteB.Checker.MacroBounds
open BeamcProofs.RouteB.Checker.RunProph
open BeamcProofs.RouteB.Checker.StackRun
open BeamcProofs.RouteB.Checker.StubBounds (StubLike)
open BeamcProofs.RouteB.Checker.WalkReach (AbsorbedAt)
open BeamcProofs.RouteB.Checker.WholeStep
open BeamcProofs.SsaSym (Sigs)
open BeamcProofs.SsaSym.W (Reads)
open BeamcProofs.Top
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim

variable {World : Type} {P : WProg World} {mabi : MachEv.Abi} {s0 : MachEv.State World}

/-! ## The run -/

/-- **The run `τ` at `MacroBounds`' boundaries and cut points**, with `P`'s prophecies. -/
noncomputable def baseRun (τ : Traj (edgeW P mabi) s0) : WRun P mabi where
  T := { st := τ.st, ev := τ.ev, len := τ.len, step := fun k h => τ.step k h }
  B := B P τ.st
  Cut := CutAt P τ.st
  E := E P τ.st τ.len
  U := Raising P τ.st

/-- The program with the run's own prophecies. -/
noncomputable abbrev selfProg (τ : Traj (edgeW P mabi) s0) : WProg World :=
  withProph P (cmRun (baseRun τ)) (maRun (baseRun τ)) (pwRun (baseRun τ))

/-- **The run `τ` with its own prophecies.** -/
noncomputable abbrev selfRun (τ : Traj (edgeW P mabi) s0) : WRun (selfProg τ) mabi := withRun (baseRun τ)

/-! ## What is asked of the run -/

/-- **What the steps of a run ask** (`stepW_of`, `stepL_of`): of one step along a listed path on the
machine's arm, the source at its own position or waiting at a tail BIF. -/
structure StepsOwe (R : WRun P mabi) (row : MachEv.AbiRow) : Prop where
  /-- A step that stays keeps the pending callers (`KeptStep.keeps_stay`). -/
  keep : ∀ m, InLen R.T.len (m + 1) → StaysAt P (R.T.st m) (R.T.st (m + 1)) →
    KeepsCallers P mabi (R.T.st m) (R.T.st (m + 1))
  /-- One that is no collection's leaves their slot roots as they are (`KeptStep.slots_stay`). -/
  slots : SlotsStay R
  step : ∀ g eC pin c π i σs k ev k' ks k0, g < P.nfun → R.Trav g c k0 i k →
    EmptyPos (P.X g) (P.W g) R.Cut c π i k →
    BeamcProofs.CertCheck.CutWalk.Inv (P.X g) eC pin (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g) c π i σs
      (R.T.st k.1) →
    LeftNone (P.X g) c π i → Stacked P mabi R (StackR P mabi R row) eC ks σs k →
    BeamcProofs.Top.SafeFrom (FullSsa.step P.runtime P.code) σs → R.T.hop R.B R.E k ev k' →
    ∀ p ∈ P.paths g, Extends p c π i → OnArm (P.X g) eC pin c π i p (R.T.st k.1) →
      StepFacts R row g c k0 π i p eC pin ks σs k ev k'
  left : ∀ g eC pin c π i σs k ev k' ks k0, g < P.nfun → R.Trav g c k0 i k →
    EmptyPos (P.X g) (P.W g) R.Cut c π i k →
    BeamcProofs.CertCheck.CutWalk.Inv (P.X g) eC pin (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g) c π i σs
      (R.T.st k.1) →
    LeftAll (P.X g) c π i → Stacked P mabi R (StackL P mabi (StackR P mabi R row)) eC ks σs k →
    R.T.hop R.B R.E k ev k' → ∀ p ∈ P.paths g, Extends p c π i → OnArm (P.X g) eC pin c π i p (R.T.st k.1) →
      ExitFacts R g c k0 π i p eC pin ks σs k k'

/-- **What is asked of the run `τ`.** -/
structure RunOwes (row : MachEv.AbiRow) (τ : Traj (edgeW P mabi) s0) : Prop where
  /-- The preamble's reads (START-NODES). -/
  start : ∀ g, g < P.nfun → ∀ c : Nat, BeamcProofs.CertCheck.PendFreeStart.StartReads (P.X g) c
  /-- Soundness of `src_must_facts` for every cut-entry source state. -/
  smSound : ∀ g, g < P.nfun → ∀ c : Nat, BeamcProofs.CertCheck.CutWalk.SmSound (P.X g) c
  steps : StepsOwe (selfRun τ) row
  abs : ∀ g, g < P.nfun → ∀ i, InLen τ.len (i + 1) → ¬ MacroBounds.B P τ.st (i + 1) → AbsorbedAt P τ.st g i
  stub : ∀ m, InLen τ.len m → InStub P τ.st m → ∃ op, opOf P (τ.st m) = some op ∧ StubLike op
  mem : ∀ m, InLen τ.len m → MemHere P.arch mabi P.prog (τ.st m)
  xret : ∀ i, InLen τ.len (i + 1) → Resolved P τ.st i → AtPacked P (τ.st i) →
    RunBounds.XretResolver P (τ.st i) →
    (τ.st (i + 1)).m.regs P.arch.retReg = P.prog.xret

/-- **The run's definitions** are `MacroBounds`' and `EmptySteps`'. -/
theorem runStat_self (R0 : Reads) {τ : Traj (edgeW P mabi) s0} (h0 : s0.frames = []) (hz : s0.m.pc = 0)
    (abs : ∀ g, g < P.nfun → ∀ i, InLen τ.len (i + 1) → ¬ MacroBounds.B P τ.st (i + 1) → AbsorbedAt P τ.st g i)
    (stub : ∀ m, InLen τ.len m → InStub P τ.st m → ∃ op, opOf P (τ.st m) = some op ∧ StubLike op)
    (mem : ∀ m, InLen τ.len m → MemHere P.arch mabi P.prog (τ.st m))
    (xret : ∀ i, InLen τ.len (i + 1) → Resolved P τ.st i → AtPacked P (τ.st i) →
      RunBounds.XretResolver P (τ.st i) →
      (τ.st (i + 1)).m.regs P.arch.retReg = P.prog.xret)
    (keep : ∀ m, InLen τ.len (m + 1) → StaysAt P (τ.st m) (τ.st (m + 1)) →
      KeepsCallers P mabi (τ.st m) (τ.st (m + 1)))
    (slots : ∀ m, InLen τ.len (m + 1) → StaysAt P (τ.st m) (τ.st (m + 1)) → NoMove P (τ.st m) →
      KeepsSlots P mabi (τ.st m) (τ.st (m + 1))) : RunStat (selfRun τ) where
  B := rfl
  Cut := rfl
  E := rfl
  U := rfl
  frames := by
    show (τ.st 0).frames = []
    rw [τ.start]
    exact h0
  pc := by
    show (τ.st 0).m.pc = 0
    rw [τ.start]
    exact hz
  abs := abs
  stub := stub
  mem := mem
  xret := xret
  keep := fun m h q => ⟨(keep m h q).own, (keep m h q).exc⟩
  slots := slots
  opens := fun h c π' => slotOpens_run (R := baseRun τ) R0 (oneCut_of rfl) (atrav_withProph (R := baseRun τ) h) c π'

/-- **The whole-program obligations of a run with its own prophecies.** -/
theorem obl_self (R0 : Reads) {row : MachEv.AbiRow} {sigs : Sigs}
    (S : ∀ cm ma pw, ProgStat (withProph P cm ma pw) mabi row sigs) {τ : Traj (edgeW P mabi) s0}
    (h0 : s0.frames = []) (hz : s0.m.pc = 0) (h : RunOwes row τ) (ulens : ∀ L ∈ P.ulens, 0 < L)
    (hne : ∃ L, L ∈ P.ulens) :
    WholeObligations (selfProg τ) mabi (selfRun τ)
      (wholeChecked (selfProg τ) mabi (selfRun τ) (StackR (selfProg τ) mabi (selfRun τ) row)) := by
  have r := runStat_self R0 h0 hz h.abs h.stub h.mem h.xret
    (fun m l q => ⟨(h.steps.keep m l q).own, (h.steps.keep m l q).exc⟩) h.steps.slots
  refine WholeRun.whole_of R0 (S _ _ _) r (fun x hx => EmptySteps.cutB (P := P) (len := τ.len) x hx) ?_
    (stepW_of R0 (S _ _ _) r h.steps.step) (stepL_of R0 (S _ _ _) r h.steps.left) ulens hne
  intro g eC pin c σs k hg hk hs
  exact startFacts_run (baseRun τ) hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2.1 hs.2.2.2.2.2 (((S P.cm P.ma P.pw).fn g hg).sorted c) (h.start g hg c)
    (h.smSound g hg c)

/-! ## The boot -/

/-- **A boot state of a certified function and the source's initial state** `σ0`. -/
structure Boot (P : WProg World) (mabi : MachEv.Abi) (cert : MachRel.Cert) (s0 : MachEv.State World)
    (σ0 : State World) : Prop where
  boot : ∃ f fc process args, MachEv.Init P.arch mabi P.prog f s0 ∧ cert.funcs s0.func = some fc ∧
    Sim.F0.BootOk P.arch mabi P.prog P.runtime s0 fc process args ∧
    σ0 = State.initial ⟨fc.modAtom, fc.base⟩ process args ∧ SafeFrom (FullSsa.step P.runtime P.code) σ0
  /-- CUT-WORLD-AHEAD at the boot. -/
  ahead : BeamcProofs.CertCheck.WorldAhead.Ahead P.runtime P.arch P.prog σ0 s0
  /-- The heap register is a multiple of 8 (`BootEntered.hpAlign`). -/
  al8 : (s0.m.regs P.arch.heapReg).toNat % 8 = 0

/-- **The boot's stack is empty.** -/
theorem Boot.stack {cert : MachRel.Cert} {σ0 : State World} (h : Boot P mabi cert s0 σ0) {R : WRun P mabi}
    {row : MachEv.AbiRow} (ret : (P.X s0.func).f.ret_types.val = [.Term]) : StackR P mabi R row [] σ0 s0 := by
  obtain ⟨_, _, _, _, init, -, -, e, -⟩ := h.boot
  exact ⟨⟨init.2.2.2.1, init.2.2.2.2.2.2.2.2.1⟩, CalleeRun.stackK_nil (by rw [e]; rfl) init.2.2.1, h.ahead, ret,
    by rw [e]; exact ⟨rfl, fun _ h => absurd h List.not_mem_nil⟩,
    by rw [e]; exact .of_none rfl fun _ h => absurd h List.not_mem_nil⟩

/-- **Position 0 of a run from a boot state is a cut point.** -/
theorem Boot.cut {cert : MachRel.Cert} {σ0 : State World} (h : Boot P mabi cert s0 σ0) (hX : BootX P mabi cert)
    (hcert : ∀ g fc, cert.funcs g = some fc → g < P.nfun) (func : ∀ g, g < P.nfun → (P.X g).func = g)
    (τ : Traj (edgeW P mabi) s0) : Cut P τ.st 0 := by
  obtain ⟨f, fc, _, _, init, hfc, boot, e, safe⟩ := h.boot
  have hf : f < P.nfun := hcert f fc (init.1 ▸ hfc)
  subst e
  obtain ⟨_, _, _, hc⟩ := hX f s0 fc _ _ hf init (init.1 ▸ hfc) boot safe
  exact cut_zero hf (func f hf) (by rw [τ.start]; exact hc.1)

/-! ## Followed -/

/-- **A run from a boot state is followed** by the whole-program instance on it. -/
noncomputable def follow_of (R0 : Reads) {row : MachEv.AbiRow} {sigs : Sigs}
    (S : ∀ cm ma pw, ProgStat (withProph P cm ma pw) mabi row sigs) (ulens : ∀ L ∈ P.ulens, 0 < L)
    (hne : ∃ L, L ∈ P.ulens) {cert : MachRel.Cert} (hX : BootX P mabi cert)
    (hcert : ∀ g fc, cert.funcs g = some fc → g < P.nfun) {σ0 : State World} (b : Boot P mabi cert s0 σ0)
    (τ : Traj (edgeW P mabi) s0) (h : RunOwes row τ) : Followed P mabi σ0 τ where
  cm := cmRun (baseRun τ)
  ma := maRun (baseRun τ)
  pw := pwRun (baseRun τ)
  B := B P τ.st
  Cut := CutAt P τ.st
  E := E P τ.st τ.len
  U := Raising P τ.st
  Stack := StackR (selfProg τ) mabi (selfRun τ) row
  cutB := fun x hx => EmptySteps.cutB x hx
  cut0 := EmptySteps.cut0 (b.cut hX hcert (fun g hg => ((S P.cm P.ma P.pw).shared g hg).2.2.2.2.2) τ)
  start := by
    have hc := b.cut hX hcert (fun g hg => ((S P.cm P.ma P.pw).shared g hg).2.2.2.2.2) τ
    have b' : Boot (selfProg τ) mabi cert s0 σ0 := ⟨b.boot, b.ahead, b.al8⟩
    obtain ⟨f, fc, process, args, init, hfc, boot, e, safe⟩ := b.boot
    have ret := (S P.cm P.ma P.pw).rets s0.func (hcert _ _ hfc)
    subst e
    exact bootRun (selfProg τ) mabi (selfRun τ) _ (bootX_withProph _ _ _ hX) hcert
      (s0 := s0) ⟨τ.start, EmptySteps.cut0 hc, not_raising_zero (by rw [τ.start]; exact init.2.1)⟩ init hfc
      boot safe fun _ _ => b'.stack ret
  obl := by
    obtain ⟨_, _, _, _, init, -⟩ := b.boot
    exact obl_self R0 S init.2.2.1 init.2.1 h ulens hne

/-- **It is followed at `MacroBounds`' boundaries and cut points.** -/
theorem followedAt_of (R0 : Reads) {row : MachEv.AbiRow} {sigs : Sigs}
    (S : ∀ cm ma pw, ProgStat (withProph P cm ma pw) mabi row sigs) (ulens : ∀ L ∈ P.ulens, 0 < L)
    (hne : ∃ L, L ∈ P.ulens) {cert : MachRel.Cert} (hX : BootX P mabi cert)
    (hcert : ∀ g fc, cert.funcs g = some fc → g < P.nfun) {σ0 : State World} (b : Boot P mabi cert s0 σ0)
    (τ : Traj (edgeW P mabi) s0) (h : RunOwes row τ) :
    MacroFacts.FollowedAt (follow_of R0 S ulens hne hX hcert b τ h) :=
  ⟨rfl, ⟨arr P τ.st, rfl⟩, rfl, fun _ _ _ h => h.2.2.2.2.2⟩

end BeamcProofs.RouteB.Checker.FollowRun
