import BeamcProofs.RouteB.Checker.RunProph

/-!
# Every run of the whole program is followed (COMPOSE-CUT-TRACE's `follow`; LV)

`CutWholeRuns.runFacts_whole` asks that every run `τ` from a boot state be followed (`Followed`), at `MacroBounds`'
boundaries (`MacroFacts.FollowedAt`). `follow_of` builds it: the boundaries, cut points, empty steps and propagation
codes are `MacroBounds`' and `EmptySteps`' of `τ`'s own states, the prophecies `RunProph`'s of the same run
(`selfRun`), the stack relation `StackRun.StackR`, and the obligations `WholeRun.whole_of`.

Premises:

* `S` (`ProgStat`): the program, at any prophecies (`Top/CutProg.progStat_of` gives it at any `RunData`);
* `RunOwes`: what is asked of the run `selfRun τ`: `start`, the start of every traversal beside the prophecies; `run`,
  `step`, `left`, `stepW_of`'s and `stepL_of`'s premises; `abs` and `stub`, `RunStat`'s two that are no definition;
* `Boot`: the boot state, its contract (`CutWholeBoot.BootX`), the relation of the worlds (CUT-WORLD-AHEAD) and one
  returned term (WHOLE-STACK).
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
  U := InProp P τ.st

/-- The program with the run's own prophecies. -/
noncomputable abbrev selfProg (τ : Traj (edgeW P mabi) s0) : WProg World :=
  withProph P (cmRun (baseRun τ)) (maRun (baseRun τ)) (pwRun (baseRun τ))

/-- **The run `τ` with its own prophecies.** -/
noncomputable abbrev selfRun (τ : Traj (edgeW P mabi) s0) : WRun (selfProg τ) mabi := withRun (baseRun τ)

/-! ## What is asked of the run -/

/-- **What the steps of a run ask** (`stepW_of`, `stepL_of`): of the boundary a macro step starts at, and of one step
along a listed path on the machine's arm, the source at its own position or waiting at a tail BIF. -/
structure StepsOwe (R : WRun P mabi) (row : MachEv.AbiRow) : Prop where
  run : ∀ g eC pin c π i σs k ev k' ks k0, g < P.nfun → R.Trav g c k0 i k →
    EmptyPos (P.X g) (P.W g) R.Cut c π i k →
    BeamcProofs.CertCheck.CutWalk.Inv (P.X g) eC pin (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g) c π i σs
      (R.T.st k.1) →
    LeftNone (P.X g) c π i → Stacked P mabi R (StackR P mabi R row) eC ks σs k →
    R.T.hop R.B R.E k ev k' → k.2 = R.E k.1 → StepRun P R.T.st k.1
  step : ∀ g eC pin c π i σs k ev k' ks k0, g < P.nfun → R.Trav g c k0 i k →
    EmptyPos (P.X g) (P.W g) R.Cut c π i k →
    BeamcProofs.CertCheck.CutWalk.Inv (P.X g) eC pin (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g) c π i σs
      (R.T.st k.1) →
    LeftNone (P.X g) c π i → Stacked P mabi R (StackR P mabi R row) eC ks σs k → R.T.hop R.B R.E k ev k' →
    ∀ p ∈ P.paths g, Extends p c π i → OnArm (P.X g) eC pin c π i p (R.T.st k.1) →
      StepFacts R row g c k0 π i p eC pin ks σs k ev k'
  runL : ∀ g eC pin c π i σs k ev k' ks k0, g < P.nfun → R.Trav g c k0 i k →
    EmptyPos (P.X g) (P.W g) R.Cut c π i k →
    BeamcProofs.CertCheck.CutWalk.Inv (P.X g) eC pin (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g) c π i σs
      (R.T.st k.1) →
    LeftAll (P.X g) c π i → Stacked P mabi R (StackL P (StackR P mabi R row)) eC ks σs k →
    R.T.hop R.B R.E k ev k' → k.2 = R.E k.1 → StepRun P R.T.st k.1
  left : ∀ g eC pin c π i σs k ev k' ks k0, g < P.nfun → R.Trav g c k0 i k →
    EmptyPos (P.X g) (P.W g) R.Cut c π i k →
    BeamcProofs.CertCheck.CutWalk.Inv (P.X g) eC pin (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g) c π i σs
      (R.T.st k.1) →
    LeftAll (P.X g) c π i → Stacked P mabi R (StackL P (StackR P mabi R row)) eC ks σs k →
    R.T.hop R.B R.E k ev k' → ∀ p ∈ P.paths g, Extends p c π i → OnArm (P.X g) eC pin c π i p (R.T.st k.1) →
      LeftFacts R g c k0 π i p eC pin ks σs k k'

/-- **What the start of a traversal asks beside the run's prophecies** (`startFacts_run`), at a cut point where the cut's
contract and frame hold: the entry view reads the literals, the off-heap words are in memory, the contract's locations
are sorted, and the preamble's reads (START-NODES). -/
structure StartOwes (P : WProg World) (st : Nat → MachEv.State World) : Prop where
  sees : ∀ g eC pin c σs k, g < P.nfun → Cut P st k → CutStart P g eC pin c σs (st k) →
    ∀ x w, (P.X g).prog.literals x = some w → pin.view.stable x = some w
  off : ∀ g eC pin c σs k, g < P.nfun → Cut P st k → CutStart P g eC pin c σs (st k) →
    MachEv.OffInMem (P.X g).prog (st k)
  sorted : ∀ g, g < P.nfun → ∀ (c : Nat) (ct : BeamcCore.Opt.certfmt.ContractExt),
    (P.X g).cert.contracts.val[c]? = some ct →
    certcheck_mach.path_check.locs_sorted ct = ok true
  reads : ∀ g, g < P.nfun → ∀ c : Nat, BeamcProofs.CertCheck.PendFreeStart.StartReads (P.X g) c

/-- **What is asked of the run `τ`.** -/
structure RunOwes (row : MachEv.AbiRow) (τ : Traj (edgeW P mabi) s0) : Prop where
  start : StartOwes P τ.st
  steps : StepsOwe (selfRun τ) row
  abs : ∀ g, g < P.nfun → ∀ i, InLen τ.len (i + 1) → ¬ MacroBounds.B P τ.st (i + 1) → AbsorbedAt P τ.st g i
  stub : ∀ m, InLen τ.len m → InStub P τ.st m → ∃ op, opOf P (τ.st m) = some op ∧ StubLike op

/-- **The run's definitions** are `MacroBounds`' and `EmptySteps`'. -/
theorem runStat_self {τ : Traj (edgeW P mabi) s0} (h0 : s0.frames = []) (hz : s0.m.pc = 0)
    (abs : ∀ g, g < P.nfun → ∀ i, InLen τ.len (i + 1) → ¬ MacroBounds.B P τ.st (i + 1) → AbsorbedAt P τ.st g i)
    (stub : ∀ m, InLen τ.len m → InStub P τ.st m → ∃ op, opOf P (τ.st m) = some op ∧ StubLike op) :
    RunStat (selfRun τ) where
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

/-- **The whole-program obligations of a run with its own prophecies.** -/
theorem obl_self (R0 : Reads) {row : MachEv.AbiRow} {sigs : Sigs}
    (S : ∀ cm ma pw, ProgStat (withProph P cm ma pw) mabi row sigs) {τ : Traj (edgeW P mabi) s0}
    (h0 : s0.frames = []) (hz : s0.m.pc = 0) (h : RunOwes row τ) (ulens : ∀ L ∈ P.ulens, 0 < L)
    (hne : ∃ L, L ∈ P.ulens) :
    WholeObligations (selfProg τ) mabi (selfRun τ)
      (wholeChecked (selfProg τ) mabi (selfRun τ) (StackR (selfProg τ) mabi (selfRun τ) row)) := by
  have r := runStat_self h0 hz h.abs h.stub
  refine WholeRun.whole_of R0 (S _ _ _) r (fun x hx => EmptySteps.cutB (P := P) (len := τ.len) x hx) ?_
    (stepW_of R0 (S _ _ _) r h.steps.run h.steps.step) (stepL_of R0 (S _ _ _) r h.steps.runL h.steps.left) ulens hne
  intro g eC pin c σs k hg hk hs
  have hk' : Cut P τ.st k.1 := by
    have h' : CutAt P τ.st k := hk
    exact h'.1
  exact startFacts_run (baseRun τ) (h.start.sees g eC pin c σs k.1 hg hk' hs)
    (h.start.off g eC pin c σs k.1 hg hk' hs) (h.start.sorted g hg c) (h.start.reads g hg c)

/-! ## The boot -/

/-- **A boot state of a certified function and the source's initial state** `σ0`. -/
structure Boot (P : WProg World) (mabi : MachEv.Abi) (cert : MachRel.Cert) (s0 : MachEv.State World)
    (σ0 : State World) : Prop where
  boot : ∃ f fc process args, MachEv.Init P.arch mabi P.prog f s0 ∧ cert.funcs s0.func = some fc ∧
    Sim.F0.BootOk P.arch mabi P.prog P.runtime s0 fc process args ∧
    σ0 = State.initial ⟨fc.modAtom, fc.base⟩ process args ∧ SafeFrom (FullSsa.step P.runtime P.code) σ0
  /-- CUT-WORLD-AHEAD at the boot. -/
  ahead : BeamcProofs.CertCheck.WorldAhead.Ahead P.runtime P.arch P.prog σ0 s0
  /-- The function booted returns one term. -/
  ret : (P.X s0.func).f.ret_types.val = [.Term]

/-- **The boot's stack is empty.** -/
theorem Boot.stack {cert : MachRel.Cert} {σ0 : State World} (h : Boot P mabi cert s0 σ0) {R : WRun P mabi}
    {row : MachEv.AbiRow} : StackR P mabi R row [] σ0 s0 := by
  obtain ⟨_, _, _, _, init, -, -, e, -⟩ := h.boot
  exact ⟨⟨init.2.2.2.1, init.2.2.2.2.2.2.2.2.1⟩, CalleeRun.stackK_nil (by rw [e]; rfl) init.2.2.1, h.ahead, h.ret⟩

/-- **Position 0 of a run from a boot state is a cut point.** -/
theorem Boot.cut {cert : MachRel.Cert} {σ0 : State World} (h : Boot P mabi cert s0 σ0) (hX : BootX P mabi cert)
    (hcert : ∀ g fc, cert.funcs g = some fc → g < P.nfun) (func : ∀ g, g < P.nfun → (P.X g).func = g)
    (τ : Traj (edgeW P mabi) s0) : Cut P τ.st 0 := by
  obtain ⟨f, fc, _, _, init, hfc, boot, e, safe⟩ := h.boot
  have hf : f < P.nfun := hcert f fc (init.1 ▸ hfc)
  subst e
  obtain ⟨_, _, _, hc⟩ := hX f s0 fc _ _ hf init (init.1 ▸ hfc) boot safe
  exact cut_zero hf (func f hf) (by rw [τ.start]; exact hc.1)

/-- Nothing comes before position `0`: it is in no propagation code. -/
theorem not_inProp_zero (st : Nat → MachEv.State World) : ¬ InProp P st 0 := by
  rintro (⟨i, h, -⟩ | ⟨i, h, -⟩) <;> omega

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
  U := InProp P τ.st
  Stack := StackR (selfProg τ) mabi (selfRun τ) row
  cutB := fun x hx => EmptySteps.cutB x hx
  cut0 := EmptySteps.cut0 (b.cut hX hcert (fun g hg => ((S P.cm P.ma P.pw).shared g hg).2.2.2.2.2) τ)
  start := by
    have hc := b.cut hX hcert (fun g hg => ((S P.cm P.ma P.pw).shared g hg).2.2.2.2.2) τ
    have b' : Boot (selfProg τ) mabi cert s0 σ0 := ⟨b.boot, b.ahead, b.ret⟩
    obtain ⟨f, fc, process, args, init, hfc, boot, e, safe⟩ := b.boot
    subst e
    exact bootRun (selfProg τ) mabi (selfRun τ) _ (bootX_withProph _ _ _ hX) hcert
      (s0 := s0) ⟨τ.start, EmptySteps.cut0 hc, not_inProp_zero τ.st⟩ init hfc boot safe fun _ _ => b'.stack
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
  ⟨rfl, ⟨arr P τ.st, rfl⟩, rfl⟩

end BeamcProofs.RouteB.Checker.FollowRun
