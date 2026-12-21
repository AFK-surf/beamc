import BeamcProofs.RouteB.Checker.CutWholeBoot

/-!
# The boot of a run (COMPOSE-CUT-TRACE, the boot part; G7)

The whole-program instance `CutWhole.wholeChecked P mabi R Stack` is on one run `R`: its target
states are positions `(k, e)` of `R`, and `P`'s prophecies (`WProg.cm` / `ma` / `pw`) are the
memories of that run's traversals. So the bridge applies the instance after the run is fixed,
once per run, and the boot it needs is the run's: a run that starts at a boot state is related at
position `(0, 0)` to the source's initial state, owing nothing.

* `StartsAt R s0`: the run starts at `s0`, at a walk boundary that is a cut point. This is what
  the bridge's choice of `R` gives for the trajectory from the boot state.
* `bootRun`: from the per-function boots (`CutWholeBoot.BootX`), for the concrete stack relation
  (`CutWhole.StackW`): `BootObW`'s two run-level premises are discharged, the cut point by
  `StartsAt` and the empty stack by `Init` (no frame) and `State.initial` (no continuation).

`CutCompose.BootOb` / `CutDepth.BootObD` ask one `Checked` instance on `machSem` for all boot
states; the per-run instances give none, so this file states the boot at the instance the bridge
has and does not claim `BootObD`.
-/

namespace BeamcProofs.RouteB.Checker.CutWholeBootRun

open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.CutWholeBoot
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim
open BeamcProofs.Top
open BeamcProofs.RouteB.Checker

variable {World : Type}

/-- **The run starts at `s0`**, at a walk boundary that is a cut point (the boot function's entry
cut). -/
structure StartsAt {P : WProg World} {mabi : MachEv.Abi} (R : WRun P mabi)
    (s0 : MachEv.State World) : Prop where
  st : R.T.st 0 = s0
  boundary : R.B 0
  cut : R.Cut 0

/-- **The boot of a run**: a run of the whole program that starts at a boot state of a certified
function is related, at its first position, to the source's initial state, owing nothing. -/
theorem bootRun (P : WProg World) (mabi : MachEv.Abi) (R : WRun P mabi) (row : MachEv.AbiRow)
    {cert : MachRel.Cert} (hX : BootX P mabi cert)
    (hcert : ∀ g fc, cert.funcs g = some fc → g < P.nfun)
    {s0 : MachEv.State World} (hR : StartsAt R s0) {f : Nat} {fc : MachRel.FuncCert}
    {process : Process World} {args : List FullVal}
    (init : MachEv.Init P.arch mabi P.prog f s0) (hfc : cert.funcs s0.func = some fc)
    (boot : Sim.F0.BootOk P.arch mabi P.prog s0 fc process args)
    (safe : SafeFrom (FullSsa.step P.runtime P.code)
      (State.initial ⟨fc.modAtom, fc.base⟩ process args)) :
    ∃ x, RelI (wholeChecked P mabi R (StackW P mabi row)) x
        (State.initial ⟨fc.modAtom, fc.base⟩ process args) (0, 0) ∧
      oweW P (CutDepth.cutOf x) (State.initial ⟨fc.modAtom, fc.base⟩ process args) (0, 0) = [] := by
  have hfun : s0.func = f := init.1
  have hf : f < P.nfun := hcert f fc (hfun ▸ hfc)
  have hframes : s0.frames = [] := init.2.2.1
  obtain ⟨e, eC, pin, hc⟩ := hX f s0 fc process args hf init (hfun ▸ hfc) boot safe
  refine ⟨.atCut (wc (.cut f e)), ?_, oweW_cut P f e _ _⟩
  show WContract P R (StackW P mabi row) (wc (.cut f e)) _ (0, 0)
  unfold WContract
  rw [dec_wc]
  show f < P.nfun ∧ R.Cut 0 ∧ ∃ eC pin ks, CertCheck.CutWalk.CutContract (P.X f) eC pin e _ (R.T.st 0) ∧
    StackW P mabi row ks _ (R.T.st 0)
  rw [hR.st]
  exact ⟨hf, hR.cut, eC, pin, [], hc, stackW_nil rfl hframes⟩

end BeamcProofs.RouteB.Checker.CutWholeBootRun
