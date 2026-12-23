import BeamcProofs.RouteB.Checker.CutWholeBoot

/-!
# The boot of a run (COMPOSE-CUT-TRACE, the boot part; G7)

The whole-program instance `CutWhole.wholeChecked P mabi R Stack` is on one run `R`: its target
states are positions `(k, e)` of `R`, and `P`'s prophecies (`WProg.cm` / `ma` / `pw`) are the
memories of that run's traversals. So the bridge applies the instance after the run is fixed,
once per run, and the boot it needs is the run's: a run that starts at a boot state is related at
position `(0, 0)` to the source's initial state, owing nothing.

* `StartsAt R s0`: the run starts at `s0`, at a cut point (a walk boundary by the instance's
  `Cut ⊆ B`, `cutPremises_whole`'s `hCB`). This is what the bridge's choice of `R` gives for the
  trajectory from the boot state and for each of its prefixes (nothing here reads `R.T.len`).
* `withProph`: the prophecies are chosen after the run. `WRun` reads only `P`'s machine and
  source, so a run of `P` carries over to `P` with any prophecies (`runWithProph`), and `BootX` does not
  read them either (`bootX_withProph`).
* `bootRun`: from the per-function boots (`CutWholeBoot.BootX`), for any relation `Stack` that a boot
  state gives with no pending caller (`hst`, from `Init` and `BootOk`): `BootObW`'s two run-level
  premises are discharged, the cut point by `StartsAt`. `Stack` is open so that it can also carry
  how far the machine's world is ahead of the source's (`BootOk.ahead`), which neither
  `CutContract` nor `StackW` records (Fable on #2186).
* `bootRun_stackW`: at `CutWhole.StackW`, where `hst` is `Init` (no frame) and `State.initial` (no
  continuation).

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

/-- **The run starts at `s0`**, at a cut point (the boot function's entry cut). -/
structure StartsAt {P : WProg World} {mabi : MachEv.Abi} (R : WRun P mabi)
    (s0 : MachEv.State World) : Prop where
  st : R.T.st 0 = s0
  /-- At the entry cut; no path arrives there, so no empty step comes before it. -/
  cut : R.Cut (0, 0)
  /-- In no propagation code. -/
  prop : ¬ R.U 0

/-- `P` with other prophecies (the memories of a run's traversals). -/
def withProph (P : WProg World)
    (cm : Nat → Nat → Aeneas.Std.Usize → BeamcProofs.CertCheck.PendPin.PathCm)
    (ma : Nat → Nat → Aeneas.Std.Usize → BeamcProofs.CertCheck.PendPin.PathMa)
    (pw : Nat → Nat → Aeneas.Std.Usize → BeamcProofs.CertCheck.PendPin.PathRets) : WProg World :=
  { P with cm := cm, ma := ma, pw := pw }

/-- **A run of `P` as a run of `P` with other prophecies**: the same trajectory, boundaries, cut
points and empty steps. The two types are not definitionally equal (`WRun` is a structure over
`P`), but a run's step condition reads only `P`'s machine and source, so the bridge can fix the
run first and read its prophecies off it. -/
def runWithProph {P : WProg World} {mabi : MachEv.Abi} (R : WRun P mabi) (cm ma pw) :
    WRun (withProph P cm ma pw) mabi where
  T := { st := R.T.st, ev := R.T.ev, len := R.T.len, step := R.T.step }
  B := R.B
  Cut := R.Cut
  E := R.E
  U := R.U

/-- It starts where the run does. -/
theorem startsAt_withProph {P : WProg World} {mabi : MachEv.Abi} {R : WRun P mabi}
    {s0 : MachEv.State World} (cm ma pw) (h : StartsAt R s0) :
    StartsAt (runWithProph R cm ma pw) s0 := ⟨h.st, h.cut, h.prop⟩

/-- The per-function boot does not read the prophecies. -/
theorem bootX_withProph {P : WProg World} {mabi : MachEv.Abi} {cert : MachRel.Cert} (cm ma pw)
    (h : BootX P mabi cert) : BootX (withProph P cm ma pw) mabi cert := h

/-- **The boot of a run**: a run of the whole program that starts at a boot state of a certified
function is related, at its first position, to the source's initial state, owing nothing. -/
theorem bootRun (P : WProg World) (mabi : MachEv.Abi) (R : WRun P mabi)
    (Stack : List (Kont World) → State World → MachEv.State World → Prop)
    {cert : MachRel.Cert} (hX : BootX P mabi cert)
    (hcert : ∀ g fc, cert.funcs g = some fc → g < P.nfun)
    {s0 : MachEv.State World} (hR : StartsAt R s0) {f : Nat} {fc : MachRel.FuncCert}
    {process : Process World} {args : List FullVal}
    (init : MachEv.Init P.arch mabi P.prog f s0) (hfc : cert.funcs s0.func = some fc)
    (boot : Sim.F0.BootOk P.arch mabi P.prog P.runtime s0 fc process args)
    (safe : SafeFrom (FullSsa.step P.runtime P.code)
      (State.initial ⟨fc.modAtom, fc.base⟩ process args))
    (hst : MachEv.Init P.arch mabi P.prog f s0 →
      Sim.F0.BootOk P.arch mabi P.prog P.runtime s0 fc process args →
      Stack [] (State.initial ⟨fc.modAtom, fc.base⟩ process args) s0) :
    ∃ x, RelI (wholeChecked P mabi R Stack) x
        (State.initial ⟨fc.modAtom, fc.base⟩ process args) (0, 0) ∧
      oweW P (CutDepth.cutOf x) (State.initial ⟨fc.modAtom, fc.base⟩ process args) (0, 0) = [] := by
  have hfun : s0.func = f := init.1
  have hf : f < P.nfun := hcert f fc (hfun ▸ hfc)
  obtain ⟨e, eC, pin, hc⟩ := hX f s0 fc process args hf init (hfun ▸ hfc) boot safe
  refine ⟨.atCut (wc (.cut f e)), ?_, oweW_cut P f e _ _⟩
  show WContract P R Stack (wc (.cut f e)) _ (0, 0)
  unfold WContract
  rw [dec_wc]
  show f < P.nfun ∧ (R.Cut (0, 0) ∧ ¬ R.U 0) ∧ ∃ eC pin ks,
    CutStart P f eC pin e _ (R.T.st 0) ∧ Stacked P mabi R Stack eC ks _ (0, 0)
  refine ⟨hf, ⟨hR.cut, hR.prop⟩, eC, pin, [], ?_, ?_, trivial, trivial⟩
  · rw [hR.st]
    exact hc
  · show Stack [] _ (R.T.st 0)
    rw [hR.st]
    exact hst init boot

/-- **`bootRun` at the concrete stack relation** `StackW`. -/
theorem bootRun_stackW (P : WProg World) (mabi : MachEv.Abi) (R : WRun P mabi) (row : MachEv.AbiRow)
    {cert : MachRel.Cert} (hX : BootX P mabi cert)
    (hcert : ∀ g fc, cert.funcs g = some fc → g < P.nfun)
    {s0 : MachEv.State World} (hR : StartsAt R s0) {f : Nat} {fc : MachRel.FuncCert}
    {process : Process World} {args : List FullVal}
    (init : MachEv.Init P.arch mabi P.prog f s0) (hfc : cert.funcs s0.func = some fc)
    (boot : Sim.F0.BootOk P.arch mabi P.prog P.runtime s0 fc process args)
    (safe : SafeFrom (FullSsa.step P.runtime P.code)
      (State.initial ⟨fc.modAtom, fc.base⟩ process args)) :
    ∃ x, RelI (wholeChecked P mabi R (StackW P mabi R row)) x
        (State.initial ⟨fc.modAtom, fc.base⟩ process args) (0, 0) ∧
      oweW P (CutDepth.cutOf x) (State.initial ⟨fc.modAtom, fc.base⟩ process args) (0, 0) = [] :=
  bootRun P mabi R (StackW P mabi R row) hX hcert hR init hfc boot safe
    fun i _ => stackW_nil rfl i.2.2.1

end BeamcProofs.RouteB.Checker.CutWholeBootRun
