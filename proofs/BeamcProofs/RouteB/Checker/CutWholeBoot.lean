import BeamcProofs.RouteB.Checker.CutWhole

/-!
# Rule 12 on the whole-program instance (CUT-P-BOOT, G7)

`CutCompose.BootOb` asks, for every boot state `s0` of a certified function, an index relating the
source's initial state to `s0`. On the whole-program instance (`CutWhole.wholeChecked`, on one run
`R`) the boot state is the run's state at a cut point `k` (`R.T.st k.1 = s0`, `R.Cut k`), and the
index is the whole-program cut `cut g e` of the boot function `g = s0.func` at its entry cut `e`:
`WContract` there is `X_g`'s `CutContract`, with the machine's frame (`CutStart`), and the
stack of no pending caller (`Stack []`).

* `BootX P mabi cert`: the per-function boot, for every function `g < nfun` of the program: from
  `MachEv.Init` at `g`, `cert`'s record `fc` of `g`, `BootOk` and the source's safety, some cut of
  `X_g` has its contract between `State.initial` and `s0`. At `X_g = cutCtxOf … g` on x86-64 it is
  `Top/CutBootOf.bootContract_cutCtxOf` (`CutBoot.bootContract_ctx`), see
  `Top/CutWholeBootOf.bootX_cutCtxOf`.
* `bootOb_whole`: `BootX` gives `BootObW`, the run-level boot of `wholeChecked`, owing nothing
  (`oweW_cut`). The passage from the run to `machSem`'s `BootOb` (which states and cut points the
  run starts from) is the bridge, COMPOSE-CUT-TRACE, as for the other obligations.

Named premises of `BootObW` (the run's and the stack relation's, not the boot's): the boot index is a
cut point of the run (`R.Cut k`) and the stack relation holds of no pending caller at the boot
(`Stack [] σs s0`, CUT-P-CALLEE's base case). `CutWholeBootRun.bootRun` discharges both, for a run
that starts at the boot state (`StartsAt`); at the stack relation `StackW`, `bootRun_stackW`.
-/

namespace BeamcProofs.RouteB.Checker.CutWholeBoot

open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.CertCheck.CutChecked
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim
open BeamcProofs.Top
open BeamcProofs.RouteB.Checker

variable {World : Type}

/-- **The per-function boot** at every function of the program: the boot state of `g` enters a
cut contract of `X_g` with the source's initial state. -/
def BootX (P : WProg World) (mabi : MachEv.Abi) (cert : MachRel.Cert) : Prop :=
  ∀ (g : Nat) (s0 : MachEv.State World) (fc : MachRel.FuncCert) (process : Process World)
    (args : List FullVal), g < P.nfun → MachEv.Init P.arch mabi P.prog g s0 →
    cert.funcs g = some fc → Sim.F0.BootOk P.arch mabi P.prog P.runtime s0 fc process args →
    SafeFrom (FullSsa.step P.runtime P.code) (State.initial ⟨fc.modAtom, fc.base⟩ process args) →
    ∃ e eC pin, CutStart P g eC pin e (State.initial ⟨fc.modAtom, fc.base⟩ process args) s0

/-- **Rule 12 on the run** (`CutCompose.BootOb` for `wholeChecked`): a boot state of a certified
function at a cut point `k` of the run, with no pending caller, is related to the source's initial
state at some index. -/
def BootObW (P : WProg World) (mabi : MachEv.Abi) (R : WRun P mabi)
    (Stack : List (Kont World) → State World → MachEv.State World → Prop) (cert : MachRel.Cert) :
    Prop :=
  ∀ (k : Nat × Nat) (s0 : MachEv.State World) (f : Nat) (fc : MachRel.FuncCert)
    (process : Process World) (args : List FullVal), R.T.st k.1 = s0 → R.Cut k → ¬ R.U k.1 →
    f < P.nfun →
    MachEv.Init P.arch mabi P.prog f s0 → cert.funcs s0.func = some fc →
    Sim.F0.BootOk P.arch mabi P.prog P.runtime s0 fc process args →
    SafeFrom (FullSsa.step P.runtime P.code) (State.initial ⟨fc.modAtom, fc.base⟩ process args) →
    Stack [] (State.initial ⟨fc.modAtom, fc.base⟩ process args) s0 →
    ∃ x, RelI (wholeChecked P mabi R Stack) x (State.initial ⟨fc.modAtom, fc.base⟩ process args) k

/-- **The whole-program boot from the per-function one**: the index is `cut g e` (`wc`), `g` the
boot function and `e` the cut `BootX` gives; nothing is owed there (`oweW_cut`). -/
theorem bootOb_whole (P : WProg World) (mabi : MachEv.Abi) (R : WRun P mabi)
    (Stack : List (Kont World) → State World → MachEv.State World → Prop) {cert : MachRel.Cert}
    (hX : BootX P mabi cert) : BootObW P mabi R Stack cert := by
  intro k s0 f fc process args hT hcut hnu hf init hfc boot safe hst
  subst hT
  have hfun : (R.T.st k.1).func = f := init.1
  rw [hfun] at hfc
  obtain ⟨e, eC, pin, hc⟩ := hX f _ fc process args hf init hfc boot safe
  refine ⟨.atCut (wc (.cut f e)), ?_⟩
  show WContract P R Stack (wc (.cut f e)) _ k
  unfold WContract
  rw [dec_wc]
  exact ⟨hf, ⟨hcut, hnu⟩, eC, pin, [], hc, hst, trivial, trivial⟩

/-- At the boot index nothing is owed (`oweW_cut`): the boot is `BootObD`'s, owing nothing. -/
theorem bootOb_whole_owes (P : WProg World) (f e : Nat) (σs : State World) (σt : Nat × Nat) :
    oweW P (some (wc (.cut f e))) σs σt = [] :=
  oweW_cut P f e σs σt

end BeamcProofs.RouteB.Checker.CutWholeBoot
