import BeamcProofs.RouteB.Checker.CalleeStep
import BeamcProofs.RouteB.Checker.MacroEnds

/-!
# The stack relation of a running machine (WHOLE-STACK, CUT-P-ENDS; LV)

`StackR` is `CalleeRun.StackK` at a state that runs with no pending exit. It is what `wholeChecked`'s
`Stack` is to be: a related state then never ends other than at an exit
(`endsAtRunning_stackR`, `CutWhole.EndsAtRunningW`).
-/

namespace BeamcProofs.RouteB.Checker.StackRun

open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.CalleeRun
open BeamcProofs.RouteB.Checker.Callee (AtCall)
open BeamcProofs.RouteB.Checker.MacroEnds
open BeamcProofs.RouteB.Checker.CutUnwindEntry (RowKeepsNoExit)

variable {World : Type} {P : WProg World} {mabi : MachEv.Abi} {row : MachEv.AbiRow}

/-- **The stack relation**, at a running state with no pending exit. -/
def StackR (P : WProg World) (mabi : MachEv.Abi) (row : MachEv.AbiRow) (ks : List (Kont World))
    (σs : State World) (σt : MachEv.State World) : Prop :=
  (σt.outcome = .running ∧ σt.proc.pendingExit = none) ∧
    StackK P mabi row (SiteOk P.arch mabi P.prog) (AtCall P.arch P.prog) ks σs σt

/-- A step into a running state carries `StackR` with `StackK`. -/
theorem StackR.step (keep : RowKeepsNoExit P.arch mabi P.prog P.runtime P.tbl)
    (noPeek : ∀ c, (P.tbl.row c).sem ≠ .recvPeek) {ks ks' : List (Kont World)}
    {σs σs' : State World} {σt σt' : MachEv.State World} {tr : Trace}
    (h : StackR P mabi row ks σs σt)
    (e : MachEvStep P.arch mabi P.prog P.tbl P.runtime σt tr σt') (run : σt'.outcome = .running)
    (k : StackK P mabi row (SiteOk P.arch mabi P.prog) (AtCall P.arch P.prog) ks' σs' σt') :
    StackR P mabi row ks' σs' σt' :=
  ⟨⟨run, noPending_step keep noPeek e h.1.2⟩, k⟩

/-- **`EndsAtRunningW` at the stack relation**: no related state other than an exit ends. -/
theorem endsAtRunning_stackR {R : WRun P mabi}
    (unw : ∀ L j σs σt, P.unw L j σs σt → σt.outcome = .running ∧ σt.proc.pendingExit = none) :
    EndsAtRunningW P mabi R (StackR P mabi row) :=
  endsAtRunning_of (related_running (fun _ _ _ h => h.1) unw)

/-- The concrete unwinding relation is of running states with no pending exit. -/
theorem unwW_running {L j : Nat} {σs : State World} {σt : MachEv.State World}
    (h : CutUnwind.unwW P mabi L j σs σt) :
    σt.outcome = .running ∧ σt.proc.pendingExit = none := by
  obtain ⟨_, _, _, _, -, -, -, -, -, hr, -, -, hp, -⟩ := h
  exact ⟨hr, hp⟩

end BeamcProofs.RouteB.Checker.StackRun
