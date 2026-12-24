import BeamcProofs.RouteB.Checker.FollowStub
import BeamcProofs.RouteB.Checker.HopMachOf

/-!
# The heap limit over a step of the followed run (`HopRun.lim`; V2, HOP-OF-MACH)

LV's `FollowStub.limit_run` at every position a step of the whole program's run goes over. It asks `MemRun` of this
run and its positions only, not of every run from the boot, so the induction that proves `MemRun` may use the step.
-/

namespace BeamcProofs.RouteB.Checker.HopLimit

open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.CutWholeRuns
open BeamcProofs.RouteB.Checker.FollowRun
open BeamcProofs.RouteB.Checker.FollowStub
open BeamcProofs.RouteB.Checker.WholeStep
open BeamcProofs.Top (Traj InLen)
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim

variable {World : Type} {P : WProg World} {mabi : MachEv.Abi} {s0 : MachEv.State World}

/-- **`HopRun.lim` on the followed run.** -/
theorem hop_limit {cert : MachRel.Cert} {σ0 : State World} (b : Boot P mabi cert s0 σ0)
    {τ : Traj (edgeW P mabi) s0} (M : ∀ n, InLen τ.len n → MemRun τ n) {k k' : Nat × Nat}
    {ev : List (semM (selfProg τ) mabi).Ev} (hop : (selfRun τ).T.hop (selfRun τ).B (selfRun τ).E k ev k') :
    ∀ m, k.1 ≤ m → m < k'.1 →
      (selfProg τ).tbl.calleeAt (selfProg τ).prog ((selfRun τ).T.st m).func ((selfRun τ).T.st m).m.pc = none →
      MachEv.ctxWord mabi ((selfRun τ).T.st (m + 1)) .heapLimit =
        MachEv.ctxWord mabi ((selfRun τ).T.st m) .heapLimit := by
  intro m _ h hc
  have hin : InLen τ.len (m + 1) := fun n e => Nat.le_trans h ((WTrace.hop_in hop).2 n e)
  exact limit_run b m hin (M _ hin) hc

end BeamcProofs.RouteB.Checker.HopLimit
