import BeamcProofs.RouteB.Checker.CutWholeRuns

/-!
# The process of a run is the boot's (WHOLE-STEP; V1b)

No machine step changes the running process's pid: a runtime call keeps it by its row (`RowSat`), and no other step
writes it. So a clause of the runtime at one pid (`RtOutRun.BifLink.commute`, R-RT-FETCH-COMMUTE) is enough for a run.
-/

namespace BeamcProofs.RouteB.Checker.PidRun

open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.CutWholeRuns (edgeW)
open BeamcProofs.Sim
open BeamcProofs.Spec
open BeamcProofs.Top (Traj InLen)

variable {World : Type}

/-- **A machine step keeps the pid.** -/
theorem step_pid {arch : MachEv.Arch} {abi : MachEv.Abi} {prog : MachEv.Prog} {tbl : MachEv.AbiTable World}
    {runtime : Runtime World} {s s' : MachEv.State World} {tr : Trace}
    (h : MachEv.MachEvStep arch abi prog tbl runtime s tr s') : s'.proc.pid = s.proc.pid := by
  cases h with
  | rtCall _ _ _ sat =>
    unfold MachEv.RowSat at sat
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, _, -, -, ⟨pid, -, -⟩, -⟩ := sat
    exact pid
  | _ => rfl

/-- **At every position of a run the pid is the boot's.** -/
theorem run_pid {P : WProg World} {mabi : MachEv.Abi} {s0 : MachEv.State World} (τ : Traj (edgeW P mabi) s0) :
    ∀ n, InLen τ.len n → (τ.st n).proc.pid = s0.proc.pid
  | 0, _ => by rw [τ.start]
  | n + 1, hin => (step_pid (τ.step n hin)).trans (run_pid τ n (hin.le (Nat.le_succ n)))

end BeamcProofs.RouteB.Checker.PidRun
