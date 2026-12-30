import BeamcProofs.Sim.BeamToSsa.LiftOptimizedBranchMerge

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedBranch

open Spec FullMachine LiftGuard LiftReverse LiftOptimized
open BeamcProofs.Opt.Extracted
open ProgramSimulation (Steps Reachable)
open BeamcProofs.Opt.FullPassSound
open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt
open BeamcCore.Lift.ssa.program
open LiftOptimizedEcho.Fixture
open LiftOptimizedEcho.Fixture.Branch
open LiftOptimizedBranchNative (argument answer)


private theorem optimizedReachable (atoms : alloc.vec.Vec String) (runtime : Runtime World)
    {s : State World} (reached : ProgramReachable runtime (optimized atoms) s) :
    ∃ process value i, i ≤ 3 ∧ s = afterState runtime process value (value.exactEq (.int 0)) i := by
  induction reached with
  | entry called process point _ entry =>
    rw [branchEntryEq] at entry
    obtain ⟨value, rfl, args⟩ := branchEntryShape atoms entry
    rw [args]
    exact ⟨process, value, 0, by decide, rfl⟩
  | next _ take ih =>
    obtain ⟨process, value, i, bound, rfl⟩ := ih
    obtain ⟨next, done⟩ := afterSteps atoms runtime process value _ rfl
    by_cases inside : i < 3
    · obtain ⟨_, rfl⟩ := TracedStep.next_deterministic take (next i inside)
      exact ⟨process, value, i + 1, by omega, rfl⟩
    · obtain rfl : i = 3 := by omega
      rw [done] at take
      cases take
  | blocked _ stop ih =>
    obtain ⟨process, value, i, bound, rfl⟩ := ih
    obtain ⟨next, done⟩ := afterSteps atoms runtime process value _ rfl
    by_cases inside : i < 3
    · rw [next i inside] at stop
      cases stop
    · obtain rfl : i = 3 := by omega
      rw [done] at stop
      cases stop

theorem optimizedPreemption (atoms : alloc.vec.Vec String) (runtime : Runtime World) :
    Nonempty (PreemptionCertificate (reachableLocalStep runtime (optimized atoms))) := by
  refine ⟨.ofBoundedRank (fun s => 6 - s.frame.point.pc) 6 (fun _ => Nat.sub_le ..) ?_⟩
  intro s events t took quiet
  obtain ⟨reachable, localStep⟩ := reachableLocalStep_next.mp took
  have take := (scopedStep_next.mp localStep).1
  obtain ⟨process, value, i, bound, rfl⟩ := optimizedReachable atoms runtime reachable
  obtain ⟨next, done⟩ := afterSteps atoms runtime process value _ rfl
  by_cases inside : i < 3
  · obtain ⟨rfl, rfl⟩ := TracedStep.next_deterministic take (next i inside)
    interval_cases i
    · change FullTrace.schedulerObs (branchCharged runtime process value).1 = none at quiet
      have event : (branchCharged runtime process value).1 =
          (Spec.charge runtime.sliceReds process.reds 1).1 := by
        unfold branchCharged State.charge branchStart State.initial
        cases Spec.charge runtime.sliceReds process.reds 1
        rfl
      rw [event] at quiet
      by_cases yields : process.reds < 1
      · simp [Spec.charge, yields, yieldTrace, FullTrace.schedulerObs, FullTrace.yielded] at quiet
      · have rest : (Spec.charge runtime.sliceReds process.reds 1).2 = process.reds - 1 := by
          simp [Spec.charge, yields]
        change (Spec.charge runtime.sliceReds process.reds 1).2 ≤ process.reds ∧ _
        rw [rest]
        exact ⟨Nat.sub_le .., fun _ => (by decide : 5 < 6)⟩
    · cases value.exactEq (.int 0)
      · exact ⟨Nat.le_refl _, fun _ => (by decide : 4 < 5)⟩
      · exact ⟨Nat.le_refl _, fun _ => (by decide : 2 < 5)⟩
    · cases value.exactEq (.int 0)
      · exact ⟨Nat.le_refl _, fun _ => (by decide : 3 < 4)⟩
      · exact ⟨Nat.le_refl _, fun _ => (by decide : 1 < 2)⟩
  · obtain rfl : i = 3 := by omega
    rw [done] at take
    cases take

theorem optimizedTerminates (atoms : alloc.vec.Vec String) (runtime : Runtime World)
    (process : Process World) (value : FullVal) {states : Nat → State World} {events : Nat → Trace}
    (run : InfiniteRun (FullSsa.step runtime (optimized atoms)) (branchStart process value) states events) :
    False := by
  obtain ⟨next, done⟩ := afterSteps atoms runtime process value _ rfl
  have atIndex (i : Nat) (bound : i ≤ 3) :
      states i = afterState runtime process value (value.exactEq (.int 0)) i := by
    induction i with
    | zero => exact run.1
    | succ i ih =>
      have atStep := run.2 i
      rw [ih (by omega)] at atStep
      exact (TracedStep.next_deterministic atStep (next i (by omega))).2
  have impossible := run.2 3
  rw [atIndex 3 (by decide), done] at impossible
  cases impossible

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedBranch
