import BeamcProofs.Sim.BeamToSsa.LiftOptimizedBranchProgress
import BeamcProofs.Opt.FullPassSound.All12.ProductionMergeBlocks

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

theorem branchMergeStage (atoms : alloc.vec.Vec String) :
    ProductionOptStage (fun _ => True) (LiftVertical.project (target atoms)) (optimized atoms) := by
  refine .ofMergeBlocks mergeProduction ⟨fun call => congrArg Option.isSome (branchEntryEq atoms call), ?_, ?_⟩
    ?_ ⟨?_, fun runtime _ _ _ => optimizedPreemption atoms runtime⟩
  · funext module index
    cases index with
    | zero =>
      by_cases here : module = 31
      · subst module; with_unfolding_all rfl
      · with_unfolding_all rfl
    | succ index => with_unfolding_all rfl
  · with_unfolding_all rfl
  · intro World runtime _ _ called process t s _ ht hs
    have point := Option.some.inj (ht.symm.trans ((branchEntryEq atoms called).trans hs))
    subst t
    obtain ⟨value, rfl, args⟩ := branchEntryShape atoms hs
    rw [args]
    obtain ⟨initial, covers⟩ := branchMergeLinks atoms runtime process value
    exact ⟨branchRelocation, initial, covers⟩
  · intro World runtime _ _ called process t s _ ht hs
    have point := Option.some.inj (ht.symm.trans ((branchEntryEq atoms called).trans hs))
    subst t
    obtain ⟨value, rfl, args⟩ := branchEntryShape atoms hs
    rw [args]
    intro states events run
    exact (optimizedTerminates atoms runtime process value run).elim

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedBranch
