import BeamcProofs.Sim.BeamToSsa.LiftOptimizedEchoMerge
import BeamcProofs.Opt.FullPassSound.All12.ProductionMergeBlocks
import BeamcProofs.Opt.FullPassSound.All12.AutoBoundary

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho

open Spec FullMachine LiftGuard Fixture
open BeamcProofs.Opt.Extracted
open ProgramSimulation (Steps Reachable)
open LiftReverse LiftOptimized
open BeamcProofs.Opt.FullPassSound
open Aeneas Aeneas.Std BeamcCore.Opt Result beamc_core
open BeamcCore.Lift.ssa.program

theorem echoMergeStage (atoms : alloc.vec.Vec String) :
    ProductionOptStage (fun _ => True) (echoProgram atoms) (echoMerged atoms) := by
  refine .ofMergeBlocks echo_merge ⟨fun call => congrArg Option.isSome (mergedEntry atoms call), ?_, ?_⟩ ?_
    (.ofCoreLowering (projectMerged atoms) ?_)
  · rw [(CoreToFullSsa.program_tables (projectEcho atoms)).2,
          (CoreToFullSsa.program_tables (projectMerged atoms)).2]
    funext m index
    cases index with
    | zero =>
      by_cases isModule : m = 31
      · subst m; with_unfolding_all rfl
      · with_unfolding_all
          change (Option.map LocalFunEntry.signature (if 0 ≠ 0 ∨ 31 ≠ m then none else none)) =
            (Option.map LocalFunEntry.signature (if 0 ≠ 0 ∨ 31 ≠ m then none else none))
        rfl
    | succ index => with_unfolding_all rfl
  · with_unfolding_all rfl
  · intro World runtime _ _ call process t s _ ht hs
    have same := Option.some.inj (ht.symm.trans ((mergedEntry atoms call).trans hs))
    subst t
    obtain ⟨v, rfl, args⟩ := echoEntryShape atoms hs
    rw [args]
    obtain ⟨initial, covered⟩ := echoMergeLinks atoms runtime process v
    exact ⟨echoMergeLayout, initial, covered⟩
  · intro World runtime _ _ call process t s _ ht hs
    have same := Option.some.inj (ht.symm.trans ((mergedEntry atoms call).trans hs))
    subst t
    obtain ⟨v, rfl, args⟩ := echoEntryShape atoms hs
    rw [args]
    exact echoMergeInfinite atoms runtime process v

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho
