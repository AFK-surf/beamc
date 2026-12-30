import BeamcProofs.Sim.BeamToSsa.LiftOptimizedEchoNative
import BeamcProofs.Sim.BeamToSsa.LiftOptimizedEchoMerge
import BeamcProofs.Sim.BeamToSsa.LiftOptimized

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho

open Spec FullMachine LiftGuard Fixture
open BeamcProofs.Opt.Extracted
open ProgramSimulation (Steps Reachable)
open LiftReverse LiftOptimized
open BeamcProofs.Opt.FullPassSound
open Aeneas Aeneas.Std BeamcCore.Opt Result beamc_core
open BeamcCore.Lift.ssa.program

theorem echoMergedDiffers (atoms : alloc.vec.Vec String) :
    echoMerged atoms ≠ echoProgram atoms := by
  intro same
  have rows := congrArg (fun p : FullSsa.Program => (p.blocks 31)[1]?) same
  cases rows


/-- The extracted block merge changes the projected SSA while preserving
the decoded native return path and its raw-source refinement. -/
def MergedEchoWitness (atoms : alloc.vec.Vec String) (raw : SourceProgram)
    (ids : LiftSourceNames.ModuleNames) (target : LiftSsaExt.Program) : Prop :=
  opt.rewrite.merge_blocks echoFn = ok (1#u32, echoMergedFn) ∧
  CoreToFullSsa.program (funIndex := none) (echoMergedCore atoms) external = some (echoMerged atoms) ∧
  echoMerged atoms ≠ LiftVertical.project target ∧
  ProductionPipeline (fun _ => True) (LiftVertical.project target) (echoMerged atoms) ∧
  ∃ selection : EndToEnd.TraceSelection (x86LTS echoBytes) echoAbi echoRuntime
      (x86RedsBackend echoBytes) echoCosts
      (SsaToMach.FullTrace.step echoRuntime (echoMerged atoms) echoLayout),
    selection.represents echoSSAStart echoStart ∧
    EndToEnd.SelectedTrace selection.group selection.stops echoStart [.evReturn (.int 27)] ∧
    LiftRename.RenamedObservableRefines ids (EndToEnd.SelectedTrace selection.group selection.stops echoStart)
      (fun trace => ∃ fuel, (TracedStep.run (sourceStep echoRuntime raw) fuel echoSourceStart).1 = trace) ∧
    ∀ events, NativeCuts selection echoStart events →
      ∃ rawStates rawEvents, InfiniteRun (sourceStep echoRuntime raw) echoSourceStart rawStates rawEvents ∧
        ∀ visible, VisiblePrefix events visible ↔ ∃ original, VisiblePrefix rawEvents original ∧
          LiftRename.trace (LiftRename.forward ids) original = visible

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho
