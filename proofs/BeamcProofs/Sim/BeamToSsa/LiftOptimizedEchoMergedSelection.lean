import BeamcProofs.Sim.BeamToSsa.LiftOptimizedEchoNative
import BeamcProofs.Sim.BeamToSsa.LiftOptimizedEchoMerge

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho

open Spec FullMachine LiftGuard Fixture
open BeamcProofs.Opt.Extracted
open ProgramSimulation (Steps Reachable)
open BeamcProofs.Opt.FullPassSound
open Aeneas Aeneas.Std BeamcCore.Opt Result beamc_core
open BeamcCore.Lift.ssa.program

def echoMergedSelection {atoms : alloc.vec.Vec String}
    (debit : FullSsa.step echoRuntime (echoMerged atoms) echoSSAStart = .next [] echoSSAChecked)
    (returns : FullSsa.step echoRuntime (echoMerged atoms) echoSSAChecked =
      .done [.evReturn (.int 27)] (.returned (.int 27))) :
    EndToEnd.TraceSelection (x86LTS echoBytes) echoAbi echoRuntime
      (x86RedsBackend echoBytes) echoCosts
      (SsaToMach.FullTrace.step echoRuntime (echoMerged atoms) echoLayout) where
  represents := fun s n =>
    (s = echoSSAStart ∧ n = echoStart) ∨ (s = echoSSAChecked ∧ n = echoMiddle)
  group := fun before events after => events = [] ∧ before = echoStart ∧ after = echoMiddle
  stops := fun native events final => native = echoMiddle ∧ events = [.evReturn (.int 27)] ∧
    final = .returned (.int 27)
  groupPath := by
    rintro _ _ _ ⟨rfl, rfl, rfl⟩
    exact .step (echoDebit echoRuntime) (.refl _)
  stopPath := by
    rintro _ _ _ ⟨rfl, rfl, rfl⟩
    exact ⟨echoFinal, [], _, .step (echoBranch echoRuntime) (.step (echoReturn echoRuntime) (.refl _)),
      echoTerminal, rfl⟩
  step := by
    rintro s _ _ _ related ⟨rfl, rfl, rfl⟩
    rcases related with ⟨rfl, _⟩ | ⟨_, impossible⟩
    · exact ⟨echoSSAChecked, [], (SsaToMach.FullTrace.step_correct _ _ _ _).trans debit,
        .inr ⟨rfl, rfl⟩, rfl⟩
    · nomatch nativePc impossible
  finish := by
    rintro s _ _ _ related ⟨rfl, rfl, rfl⟩
    rcases related with ⟨_, impossible⟩ | ⟨rfl, _⟩
    · nomatch nativePc impossible
    · exact ⟨_, (SsaToMach.FullTrace.step_correct _ _ _ _).trans returns, rfl⟩

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho
