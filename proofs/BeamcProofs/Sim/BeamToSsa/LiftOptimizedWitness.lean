import BeamcProofs.Sim.BeamToSsa.LiftOptimized

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedWitness

open Spec FullMachine LiftOptimized
open Aeneas.Std

private def runtime : Runtime Unit where
  atoms := ⟨0, 1⟩
  tryClauseAtom := 2
  exceptionExitAtom := 3
  infinityAtom := 4
  timeoutValueAtom := 5
  allAtom := 6
  invokeBif := fun w _ => (.returned .nil, w)
  send := fun w _ _ value => (.returned value, w)
  fetch := fun w _ => ([], w)
  wait := fun w _ _ => (.blocked, w)

private def abi : EventABI X86St Unit where
  definingModule := fun _ => 0
  bifAt := fun _ => none
  resumeBif := fun _ _ _ => False
  gcAt := fun _ _ _ => False
  exitAt := fun _ _ => False
  returnAt := fun _ _ => False
  otherEvent := fun _ _ _ _ _ => False
  failStopAt := fun _ => False

private def branchBytes : List U8 := [233#u8, 251#u8, 255#u8, 255#u8, 255#u8]

private def branchCPU : X86St := ⟨0, fun _ => 0, ⟨none, none, false, none, none⟩, fun _ => 0⟩

private def branchState : EventState X86St Unit := ⟨branchCPU, ()⟩

private theorem branchEdge :
    EventEdge (x86LTS branchBytes) abi runtime (x86RedsBackend branchBytes) (fun _ => none)
      branchState [] branchState := by
  apply EventEdge.instruction rfl
  refine ⟨rfl, branchBytes, ⟨0, false, [0xE9], 0, none, [0xFB, 0xFF, 0xFF, 0xFF]⟩,
    ⟨[], [], rfl, rfl⟩, ?_, ?_⟩
  · with_unfolding_all rfl
  · exact .jmp (t := 0) (by rfl)

private def selectBranch (includeEdge : Bool) :
    EndToEnd.TraceSelection (x86LTS branchBytes) abi runtime (x86RedsBackend branchBytes)
      (fun _ => none) (fun s => .next [] s) where
  represents := fun _ native => native = branchState
  group := fun s tr t => includeEdge = true ∧ s = branchState ∧ tr = [] ∧ t = branchState
  stops := fun _ _ _ => False
  groupPath := by
    rintro _ _ _ ⟨_, rfl, rfl, rfl⟩
    exact .step branchEdge (.refl _)
  stopPath := fun _ _ _ stopped => stopped.elim
  step := by
    rintro s _ _ _ _ ⟨_, rfl, rfl, rfl⟩
    exact ⟨s, [], rfl, rfl, rfl⟩
  finish := fun _ _ _ _ _ stopped => stopped.elim

/-- The same decoded x86 self-branch admits positive cuts for a selection that
covers its edge, and no cuts for a valid selection that omits that edge. -/
theorem x86_selection_cuts :
    Nonempty (NativeCuts (selectBranch true) branchState (fun _ => [])) ∧
      ¬ Nonempty (NativeCuts (selectBranch false) branchState (fun _ => [])) := by
  refine ⟨⟨NativeCuts.ofEdges (selected := selectBranch true) (states := fun _ => branchState)
    (events := fun _ => []) (fun _ => branchEdge) (fun _ => ⟨rfl, rfl, rfl, rfl⟩)⟩, ?_⟩
  rintro ⟨cuts⟩
  have impossible : false = true := (cuts.group 0).1
  cases impossible

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedWitness
