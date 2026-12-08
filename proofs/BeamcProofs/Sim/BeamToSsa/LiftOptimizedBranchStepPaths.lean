import BeamcProofs.Sim.BeamToSsa.LiftOptimizedBranchProjection

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedBranch

open Spec FullMachine LiftGuard
open BeamcProofs.Opt.Extracted
open ProgramSimulation (Steps Reachable)
open BeamcProofs.Opt.FullPassSound
open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt
open BeamcCore.Lift.ssa.program
open LiftOptimizedEcho.Fixture
open LiftOptimizedEcho.Fixture.Branch
open LiftOptimizedBranchNative (argument answer)


def branchStart {World} (process : Process World) (value : FullVal) : State World :=
  State.initial ⟨31, 0⟩ process [value]

def branchCharged {World} (runtime : Runtime World) (process : Process World) (value : FullVal) :=
  (branchStart process value).charge runtime 1

def branchChecked {World} (runtime : Runtime World) (process : Process World) (value : FullVal) :=
  let reds := (Spec.charge runtime.sliceReds process.reds 1).2
  (branchStart { process with reds } value).advance

private theorem branch_check {World} (runtime : Runtime World) (process : Process World) (value : FullVal) :
    (branchCharged runtime process value).2.advance = branchChecked runtime process value := by
  unfold branchCharged branchChecked State.charge branchStart State.initial
  cases Spec.charge runtime.sliceReds process.reds 1
  rfl

def branchEntered {World} (runtime : Runtime World) (process : Process World) (value : FullVal) :
    State World :=
  let checked := branchChecked runtime process value
  (checked.withRegs (checked.frame.regs.write 2 value)).atPc 2

private def branchChosen {World} (runtime : Runtime World) (process : Process World) (value : FullVal)
    (merged : Bool) (hit : Bool) : State World :=
  let before := if merged then branchChecked runtime process value else branchEntered runtime process value
  before.atPc (writePc hit - if merged then 1 else 0)

private def branchWritten {World} (runtime : Runtime World) (process : Process World) (value : FullVal)
    (merged : Bool) (hit : Bool) : State World :=
  let before := branchChosen runtime process value merged hit
  before.advance.withRegs (before.frame.regs.write (writeSlot hit) (.int (answer hit)))

def beforeState {World} (runtime : Runtime World) (process : Process World) (value : FullVal)
    (hit : Bool) : Nat → State World
  | 0 => branchStart process value
  | 1 => branchChecked runtime process value
  | 2 => branchEntered runtime process value
  | 3 => branchChosen runtime process value false hit
  | _ => branchWritten runtime process value false hit

def afterState {World} (runtime : Runtime World) (process : Process World) (value : FullVal)
    (hit : Bool) : Nat → State World
  | 0 => branchStart process value
  | 1 => branchChecked runtime process value
  | 2 => branchChosen runtime process value true hit
  | _ => branchWritten runtime process value true hit

def compareRow (operand : FullSsa.Operand) (jumpTo : Nat) : FullSsa.PrimBlock :=
  ⟨.requireComparison .neExact [], [operand, .constant (.int 0)], [], some jumpTo⟩

theorem comparison
    (runtime : Runtime World) (process : Process World) {value : FullVal} {hit : Bool}
    (sameTest : value.exactEq (.int 0) = hit) :
    ∀ m dest operand,
      (compareRow operand dest).op.eval runtime m process [value, .int 0] =
        if hit then .failed badarg process [] else .values [] process [] := by
  intro m dest operand
  cases hit
  · simp [compareRow, Spec.Prim.eval, Spec.Comparison.test, sameTest]
  · simp [compareRow, Spec.Prim.eval, Spec.Comparison.test, sameTest]
    rfl

theorem beforeSteps (atoms : alloc.vec.Vec String) (runtime : Runtime World)
    (process : Process World) (value : FullVal) (hit : Bool) (sameTest : value.exactEq (.int 0) = hit) :
    let state := beforeState runtime process value hit
    let code := LiftVertical.project (target atoms)
    (∀ i < 4, FullSsa.step runtime code (state i) =
      .next (if i = 0 then (branchCharged runtime process value).1 else []) (state (i + 1))) ∧
      FullSsa.step runtime code (state 4) =
        .done [.evReturn (.int (answer hit))] (.returned (.int (answer hit))) := by
  dsimp only
  constructor
  · intro i inside
    interval_cases i
    · change FullSsa.step runtime _ (branchStart process value) =
        .next (branchCharged runtime process value).1 (branchChecked runtime process value)
      rw [← branch_check]
      with_unfolding_all rfl
    · with_unfolding_all rfl
    · change FullSsa.execPrim runtime (branchEntered runtime process value) (compareRow (.param 3) 5) = _
      unfold FullSsa.execPrim
      have reads :
          (compareRow (.param 3) 5).args.mapM
            (FullSsa.Operand.read (branchEntered runtime process value).frame.regs) =
              some [value, .int 0] := by with_unfolding_all rfl
      rw [reads]
      dsimp only
      rw [comparison runtime _ sameTest]
      cases hit <;> with_unfolding_all rfl
    · cases hit <;> with_unfolding_all rfl
  · cases hit <;> with_unfolding_all rfl

theorem afterSteps (atoms : alloc.vec.Vec String) (runtime : Runtime World)
    (process : Process World) (value : FullVal) (hit : Bool) (sameTest : value.exactEq (.int 0) = hit) :
    let state := afterState runtime process value hit
    (∀ i < 3, FullSsa.step runtime (optimized atoms) (state i) =
      .next (if i = 0 then (branchCharged runtime process value).1 else []) (state (i + 1))) ∧
      FullSsa.step runtime (optimized atoms) (state 3) =
        .done [.evReturn (.int (answer hit))] (.returned (.int (answer hit))) := by
  dsimp only
  constructor
  · intro i inside
    interval_cases i
    · change FullSsa.step runtime _ (branchStart process value) =
        .next (branchCharged runtime process value).1 (branchChecked runtime process value)
      rw [← branch_check]
      with_unfolding_all rfl
    · change FullSsa.execPrim runtime (branchChecked runtime process value) (compareRow (.param 1) 4) = _
      unfold FullSsa.execPrim
      have reads :
          (compareRow (.param 1) 4).args.mapM
            (FullSsa.Operand.read (branchChecked runtime process value).frame.regs) =
              some [value, .int 0] := by with_unfolding_all rfl
      rw [reads]
      dsimp only
      rw [comparison runtime _ sameTest]
      cases hit <;> with_unfolding_all rfl
    · cases hit <;> with_unfolding_all rfl
  · cases hit <;> with_unfolding_all rfl

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedBranch
