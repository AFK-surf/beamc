import BeamcProofs.Sim.BeamToSsa.LiftTryCallNestedStages
import BeamcProofs.Sim.BeamToSsa.LiftTryCallSsa

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TryCall.Nested

open Spec FullMachine LiftSsaExt

def middleCall : Stage → Nat
  | .lifted => 10
  | .merged => 9
  | .compacted => 7

def innerEntry : Stage → Nat
  | .compacted => 9
  | _ => 12

private def middleBound : Stage → RegFile
  | .lifted => (initialRegs .nil).write 2 .nil
  | _ => initialRegs .nil

def targetMiddle (stage : Stage) : Continuation :=
  ⟨⟨⟨31, middleCall stage + 1⟩, middleBound stage, [], none⟩, 0, some [4]⟩

private def inMiddle (stage : Stage) (value : FullVal) (extra pc cost : Nat) (regs : RegFile) : State Unit :=
  ⟨⟨⟨31, pc⟩, regs, [], none⟩, [targetCaller stage value], process (extra + cost)⟩

private def inInner (stage : Stage) (value : FullVal) (extra pc cost : Nat) (regs : RegFile) : State Unit :=
  ⟨⟨⟨31, pc⟩, regs, [], none⟩, [targetMiddle stage, targetCaller stage value], process (extra + cost)⟩

def faultIndex : Stage → Nat
  | .lifted => 10
  | _ => 7

def target (stage : Stage) (value : FullVal) (extra : Nat) (i : Nat) : State Unit :=
  let regs := initialRegs .nil
  let middle := inMiddle stage value extra
  let inner := inInner stage value extra
  match stage, i with
  | .lifted, 0 | .lifted, 1 | .lifted, 2 | .lifted, 3 => ssaPrefix stage value (extra + 2) i
  | .lifted, 4 => middle 8 4 regs
  | .lifted, 5 => middle 9 3 regs
  | .lifted, 6 => middle 10 3 (middleBound stage)
  | .lifted, 7 => inner 12 2 regs
  | .lifted, 8 => inner 13 1 regs
  | .lifted, 9 => inner 14 1 (middleBound stage)
  | .lifted, _ => inner 15 1 ((middleBound stage).write 4 (.int 1))
  | _, 0 | _, 1 | _, 2 => ssaPrefix stage value (extra + 2) i
  | _, 3 => middle stage.entryPc 4 regs
  | _, 4 => middle (middleCall stage) 3 regs
  | _, 5 => inner (innerEntry stage) 2 regs
  | _, 6 => inner (innerEntry stage + 1) 1 regs
  | _, _ => inner (innerEntry stage + 2) 1 (regs.write 4 (.int 1))

def middleOperand : Stage → FullSsa.Operand
  | .lifted => .param 3
  | _ => .param 1

theorem protected_call (stage : Stage) :
    (code stage).fetch ⟨31, stage.callPc⟩ =
      some (.caughtCall (.callDirect stage.entryPc [.param 6] (.keepMany [6])) stage.callEdge) := by
  cases stage <;> with_unfolding_all rfl

theorem unprotected_call (stage : Stage) :
    (code stage).fetch ⟨31, middleCall stage⟩ =
      some (.reference (.control (.callDirect (innerEntry stage) [middleOperand stage] (.keepMany [4])))) := by
  cases stage <;> with_unfolding_all rfl

theorem landing (stage : Stage) :
    (code stage).fetch ⟨31, stage.landingPc⟩ = some (.landing .tryHandler [7, 8, 9]) := by
  cases stage <;> with_unfolding_all rfl

private theorem check_reds (program : Program) (before : State Unit) (remaining : Nat)
    (fetched : program.fetch before.frame.point = some (.reference (.control (.checkReductions 1))))
    (enough : before.process.reds = remaining + 1) :
    step runtime program before = .next [] { before.advance with process := { before.process with reds := remaining } } := by
  rw [step_of_fetch runtime program before fetched]
  change TracedStep.next (before.charge runtime 1).1 (before.charge runtime 1).2.advance = _
  rw [charge_state before remaining enough]
  rfl

private theorem enter_middle (stage : Stage) (value : FullVal) (extra : Nat) :
    step runtime (code stage) (ssaBeforeCall stage value (extra + 2)) =
      .next [] (inMiddle stage value extra stage.entryPc 4 (initialRegs .nil)) := by
  let before := ssaBeforeCall stage value (extra + 2)
  have read : [FullSsa.Operand.param 6].mapM (FullSsa.Operand.read before.frame.regs) = some [.nil] := by
    cases stage <;> rfl
  rw [caught_direct_entry runtime (code stage) before (protected_call stage) rfl read,
    charge_state before (extra + 4) rfl]
  rfl

private theorem enter_inner (stage : Stage) (value : FullVal) (extra : Nat) :
    step runtime (code stage) (inMiddle stage value extra (middleCall stage) 3 (middleBound stage)) =
      .next [] (inInner stage value extra (innerEntry stage) 2 (initialRegs .nil)) := by
  let before := inMiddle stage value extra (middleCall stage) 3 (middleBound stage)
  have read : [middleOperand stage].mapM (FullSsa.Operand.read before.frame.regs) = some [.nil] := by
    cases stage <;> rfl
  rw [step_of_fetch runtime (code stage) before (unprotected_call stage)]
  simp only [exec, FullSsa.exec, FullSsa.execTerm, read]
  rw [callLocal, charge_state _ (extra + 2) rfl]
  rfl

theorem target_prefix (stage : Stage) (value : FullVal) (extra : Nat) : ∀ i < faultIndex stage,
    step runtime (code stage) (target stage value extra i) = .next [] (target stage value extra (i + 1)) := by
  intro i within
  cases stage
  · change i < 10 at within
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i
    · exact check_reds _ _ (extra + 5) (by with_unfolding_all rfl) rfl
    · with_unfolding_all rfl
    · with_unfolding_all rfl
    · exact enter_middle .lifted value extra
    · exact check_reds _ _ (extra + 3) (by with_unfolding_all rfl) rfl
    · with_unfolding_all rfl
    · exact enter_inner .lifted value extra
    · exact check_reds _ _ (extra + 1) (by with_unfolding_all rfl) rfl
    · with_unfolding_all rfl
    · with_unfolding_all rfl
    · omega
  · change i < 7 at within
    rcases i with _ | _ | _ | _ | _ | _ | _ | i
    · exact check_reds _ _ (extra + 5) (by with_unfolding_all rfl) rfl
    · with_unfolding_all rfl
    · exact enter_middle .merged value extra
    · exact check_reds _ _ (extra + 3) (by with_unfolding_all rfl) rfl
    · exact enter_inner .merged value extra
    · exact check_reds _ _ (extra + 1) (by with_unfolding_all rfl) rfl
    · with_unfolding_all rfl
    · omega
  · change i < 7 at within
    rcases i with _ | _ | _ | _ | _ | _ | _ | i
    · exact check_reds _ _ (extra + 5) (by with_unfolding_all rfl) rfl
    · with_unfolding_all rfl
    · exact enter_middle .compacted value extra
    · exact check_reds _ _ (extra + 3) (by with_unfolding_all rfl) rfl
    · exact enter_inner .compacted value extra
    · exact check_reds _ _ (extra + 1) (by with_unfolding_all rfl) rfl
    · with_unfolding_all rfl
    · omega

theorem target_arithmetic (stage : Stage) (value : FullVal) (extra : Nat) :
    (code stage).fetch (target stage value extra (faultIndex stage)).frame.point =
      some (.reference (.prim ⟨.add, [stage.lhs, .param 5], [5], none⟩)) := by
  cases stage <;> with_unfolding_all rfl

theorem target_read (stage : Stage) (value : FullVal) (extra : Nat) :
    [stage.lhs, .param 5].mapM (FullSsa.Operand.read (target stage value extra (faultIndex stage)).frame.regs) =
      some [.nil, .int 1] := by
  cases stage <;> rfl

theorem target_trampoline (value : FullVal) (extra : Nat) :
    step runtime (code .lifted) (ssaCaught .lifted value extra) = .next [] (ssaLanding .lifted value extra) := by
  let caught := ssaCaught .lifted value extra
  let updated := caught.withRegs (caught.frame.regs.write 3 value)
  with_unfolding_all change TracedStep.next (updated.charge runtime 1).1 ((updated.charge runtime 1).2.atPc 5) = _
  rw [charge_state updated extra rfl]
  rfl

theorem target_case (stage : Stage) (value : FullVal) (extra : Nat) :
    step runtime (code stage) (ssaLanding stage value extra) = .next [] (ssaReturning stage value extra) := by
  cases stage <;> with_unfolding_all rfl

theorem target_done (stage : Stage) (value : FullVal) (extra : Nat) :
    step runtime (code stage) (ssaReturning stage value extra) = .done [.evReturn value] (.returned value) := by
  cases stage <;> with_unfolding_all rfl

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TryCall.Nested
