import BeamcProofs.Sim.BeamToSsa.LiftTryCallSource
import BeamcProofs.Sim.BeamToSsa.LiftTryCallStages

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TryCall

open BeamcCore.Opt Spec FullMachine
open LiftSsaExt

set_option maxHeartbeats 3000000

def Stage.savedSlot : Stage → Nat
  | .lifted => 2
  | _ => 0

def Stage.entryPc : Stage → Nat
  | .compacted => 6
  | _ => 8

def Stage.callPc : Stage → Nat
  | .lifted => 3
  | _ => 2

def Stage.catchPc : Stage → Nat
  | .lifted => 7
  | .merged => 6
  | .compacted => 4

def Stage.callEdge (stage : Stage) : ExceptionTarget := ⟨stage.catchPc, .tryHandler⟩

private def ssaY (stage : Stage) (value : FullVal) : RegFile :=
  if stage = .lifted then (initialRegs value).write 2 value else initialRegs value

private def ssaArgs (stage : Stage) (value : FullVal) : RegFile := (ssaY stage value).write 5 .nil

def ssaBeforeCall (stage : Stage) (value : FullVal) (extra : Nat) : State Unit :=
  ⟨⟨⟨31, stage.callPc⟩, ssaArgs stage value, [], none⟩, [], process (extra + 3)⟩

def targetCaller (stage : Stage) (value : FullVal) : Continuation :=
  protectedContinuation (ssaBeforeCall stage value 0) stage.callEdge 0 (some [6])

private def calleeAt (stage : Stage) (value : FullVal) (extra offset remaining : Nat)
    (regs : RegFile) : State Unit :=
  ⟨⟨⟨31, stage.entryPc + offset⟩, regs, [], none⟩, [targetCaller stage value],
    process (extra + remaining)⟩

def Stage.faultIndex : Stage → Nat
  | .lifted => 7
  | _ => 5

def Stage.lhs : Stage → FullSsa.Operand
  | .lifted => .param 3
  | _ => .param 1

def ssaPrefix (stage : Stage) (value : FullVal) (extra : Nat) (i : Nat) : State Unit :=
  let enter := calleeAt stage value extra
  let nilRegs := initialRegs .nil
  let bound := nilRegs.write 2 .nil
  match i with
  | 0 => State.initial ⟨31, 0⟩ (process (extra + 4)) [value]
  | 1 => State.initial ⟨31, 1⟩ (process (extra + 3)) [value]
  | i + 2 =>
    if stage = .lifted then
      match i with
      | 0 => ⟨⟨⟨31, 2⟩, ssaY stage value, [], none⟩, [], process (extra + 3)⟩
      | 1 => ssaBeforeCall stage value extra
      | 2 => enter 0 2 nilRegs
      | 3 => enter 1 1 nilRegs
      | 4 => enter 2 1 bound
      | _ => enter 3 1 (bound.write 4 (.int 1))
    else
      match i with
      | 0 => ssaBeforeCall stage value extra
      | 1 => enter 0 2 nilRegs
      | 2 => enter 1 1 nilRegs
      | _ => enter 2 1 (nilRegs.write 4 (.int 1))

def ssaFault (stage : Stage) (value : FullVal) (extra : Nat) : State Unit :=
  ssaPrefix stage value extra stage.faultIndex

def ssaCaught (stage : Stage) (value : FullVal) (extra : Nat) : State Unit :=
  ⟨handlerLanding (targetCaller stage value).frame stage.callEdge.handler [] badarith, [],
    process (extra + 1)⟩

def ssaLanding (stage : Stage) (value : FullVal) (extra : Nat) : State Unit :=
  if stage = .lifted then
    ⟨⟨⟨31, 5⟩, (ssaArgs stage value).write 3 value, [], some (stage.callEdge.handler, badarith)⟩,
      [], process extra⟩
  else ssaCaught stage value extra

def ssaReturning (stage : Stage) (value : FullVal) (extra : Nat) : State Unit :=
  let landing := ssaLanding stage value extra
  let regs := ((landing.frame.regs.write 7 (.atom (Beam.classAtom badarith.cls))).write 8 badarith.reason).write 9
    (.rawStacktrace badarith.cls badarith.stacktrace)
  { landing.advance with frame := { landing.advance.frame with regs, caught := none } }

theorem target_call (stage : Stage) (value : FullVal) (extra : Nat) :
    stage.code.fetch (ssaBeforeCall stage value extra).frame.point =
      some (.caughtCall (.callDirect stage.entryPc [.param 6] (.keepMany [6])) stage.callEdge) := by
  cases stage <;> with_unfolding_all rfl

theorem target_landing (stage : Stage) (value : FullVal) (extra : Nat) :
    stage.code.fetch (ssaLanding stage value extra).frame.point =
      some (.landing .tryHandler [7, 8, 9]) := by
  cases stage <;> with_unfolding_all rfl

private theorem checked (program : Program) (before : State Unit) (remaining : Nat)
    (fetched : program.fetch before.frame.point = some (.reference (.control (.checkReductions 1))))
    (enough : before.process.reds = remaining + 1) :
    step runtime program before =
      .next [] { before.advance with process := { before.process with reds := remaining } } := by
  rw [step_of_fetch runtime program before fetched]
  change TracedStep.next (before.charge runtime 1).1 (before.charge runtime 1).2.advance = _
  rw [charge_state before remaining enough]
  rfl

private theorem entered (stage : Stage) (value : FullVal) (extra : Nat) :
    step runtime stage.code (ssaBeforeCall stage value extra) =
      .next [] (calleeAt stage value extra 0 2 (initialRegs .nil)) := by
  let before := ssaBeforeCall stage value extra
  have arg : [FullSsa.Operand.param 6].mapM (FullSsa.Operand.read before.frame.regs) = some [.nil] := by
    cases stage <;> with_unfolding_all rfl
  rw [caught_direct_entry runtime stage.code before (target_call stage value extra) rfl arg,
    charge_state before (extra + 2) rfl]
  rfl

theorem target_prefix (stage : Stage) (value : FullVal) (extra : Nat) : ∀ i < stage.faultIndex,
    step runtime stage.code (ssaPrefix stage value extra i) = .next [] (ssaPrefix stage value extra (i + 1)) := by
  intro i inside
  cases stage
  · change i < 7 at inside
    rcases i with _ | _ | _ | _ | _ | _ | _ | i
    · with_unfolding_all exact checked _ _ (extra + 3) rfl rfl
    · with_unfolding_all rfl
    · with_unfolding_all rfl
    · exact entered .lifted value extra
    · with_unfolding_all exact checked _ _ (extra + 1) rfl rfl
    · with_unfolding_all rfl
    · with_unfolding_all rfl
    · omega
  · change i < 5 at inside
    rcases i with _ | _ | _ | _ | _ | i
    · with_unfolding_all exact checked _ _ (extra + 3) rfl rfl
    · with_unfolding_all rfl
    · exact entered .merged value extra
    · with_unfolding_all exact checked _ _ (extra + 1) rfl rfl
    · with_unfolding_all rfl
    · omega
  · change i < 5 at inside
    rcases i with _ | _ | _ | _ | _ | i
    · with_unfolding_all exact checked _ _ (extra + 3) rfl rfl
    · with_unfolding_all rfl
    · exact entered .compacted value extra
    · with_unfolding_all exact checked _ _ (extra + 1) rfl rfl
    · with_unfolding_all rfl
    · omega

theorem target_arithmetic (stage : Stage) (value : FullVal) (extra : Nat) :
    stage.code.fetch (ssaFault stage value extra).frame.point =
      some (.reference (.prim ⟨.add, [stage.lhs, .param 5], [5], none⟩)) := by
  cases stage <;> with_unfolding_all rfl

theorem target_read (stage : Stage) (value : FullVal) (extra : Nat) :
    [stage.lhs, .param 5].mapM (FullSsa.Operand.read (ssaFault stage value extra).frame.regs) =
      some [.nil, .int 1] := by
  cases stage <;> with_unfolding_all rfl

theorem target_trampoline (value : FullVal) (extra : Nat) :
    step runtime Stage.lifted.code (ssaCaught .lifted value extra) = .next [] (ssaLanding .lifted value extra) := by
  let caught := ssaCaught .lifted value extra
  let updated := caught.withRegs (caught.frame.regs.write 3 value)
  with_unfolding_all change TracedStep.next (updated.charge runtime 1).1 ((updated.charge runtime 1).2.atPc 5) = _
  rw [charge_state updated extra rfl]
  rfl

theorem target_case (stage : Stage) (value : FullVal) (extra : Nat) :
    step runtime stage.code (ssaLanding stage value extra) = .next [] (ssaReturning stage value extra) := by
  cases stage <;> with_unfolding_all rfl

theorem target_done (stage : Stage) (value : FullVal) (extra : Nat) :
    step runtime stage.code (ssaReturning stage value extra) = .done [.evReturn value] (.returned value) := by
  cases stage <;> with_unfolding_all rfl

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TryCall
