import BeamcProofs.Sim.BeamToSsa.LiftTryCallSource
import BeamcProofs.Sim.BeamToSsa.LiftTryCallStages

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TryCall

open BeamcCore.Opt Spec FullMachine
open LiftSsaExt
set_option maxHeartbeats 3000000

private def ssaY : RegFile := (initialRegs value).write 2 value
private def ssaArgs : RegFile := ssaY.write 5 .nil

def callEdge : ExceptionTarget := ⟨7, .tryHandler⟩

def ssaBeforeCall : State Unit := ⟨⟨⟨31, 3⟩, ssaArgs, [], none⟩, [], charged⟩

def targetCaller : Continuation := protectedContinuation ssaBeforeCall callEdge 0 (some [6])

private def calleeProcess : Process Unit := { process with reds := 8 }
private def faultProcess : Process Unit := { process with reds := 7 }

private def calleeRegs (stage : Stage) : RegFile :=
  if stage = .lifted then (initialRegs .nil).write 2 .nil else initialRegs .nil

def Stage.faultIndex : Stage → Nat
  | .lifted => 7
  | _ => 6

def Stage.lhs : Stage → FullSsa.Operand
  | .lifted => .param 3
  | _ => .param 1

def ssaPrefix (stage : Stage) : Nat → State Unit
  | 0 => State.initial ⟨31, 0⟩ process [value]
  | 1 => State.initial ⟨31, 1⟩ charged [value]
  | 2 => ⟨⟨⟨31, 2⟩, ssaY, [], none⟩, [], charged⟩
  | 3 => ssaBeforeCall
  | 4 => ⟨⟨⟨31, 8⟩, initialRegs .nil, [], none⟩, [targetCaller], calleeProcess⟩
  | 5 => ⟨⟨⟨31, 9⟩, initialRegs .nil, [], none⟩, [targetCaller], faultProcess⟩
  | 6 => ⟨⟨⟨31, 10⟩, if stage = .lifted then calleeRegs stage else (calleeRegs stage).write 4 (.int 1),
      [], none⟩, [targetCaller], faultProcess⟩
  | _ => ⟨⟨⟨31, 11⟩, (calleeRegs stage).write 4 (.int 1), [], none⟩, [targetCaller], faultProcess⟩

def ssaFault (stage : Stage) : State Unit := ssaPrefix stage stage.faultIndex

def ssaCaught : State Unit :=
  ⟨handlerLanding targetCaller.frame callEdge.handler [] badarith, [], faultProcess⟩

private def landingProcess : Process Unit := { process with reds := 6 }

private def landingRegs : RegFile := ssaArgs.write 3 value

def ssaLanding : State Unit :=
  ⟨⟨⟨31, 5⟩, landingRegs, [], some (callEdge.handler, badarith)⟩, [], landingProcess⟩

def ssaReturning : State Unit :=
  let regs := ((landingRegs.write 7 (.atom (Beam.classAtom badarith.cls))).write 8 badarith.reason).write 9
    (.rawStacktrace badarith.cls badarith.stacktrace)
  ⟨⟨⟨31, 6⟩, regs, [], none⟩, [], landingProcess⟩

theorem target_call (stage : Stage) : stage.code.fetch ssaBeforeCall.frame.point =
    some (.caughtCall (.callDirect 8 [.param 6] (.keepMany [6])) callEdge) := by
  cases stage <;> with_unfolding_all rfl

theorem target_prefix (stage : Stage) : ∀ i < stage.faultIndex,
    step runtime stage.code (ssaPrefix stage i) = .next [] (ssaPrefix stage (i + 1)) := by
  intro i inside
  cases stage
  · change i < 7 at inside
    rcases i with _ | _ | _ | _ | _ | _ | _ | i <;> first | with_unfolding_all rfl | omega
  · change i < 6 at inside
    rcases i with _ | _ | _ | _ | _ | _ | i <;> first | with_unfolding_all rfl | omega
  · change i < 6 at inside
    rcases i with _ | _ | _ | _ | _ | _ | i <;> first | with_unfolding_all rfl | omega

theorem target_arithmetic (stage : Stage) : stage.code.fetch (ssaFault stage).frame.point =
    some (.reference (.prim ⟨.add, [stage.lhs, .param 5], [5], none⟩)) := by
  cases stage <;> with_unfolding_all rfl

theorem target_read (stage : Stage) :
    [stage.lhs, .param 5].mapM (FullSsa.Operand.read (ssaFault stage).frame.regs) =
      some [.nil, .int 1] := by
  cases stage <;> with_unfolding_all rfl

theorem target_trampoline (stage : Stage) :
    step runtime stage.code ssaCaught = .next [] ssaLanding := by
  cases stage <;> with_unfolding_all rfl

theorem target_case (stage : Stage) :
    step runtime stage.code ssaLanding = .next [] ssaReturning := by
  cases stage <;> with_unfolding_all rfl

theorem target_done (stage : Stage) :
    step runtime stage.code ssaReturning = .done [.evReturn value] (.returned value) := by
  cases stage <;> with_unfolding_all rfl

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TryCall
