import BeamcProofs.Sim.BeamToSsa.LiftTailCallCompile
import BeamcProofs.Sim.BeamToSsa.LiftOptimizedNonTailBlockStart
import BeamcProofs.Sim.BeamToSsa.LiftOptimizedNonTailBlocks
import BeamcProofs.Sim.BeamToSsa.LiftOptimizedNonTailCursors
import BeamcProofs.Sim.BeamToSsa.LiftEmissionAppend
import BeamcProofs.Sim.BeamToSsa.LiftFixtureSchedule
import BeamcProofs.Sim.BeamToSsa.LiftMixed
import BeamcProofs.Sim.BeamToSsa.LiftOptimizedNonTailCallerAnalysis
import BeamcProofs.Sim.BeamToSsa.LiftOptimizedNonTailCalleeAnalysis
import BeamcProofs.Sim.BeamToSsa.LiftOptimizedNonTailCallerEmission
import BeamcProofs.Sim.BeamToSsa.LiftOptimizedNonTailCalleeEmission

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture

open Aeneas Aeneas.Std BeamcCore.Opt Result
open BeamcCore.Lift beamc_core BeamcCore.Lift.ssa.program
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open scoped BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.Evaluation

set_option cbv.maxSteps 1200000
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
set_option pp.maxSteps 450

namespace NonTailSum

def mergedCore (atoms : alloc.vec.Vec String) : ssa.SsaProgram :=
  { core atoms with functions := vec [caller, TailCall.mergedCallee] }

def compactedCore (atoms : alloc.vec.Vec String) : ssa.SsaProgram :=
  { core atoms with functions := vec [caller, TailCall.compactedCallee] }

private theorem callerSuffix (prep : Prepared) :
    LiftCfgSim.EmissionSteps (input prep) 1#usize (beforeBody true (input prep), 3#usize)
      (emitted true (input prep), 10#usize) := by
  have returning := callerCursorSteps prep .returning
  have deallocated := LiftCfgSim.EmissionSteps.append (callerCursorSteps prep .deallocate) returning
  have restored := LiftCfgSim.EmissionSteps.append (callerCursorSteps prep .combine) deallocated
  have called := LiftCfgSim.EmissionSteps.append (callerCursorSteps prep .call) restored
  have argument := LiftCfgSim.EmissionSteps.append (callerCursorSteps prep .argument) called
  have saved := LiftCfgSim.EmissionSteps.append (callerCursorSteps prep .save) argument
  exact LiftCfgSim.EmissionSteps.append (callerCursorSteps prep .allocate) saved

private theorem analysis (isCaller : Bool) (prep : Prepared) :
    LiftFunction.Prepared (input prep) (functionInfo isCaller) (analyzed isCaller (input prep)) := by
  cases isCaller
  · exact calleeAnalysis prep
  · exact callerAnalysis prep

private theorem emitAll (isCaller : Bool) (prep : Prepared) :
    FnLift.lift_all (analyzed isCaller (input prep)) (input prep) =
      ok (.Ok (), emitted isCaller (input prep)) := by
  cases isCaller
  · exact calleeEmission prep
  · exact callerEmission prep

private theorem infoSchedule (isCaller : Bool) (prep : Prepared) :
    LiftCfgSim.FunctionEmissionSteps (input prep) (scheduled isCaller (input prep), 0#usize)
      (afterInfo isCaller (input prep), 1#usize) := by
  exact .emit .refl ⟨1#u32, rfl, by with_unfolding_all decide⟩ (firstBlock isCaller prep) rfl

private def linked (isCaller : Bool) (prep : Prepared) :
    LiftMixed.LinkedLift (core prep.plan.ctx.atoms.names) (fn isCaller) :=
  ⟨input prep, analyzed isCaller (input prep), emitted isCaller (input prep),
    by cases isCaller <;> simp [fn, core, functions, vec],
    ⟨functionInfo isCaller, analysis isCaller prep⟩, emitAll isCaller prep, compact isCaller,
    scheduled isCaller (input prep), rfl, 2#usize,
    .emit (infoSchedule isCaller prep) ⟨2#u32, rfl, by with_unfolding_all decide⟩ (lastBlock isCaller prep) rfl,
    echoScheduledRowsNamed, slotsDistinct _ rfl twoRowsDistinct, rfl,
      by dsimp only [LiftMixed.NumbersFit, scheduled]; with_unfolding_all decide⟩

theorem caller_info_schedule (prep : Prepared) :
    LiftCfgSim.FunctionEmissionSteps (input prep) (callerEntry (input prep), 0#usize) (afterInfo true (input prep), 1#usize) :=
  infoSchedule true prep

theorem caller_body_started (prep : Prepared) :
    LiftLiteral.BlockStarts (afterInfo true (input prep)) 1#usize (CallerSite.allocate.cursor (input prep), 3#usize) :=
  started true prep

/-- The caller's production lift. -/
def callerLift (prep : Prepared) : LiftMixed.LinkedLift (core prep.plan.ctx.atoms.names) caller :=
  linked true prep

/-- The caller's first body bytecode is on its emission schedule. -/
theorem caller_start (prep : Prepared) :
    (callerLift prep).emitsIn 1#usize CallerSite.allocate.index (CallerSite.allocate.cursor (input prep)) :=
  ⟨2#usize, afterInfo true (input prep), emitted true (input prep),
    (beforeBody true (input prep), 3#usize), (emitted true (input prep), 10#usize),
    infoSchedule true prep, lastBlock true prep, rfl, .refl, started true prep,
    .refl, callerSuffix prep, done true prep⟩

def calleeLift (prep : Prepared) : LiftMixed.LinkedLift (core prep.plan.ctx.atoms.names) callee :=
  linked false prep

theorem callee_start (prep : Prepared) : (calleeLift prep).emitsIn 1#usize 13#usize (calleeCursor (input prep)) :=
  ⟨2#usize, afterInfo false (input prep), emitted false (input prep),
    (calleeCursor (input prep), 13#usize), (emitted false (input prep), 14#usize),
    infoSchedule false prep, lastBlock false prep, rfl, .refl, started false prep, .refl,
    calleeSteps prep, done false prep⟩

end NonTailSum

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture
