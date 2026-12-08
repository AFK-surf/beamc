import BeamcProofs.Sim.BeamToSsa.LiftEchoFixtureRows

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture

open Lean Meta
open Aeneas Aeneas.Std BeamcCore.Opt Result
open BeamcCore.Lift
open beamc_core
open BeamcCore.Lift.ssa.program

open scoped Evaluation
open Evaluation (replicateValTypes)

set_option cbv.maxSteps 1200000
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option pp.maxSteps 450
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Opt.Extracted

namespace TailCall

def calleeInput (plan : LiftPlan) (mc : ssa.program.ModCtx) : LiftInput :=
  ⟨alloc.vec.Vec.deref plan.ctx.atoms.names, plan.ctx.extra, beamModule, mc, alloc.vec.Vec.deref (vec [])⟩

def calleeInfo : ssa.program.FuncInfo :=
  ⟨0#u32, 4#usize, 5#usize, 8#usize, 33#u32, 1#u32⟩

def calleeSplit (l : LiftInput) : FnLift :=
  let none := BeamcCore.Lift.ssa.program.NONE
  { LiftFunction.initialState l calleeInfo (vec [none, none, none, 0#u32, 1#u32]) with
    lit_base := 0#u32, bstart := vec [4#usize, 6#usize], bend := vec [6#usize, 8#usize] }

def calleeLayout (l : LiftInput) : FnLift :=
  { calleeSplit l with lay := ⟨3#u32, 0#u32, 0#u32⟩ }

def calleeEffects (l : LiftInput) : FnLift :=
  { calleeLayout l with effs := vec [echoEffect, { echoEffect with terminator := true },
    echoEffect, { echoEffect with uses := vec [0#u32], terminator := true }] }

def calleeHandlers (l : LiftInput) : FnLift :=
  { calleeEffects l with entry_state := vec [some (vec []), some (vec [])] }

def calleeAnalyzed (l : LiftInput) : FnLift :=
  { calleeHandlers l with live := vec [0#u64, 1#u64] }

def calleeScheduled (l : LiftInput) : FnLift :=
  { calleeAnalyzed l with
    blocks := vec [echoRawEntry, ⟨1#u32, vec [], vec [], .Unreachable⟩, echoRawBefore]
    val_types := vec [.Term, .Term]
    ssa_of := vec [1#u32, 2#u32]
    param_regs := vec [vec [], vec [0#u32]]
    regs := vec [some 0#u32, none, none] }

def calleeAfterInfo (l : LiftInput) : FnLift :=
  { calleeScheduled l with
    blocks := vec [echoRawEntry, echoRawDead, echoRawBefore]
    val_types := vec [.Term, .Term, .Term]
    regs := vec [none, none, none] }

def returnCursor (plan : LiftPlan) (mc : ssa.program.ModCtx) : FnLift :=
  { calleeAfterInfo (calleeInput plan mc) with regs := vec [some 1#u32, none, none], cur := some 2#u32 }

def calleeEmitted (plan : LiftPlan) (mc : ssa.program.ModCtx) : FnLift :=
  { returnCursor plan mc with blocks := echoRawBlocks, cur := none }

end TailCall

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture
