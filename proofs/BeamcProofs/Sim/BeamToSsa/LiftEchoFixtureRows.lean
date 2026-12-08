import BeamcProofs.Sim.BeamToSsa.LiftEchoRows
import BeamcProofs.Sim.BeamToSsa.LiftFunction

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture

open Lean Meta
open Aeneas Aeneas.Std BeamcCore.Opt Result
open BeamcCore.Lift
open beamc_core
open BeamcCore.Lift.ssa.program

open scoped Evaluation
open Evaluation (replicateValTypes)

set_option cbv.maxSteps 1200000
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
set_option pp.maxSteps 450
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Opt.Extracted

def echoLiftInput (plan : LiftPlan) (mc : ssa.program.ModCtx) : LiftInput :=
  ⟨alloc.vec.Vec.deref plan.ctx.atoms.names, plan.ctx.extra, fixture, mc,
    alloc.vec.Vec.deref (vec [])⟩

def echoInfo : ssa.program.FuncInfo :=
  ⟨0#u32, 0#usize, 1#usize, 4#usize, 32#u32, 1#u32⟩

def echoLabels : alloc.vec.Vec U32 :=
  vec [BeamcCore.Lift.ssa.program.NONE, 0#u32, 1#u32]

def echoSplit (l : LiftInput) : FnLift :=
  { LiftFunction.initialState l echoInfo echoLabels with
    lit_base := 0#u32, bstart := vec [0#usize, 2#usize], bend := vec [2#usize, 4#usize] }

def echoLayoutState (l : LiftInput) : FnLift :=
  { echoSplit l with lay := ⟨3#u32, 0#u32, 0#u32⟩ }

def echoEffects (l : LiftInput) : FnLift :=
  { echoLayoutState l with effs := vec [echoEffect, { echoEffect with terminator := true },
    echoEffect, { echoEffect with uses := vec [0#u32], terminator := true }] }

def echoHandlers (l : LiftInput) : FnLift :=
  { echoEffects l with entry_state := vec [some (vec []), some (vec [])] }

def echoAnalyzed (l : LiftInput) : FnLift :=
  { echoHandlers l with live := vec [0#u64, 1#u64] }

def echoScheduled (l : LiftInput) : FnLift :=
  { echoAnalyzed l with
    blocks := vec [echoRawEntry, ⟨1#u32, vec [], vec [], .Unreachable⟩, echoRawBefore]
    val_types := vec [.Term, .Term]
    ssa_of := vec [1#u32, 2#u32]
    param_regs := vec [vec [], vec [0#u32]]
    regs := vec [some 0#u32, none, none] }

def echoAfterInfo (l : LiftInput) : FnLift :=
  { echoScheduled l with
    blocks := vec [echoRawEntry, echoRawDead, echoRawBefore]
    val_types := vec [.Term, .Term, .Term]
    regs := vec [none, none, none] }

def echoReturnCursor (l : LiftInput) : FnLift :=
  { echoAfterInfo l with regs := vec [some 1#u32, none, none], cur := some 2#u32 }

def echoEmitted (l : LiftInput) : FnLift :=
  { echoReturnCursor l with blocks := vec [echoRawEntry, echoRawDead, echoRawReturn], cur := none }

def echoRawBlocks : alloc.vec.Vec ssa.SsaBlock :=
  vec [echoRawEntry, echoRawDead, echoRawReturn]

theorem echoCompact :
    ssa.verify.compact_and_mark_loops_core echoRawBlocks = ok (.Ok echoFn.blocks) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

theorem echoEntrySuccessors :
    ssa.verify.block_succs echoRawEntry (alloc.vec.Vec.new U32) = ok (vec [2#u32]) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

theorem echoReturnSuccessors :
    ssa.verify.block_succs echoRawReturn (alloc.vec.Vec.new U32) = ok (vec []) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture
