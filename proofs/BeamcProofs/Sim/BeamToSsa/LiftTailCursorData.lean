import BeamcProofs.Sim.BeamToSsa.LiftEchoFixtureRows
import BeamcProofs.Sim.BeamToSsa.LiftTailLoopCompile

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

namespace TailCursor

inductive CallFixture where
  | transfer
  | loop

def CallFixture.beam : CallFixture → beam.BeamModule
  | .transfer => TailCall.beamModule
  | .loop => TailLoop.beamModule

def CallFixture.id : CallFixture → U32
  | .transfer => 1#u32
  | .loop => 0#u32

def CallFixture.fn : CallFixture → ssa.SsaFunction
  | .transfer => TailCall.caller
  | .loop => TailLoop.fn

def CallFixture.core : CallFixture → alloc.vec.Vec String → ssa.SsaProgram
  | .transfer => TailCall.core
  | .loop => TailLoop.core

def CallFixture.labelMap : CallFixture → alloc.vec.Vec U32
  | .transfer => vec [ssa.program.NONE, ssa.program.NONE, 0#u32, ssa.program.NONE, 1#u32]
  | .loop => TailLoop.labels

def bodyRow (f : CallFixture) : ssa.SsaBlock :=
  { echoRawBefore with term := .TailCallDirect f.id (vec [1#u32]) }

def rawRows (f : CallFixture) : alloc.vec.Vec ssa.SsaBlock :=
  vec [echoRawEntry, echoRawDead, bodyRow f]

def input (f : CallFixture) (plan : LiftPlan) (mc : ssa.program.ModCtx) : LiftInput :=
  ⟨alloc.vec.Vec.deref plan.ctx.atoms.names, plan.ctx.extra, f.beam,
    { mc with label_func := f.labelMap }, alloc.vec.Vec.deref (vec [])⟩

def blockLabels : CallFixture → alloc.vec.Vec U32
  | .transfer => vec [ssa.program.NONE, 0#u32, 1#u32, ssa.program.NONE, ssa.program.NONE]
  | .loop => echoLabels

def split (f : CallFixture) (l : LiftInput) : FnLift :=
  { echoSplit l with label_block := blockLabels f }

def layout (f : CallFixture) (l : LiftInput) : FnLift :=
  { echoLayoutState l with label_block := blockLabels f }

def effects (f : CallFixture) (l : LiftInput) : FnLift :=
  { echoEffects l with label_block := blockLabels f }

def handlers (f : CallFixture) (l : LiftInput) : FnLift :=
  { echoHandlers l with label_block := blockLabels f }

def analyzed (f : CallFixture) (plan : LiftPlan) (mc : ssa.program.ModCtx) : FnLift :=
  { echoAnalyzed (input f plan mc) with label_block := blockLabels f }

def scheduled (f : CallFixture) (plan : LiftPlan) (mc : ssa.program.ModCtx) : FnLift :=
  { echoScheduled (input f plan mc) with label_block := blockLabels f }

def afterInfo (f : CallFixture) (plan : LiftPlan) (mc : ssa.program.ModCtx) : FnLift :=
  { echoAfterInfo (input f plan mc) with label_block := blockLabels f }

def cursor (f : CallFixture) (plan : LiftPlan) (mc : ssa.program.ModCtx) : FnLift :=
  { afterInfo f plan mc with regs := vec [some 1#u32, none, none], cur := some 2#u32 }

def emitted (f : CallFixture) (plan : LiftPlan) (mc : ssa.program.ModCtx) : FnLift :=
  { cursor f plan mc with blocks := rawRows f, cur := none }

end TailCursor

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture
