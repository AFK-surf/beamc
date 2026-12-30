import BeamcProofs.Sim.BeamToSsa.LiftTailCallPlan
import BeamcProofs.Sim.BeamToSsa.LiftEchoRows
import BeamcProofs.Sim.BeamToSsa.LiftFunction

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TailCall

open Aeneas Aeneas.Std Result
open BeamcCore.Lift BeamcCore.Opt beamc_core BeamcCore.Lift.ssa.program
open ssa.lift (FnLift LiftInput)
open scoped LiftOptimizedEcho.Fixture.Evaluation

def inputFromAtoms (table : ssa.atoms.AtomTable) : LiftInput :=
  let p := planFromAtoms table
  ⟨p.ctx.atoms.names.deref, p.ctx.extra, beamModule, plannedContext, p.literals.deref⟩

def initialLabels : alloc.vec.Vec U32 := vec (List.replicate 5 ssa.program.NONE)

def blockLabels (isCaller : Bool) : alloc.vec.Vec U32 :=
  let none := ssa.program.NONE
  if isCaller then vec [none, 0#u32, 1#u32, none, none]
  else vec [none, none, none, 0#u32, 1#u32]

def splitState (isCaller : Bool) (l : LiftInput) : FnLift :=
  { LiftFunction.initialState l (functionInfo isCaller) (blockLabels isCaller) with
    lit_base := 0#u32
    bstart := if isCaller then vec [0#usize, 2#usize] else vec [4#usize, 6#usize]
    bend := if isCaller then vec [2#usize, 4#usize] else vec [6#usize, 8#usize] }

def layoutState (isCaller : Bool) (l : LiftInput) : FnLift :=
  { splitState isCaller l with lay := ⟨3#u32, 0#u32, 0#u32⟩ }

def effectState (isCaller : Bool) (l : LiftInput) : FnLift :=
  { layoutState isCaller l with effs := vec [echoEffect, { echoEffect with terminator := true },
    echoEffect, { echoEffect with uses := vec [0#u32], terminator := true }] }

def handlerState (isCaller : Bool) (l : LiftInput) : FnLift :=
  { effectState isCaller l with entry_state := vec [some (vec []), some (vec [])] }

def analyzedState (isCaller : Bool) (l : LiftInput) : FnLift :=
  { handlerState isCaller l with live := vec [0#u64, 1#u64] }

def rawRows (isCaller : Bool) : alloc.vec.Vec ssa.SsaBlock :=
  vec [echoRawEntry, echoRawDead,
    if isCaller then { echoRawBefore with term := .TailCallDirect 1#u32 (vec [1#u32]) }
    else echoRawReturn]

def emittedState (isCaller : Bool) (l : LiftInput) : FnLift :=
  { analyzedState isCaller l with
    blocks := rawRows isCaller
    val_types := vec [.Term, .Term, .Term]
    ssa_of := vec [1#u32, 2#u32]
    param_regs := vec [vec [], vec [0#u32]]
    regs := vec [some 1#u32, none, none] }

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TailCall
