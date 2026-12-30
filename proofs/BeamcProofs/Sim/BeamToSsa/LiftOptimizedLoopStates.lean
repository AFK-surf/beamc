import BeamcProofs.Sim.BeamToSsa.LiftOptimizedLoopPrepare
import BeamcProofs.Sim.BeamToSsa.LiftEchoRows
import BeamcProofs.Sim.BeamToSsa.LiftMixed

/-! The compiler states of the loop example's production lift. -/

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture

open Lean Meta
open Aeneas Aeneas.Std BeamcCore.Opt Result
open BeamcCore.Lift
open beamc_core
open BeamcCore.Lift.ssa.program
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open scoped Evaluation

set_option cbv.maxSteps 1200000
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

namespace Loop

def liftInput (plan : LiftPlan) (mc : ssa.program.ModCtx) : LiftInput :=
  ⟨alloc.vec.Vec.deref plan.ctx.atoms.names, plan.ctx.extra, beamModule, mc, alloc.vec.Vec.deref (vec [])⟩

def labels : alloc.vec.Vec U32 :=
  vec [BeamcCore.Lift.ssa.program.NONE, 0#u32, 1#u32, 2#u32, 3#u32]

def split (l : LiftInput) : FnLift :=
  { LiftFunction.initialState l info labels with
    lit_base := 0#u32
    bstart := vec [0#usize, 2#usize, 4#usize, 5#usize]
    bend := vec [2#usize, 4#usize, 5#usize, 7#usize] }

def layout (l : LiftInput) : FnLift := { split l with lay := ⟨3#u32, 0#u32, 0#u32⟩ }

def jumped : BeamcCore.Lift.ssa.lift.Eff := { echoEffect with edges := vec [3#u32], terminator := true }

def effects (l : LiftInput) : FnLift :=
  { layout l with effs := vec [echoEffect, { echoEffect with terminator := true }, echoEffect, jumped,
    echoEffect, echoEffect, jumped] }

def handlers (l : LiftInput) : FnLift :=
  { effects l with entry_state := vec [some (vec []), some (vec []), some (vec []), some (vec [])] }

def analyzed (l : LiftInput) : FnLift := { handlers l with live := vec [0#u64, 0#u64, 0#u64, 0#u64] }

def blank (id : U32) : ssa.SsaBlock := ⟨id, vec [], vec [], .Unreachable⟩
def jumpRow (id target : U32) : ssa.SsaBlock := ⟨id, vec [], vec [], .Jump target (vec [])⟩
def rawEntry : ssa.SsaBlock := ⟨0#u32, vec [0#u32], vec [.RedsCheck 1#u32], .Jump 2#u32 (vec [])⟩
def rawDead : ssa.SsaBlock := ⟨1#u32, vec [], vec [.ConstAtom 1#u32 8#u32], .Raise 2#u64 1#u32⟩

def blocks : alloc.vec.Vec ssa.SsaBlock :=
  vec [rawEntry, rawDead, jumpRow 2#u32 3#u32, jumpRow 3#u32 4#u32, jumpRow 4#u32 3#u32]

def scheduled (l : LiftInput) : FnLift :=
  { analyzed l with
    blocks := vec [rawEntry, blank 1#u32, blank 2#u32, blank 3#u32, blank 4#u32]
    val_types := vec [.Term]
    ssa_of := vec [1#u32, 2#u32, 3#u32, 4#u32]
    param_regs := vec [vec [], vec [], vec [], vec []]
    regs := vec [some 0#u32, none, none] }

def afterInfo (l : LiftInput) : FnLift :=
  { scheduled l with
    blocks := vec [rawEntry, rawDead, blank 2#u32, blank 3#u32, blank 4#u32]
    val_types := vec [.Term, .Term]
    regs := vec [none, none, none] }

def beforeJump (l : LiftInput) : FnLift := { afterInfo l with cur := some 2#u32 }

def afterJump (l : LiftInput) : FnLift :=
  { beforeJump l with blocks := vec [rawEntry, rawDead, jumpRow 2#u32 3#u32, blank 3#u32, blank 4#u32], cur := none }

def beforeFall (l : LiftInput) : FnLift := { afterJump l with cur := some 3#u32 }

def afterFall (l : LiftInput) : FnLift :=
  { beforeFall l with
    blocks := vec [rawEntry, rawDead, jumpRow 2#u32 3#u32, jumpRow 3#u32 4#u32, blank 4#u32], cur := none }

def beforeBack (l : LiftInput) : FnLift := { afterFall l with cur := some 4#u32 }

def emitted (l : LiftInput) : FnLift := { beforeBack l with blocks, cur := none }


end Loop

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture
