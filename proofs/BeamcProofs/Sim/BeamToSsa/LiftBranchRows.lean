import BeamcProofs.Sim.BeamToSsa.LiftBranchPrepare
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

namespace Branch

def liftInput (plan : LiftPlan) (mc : ssa.program.ModCtx) : LiftInput :=
  ⟨alloc.vec.Vec.deref plan.ctx.atoms.names, plan.ctx.extra, beamModule, mc, alloc.vec.Vec.deref (vec [])⟩

def labels : alloc.vec.Vec U32 :=
  vec [BeamcCore.Lift.ssa.program.NONE, 0#u32, 1#u32, 3#u32, 2#u32]

def split (l : LiftInput) : FnLift :=
  { LiftFunction.initialState l info labels with
    lit_base := 0#u32
    bstart := vec [0#usize, 2#usize, 4#usize, 7#usize]
    bend := vec [2#usize, 4#usize, 7#usize, 10#usize] }

def layout (l : LiftInput) : FnLift :=
  { split l with lay := ⟨3#u32, 0#u32, 0#u32⟩ }

def selected : BeamcCore.Lift.ssa.lift.Eff :=
  { echoEffect with uses := vec [0#u32], edges := vec [4#u32, 3#u32], terminator := true }

def moved : BeamcCore.Lift.ssa.lift.Eff :=
  { echoEffect with defs := vec [0#u32] }

def returned : BeamcCore.Lift.ssa.lift.Eff :=
  { echoEffect with uses := vec [0#u32], terminator := true }

def effects (l : LiftInput) : FnLift :=
  { layout l with effs := vec [echoEffect, { echoEffect with terminator := true }, echoEffect,
    selected, echoEffect, moved, returned, echoEffect, moved, returned] }

def handlers (l : LiftInput) : FnLift :=
  { effects l with entry_state := vec [some (vec []), some (vec []), some (vec []), some (vec [])] }

def analyzed (l : LiftInput) : FnLift :=
  { handlers l with live := vec [0#u64, 1#u64, 0#u64, 0#u64] }

def blank (id : U32) (args : alloc.vec.Vec U32 := vec []) : ssa.SsaBlock :=
  ⟨id, args, vec [], .Unreachable⟩

def rawEntry : ssa.SsaBlock := entryRow 2#u32
def rawSwitch : ssa.SsaBlock := switchRow 2#u32 4#u32 3#u32
def rawDefault : ssa.SsaBlock := returnRow 3#u32 3#u32 9#i64
def rawHit : ssa.SsaBlock := returnRow 4#u32 4#u32 7#i64

def blocks : alloc.vec.Vec ssa.SsaBlock :=
  vec [rawEntry, echoRawDead, rawSwitch, rawDefault, rawHit]

def scheduled (l : LiftInput) : FnLift :=
  { analyzed l with
    blocks := vec [rawEntry, blank 1#u32, blank 2#u32 (vec [1#u32]), blank 3#u32, blank 4#u32]
    val_types := vec [.Term, .Term]
    ssa_of := vec [1#u32, 2#u32, 3#u32, 4#u32]
    param_regs := vec [vec [], vec [0#u32], vec [], vec []]
    regs := vec [some 0#u32, none, none] }

def afterInfo (l : LiftInput) : FnLift :=
  { scheduled l with
    blocks := vec [rawEntry, echoRawDead, blank 2#u32 (vec [1#u32]), blank 3#u32, blank 4#u32]
    val_types := vec [.Term, .Term, .Term]
    regs := vec [none, none, none] }

def beforeSelect (l : LiftInput) : FnLift :=
  { afterInfo l with regs := vec [some 1#u32, none, none], cur := some 2#u32 }

def afterSelect (l : LiftInput) : FnLift :=
  { beforeSelect l with
    blocks := vec [rawEntry, echoRawDead, rawSwitch, blank 3#u32, blank 4#u32],
    cur := none }

def beforeDefault (l : LiftInput) : FnLift :=
  { afterSelect l with regs := vec [none, none, none], cur := some 3#u32 }

def defaultReturn (l : LiftInput) : FnLift :=
  { beforeDefault l with
    blocks := vec [rawEntry, echoRawDead, rawSwitch, { rawDefault with term := .Unreachable }, blank 4#u32]
    regs := vec [some 3#u32, none, none]
    val_types := vec [.Term, .Term, .Term, .Term] }

def afterDefault (l : LiftInput) : FnLift :=
  { defaultReturn l with
    blocks := vec [rawEntry, echoRawDead, rawSwitch, rawDefault, blank 4#u32],
    cur := none }

def beforeHit (l : LiftInput) : FnLift :=
  { afterDefault l with regs := vec [none, none, none], cur := some 4#u32 }

def hitReturn (l : LiftInput) : FnLift :=
  { beforeHit l with
    blocks := vec [rawEntry, echoRawDead, rawSwitch, rawDefault, { rawHit with term := .Unreachable }]
    regs := vec [some 4#u32, none, none]
    val_types := vec [.Term, .Term, .Term, .Term, .Term] }

def emitted (l : LiftInput) : FnLift :=
  { hitReturn l with blocks, cur := none }

/-- Live cursors for the source instructions with emitted SSA rows. -/
inductive Site where
  | branch | defaultMove | defaultRet | hitMove | hitRet

def Site.index : Site → Usize
  | .branch => 3#usize
  | .defaultMove => 5#usize
  | .defaultRet => 6#usize
  | .hitMove => 8#usize
  | .hitRet => 9#usize

def Site.block : Site → Usize
  | .branch => 1#usize
  | .defaultMove | .defaultRet => 2#usize
  | .hitMove | .hitRet => 3#usize

def Site.current : Site → U32
  | .branch => 2#u32
  | .defaultMove | .defaultRet => 3#u32
  | .hitMove | .hitRet => 4#u32

def Site.dense : Site → U32
  | .branch => 1#u32
  | .defaultMove | .defaultRet => 2#u32
  | .hitMove | .hitRet => 3#u32

def Site.targetPc : Site → Nat
  | .branch => 2
  | .defaultMove => 3
  | .defaultRet => 4
  | .hitMove => 5
  | .hitRet => 6

def Site.offset : Site → Nat
  | .defaultRet | .hitRet => 1
  | _ => 0

def Site.frameState (plan : LiftPlan) (mc : ssa.program.ModCtx) (site : Site) : FnLift :=
  let l := liftInput plan mc
  match site with
  | .branch => beforeSelect l
  | .defaultMove => beforeDefault l
  | .defaultRet => defaultReturn l
  | .hitMove => beforeHit l
  | .hitRet => hitReturn l

def Site.original : Site → ssa.SsaBlock
  | .branch => rawSwitch
  | .defaultMove | .defaultRet => rawDefault
  | .hitMove | .hitRet => rawHit

def Site.prefixRow : Site → ssa.SsaBlock
  | .branch => blank 2#u32 (vec [1#u32])
  | .defaultMove => blank 3#u32
  | .defaultRet => { rawDefault with term := .Unreachable }
  | .hitMove => blank 4#u32
  | .hitRet => { rawHit with term := .Unreachable }

def Site.finalRow : Site → ssa.SsaBlock
  | .branch => switchRow 1#u32 3#u32 2#u32
  | .defaultMove | .defaultRet => returnRow 2#u32 3#u32 9#i64
  | .hitMove | .hitRet => returnRow 3#u32 4#u32 7#i64

end Branch

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture
