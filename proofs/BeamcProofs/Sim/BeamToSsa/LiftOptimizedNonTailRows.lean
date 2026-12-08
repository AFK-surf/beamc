import BeamcProofs.Sim.BeamToSsa.LiftOptimizedNonTailData
import BeamcProofs.Sim.BeamToSsa.LiftEchoRows
import BeamcProofs.Sim.BeamToSsa.LiftFunction

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture

open Aeneas Aeneas.Std BeamcCore.Opt Result
open BeamcCore.Lift beamc_core BeamcCore.Lift.ssa.program
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open scoped BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.Evaluation

set_option cbv.maxSteps 1200000
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option pp.maxSteps 450

namespace NonTailSum

def input (prep : Prepared) : LiftInput :=
  ⟨alloc.vec.Vec.deref atomVector, extraAtoms, beamModule,
    { prep.context with label_func := labelFunctions, atom_map := atomMap },
    alloc.vec.Vec.deref (vec [])⟩

theorem checkedInput (prep : Prepared) :
    input prep = ⟨alloc.vec.Vec.deref prep.plan.ctx.atoms.names, prep.plan.ctx.extra, beamModule,
      prep.context, alloc.vec.Vec.deref prep.plan.literals⟩ := by
  have atomTable : prep.plan.ctx.atoms.names = atomVector :=
    (alloc.vec.Vec.eq_iff _ _).mpr prep.atomNames
  have context : { prep.context with label_func := labelFunctions, atom_map := atomMap } = prep.context := by
    rw [← prep.labelFuncs, ← prep.atomMapAt]
  have literals : prep.plan.literals = vec [] := (alloc.vec.Vec.eq_iff _ _).mpr prep.noLiterals
  unfold input
  rw [context, literals, atomTable, prep.extraAt]

def functionInfo (isCaller : Bool) : ssa.program.FuncInfo :=
  if isCaller then ⟨0#u32, 0#usize, 1#usize, 10#usize, 32#u32, 1#u32⟩
  else ⟨0#u32, 10#usize, 11#usize, 14#usize, 33#u32, 1#u32⟩

private def localLabels (isCaller : Bool) : alloc.vec.Vec U32 :=
  let none := ssa.program.NONE
  if isCaller then vec [none, 0#u32, 1#u32, none, none]
  else vec [none, none, none, 0#u32, 1#u32]

def split (isCaller : Bool) (l : LiftInput) : FnLift :=
  { LiftFunction.initialState l (functionInfo isCaller) (localLabels isCaller) with
    lit_base := 0#u32
    bstart := if isCaller then vec [0#usize, 2#usize] else vec [10#usize, 12#usize]
    bend := if isCaller then vec [2#usize, 10#usize] else vec [12#usize, 14#usize] }

def layout (isCaller : Bool) (l : LiftInput) : FnLift :=
  { split isCaller l with lay := ⟨3#u32, if isCaller then 1#u32 else 0#u32, 0#u32⟩ }

def effects (isCaller : Bool) (l : LiftInput) : FnLift :=
  let returned := { echoEffect with uses := vec [0#u32], terminator := true }
  let head := [echoEffect, { echoEffect with terminator := true }, echoEffect]
  let reset := { echoEffect with kill_y := true }
  let body := [reset, { echoEffect with uses := vec [0#u32], defs := vec [3#u32] },
    { echoEffect with defs := vec [0#u32] },
    { echoEffect with uses := vec [0#u32], defs := vec [0#u32], kill_x := true, raises := true },
    { echoEffect with uses := vec [3#u32, 0#u32], defs := vec [0#u32], raises := true }, reset]
  { layout isCaller l with effs := vec (head ++ (if isCaller then body else []) ++ [returned]) (by
      cases isCaller <;> scalar_tac) }

def handlers (isCaller : Bool) (l : LiftInput) : FnLift :=
  { effects isCaller l with entry_state := vec [some (vec []), some (vec [])] }

def analyzed (isCaller : Bool) (l : LiftInput) : FnLift :=
  { handlers isCaller l with live := vec [0#u64, 1#u64] }

def fn (isCaller : Bool) : ssa.SsaFunction := if isCaller then caller else callee

def original (isCaller : Bool) : ssa.SsaBlock :=
  if isCaller then { row with id := 2#u32 } else echoRawReturn

def rawRows (isCaller : Bool) : alloc.vec.Vec ssa.SsaBlock :=
  vec [echoRawEntry, echoRawDead, original isCaller]

def initialRegisters (isCaller : Bool) (val : Option U32) :
    alloc.vec.Vec (Option ssa.ValId) :=
  if isCaller then vec [val, none, none, none] else vec [val, none, none]

def scheduled (isCaller : Bool) (l : LiftInput) : FnLift :=
  { analyzed isCaller l with
    blocks := vec [echoRawEntry, ⟨1#u32, vec [], vec [], .Unreachable⟩, echoRawBefore]
    val_types := vec [.Term, .Term]
    ssa_of := vec [1#u32, 2#u32]
    param_regs := vec [vec [], vec [0#u32]]
    regs := initialRegisters isCaller (some 0#u32) }

def afterInfo (isCaller : Bool) (l : LiftInput) : FnLift :=
  { scheduled isCaller l with
    blocks := vec [echoRawEntry, echoRawDead, echoRawBefore]
    val_types := vec [.Term, .Term, .Term]
    regs := initialRegisters isCaller none }

def beforeBody (isCaller : Bool) (l : LiftInput) : FnLift :=
  { afterInfo isCaller l with regs := initialRegisters isCaller (some 1#u32), cur := some 2#u32 }

inductive CallerSite where
  | allocate | save | argument | call | combine | deallocate | returning

def CallerSite.index : CallerSite → Usize
  | .allocate => 3#usize
  | .save => 4#usize
  | .argument => 5#usize
  | .call => 6#usize
  | .combine => 7#usize
  | .deallocate => 8#usize
  | .returning => 9#usize

def CallerSite.prefixRow : CallerSite → ssa.SsaBlock
  | .allocate | .save | .argument => echoRawBefore
  | .call => { echoRawBefore with instrs := vec [.ConstSmall 3#u32 27#i64] }
  | .combine => { echoRawBefore with instrs := vec [.ConstSmall 3#u32 27#i64, callInstr] }
  | .deallocate | .returning => { echoRawBefore with instrs := row.instrs }

def CallerSite.cursor (site : CallerSite) (l : LiftInput) : FnLift :=
  let before := beforeBody true l
  match site with
  | .allocate | .save => before
  | .argument => { before with regs := vec [some 1#u32, none, none, some 1#u32] }
  | .call =>
    { before with
      blocks := vec [echoRawEntry, echoRawDead, site.prefixRow]
      val_types := vec [.Term, .Term, .Term, .Term]
      regs := vec [some 3#u32, none, none, some 1#u32] }
  | .combine =>
    { before with
      blocks := vec [echoRawEntry, echoRawDead, site.prefixRow]
      val_types := vec [.Term, .Term, .Term, .Term, .Term]
      regs := vec [some 4#u32, none, none, some 1#u32] }
  | .deallocate =>
    { before with
      blocks := vec [echoRawEntry, echoRawDead, site.prefixRow]
      val_types := caller.val_types
      regs := vec [some 5#u32, none, none, some 1#u32] }
  | .returning =>
    { before with
      blocks := vec [echoRawEntry, echoRawDead, site.prefixRow]
      val_types := caller.val_types
      regs := vec [some 5#u32, none, none, none] }

def calleeCursor (l : LiftInput) : FnLift := beforeBody false l

def emitted (isCaller : Bool) (l : LiftInput) : FnLift :=
  { (if isCaller then CallerSite.returning.cursor l else calleeCursor l) with
    blocks := rawRows isCaller
    cur := none }

end NonTailSum

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture
