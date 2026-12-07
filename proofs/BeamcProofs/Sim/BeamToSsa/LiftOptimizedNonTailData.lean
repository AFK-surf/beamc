import BeamcProofs.Sim.BeamToSsa.LiftFixtureData

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture

open Aeneas Aeneas.Std BeamcCore.Opt Result
open BeamcCore.Lift beamc_core BeamcCore.Lift.ssa.program
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open scoped BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.Evaluation

set_option cbv.maxSteps 1200000
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192
set_option pp.maxSteps 450

namespace NonTailSum

private def label (n : U64) : beam.BeamInstr := ⟨1#u16, vec [.Unsigned n]⟩
private def funcInfo (fn : U32) : beam.BeamInstr :=
  ⟨2#u16, vec [.Atom 0#u32, .Atom fn, .Unsigned 1#u64]⟩
def allocate : beam.BeamInstr := ⟨12#u16, vec [.Unsigned 1#u64, .Unsigned 1#u64]⟩
def save : beam.BeamInstr := ⟨64#u16, vec [.XReg 0#u32, .YReg 0#u32]⟩
def changeArg : beam.BeamInstr := ⟨64#u16, vec [.LiteralInt 27#i64, .XReg 0#u32]⟩
def call : beam.BeamInstr := ⟨4#u16, vec [.Unsigned 1#u64, .Label 4#u32]⟩
def combine : beam.BeamInstr :=
  ⟨125#u16, vec [.Label 0#u32, .Unsigned 1#u64, .Unsigned 0#u64, .YReg 0#u32, .XReg 0#u32, .XReg 0#u32]⟩

def deallocate : beam.BeamInstr := ⟨18#u16, vec [.Unsigned 1#u64]⟩
private def ret : beam.BeamInstr := ⟨19#u16, vec []⟩
def beamModule : beam.BeamModule :=
  { fixture with
    atoms := vec ["m", "f", "g", "load_nif", "erlang", "+"]
    imports := vec [⟨4#u32, 5#u32, 2#u32⟩]
    code := vec [label 1#u64, funcInfo 1#u32, label 2#u64, allocate, save, changeArg, call,
      combine, deallocate, ret, label 3#u64, funcInfo 2#u32, label 4#u64, ret, ⟨3#u16, vec []⟩]
    max_opcode := 125#u32
    label_count := 5#u32
    function_count := 2#u32 }
def beamProgram : BeamcCore.Lift.beam.BeamProgram := ⟨vec [beamModule]⟩
def callInstr : ssa.SsaInstr := .CallDirect (vec [4#u32]) 1#u32 (vec [3#u32]) none
def row : ssa.SsaBlock := ⟨1#u32, vec [1#u32], vec [.ConstSmall 3#u32 27#i64, callInstr, .Add 5#u32 1#u32 4#u32 none],
  .Return (vec [5#u32])⟩
def caller : ssa.SsaFunction :=
  { echoFn with
    blocks := vec [echoFn.blocks.val[0], row],
    val_types := vec [.Term, .Term, .Term, .Term, .Term, .Term] }

def callee : ssa.SsaFunction := TailCall.callee

def functions : alloc.vec.Vec ssa.SsaFunction := vec [caller, callee]

def pools : alloc.vec.Vec (alloc.vec.Vec ssa.LitNode) := TailCall.pools

def core (atoms : alloc.vec.Vec String) : ssa.SsaProgram :=
  { echoCore atoms with functions }

def labelFunctions : alloc.vec.Vec U32 :=
  vec [ssa.program.NONE, ssa.program.NONE, 0#u32, ssa.program.NONE, 1#u32]

def atoms : List String := TailCall.atoms ++ ["+"]

def atomVector : alloc.vec.Vec String := vec atoms (by
  change 36 ≤ Usize.max
  scalar_tac)

def atomMap : alloc.vec.Vec U32 := vec [31#u32, 32#u32, 33#u32, 34#u32, 25#u32, 35#u32]

def extraAtoms : Array U32 7#usize :=
  Array.make 7#usize [25#u32, 26#u32, 27#u32, 28#u32, 4#u32, 29#u32, 30#u32]

structure Prepared where
  plan : LiftPlan
  context : ssa.program.ModCtx
  ready : lift_prepare beamProgram = ok (.Ok plan)
  moduleAt : plan.prog.modules.val = [beamModule]
  contextAt : plan.ctx.mods.val = [context]
  moduleName : context.mod_atom.val = 31
  labelFuncs : context.label_func = labelFunctions
  atomNames : plan.ctx.atoms.names.val = atoms
  atomMapAt : context.atom_map = atomMap
  extraAt : plan.ctx.extra = extraAtoms
  noLiterals : plan.literals.val = []

end NonTailSum

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture
