import BeamcProofs.Sim.BeamToSsa.LiftExceptionClassesFixture
import BeamcProofs.Sim.BeamToSsa.LiftClosureTrace

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.ExceptionClasses

open Spec FullMachine BeamcCore.Opt BeamcCore.Lift

set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option cbv.maxSteps 600000

private theorem source_some (table : ssa.atoms.AtomTable) :
    (LiftSourceNames.projectModules ClosureCall.linkage (planFromAtoms table) ClosureCall.literals).isSome = true := by
  with_unfolding_all rfl

def decoded (table : ssa.atoms.AtomTable) : LiftGuard.SourceProgram × LiftSourceNames.ModuleNames :=
  (LiftSourceNames.projectModules ClosureCall.linkage (planFromAtoms table) ClosureCall.literals).get
    (source_some table)

theorem source_projected (table : ssa.atoms.AtomTable) :
    LiftSourceNames.projectModules ClosureCall.linkage (planFromAtoms table) ClosureCall.literals = some (decoded table) :=
  (Option.some_get (source_some table)).symm

theorem source_entry (table : ssa.atoms.AtomTable) : (decoded table).1.tables.exports 31 32 4 = .function 2 := by
  with_unfolding_all rfl

def handler : Handler := ⟨1024, 11, .tryHandler⟩

def sourceRaise : FullBeam.Instr := .exec .rawRaise [.reg 0, .reg 1, .reg 2] [0]
def sourceGuard : FullBeam.Instr := .exec .requireExact [.reg 0, .reg 1025] [] (some 20)
def sourceBuild : FullBeam.Instr := .exec .buildStacktrace [.reg 0] [0]
def sourceRethrow : FullBeam.Instr := .exec .reRaise [.reg 2, .reg 1] []

private def sourceRows : Array LiftGuard.SourceInstruction :=
  let info := FullBeam.Instr.raise .error (.lit (.atom atomFunctionClause)) (.lit .nil)
  let ret := FullBeam.Instr.ret (.reg 0)
  #[.reference (.jump 1), .reference info, .reference (.jump 3), .reference (.jump 4),
    .reference (.exec .move [.reg 3] [1025]), .reference (.tryEnter 1024 11),
    .reference sourceRaise, .reference (.tryEnd 1024), .reference (.exec .move [.reg 1] [0]),
    .reference (.jump 10), .reference ret,
    .reference (.jump 12), .reference (.tryCase 1024), .reference sourceGuard,
    .reference (.exec .makeTuple [.reg 0, .reg 1, .reg 2] [1025]),
    .reference (.exec .move [.reg 2] [0]), .reference sourceBuild,
    .reference (.exec .makeTuple [.reg 1025, .reg 0] [0]), .reference (.jump 19), .reference ret,
    .reference (.jump 21), .reference sourceRethrow, .reference (.jump 23)]

private def sourceCode : LiftGuard.SourceProgram → Array LiftGuard.SourceInstruction
  | .reference p => (p.code 31).map .reference
  | .extended _ code => code 31

private theorem projected_rows (table : ssa.atoms.AtomTable) : sourceCode (decoded table).1 = sourceRows := by
  with_unfolding_all rfl

private theorem source_fetch (table : ssa.atoms.AtomTable) (pc : Nat) :
    (decoded table).1.fetch ⟨31, pc⟩ = sourceRows[pc]? := by
  rw [← projected_rows table]
  generalize (decoded table).1 = p
  cases p <;> simp [LiftGuard.SourceProgram.fetch, sourceCode]

theorem source_sites (table : ssa.atoms.AtomTable) :
    (decoded table).1.fetch ⟨31, 5⟩ = some (.reference (.tryEnter 1024 11)) ∧
    (decoded table).1.fetch ⟨31, 6⟩ = some (.reference sourceRaise) ∧
    (decoded table).1.fetch ⟨31, 7⟩ = some (.reference (.tryEnd 1024)) ∧
    (decoded table).1.fetch ⟨31, 12⟩ = some (.reference (.tryCase 1024)) ∧
    (decoded table).1.fetch ⟨31, 13⟩ = some (.reference sourceGuard) ∧
    (decoded table).1.fetch ⟨31, 16⟩ = some (.reference sourceBuild) ∧
    (decoded table).1.fetch ⟨31, 21⟩ = some (.reference sourceRethrow) :=
  ⟨source_fetch table 5, source_fetch table 6, source_fetch table 7, source_fetch table 12,
    source_fetch table 13, source_fetch table 16, source_fetch table 21⟩

structure Payload where
  cls : ExcClass
  reason : FullVal
  traceInput : FullVal

def Payload.classValue (payload : Payload) : FullVal := .atom (Beam.classAtom payload.cls)
def Payload.trace (payload : Payload) : FullVal := (unpackStacktrace payload.traceInput).2
def Payload.raw (payload : Payload) : FullVal := .rawStacktrace payload.cls payload.trace
def Payload.exception (payload : Payload) : Exception := ⟨payload.cls, payload.reason, payload.trace⟩

def Payload.answer (payload : Payload) : FullVal :=
  .tuple [.tuple [payload.classValue, payload.reason, payload.raw], payload.trace]

abbrev Step := State Unit → TracedStep (State Unit)

def sourceStep (table : ssa.atoms.AtomTable) : Step := LiftGuard.sourceStep ClosureCall.runtime (decoded table).1

def start (entry : Nat) (classValue reason traceInput wanted : FullVal) : State Unit :=
  State.initial ⟨31, entry⟩ ⟨⟨0, 0, 1, 0⟩, 10, #[], {}, ()⟩ [classValue, reason, traceInput, wanted]

def initial (entry : Nat) (payload : Payload) (wanted : FullVal) : State Unit :=
  start entry payload.classValue payload.reason payload.traceInput wanted

/-- The non-raising path uses the well-known non-class atom `ok`. -/
def normalInput : FullVal := .atom 2

def returned (value : FullVal) : Trace × Option (Final ⊕ State Unit) :=
  ([.evReturn value], some (.inl (.returned value)))

def exited (exception : Exception) : Trace × Option (Final ⊕ State Unit) :=
  ([.evExit exception], some (.inl (.exited exception)))

/-- Observe the installed handler, pending exception and live registers at a checkpoint. -/
def At (step : Step) (fuel pc : Nat) (initial : State Unit)
    (handlers : List Handler) (caught : Option (Handler × Exception))
    (slots : List (Nat × FullVal)) : Prop :=
  ∃ state, TracedStep.run step fuel initial = ([], some (.inr state)) ∧
    state.frame.point = ⟨31, pc⟩ ∧ state.frame.handlers = handlers ∧ state.frame.caught = caught ∧
    slots.map (fun (reg, _) => state.frame.regs reg) = slots.map (fun (_, value) => some value)

theorem unpack_caught (cls : ExcClass) (trace : FullVal) :
    unpackStacktrace (.rawStacktrace cls trace) = (cls, trace) := rfl

private def sourceTables (table : ssa.atoms.AtomTable) : FullBeam.Program := (decoded table).1.tables

section
attribute [local cbv_opaque] sourceStep sourceTables FullVal.exactEq unpackStacktrace
attribute [local cbv_eval] unpack_caught

@[local cbv_eval] private theorem step_at_module (table : ssa.atoms.AtomTable)
    (pc : Nat) (regs : RegFile) (handlers : List Handler) (caught : Option (Handler × Exception))
    (stack : List Continuation) (process : Process Unit) :
    sourceStep table ⟨⟨⟨31, pc⟩, regs, handlers, caught⟩, stack, process⟩ =
    LiftGuard.sourceStep ClosureCall.runtime (.extended (sourceTables table) (fun _ => sourceRows))
      ⟨⟨⟨31, pc⟩, regs, handlers, caught⟩, stack, process⟩ := by
  obtain ⟨tables, code, h⟩ : ∃ tables code, (decoded table).1 = .extended tables code := ⟨_, _, rfl⟩
  have rows := source_fetch table pc
  rw [h] at rows
  change (code 31)[pc]? = sourceRows[pc]? at rows
  rw [sourceStep, sourceTables, h]
  simp only [LiftGuard.SourceProgram.tables, LiftGuard.sourceStep, State.currentModule, rows]

private def atGuard (payload : Payload) (wanted : FullVal) : State Unit :=
  let state := (initial 2 payload wanted).atPc 13
  let regs := (((state.frame.regs.write 1025 wanted).write 0 payload.classValue).write 1 payload.reason).write 2 payload.raw
  state.withRegs regs

private theorem caught_prefix (table : ssa.atoms.AtomTable) (payload : Payload) (wanted : FullVal) (fuel : Nat) :
    TracedStep.run (sourceStep table) (fuel + 7) (initial 2 payload wanted) =
      TracedStep.run (sourceStep table) fuel (atGuard payload wanted) := by
  obtain ⟨cls, reason, trace⟩ := payload
  cases cls
  all_goals conv_lhs => cbv
  all_goals conv_rhs => cbv

theorem source_caught (table : ssa.atoms.AtomTable) (payload : Payload) (wanted : FullVal) :
    At (sourceStep table) 7 13 (initial 2 payload wanted) [] none
      [(0, payload.classValue), (1, payload.reason), (2, payload.raw), (1025, wanted)] :=
  ⟨atGuard payload wanted, caught_prefix table payload wanted 0, rfl, rfl, rfl, rfl⟩

theorem source_matched (table : ssa.atoms.AtomTable) (payload : Payload) (wanted : FullVal)
    (matching : payload.classValue.exactEq wanted = true) :
    TracedStep.run (sourceStep table) 14 (initial 2 payload wanted) = returned payload.answer := by
  rw [caught_prefix table payload wanted 7]
  conv_lhs => cbv
  conv at matching => lhs; cbv
  simp only [matching, ite_true]
  conv_lhs => cbv
  with_unfolding_all rfl

theorem source_unmatched (table : ssa.atoms.AtomTable) (payload : Payload) (wanted : FullVal)
    (mismatch : payload.classValue.exactEq wanted = false) :
    TracedStep.run (sourceStep table) 10 (initial 2 payload wanted) = exited payload.exception := by
  rw [caught_prefix table payload wanted 3]
  conv_lhs => cbv
  conv at mismatch => lhs; cbv
  simp only [mismatch, Bool.false_eq_true, ite_false]
  conv_lhs => cbv
  with_unfolding_all rfl

private def normalAfterTry (reason trace wanted : FullVal) : State Unit :=
  let state := (start 2 normalInput reason trace wanted).atPc 8
  state.withRegs ((state.frame.regs.write 1025 wanted).write 0 (.atom atomBadarg))

private theorem normal_prefix (table : ssa.atoms.AtomTable) (reason trace wanted : FullVal) (fuel : Nat) :
    TracedStep.run (sourceStep table) (fuel + 6) (start 2 normalInput reason trace wanted) =
      TracedStep.run (sourceStep table) fuel (normalAfterTry reason trace wanted) := by
  conv_lhs => cbv
  conv_rhs => cbv

theorem source_normal (table : ssa.atoms.AtomTable) (reason trace wanted : FullVal) :
    At (sourceStep table) 6 8 (start 2 normalInput reason trace wanted) [] none
      [(0, .atom atomBadarg), (1, reason)] ∧
    TracedStep.run (sourceStep table) 9 (start 2 normalInput reason trace wanted) = returned reason := by
  refine ⟨⟨normalAfterTry reason trace wanted, normal_prefix table reason trace wanted 0, rfl, rfl, rfl, rfl⟩, ?_⟩
  rw [normal_prefix table reason trace wanted 3]
  conv_lhs => cbv
  with_unfolding_all rfl

end

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.ExceptionClasses
