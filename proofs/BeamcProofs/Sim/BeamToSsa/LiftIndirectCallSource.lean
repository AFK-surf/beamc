import BeamcProofs.Sim.BeamToSsa.LiftIndirectCallFixture
import BeamcProofs.Sim.BeamToSsa.LiftClosureTrace

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.IndirectCall

open Spec FullMachine BeamcCore.Lift

set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option cbv.maxSteps 600000

private theorem source_some (table : ssa.atoms.AtomTable) :
    (LiftSourceNames.projectModules ClosureCall.linkage (planFromAtoms table) ClosureCall.literals).isSome = true := by
  with_unfolding_all rfl

def decoded (table : ssa.atoms.AtomTable) : LiftGuard.SourceProgram × LiftSourceNames.ModuleNames :=
  (LiftSourceNames.projectModules ClosureCall.linkage (planFromAtoms table) ClosureCall.literals).get (source_some table)

/-- Normalize the source closure's FunT index to the compiled function ID. -/
def source (table : ssa.atoms.AtomTable) : LiftGuard.SourceProgram :=
  LiftSourceNames.canonicalModules (decoded table).2 (decoded table).1

theorem source_projected (table : ssa.atoms.AtomTable) :
    LiftSourceNames.projectModules ClosureCall.linkage (planFromAtoms table) ClosureCall.literals =
      some (decoded table) :=
  (Option.some_get (source_some table)).symm

theorem source_entries (table : ssa.atoms.AtomTable) :
    (source table).tables.exports 31 32 2 = .function 2 ∧ (decoded table).2 31 = [(0, 1)] := by
  constructor <;> with_unfolding_all rfl

def sourceGuard : LiftGuard.SourceInstruction := .guard ⟨.nil, .reg 1, 6⟩
def sourceMake : LiftGuard.SourceInstruction := .reference (.exec (.makeFun (.local 31 1 0)) [.reg 0] [0])
def sourceCall : LiftGuard.SourceInstruction := .reference (.callFun (.reg 0) [] (.keep 0))

private def sourceRows : Array LiftGuard.SourceInstruction :=
  let ret := LiftGuard.SourceInstruction.reference (.ret (.reg 0))
  let jump := fun pc => LiftGuard.SourceInstruction.reference (.jump pc)
  let info := LiftGuard.SourceInstruction.reference (.raise .error (.lit (.atom atomFunctionClause)) (.lit .nil))
  #[jump 1, info, jump 3, sourceGuard, sourceMake, jump 8,
    jump 7, .reference (.exec .move [.reg 1] [0]), jump 9, sourceCall,
    .reference (.exec .makeTuple [.reg 0, .lit (.int 7)] [0]), ret, jump 13, info, jump 15, ret, jump 17]

private def sourceCode : LiftGuard.SourceProgram → Array LiftGuard.SourceInstruction
  | .reference old => (old.code 31).map .reference
  | .extended _ code => code 31

private theorem projected_rows (table : ssa.atoms.AtomTable) : sourceCode (source table) = sourceRows := by
  with_unfolding_all rfl

private theorem source_fetch (table : ssa.atoms.AtomTable) (pc : Nat) :
    (source table).fetch ⟨31, pc⟩ = sourceRows[pc]? := by
  rw [← projected_rows]
  generalize source table = p
  cases p <;> simp [sourceCode, LiftGuard.SourceProgram.fetch]

theorem source_sites (table : ssa.atoms.AtomTable) :
    (source table).fetch ⟨31, 3⟩ = some sourceGuard ∧
    (source table).fetch ⟨31, 4⟩ = some sourceMake ∧
    (source table).fetch ⟨31, 9⟩ = some sourceCall :=
  ⟨source_fetch table 3, source_fetch table 4, source_fetch table 9⟩

abbrev Step := State Unit → TracedStep (State Unit)
abbrev Run := Trace × Option (Final ⊕ State Unit)

def initial (pc : Nat) (capture candidate : FullVal) : State Unit :=
  State.initial ⟨31, pc⟩ ⟨⟨0, 0, 1, 0⟩, 10, #[], {}, ()⟩ [capture, candidate]

def suppliedFun : FullVal := .fn (.exported 31 32 2) []

def callTrace : Trace := [.evFunCall (.local 31 1 0) []]

def returned (capture : FullVal) : Run :=
  let result := FullVal.tuple [capture, .int 7]
  (callTrace ++ [.evReturn result], some (.inl (.returned result)))

def badFun (value : Int) : Exception := ⟨.error, .tuple [.atom atomBadfun, .int value], .nil⟩
def badArity : Exception := ⟨.error, .tuple [.atom atomBadarity, .tuple [suppliedFun, .nil]], .nil⟩

def rejected (trace : Trace) (exc : Exception) : Run :=
  (trace ++ [.evExit exc], some (.inl (.exited exc)))

/-- Observe entry into the lambda, its exact captured argument and the
caller's one saved return point and result slot. -/
def entryView (run : Run) : Trace × Option (Point × Option FullVal × List (Point × Nat)) :=
  (run.1, match run.2 with
  | some (.inr callee) => some (callee.frame.point, callee.frame.regs 0,
      callee.stack.map fun frame => (frame.frame.point, frame.dst))
  | _ => none)

def sourceStep (table : ssa.atoms.AtomTable) : Step :=
  LiftGuard.sourceStep ClosureCall.runtime (source table)

private def sourceTables (table : ssa.atoms.AtomTable) : FullBeam.Program := (source table).tables

section
attribute [local cbv_opaque] sourceStep sourceTables

@[local cbv_eval] private theorem source_lambda (table : ssa.atoms.AtomTable) :
    (sourceTables table).funs 31 1 = some ⟨14, ⟨0, 1⟩⟩ := by
  with_unfolding_all rfl

@[local cbv_eval] private theorem step_at_module (table : ssa.atoms.AtomTable)
    (pc : Nat) (regs : RegFile) (handlers : List Handler) (caught : Option (Handler × Exception))
    (stack : List Continuation) (process : Process Unit) :
    sourceStep table ⟨⟨⟨31, pc⟩, regs, handlers, caught⟩, stack, process⟩ =
    LiftGuard.sourceStep ClosureCall.runtime (.extended (sourceTables table) (fun _ => sourceRows))
      ⟨⟨⟨31, pc⟩, regs, handlers, caught⟩, stack, process⟩ := by
  obtain ⟨tables, code, h⟩ : ∃ tables code, source table = .extended tables code := ⟨_, _, rfl⟩
  have rows := source_fetch table pc
  rw [h] at rows
  change (code 31)[pc]? = sourceRows[pc]? at rows
  rw [sourceStep, sourceTables, h]
  simp only [LiftGuard.SourceProgram.tables, LiftGuard.sourceStep, State.currentModule, rows]

theorem source_enters (table : ssa.atoms.AtomTable) (capture : FullVal) :
    entryView (TracedStep.run (sourceStep table) 6 (initial 2 capture .nil)) =
      (callTrace, some (⟨31, 14⟩, some capture, [(⟨31, 10⟩, 0)])) := by
  conv_lhs => cbv
  with_unfolding_all rfl

theorem source_returns (table : ssa.atoms.AtomTable) (capture : FullVal) :
    TracedStep.run (sourceStep table) 10 (initial 2 capture .nil) = returned capture := by
  conv_lhs => cbv
  with_unfolding_all rfl

theorem source_badfun (table : ssa.atoms.AtomTable) (capture : FullVal) (value : Int) :
    TracedStep.run (sourceStep table) 6 (initial 2 capture (.int value)) = rejected [] (badFun value) := by
  conv_lhs => cbv
  with_unfolding_all rfl

theorem source_badarity (table : ssa.atoms.AtomTable) (capture : FullVal) :
    TracedStep.run (sourceStep table) 6 (initial 2 capture suppliedFun) =
      rejected [.evFunCall (.exported 31 32 2) []] badArity := by
  conv_lhs => cbv
  with_unfolding_all rfl

end

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.IndirectCall
