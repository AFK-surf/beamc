import BeamcProofs.Sim.BeamToSsa.LiftTryClosureFixture
import BeamcProofs.Sim.BeamToSsa.LiftClosureTrace

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TryClosure

open Spec FullMachine BeamcCore.Lift

set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option cbv.maxSteps 600000

private theorem source_some (raises : Bool) (table : ssa.atoms.AtomTable) :
    (LiftSourceNames.projectModules ClosureCall.linkage (planFromAtoms raises table) ClosureCall.literals).isSome =
      true := by
  cases raises <;> with_unfolding_all rfl

def decoded (raises : Bool) (table : ssa.atoms.AtomTable) :
    LiftGuard.SourceProgram × LiftSourceNames.ModuleNames :=
  (LiftSourceNames.projectModules ClosureCall.linkage (planFromAtoms raises table) ClosureCall.literals).get
    (source_some raises table)

def source (raises : Bool) (table : ssa.atoms.AtomTable) : LiftGuard.SourceProgram :=
  LiftSourceNames.canonicalModules (decoded raises table).2 (decoded raises table).1

theorem source_projected (raises : Bool) (table : ssa.atoms.AtomTable) :
    LiftSourceNames.projectModules ClosureCall.linkage (planFromAtoms raises table) ClosureCall.literals =
      some (decoded raises table) :=
  (Option.some_get (source_some raises table)).symm

theorem source_linked (raises : Bool) (table : ssa.atoms.AtomTable) :
    (source raises table).tables.exports 31 32 2 = .function 2 ∧
    (decoded raises table).2 31 = [(0, 1)] := by
  cases raises <;> exact ⟨by with_unfolding_all rfl, by with_unfolding_all rfl⟩

private def sourceInstructions (raises : Bool) (lambda : Nat) : List LiftGuard.SourceInstruction :=
  let info := FullBeam.Instr.raise .error (.lit (.atom atomFunctionClause)) (.lit .nil)
  let ret := FullBeam.Instr.ret (.reg 0)
  [
    .reference (.jump 1), .reference info, .reference (.jump 3), .reference (.jump 4),
    .reference (.exec .move [.reg 1] [1024]),
    .reference (.tryEnter 1025 11),
    .reference (.exec (.makeFun (.local 31 lambda 0)) [.reg 0] [0]),
    .reference (.callFun (.reg 0) [] (.keep 0)),
    .reference (.tryEnd 1025), .reference (.jump 10), .reference ret,
    .reference (.jump 12), .reference (.tryCase 1025),
    .reference (.exec .makeTuple [.reg 1024, .reg 1] [0]), .reference (.jump 15), .reference ret,
    .reference (.jump 17), .reference info, .reference (.jump 19),
    if raises then .raise (.tagged 7 (.reg 0)) else .reference ret,
    .reference (.jump 21)]

def sourceRows (raises : Bool) : Array LiftGuard.SourceInstruction :=
  (sourceInstructions raises 1).toArray

private def codeAt31 : LiftGuard.SourceProgram → Array LiftGuard.SourceInstruction
  | .reference p => (p.code 31).map .reference
  | .extended _ code => code 31

private def rawRows (raises : Bool) : Array LiftGuard.SourceInstruction :=
  (sourceInstructions raises 0).toArray

private theorem raw_code (raises : Bool) (table : ssa.atoms.AtomTable) :
    codeAt31 (decoded raises table).1 = rawRows raises := by
  cases raises <;> with_unfolding_all rfl

private theorem raw_fetch (raises : Bool) (table : ssa.atoms.AtomTable) (pc : Nat) :
    (decoded raises table).1.fetch ⟨31, pc⟩ = (rawRows raises)[pc]? := by
  rw [← raw_code raises table]
  generalize (decoded raises table).1 = p
  cases p <;> simp [LiftGuard.SourceProgram.fetch, codeAt31]

private theorem canonical_code (raises : Bool) (table : ssa.atoms.AtomTable) :
    (rawRows raises).map (LiftSourceNames.canonicalInstruction (decoded raises table).2) =
      sourceRows raises := by
  have names := (source_linked raises table).2
  cases raises <;> simp only [rawRows, sourceRows, List.map_toArray, sourceInstructions, Bool.false_eq_true,
    ite_false, ite_true, List.map_cons, List.map_nil, LiftSourceNames.canonicalInstruction,
    LiftSourceNames.canonicalPrimitive, names, List.lookup_cons, Option.map_some, Option.getD_some]
  all_goals rfl

/-- Cache the projection at the module the two functions execute in. -/
theorem source_rows (raises : Bool) (table : ssa.atoms.AtomTable) (pc : Nat) :
    (source raises table).fetch ⟨31, pc⟩ = (sourceRows raises)[pc]? := by
  unfold source
  rw [LiftSourceNames.canonical_fetch, raw_fetch raises table pc, ← Array.getElem?_map, canonical_code raises table]

def sourceTables (raises : Bool) (table : ssa.atoms.AtomTable) : FullBeam.Program :=
  (source raises table).tables

theorem source_lambda (raises : Bool) (table : ssa.atoms.AtomTable) :
    (sourceTables raises table).funs 31 1 = some ⟨18, ⟨0, 1⟩⟩ := by
  cases raises <;> with_unfolding_all rfl

def initial (entry : Nat) (capture saved : Int) : State Unit :=
  State.initial ⟨31, entry⟩ ⟨⟨0, 0, 1, 0⟩, 10, #[], {}, ()⟩ [.int capture, .int saved]

def callTrace : Trace := ClosureCall.callTrace 1

def badmatch (capture : Int) : Exception := ⟨.error, .tuple [.atom 7, .int capture], .nil⟩

def answer (raises : Bool) (capture saved : Int) : FullVal :=
  if raises then .tuple [.int saved, (badmatch capture).reason] else .int capture

def result (raises : Bool) (capture saved : Int) : Trace × Option (Final ⊕ State Unit) :=
  (callTrace ++ [.evReturn (answer raises capture saved)], some (.inl (.returned (answer raises capture saved))))

abbrev Step := State Unit → TracedStep (State Unit)

/-- The closure runs in a fresh frame with its captured X0. Its only saved
continuation retains the protected caller's handler and saved Y0 value. -/
def Entered (step : Step) (fuel entry lambda resume slot : Nat) (handler : Handler) (capture saved : Int) : Prop :=
  ∃ callee, TracedStep.run step fuel (initial entry capture saved) = (callTrace, some (.inr callee)) ∧
    callee.frame.point = ⟨31, lambda⟩ ∧ callee.frame.regs 0 = some (.int capture) ∧
    callee.frame.handlers = [] ∧ callee.stack.length = 1 ∧
    (callee.stack.head?.map fun caller =>
      (caller.frame.point, caller.frame.regs slot, caller.frame.handlers)) =
      some (⟨31, resume⟩, some (.int saved), [handler])

/-- State of the restored caller before or after consuming its exception.
Both the call stack and the active handler list must be empty. -/
def AtCaller (step : Step) (fuel entry pc : Nat) (capture saved : Int)
    (caught : Option (Handler × Exception)) (slots : List (Nat × FullVal)) : Prop :=
  ∃ state, TracedStep.run step fuel (initial entry capture saved) = (callTrace, some (.inr state)) ∧
    state.frame.point = ⟨31, pc⟩ ∧ state.stack = [] ∧ state.frame.handlers = [] ∧ state.frame.caught = caught ∧
    slots.map (fun (slot, _) => state.frame.regs slot) = slots.map (fun (_, value) => some value)

def sourceHandler : Handler := ⟨1025, 11, .tryHandler⟩

def exceptionSlots (classSlot reasonSlot stackSlot : Nat) (capture : Int) : List (Nat × FullVal) :=
  [(classSlot, .atom (Beam.classAtom .error)), (reasonSlot, (badmatch capture).reason),
    (stackSlot, .rawStacktrace .error .nil)]

def sourceStep (raises : Bool) (table : ssa.atoms.AtomTable) : Step :=
  LiftGuard.sourceStep ClosureCall.runtime (source raises table)

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TryClosure
