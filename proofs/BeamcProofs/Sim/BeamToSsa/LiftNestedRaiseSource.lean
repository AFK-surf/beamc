import BeamcProofs.Sim.BeamToSsa.LiftNestedRaiseFixture
import BeamcProofs.Sim.BeamToSsa.LiftClosureTrace

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.NestedRaise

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

theorem source_entry (table : ssa.atoms.AtomTable) : (decoded table).1.tables.exports 31 32 3 = .function 2 := by
  with_unfolding_all rfl

def outerHandler : Handler := ⟨1024, 18, .tryHandler⟩
def innerHandler : Handler := ⟨1025, 11, .tryHandler⟩

def sourceRaise : FullBeam.Instr := .exec .rawRaise [.reg 0, .reg 1, .reg 2] [0]
def sourceBuild : FullBeam.Instr := .exec .buildStacktrace [.reg 0] [0]
def sourceRethrow : FullBeam.Instr := .exec .reRaise [.reg 1026, .reg 1025] []

private def sourceRows : Array LiftGuard.SourceInstruction :=
  let info := FullBeam.Instr.raise .error (.lit (.atom atomFunctionClause)) (.lit .nil)
  let ret := FullBeam.Instr.ret (.reg 0)
  #[.reference (.jump 1), .reference info, .reference (.jump 3), .reference (.jump 4),
    .reference (.tryEnter 1024 18), .reference (.tryEnter 1025 11), .reference sourceRaise,
    .reference (.tryEnd 1025), .reference (.tryEnd 1024), .reference (.jump 10), .reference ret,
    .reference (.jump 12), .reference (.tryCase 1025), .reference (.exec .move [.reg 1] [1025]),
    .reference (.exec .move [.reg 2] [1026]), .reference (.exec .move [.reg 2] [0]),
    .reference sourceBuild, .reference sourceRethrow, .reference (.jump 19), .reference (.tryCase 1024),
    .reference (.exec .makeTuple [.reg 0, .reg 1, .reg 2] [0]), .reference (.jump 22), .reference ret,
    .reference (.jump 24)]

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
    (decoded table).1.fetch ⟨31, 6⟩ = some (.reference sourceRaise) ∧
    (decoded table).1.fetch ⟨31, 12⟩ = some (.reference (.tryCase 1025)) ∧
    (decoded table).1.fetch ⟨31, 16⟩ = some (.reference sourceBuild) ∧
    (decoded table).1.fetch ⟨31, 17⟩ = some (.reference sourceRethrow) ∧
    (decoded table).1.fetch ⟨31, 19⟩ = some (.reference (.tryCase 1024)) :=
  ⟨source_fetch table 6, source_fetch table 12, source_fetch table 16, source_fetch table 17,
    source_fetch table 19⟩

structure Payload where
  cls : ExcClass
  reason : FullVal
  firstFrame : FullVal
  secondFrame : FullVal

def Payload.classValue (payload : Payload) : FullVal := .atom (Beam.classAtom payload.cls)

def Payload.trace (payload : Payload) : FullVal := .cons payload.firstFrame (.cons payload.secondFrame .nil)

def Payload.raw (payload : Payload) : FullVal := .rawStacktrace payload.cls payload.trace

def Payload.exception (payload : Payload) : Exception := ⟨payload.cls, payload.reason, payload.trace⟩

def Payload.answer (payload : Payload) : FullVal := .tuple [payload.classValue, payload.reason, payload.raw]

abbrev Step := State Unit → TracedStep (State Unit)

def sourceStep (table : ssa.atoms.AtomTable) : Step := LiftGuard.sourceStep ClosureCall.runtime (decoded table).1

def initial (entry : Nat) (payload : Payload) : State Unit :=
  State.initial ⟨31, entry⟩ ⟨⟨0, 0, 1, 0⟩, 10, #[], {}, ()⟩ [payload.classValue, payload.reason, payload.trace]

def returned (value : FullVal) : Trace × Option (Final ⊕ State Unit) :=
  ([.evReturn value], some (.inl (.returned value)))

/-- The handler state and selected registers at a linked-machine checkpoint. -/
def At (step : Step) (fuel entry : Nat) (payload : Payload) (pc : Nat)
    (handlers : List Handler) (caught : Option (Handler × Exception))
    (slots : List (Nat × Option FullVal)) : Prop :=
  ∃ s, TracedStep.run step fuel (initial entry payload) = ([], some (.inr s)) ∧
    s.frame.point = ⟨31, pc⟩ ∧ s.frame.handlers = handlers ∧ s.frame.caught = caught ∧
    slots.map (fun row => s.frame.regs row.1) = slots.map Prod.snd

private def sourceTables (table : ssa.atoms.AtomTable) : FullBeam.Program := (decoded table).1.tables

section
attribute [local cbv_opaque] sourceStep sourceTables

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

private def beforeRaise (payload : Payload) : State Unit :=
  let s := (initial 2 payload).atPc 6
  { s with frame := { s.frame with handlers := [innerHandler, outerHandler] } }

private theorem install_prefix (table : ssa.atoms.AtomTable) (payload : Payload) (fuel : Nat) :
    TracedStep.run (sourceStep table) (fuel + 4) (initial 2 payload) =
      TracedStep.run (sourceStep table) fuel (beforeRaise payload) := by
  conv_lhs => cbv
  conv_rhs => cbv

private def innerPending (payload : Payload) : State Unit :=
  let s := (initial 2 payload).atPc 11
  { s with frame := { s.frame with handlers := [outerHandler], caught := some (innerHandler, payload.exception) } }

private theorem raise_prefix (table : ssa.atoms.AtomTable) (payload : Payload) (fuel : Nat) :
    TracedStep.run (sourceStep table) (fuel + 5) (initial 2 payload) =
      TracedStep.run (sourceStep table) fuel (innerPending payload) := by
  refine (install_prefix table payload (fuel + 1)).trans ?_
  obtain ⟨cls, reason, first, second⟩ := payload
  cases cls
  all_goals conv_lhs => cbv
  all_goals conv_rhs => cbv

private def innerLanding (payload : Payload) : State Unit :=
  let s := (innerPending payload).atPc 13
  let regs := ((s.frame.regs.write 0 payload.classValue).write 1 payload.reason).write 2 payload.raw
  { s with frame := { s.frame with regs := regs, caught := none } }

private theorem inner_prefix (table : ssa.atoms.AtomTable) (payload : Payload) (fuel : Nat) :
    TracedStep.run (sourceStep table) (fuel + 7) (initial 2 payload) =
      TracedStep.run (sourceStep table) fuel (innerLanding payload) := by
  refine (raise_prefix table payload (fuel + 2)).trans ?_
  conv_lhs => cbv
  conv_rhs => cbv

private def built (payload : Payload) : State Unit :=
  let s := (innerLanding payload).atPc 17
  let regs := (((s.frame.regs.write 1025 payload.reason).write 1026 payload.raw).write 0 payload.raw).write 0 payload.trace
  s.withRegs regs

private theorem build_prefix (table : ssa.atoms.AtomTable) (payload : Payload) (fuel : Nat) :
    TracedStep.run (sourceStep table) (fuel + 11) (initial 2 payload) =
      TracedStep.run (sourceStep table) fuel (built payload) := by
  refine (inner_prefix table payload (fuel + 4)).trans ?_
  conv_lhs => cbv
  conv_rhs => cbv

private def outerPending (payload : Payload) : State Unit :=
  let s := (built payload).atPc 18
  { s with frame := { s.frame with handlers := [], caught := some (outerHandler, payload.exception) } }

private theorem rethrow_prefix (table : ssa.atoms.AtomTable) (payload : Payload) (fuel : Nat) :
    TracedStep.run (sourceStep table) (fuel + 12) (initial 2 payload) =
      TracedStep.run (sourceStep table) fuel (outerPending payload) := by
  refine (build_prefix table payload (fuel + 1)).trans ?_
  conv_lhs => cbv
  conv_rhs => cbv

private def outerLanding (payload : Payload) : State Unit :=
  let s := (outerPending payload).atPc 20
  let regs := ((s.frame.regs.write 0 payload.classValue).write 1 payload.reason).write 2 payload.raw
  { s with frame := { s.frame with regs := regs, caught := none } }

private theorem outer_prefix (table : ssa.atoms.AtomTable) (payload : Payload) (fuel : Nat) :
    TracedStep.run (sourceStep table) (fuel + 14) (initial 2 payload) =
      TracedStep.run (sourceStep table) fuel (outerLanding payload) := by
  refine (rethrow_prefix table payload (fuel + 2)).trans ?_
  conv_lhs => cbv
  conv_rhs => cbv

theorem source_trace (table : ssa.atoms.AtomTable) (payload : Payload) :
    At (sourceStep table) 5 2 payload 11 [outerHandler] (some (innerHandler, payload.exception)) [] ∧
    At (sourceStep table) 7 2 payload 13 [outerHandler] none
      [(0, some payload.classValue), (1, some payload.reason), (2, some payload.raw)] ∧
    At (sourceStep table) 11 2 payload 17 [outerHandler] none
      [(0, some payload.trace), (1025, some payload.reason), (1026, some payload.raw)] ∧
    At (sourceStep table) 12 2 payload 18 [] (some (outerHandler, payload.exception)) [] ∧
    At (sourceStep table) 14 2 payload 20 [] none
      [(0, some payload.classValue), (1, some payload.reason), (2, some payload.raw)] ∧
    TracedStep.run (sourceStep table) 17 (initial 2 payload) = returned payload.answer := by
  refine ⟨⟨_, raise_prefix table payload 0, rfl, rfl, rfl, rfl⟩,
    ⟨_, inner_prefix table payload 0, rfl, rfl, rfl, rfl⟩,
    ⟨_, build_prefix table payload 0, rfl, rfl, rfl, rfl⟩,
    ⟨_, rethrow_prefix table payload 0, rfl, rfl, rfl, rfl⟩,
    ⟨_, outer_prefix table payload 0, rfl, rfl, rfl, rfl⟩,
    (outer_prefix table payload 3).trans ?_⟩
  conv_lhs => cbv
  with_unfolding_all rfl

end

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.NestedRaise
