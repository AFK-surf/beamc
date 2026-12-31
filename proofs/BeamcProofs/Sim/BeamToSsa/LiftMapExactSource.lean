import BeamcProofs.Sim.BeamToSsa.LiftMapExactFixture
import BeamcProofs.Sim.BeamToSsa.LiftClosureTrace
import BeamcProofs.Sim.BeamToSsa.LiftSourceShadow

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.MapExact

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

theorem source_entry (table : ssa.atoms.AtomTable) : (decoded table).1.tables.exports 31 32 2 = .function 2 := by
  have sp : (LiftGuard.projectSource ClosureCall.linkage beamModule (ClosureCall.literals 0)).isSome = true := by with_unfolding_all rfl
  refine (LiftSourceShadow.exports_single (mod := 31) (f := 32) (a := 2) (m := beamModule) (mc := moduleContext)
    (source_projected table) (by with_unfolding_all rfl) (by with_unfolding_all rfl) (by with_unfolding_all rfl)
    (by with_unfolding_all rfl) (Option.some_get sp).symm (by with_unfolding_all decide)
    (by with_unfolding_all decide) (LiftSourceShadow.bifShadowed_false (link := ClosureCall.linkage) (m := 31) (f := 32) (a := 2) (sm := "m") (sf := "f")
      (by with_unfolding_all rfl) (by with_unfolding_all rfl) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide +kernel) (by decide +kernel))).trans ?_
  with_unfolding_all rfl

def sourceHandler : Handler := ⟨1024, 9, .tryHandler⟩

def sourcePut : FullBeam.Instr := .exec .putMapExact [.reg 0, .lit (.int 10), .reg 1] [0]

private def sourceRows : Array LiftGuard.SourceInstruction :=
  let info := FullBeam.Instr.raise .error (.lit (.atom atomFunctionClause)) (.lit .nil)
  let ret := FullBeam.Instr.ret (.reg 0)
  #[.reference (.jump 1), .reference info, .reference (.jump 3), .reference (.jump 4),
    .reference (.tryEnter 1024 9), .reference sourcePut, .reference (.tryEnd 1024),
    .reference (.jump 8), .reference ret, .reference (.jump 10), .reference (.tryCase 1024),
    .reference (.exec .makeTuple [.reg 0, .reg 1] [0]), .reference (.jump 13), .reference ret,
    .reference (.jump 15)]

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
    (decoded table).1.fetch ⟨31, 4⟩ = some (.reference (.tryEnter 1024 9)) ∧
    (decoded table).1.fetch ⟨31, 5⟩ = some (.reference sourcePut) ∧
    (decoded table).1.fetch ⟨31, 6⟩ = some (.reference (.tryEnd 1024)) ∧
    (decoded table).1.fetch ⟨31, 10⟩ = some (.reference (.tryCase 1024)) :=
  ⟨source_fetch table 4, source_fetch table 5, source_fetch table 6, source_fetch table 10⟩

def original (old other : FullVal) : FullVal := .map [(.int 10, old), (.int 20, other)]

inductive Failure where
  | missing (retained : FullVal)
  | badMap (value : Int)

def Failure.value : Failure → FullVal
  | .missing retained => .map [(.int 20, retained)]
  | .badMap value => .int value

def Failure.exception : Failure → Exception
  | .missing _ => ⟨.error, .tuple [.atom 15, .int 10], .nil⟩
  | .badMap value => ⟨.error, .tuple [.atom 14, .int value], .nil⟩

def Failure.answer (failure : Failure) : FullVal := .tuple [.atom 3, failure.exception.reason]

abbrev Step := State Unit → TracedStep (State Unit)

def sourceStep (table : ssa.atoms.AtomTable) : Step := LiftGuard.sourceStep ClosureCall.runtime (decoded table).1

def initial (entry : Nat) (value replacement : FullVal) : State Unit :=
  State.initial ⟨31, entry⟩ ⟨⟨0, 0, 1, 0⟩, 10, #[], {}, ()⟩ [value, replacement]

def returned (value : FullVal) : Trace × Option (Final ⊕ State Unit) :=
  ([.evReturn value], some (.inl (.returned value)))

/-- The local handler, pending exception and selected registers at a linked-machine checkpoint. -/
def At (step : Step) (fuel entry : Nat) (value replacement : FullVal) (pc : Nat)
    (handlers : List Handler) (caught : Option (Handler × Exception))
    (slots : List (Nat × Option FullVal)) : Prop :=
  ∃ s, TracedStep.run step fuel (initial entry value replacement) = ([], some (.inr s)) ∧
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

private def beforePut (value replacement : FullVal) : State Unit :=
  let s := (initial 2 value replacement).atPc 5
  { s with frame := { s.frame with handlers := [sourceHandler] } }

private theorem put_prefix (table : ssa.atoms.AtomTable) (value replacement : FullVal) (fuel : Nat) :
    TracedStep.run (sourceStep table) (fuel + 3) (initial 2 value replacement) =
      TracedStep.run (sourceStep table) fuel (beforePut value replacement) := by
  conv_lhs => cbv
  conv_rhs => cbv

private def updated (old replacement other : FullVal) : State Unit :=
  let s := (beforePut (original old other) replacement).atPc 6
  s.withRegs (s.frame.regs.write 0 (original replacement other))

private theorem update_prefix (table : ssa.atoms.AtomTable) (old replacement other : FullVal) (fuel : Nat) :
    TracedStep.run (sourceStep table) (fuel + 4) (initial 2 (original old other) replacement) =
      TracedStep.run (sourceStep table) fuel (updated old replacement other) := by
  refine (put_prefix table _ replacement (fuel + 1)).trans ?_
  conv_lhs => cbv
  conv_rhs => cbv

private def afterEnd (old replacement other : FullVal) : State Unit :=
  let s := (updated old replacement other).atPc 7
  { s with frame := { s.frame with handlers := [] } }

theorem source_normal (table : ssa.atoms.AtomTable) (old replacement other : FullVal) :
    At (sourceStep table) 4 2 (original old other) replacement 6 [sourceHandler] none
      [(0, some (original replacement other))] ∧
    At (sourceStep table) 5 2 (original old other) replacement 7 [] none
      [(0, some (original replacement other))] ∧
    TracedStep.run (sourceStep table) 7 (initial 2 (original old other) replacement) =
      returned (original replacement other) := by
  refine ⟨⟨_, update_prefix table old replacement other 0, rfl, rfl, rfl, rfl⟩,
    ⟨afterEnd old replacement other, (update_prefix table old replacement other 1).trans ?_, rfl, rfl, rfl, rfl⟩,
    (update_prefix table old replacement other 3).trans ?_⟩
  all_goals conv_lhs => cbv
  all_goals with_unfolding_all rfl

private def pending (failure : Failure) (replacement : FullVal) : State Unit :=
  let s := (initial 2 failure.value replacement).atPc 9
  { s with frame := { s.frame with caught := some (sourceHandler, failure.exception) } }

private theorem failure_prefix (table : ssa.atoms.AtomTable) (failure : Failure)
    (replacement : FullVal) (fuel : Nat) :
    TracedStep.run (sourceStep table) (fuel + 4) (initial 2 failure.value replacement) =
      TracedStep.run (sourceStep table) fuel (pending failure replacement) := by
  refine (put_prefix table _ replacement (fuel + 1)).trans ?_
  cases failure
  all_goals conv_lhs => cbv
  all_goals conv_rhs => cbv

private def landed (failure : Failure) (replacement : FullVal) : State Unit :=
  let s := (pending failure replacement).atPc 11
  let regs := ((s.frame.regs.write 0 (.atom 3)).write 1 failure.exception.reason).write 2 (.rawStacktrace .error .nil)
  { s with frame := { s.frame with regs := regs, caught := none } }

theorem source_caught (table : ssa.atoms.AtomTable) (failure : Failure) (replacement : FullVal) :
    At (sourceStep table) 4 2 failure.value replacement 9 [] (some (sourceHandler, failure.exception))
      [(0, some failure.value), (1, some replacement)] ∧
    At (sourceStep table) 6 2 failure.value replacement 11 [] none
      [(0, some (.atom 3)), (1, some failure.exception.reason), (2, some (.rawStacktrace .error .nil))] ∧
    TracedStep.run (sourceStep table) 9 (initial 2 failure.value replacement) = returned failure.answer := by
  refine ⟨⟨_, failure_prefix table failure replacement 0, rfl, rfl, rfl, rfl⟩,
    ⟨landed failure replacement, (failure_prefix table failure replacement 2).trans ?_, rfl, rfl, rfl, rfl⟩, ?_⟩
  · cases failure
    all_goals conv_lhs => cbv
    all_goals with_unfolding_all rfl
  · refine (failure_prefix table failure replacement 5).trans ?_
    cases failure
    all_goals conv_lhs => cbv
    all_goals with_unfolding_all rfl

end

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.MapExact
