import BeamcProofs.Sim.BeamToSsa.LiftTupleConstructionFixture
import BeamcProofs.Sim.BeamToSsa.LiftClosureTrace
import BeamcProofs.Sim.BeamToSsa.LiftSourceShadow

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TupleConstruction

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

theorem source_entry (table : ssa.atoms.AtomTable) : (decoded table).1.tables.exports 31 32 1 = .function 2 := by
  have sp : (LiftGuard.projectSource ClosureCall.linkage beamModule (ClosureCall.literals 0)).isSome = true := by with_unfolding_all rfl
  refine (LiftSourceShadow.exports_single (mod := 31) (f := 32) (a := 1) (m := beamModule) (mc := moduleContext)
    (source_projected table) (by with_unfolding_all rfl) (by with_unfolding_all rfl) (by with_unfolding_all rfl)
    (by with_unfolding_all rfl) (Option.some_get sp).symm (by with_unfolding_all decide)
    (by with_unfolding_all decide) (LiftSourceShadow.bifShadowed_false (link := ClosureCall.linkage) (m := 31) (f := 32) (a := 1) (sm := "m") (sf := "f")
      (by with_unfolding_all rfl) (by with_unfolding_all rfl) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide +kernel) (by decide +kernel))).trans ?_
  with_unfolding_all rfl

def sourceSelect : LiftGuard.SourceSelect :=
  ⟨.TupleArity, .reg 0, [(.lit (.int 2), 4), (.lit (.int 3), 9)], 15⟩

def sourceFailure : LiftGuard.SourceInstruction := .raise (.tagged atomCaseClause (.reg 0))

private def getElement (index dest : Nat) : LiftGuard.SourceInstruction :=
  .reference (.exec (.tupleGet index) [.reg 0] [dest])

private def sourceRows : Array LiftGuard.SourceInstruction :=
  let info := FullBeam.Instr.raise .error (.lit (.atom atomFunctionClause)) (.lit .nil)
  #[.reference (.jump 1), .reference info, .reference (.jump 3), .select sourceSelect,
    .reference (.jump 5), getElement 0 1, getElement 1 2,
    .reference (.exec .makeTuple [.reg 2, .reg 1] [0]), .reference (.ret (.reg 0)),
    .reference (.jump 10), getElement 0 1, getElement 1 2, getElement 2 3,
    .reference (.exec .makeTuple [.reg 3, .reg 1, .reg 2] [0]), .reference (.ret (.reg 0)),
    .reference (.jump 16), sourceFailure, .reference (.jump 18)]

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
    (decoded table).1.fetch ⟨31, 3⟩ = some (.select sourceSelect) ∧
    (decoded table).1.fetch ⟨31, 16⟩ = some sourceFailure :=
  ⟨source_fetch table 3, source_fetch table 16⟩

inductive Hit where
  | pair (first second : FullVal)
  | triple (first second third : FullVal)

def Hit.value : Hit → FullVal
  | .pair a b => .tuple [a, b]
  | .triple a b c => .tuple [a, b, c]

def Hit.answer : Hit → FullVal
  | .pair a b => .tuple [b, a]
  | .triple a b c => .tuple [c, a, b]

def Hit.fuel : Hit → Nat
  | .pair _ _ => 7
  | .triple _ _ _ => 8

/-- Every non-tuple, and every tuple of a different arity, takes the default. -/
def FallsThrough : FullVal → Prop
  | .tuple fields => fields.length ≠ 2 ∧ fields.length ≠ 3
  | _ => True

theorem select_default (value : FullVal) (pair triple fallback : α) (miss : FallsThrough value) :
    LiftSsaExt.selectDestination .TupleArity value [(.int 2, pair), (.int 3, triple)] fallback = fallback := by
  cases value <;> try rfl
  case tuple fields =>
    obtain ⟨notTwo, notThree⟩ : fields.length ≠ 2 ∧ fields.length ≠ 3 := miss
    have two : ((fields.length : Int) == 2) = false :=
      beq_eq_false_iff_ne.mpr fun same => notTwo (Int.ofNat.inj same)
    have three : ((fields.length : Int) == 3) = false :=
      beq_eq_false_iff_ne.mpr fun same => notThree (Int.ofNat.inj same)
    simp [LiftSsaExt.selectDestination, LiftSsaExt.selectMatches, List.find?, FullVal.exactEq, two, three]

def caseClause (value : FullVal) : Exception := ⟨.error, .tuple [.atom atomCaseClause, value], .nil⟩

abbrev Step := State Unit → TracedStep (State Unit)
def sourceStep (table : ssa.atoms.AtomTable) : Step :=
  LiftGuard.sourceStep ClosureCall.runtime (decoded table).1

def initial (entry : Nat) (value : FullVal) : State Unit :=
  State.initial ⟨31, entry⟩ ⟨⟨0, 0, 1, 0⟩, 10, #[], {}, ()⟩ [value]

def returned (value : FullVal) : Trace × Option (Final ⊕ State Unit) :=
  ([.evReturn value], some (.inl (.returned value)))

def rejected (value : FullVal) : Trace × Option (Final ⊕ State Unit) :=
  ([.evExit (caseClause value)], some (.inl (.exited (caseClause value))))

/-- Observe a live execution checkpoint and the inputs to its next instruction. -/
def At (step : Step) (fuel pc : Nat) (start : State Unit)
    (registers : List (Nat × FullVal)) : Prop :=
  ∃ state, TracedStep.run step fuel start = ([], some (.inr state)) ∧
    state.frame.point = ⟨31, pc⟩ ∧
    registers.map (fun (slot, _) => state.frame.regs slot) =
      registers.map (fun (_, value) => some value)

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

private def atSelect (value : FullVal) : State Unit := (initial 2 value).atPc 3

private theorem source_prefix (table : ssa.atoms.AtomTable) (value : FullVal) (fuel : Nat) :
    TracedStep.run (sourceStep table) (fuel + 1) (initial 2 value) =
      TracedStep.run (sourceStep table) fuel (atSelect value) := by
  conv_lhs => cbv
  conv_rhs => cbv

theorem source_normal (table : ssa.atoms.AtomTable) (hit : Hit) :
    TracedStep.run (sourceStep table) hit.fuel (initial 2 hit.value) = returned hit.answer := by
  cases hit
  all_goals conv_lhs => cbv
  all_goals with_unfolding_all rfl

theorem source_pair_fields (table : ssa.atoms.AtomTable) (a b : FullVal) :
    At (sourceStep table) 5 7 (initial 2 (.tuple [a, b])) [(1, a), (2, b)] := by
  let state := (initial 2 (.tuple [a, b])).atPc 7
  let regs := (state.frame.regs.write 1 a).write 2 b
  refine ⟨state.withRegs regs, ?_, rfl, rfl⟩
  conv_lhs => cbv
  with_unfolding_all rfl

theorem source_triple_fields (table : ssa.atoms.AtomTable) (a b c : FullVal) :
    At (sourceStep table) 6 13 (initial 2 (.tuple [a, b, c])) [(1, a), (2, b), (3, c)] := by
  let state := (initial 2 (.tuple [a, b, c])).atPc 13
  let regs := ((state.frame.regs.write 1 a).write 2 b).write 3 c
  refine ⟨state.withRegs regs, ?_, rfl, rfl⟩
  conv_lhs => cbv
  with_unfolding_all rfl

private theorem miss_at_select (table : ssa.atoms.AtomTable) (value : FullVal) (miss : FallsThrough value) :
    sourceStep table (atSelect value) = .next [] ((atSelect value).atPc 15) := by
  unfold sourceStep
  rw [LiftGuard.source_fetch_select ClosureCall.runtime (decoded table).1 _ (source_sites table).1]
  change jump ClosureCall.runtime (atSelect value)
    (LiftSsaExt.selectDestination .TupleArity value [(.int 2, 4), (.int 3, 9)] 15) = _
  rw [select_default value _ _ _ miss]
  rfl

private theorem miss_route (table : ssa.atoms.AtomTable) (value : FullVal) (miss : FallsThrough value) (fuel : Nat) :
    TracedStep.run (sourceStep table) (fuel + 2) (initial 2 value) =
      TracedStep.run (sourceStep table) fuel ((atSelect value).atPc 15) := by
  refine (source_prefix table value (fuel + 1)).trans ?_
  simp only [TracedStep.run, miss_at_select table value miss, List.nil_append]

theorem source_default (table : ssa.atoms.AtomTable) (value : FullVal) (miss : FallsThrough value) :
    At (sourceStep table) 2 15 (initial 2 value) [(0, value)] :=
  ⟨_, miss_route table value miss 0, rfl, rfl⟩

theorem source_rejects (table : ssa.atoms.AtomTable) (value : FullVal) (miss : FallsThrough value) :
    TracedStep.run (sourceStep table) 4 (initial 2 value) = rejected value := by
  rw [miss_route table value miss 2]
  conv_lhs => cbv
  with_unfolding_all rfl

end

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TupleConstruction
