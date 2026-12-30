import BeamcProofs.Sim.BeamToSsa.LiftCatchArityFixture
import BeamcProofs.Sim.BeamToSsa.LiftClosureTrace
import BeamcProofs.Sim.BeamToSsa.LiftSourceShadow

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.CatchArity

open Spec FullMachine BeamcCore.Opt BeamcCore.Lift

set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option cbv.maxSteps 600000

/-- The runtime interns `EXIT` when constructing a catch value. The tag
gets the first fresh atom ID after the program's linked names. -/
def runtimeNames : List String := ClosureCall.atoms.val ++ ["EXIT"]

def runtime : Runtime Unit :=
  { ClosureCall.runtime with exceptionExitAtom := ClosureCall.atoms.val.length }

def linkage : Frontend.Linkage := ⟨runtimeNames, ClosureCall.linkage.builtin, fun _ => none, fun _ => 0⟩

theorem exit_name : runtimeNames[runtime.exceptionExitAtom]? = some "EXIT" := by
  with_unfolding_all rfl

private theorem source_some (table : ssa.atoms.AtomTable) :
    (LiftSourceNames.projectModules linkage (planFromAtoms table) ClosureCall.literals).isSome = true := by
  with_unfolding_all rfl

def decoded (table : ssa.atoms.AtomTable) : LiftGuard.SourceProgram × LiftSourceNames.ModuleNames :=
  (LiftSourceNames.projectModules linkage (planFromAtoms table) ClosureCall.literals).get
    (source_some table)

theorem source_projected (table : ssa.atoms.AtomTable) :
    LiftSourceNames.projectModules linkage (planFromAtoms table) ClosureCall.literals = some (decoded table) :=
  (Option.some_get (source_some table)).symm

theorem source_entry (table : ssa.atoms.AtomTable) : (decoded table).1.tables.exports 31 32 1 = .function 2 := by
  have sp : (LiftGuard.projectSource linkage beamModule (ClosureCall.literals 0)).isSome = true := by with_unfolding_all rfl
  refine (LiftSourceShadow.exports_single (mod := 31) (f := 32) (a := 1) (m := beamModule) (mc := moduleContext)
    (source_projected table) (by with_unfolding_all rfl) (by with_unfolding_all rfl) (by with_unfolding_all rfl)
    (by with_unfolding_all rfl) (Option.some_get sp).symm (by with_unfolding_all decide)
    (by with_unfolding_all decide) (LiftSourceShadow.bifShadowed_false (link := linkage) (m := 31) (f := 32) (a := 1) (sm := "m") (sf := "f")
      (by with_unfolding_all rfl) (by with_unfolding_all rfl) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide +kernel) (by decide +kernel))).trans ?_
  with_unfolding_all rfl

def sourceHandler : Handler := ⟨1024, 14, .catchHandler⟩

def sourceSelect : LiftGuard.SourceSelect :=
  ⟨.TupleArity, .reg 0, [(.lit (.int 2), 6), (.lit (.int 3), 9)], 12⟩

private def sourceRows : Array LiftGuard.SourceInstruction :=
  let info := FullBeam.Instr.raise .error (.lit (.atom atomFunctionClause)) (.lit .nil)
  #[.reference (.jump 1), .reference info, .reference (.jump 3), .reference (.jump 4),
    .reference (.catchEnter 1024 14), .select sourceSelect,
    .reference (.jump 7), .reference (.exec .move [.lit (.int 22)] [0]), .reference (.jump 14),
    .reference (.jump 10), .reference (.exec .move [.lit (.int 33)] [0]), .reference (.jump 14),
    .reference (.jump 13), .raise (.tagged 7 (.reg 0)),
    .reference (.jump 15), .reference (.catchEnd 1024), .reference (.jump 17),
    .reference (.ret (.reg 0)), .reference (.jump 19)]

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
    (decoded table).1.fetch ⟨31, 4⟩ = some (.reference (.catchEnter 1024 14)) ∧
    (decoded table).1.fetch ⟨31, 5⟩ = some (.select sourceSelect) ∧
    (decoded table).1.fetch ⟨31, 13⟩ = some (.raise (.tagged 7 (.reg 0))) ∧
    (decoded table).1.fetch ⟨31, 15⟩ = some (.reference (.catchEnd 1024)) :=
  ⟨source_fetch table 4, source_fetch table 5, source_fetch table 13, source_fetch table 15⟩

inductive Hit where
  | pair (first second : FullVal)
  | triple (first second third : FullVal)

def Hit.value : Hit → FullVal
  | .pair a b => .tuple [a, b]
  | .triple a b c => .tuple [a, b, c]

def Hit.answer : Hit → FullVal
  | .pair _ _ => .int 22
  | .triple _ _ _ => .int 33

def Hit.sourcePc : Hit → Nat
  | .pair _ _ => 6
  | .triple _ _ _ => 9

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

def rejected (value : FullVal) : Exception := ⟨.error, .tuple [.atom 7, value], .nil⟩

def caughtValue (value : FullVal) : FullVal := .tuple [.atom 35, .tuple [(rejected value).reason, .nil]]

abbrev Step := State Unit → TracedStep (State Unit)
def sourceStep (table : ssa.atoms.AtomTable) : Step := LiftGuard.sourceStep runtime (decoded table).1

def initial (entry : Nat) (value : FullVal) : State Unit :=
  State.initial ⟨31, entry⟩ ⟨⟨0, 0, 1, 0⟩, 10, #[], {}, ()⟩ [value]

def returned (value : FullVal) : Trace × Option (Final ⊕ State Unit) :=
  ([.evReturn value], some (.inl (.returned value)))

/-- One observation of the actual run, including the complete local handler
state and the register used by the following instruction. -/
def At (step : Step) (fuel entry : Nat) (input : FullVal) (pc : Nat)
    (handlers : List Handler) (caught : Option (Handler × Exception)) (slot : Nat) (value : FullVal) : Prop :=
  ∃ s, TracedStep.run step fuel (initial entry input) = ([], some (.inr s)) ∧
    s.frame.point = ⟨31, pc⟩ ∧ s.frame.handlers = handlers ∧ s.frame.caught = caught ∧
    s.stack = [] ∧ s.frame.regs slot = some value

private def sourceTables (table : ssa.atoms.AtomTable) : FullBeam.Program := (decoded table).1.tables

section
attribute [local cbv_opaque] sourceStep sourceTables

@[local cbv_eval] private theorem step_at_module (table : ssa.atoms.AtomTable)
    (pc : Nat) (regs : RegFile) (handlers : List Handler) (caught : Option (Handler × Exception))
    (stack : List Continuation) (process : Process Unit) :
    sourceStep table ⟨⟨⟨31, pc⟩, regs, handlers, caught⟩, stack, process⟩ =
    LiftGuard.sourceStep runtime (.extended (sourceTables table) (fun _ => sourceRows))
      ⟨⟨⟨31, pc⟩, regs, handlers, caught⟩, stack, process⟩ := by
  obtain ⟨tables, code, h⟩ : ∃ tables code, (decoded table).1 = .extended tables code := ⟨_, _, rfl⟩
  have rows := source_fetch table pc
  rw [h] at rows
  change (code 31)[pc]? = sourceRows[pc]? at rows
  rw [sourceStep, sourceTables, h]
  simp only [LiftGuard.SourceProgram.tables, LiftGuard.sourceStep, State.currentModule, rows]

private def atSelect (value : FullVal) : State Unit :=
  let s := (initial 2 value).atPc 5
  { s with frame := { s.frame with handlers := [sourceHandler] } }

private theorem source_prefix (table : ssa.atoms.AtomTable) (value : FullVal) (fuel : Nat) :
    TracedStep.run (sourceStep table) (fuel + 3) (initial 2 value) =
      TracedStep.run (sourceStep table) fuel (atSelect value) := by
  conv_lhs => cbv
  conv_rhs => cbv

theorem source_installs (table : ssa.atoms.AtomTable) (value : FullVal) :
    At (sourceStep table) 3 2 value 5 [sourceHandler] none 0 value :=
  ⟨atSelect value, source_prefix table value 0, rfl, rfl, rfl, rfl, rfl⟩

private theorem hit_route (table : ssa.atoms.AtomTable) (hit : Hit) (fuel : Nat) :
    TracedStep.run (sourceStep table) (fuel + 4) (initial 2 hit.value) =
      TracedStep.run (sourceStep table) fuel ((atSelect hit.value).atPc hit.sourcePc) := by
  refine (source_prefix table hit.value (fuel + 1)).trans ?_
  cases hit
  all_goals conv_lhs => cbv
  all_goals conv_rhs => cbv

theorem source_hits (table : ssa.atoms.AtomTable) (hit : Hit) :
    At (sourceStep table) 4 2 hit.value hit.sourcePc [sourceHandler] none 0 hit.value :=
  ⟨_, hit_route table hit 0, rfl, rfl, rfl, rfl, rfl⟩

private def normalLanding (hit : Hit) : State Unit :=
  let s := (atSelect hit.value).atPc 15
  s.withRegs (s.frame.regs.write 0 hit.answer)

private theorem hit_prefix (table : ssa.atoms.AtomTable) (hit : Hit) (fuel : Nat) :
    TracedStep.run (sourceStep table) (fuel + 8) (initial 2 hit.value) =
      TracedStep.run (sourceStep table) fuel (normalLanding hit) := by
  refine (hit_route table hit (fuel + 4)).trans ?_
  cases hit
  all_goals conv_lhs => cbv
  all_goals conv_rhs => cbv

private def afterCatchEnd (hit : Hit) : State Unit :=
  let s := (normalLanding hit).atPc 16
  { s with frame := { s.frame with handlers := [] } }

theorem source_normal (table : ssa.atoms.AtomTable) (hit : Hit) :
    At (sourceStep table) 8 2 hit.value 15 [sourceHandler] none 0 hit.answer ∧
    At (sourceStep table) 9 2 hit.value 16 [] none 0 hit.answer ∧
    TracedStep.run (sourceStep table) 11 (initial 2 hit.value) = returned hit.answer := by
  refine ⟨⟨_, hit_prefix table hit 0, rfl, rfl, rfl, rfl, rfl⟩,
    ⟨afterCatchEnd hit, (hit_prefix table hit 1).trans ?_, rfl, rfl, rfl, rfl, rfl⟩,
    (hit_prefix table hit 3).trans ?_⟩
  all_goals conv_lhs => cbv
  all_goals with_unfolding_all rfl

private def pending (value : FullVal) : State Unit :=
  let s := (initial 2 value).atPc 14
  { s with frame := { s.frame with caught := some (sourceHandler, rejected value) } }

private theorem miss_at_select (table : ssa.atoms.AtomTable) (value : FullVal) (miss : FallsThrough value) :
    sourceStep table (atSelect value) = .next [] ((atSelect value).atPc 12) := by
  unfold sourceStep
  rw [LiftGuard.source_fetch_select runtime (decoded table).1 _ (source_sites table).2.1]
  change jump runtime (atSelect value)
    (LiftSsaExt.selectDestination .TupleArity value [(.int 2, 6), (.int 3, 9)] 12) = _
  rw [select_default value _ _ _ miss]
  rfl

private theorem miss_route (table : ssa.atoms.AtomTable) (value : FullVal) (miss : FallsThrough value) (fuel : Nat) :
    TracedStep.run (sourceStep table) (fuel + 4) (initial 2 value) =
      TracedStep.run (sourceStep table) fuel ((atSelect value).atPc 12) := by
  refine (source_prefix table value (fuel + 1)).trans ?_
  simp only [TracedStep.run, miss_at_select table value miss, List.nil_append]

theorem source_defaults (table : ssa.atoms.AtomTable) (value : FullVal) (miss : FallsThrough value) :
    At (sourceStep table) 4 2 value 12 [sourceHandler] none 0 value :=
  ⟨_, miss_route table value miss 0, rfl, rfl, rfl, rfl, rfl⟩

private theorem caught_prefix (table : ssa.atoms.AtomTable) (value : FullVal) (miss : FallsThrough value) (fuel : Nat) :
    TracedStep.run (sourceStep table) (fuel + 6) (initial 2 value) =
      TracedStep.run (sourceStep table) fuel (pending value) := by
  refine (miss_route table value miss (fuel + 2)).trans ?_
  conv_lhs => cbv
  conv_rhs => cbv

private def caughtLanding (value : FullVal) : State Unit :=
  let s := (pending value).atPc 16
  { s with frame := { s.frame with regs := s.frame.regs.write 0 (caughtValue value), caught := none } }

theorem source_caught (table : ssa.atoms.AtomTable) (value : FullVal) (miss : FallsThrough value) :
    At (sourceStep table) 6 2 value 14 [] (some (sourceHandler, rejected value)) 0 value ∧
    At (sourceStep table) 8 2 value 16 [] none 0 (caughtValue value) ∧
    TracedStep.run (sourceStep table) 10 (initial 2 value) = returned (caughtValue value) := by
  refine ⟨⟨_, caught_prefix table value miss 0, rfl, rfl, rfl, rfl, rfl⟩,
    ⟨caughtLanding value, (caught_prefix table value miss 2).trans ?_, rfl, rfl, rfl, rfl, rfl⟩,
    (caught_prefix table value miss 4).trans ?_⟩
  all_goals conv_lhs => cbv
  all_goals with_unfolding_all rfl

end

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.CatchArity
