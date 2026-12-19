import BeamcProofs.Sim.BeamToSsa.LiftListReverseFixture
import BeamcProofs.Sim.BeamToSsa.LiftClosureTrace
import BeamcProofs.Sim.BeamToSsa.LiftSourceShadow

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.ListReverse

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

def sourceCons : LiftGuard.SourceInstruction := .guard ⟨.nonemptyList, .reg 0, 7⟩
def sourceSplit : LiftGuard.SourceInstruction := .data ⟨.splitCons, [.reg 0], [2, 0]⟩
def sourcePush : LiftGuard.SourceInstruction := .data ⟨.makeCons, [.reg 2, .reg 1], [1]⟩
def sourceRecurse : LiftGuard.SourceInstruction := .reference (.callLocal 2 [.reg 0, .reg 1] .tail)
def sourceNil : LiftGuard.SourceInstruction := .guard ⟨.nil, .reg 0, 11⟩

private def sourceRows : Array LiftGuard.SourceInstruction :=
  let ret := LiftGuard.SourceInstruction.reference (.ret (.reg 0))
  #[.reference (.jump 1), .reference (.raise .error (.lit (.atom atomFunctionClause)) (.lit .nil)),
    .reference (.jump 3), sourceCons, sourceSplit, sourcePush, sourceRecurse, .reference (.jump 8),
    sourceNil, .reference (.exec .move [.reg 1] [0]), ret, .reference (.jump 12),
    .reference (.exec .move [.lit (.int (-1))] [0]), ret, .reference (.jump 15)]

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
    (decoded table).1.fetch ⟨31, 3⟩ = some sourceCons ∧
    (decoded table).1.fetch ⟨31, 4⟩ = some sourceSplit ∧
    (decoded table).1.fetch ⟨31, 5⟩ = some sourcePush ∧
    (decoded table).1.fetch ⟨31, 6⟩ = some sourceRecurse ∧
    (decoded table).1.fetch ⟨31, 8⟩ = some sourceNil :=
  ⟨source_fetch table 3, source_fetch table 4, source_fetch table 5, source_fetch table 6, source_fetch table 8⟩

/-- An arbitrary spine can end in nil or an integer, exercising both proper
lists and improper lists. The empty spine also covers a non-list input. -/
inductive Terminator where
  | nil
  | integer (value : Int)

def Terminator.value : Terminator → FullVal
  | .nil => .nil
  | .integer n => .int n

def spine (elements : List FullVal) (finish : Terminator) : FullVal :=
  elements.foldr FullVal.cons finish.value

def answer (elements : List FullVal) (finish : Terminator) (accumulator : FullVal) : FullVal :=
  match finish with
  | .nil => elements.foldl (fun acc head => .cons head acc) accumulator
  | .integer _ => .int (-1)

def initial (entry reds : Nat) (list accumulator : FullVal) : State Unit :=
  State.initial ⟨31, entry⟩ ⟨⟨0, 0, 1, 0⟩, reds, #[], {}, ()⟩ [list, accumulator]

def returned (v : FullVal) : Trace × Option (Final ⊕ State Unit) :=
  ([.evReturn v], some (.inl (.returned v)))

abbrev Step := State Unit → TracedStep (State Unit)

def sourceStep (table : ssa.atoms.AtomTable) : Step := LiftGuard.sourceStep ClosureCall.runtime (decoded table).1

theorem charge_one (slice budget : Nat) : Spec.charge slice (budget + 1) 1 = ([], budget) := by
  have enough : ¬ budget + 1 < 1 := by omega
  simp [Spec.charge, enough]

section
private def sourceTables (table : ssa.atoms.AtomTable) : FullBeam.Program := (decoded table).1.tables
attribute [local cbv_opaque] sourceStep sourceTables Spec.charge
attribute [local cbv_eval] charge_one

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

/-- One complete nonempty iteration reenters the same export with two
arguments and an empty call stack. -/
theorem source_cons_prefix (table : ssa.atoms.AtomTable)
    (head tail acc : FullVal) (budget fuel : Nat) :
    TracedStep.run (sourceStep table) (fuel + 5) (initial 2 (budget + 1) (.cons head tail) acc) =
      TracedStep.run (sourceStep table) fuel (initial 2 budget tail (.cons head acc)) := by
  conv_lhs => cbv
  conv_rhs => cbv

private theorem source_finish (table : ssa.atoms.AtomTable) (endValue : Terminator)
    (budget : Nat) (acc : FullVal) :
    TracedStep.run (sourceStep table) 7 (initial 2 budget endValue.value acc) =
      returned (answer [] endValue acc) := by
  cases endValue <;> (conv_lhs => cbv) <;> rfl

end

theorem source_runs (table : ssa.atoms.AtomTable) (elements : List FullVal) (endValue : Terminator)
    (acc : FullVal) (budget : Nat) (enough : elements.length ≤ budget) :
    TracedStep.run (sourceStep table) (5 * elements.length + 7)
      (initial 2 budget (spine elements endValue) acc) = returned (answer elements endValue acc) := by
  induction elements generalizing acc budget with
  | nil => exact source_finish table endValue budget acc
  | cons head tail ih =>
    obtain ⟨budget, rfl⟩ : ∃ n, budget = n + 1 := by
      simp only [List.length_cons] at enough
      exact ⟨budget - 1, by omega⟩
    have bounded : tail.length ≤ budget := by simpa using enough
    change TracedStep.run (sourceStep table) (5 * (tail.length + 1) + 7)
      (initial 2 (budget + 1) (.cons head (spine tail endValue)) acc) = _
    rw [Nat.mul_succ, Nat.add_right_comm (5 * tail.length) 5 7, source_cons_prefix]
    cases endValue <;> simpa [answer] using ih (.cons head acc) budget bounded

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.ListReverse
