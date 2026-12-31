import BeamcProofs.Sim.BeamToSsa.LiftSelectApplyFixture
import BeamcProofs.Sim.BeamToSsa.LiftClosureTrace
import BeamcProofs.Sim.BeamToSsa.LiftSourceShadow

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.SelectApply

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

def sourceTables (table : ssa.atoms.AtomTable) : FullBeam.Program := (decoded table).1.tables

theorem source_export (table : ssa.atoms.AtomTable) :
    (sourceTables table).exports 31 33 1 = .function 18 := by
  show (decoded table).1.tables.exports 31 33 1 = _
  have sp : (LiftGuard.projectSource ClosureCall.linkage beamModule (ClosureCall.literals 0)).isSome = true := by with_unfolding_all rfl
  refine (LiftSourceShadow.exports_single (mod := 31) (f := 33) (a := 1) (m := beamModule) (mc := moduleContext)
    (source_projected table) (by with_unfolding_all rfl) (by with_unfolding_all rfl) (by with_unfolding_all rfl)
    (by with_unfolding_all rfl) (Option.some_get sp).symm (by with_unfolding_all decide)
    (by with_unfolding_all decide) (LiftSourceShadow.bifShadowed_false (link := ClosureCall.linkage) (m := 31) (f := 33) (a := 1) (sm := "m") (sf := "g")
      (by with_unfolding_all rfl) (by with_unfolding_all rfl) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide +kernel) (by decide +kernel))).trans ?_
  with_unfolding_all rfl

theorem source_entry (table : ssa.atoms.AtomTable) :
    (sourceTables table).exports 31 32 3 = .function 2 := by
  show (decoded table).1.tables.exports 31 32 3 = _
  have sp : (LiftGuard.projectSource ClosureCall.linkage beamModule (ClosureCall.literals 0)).isSome = true := by with_unfolding_all rfl
  refine (LiftSourceShadow.exports_single (mod := 31) (f := 32) (a := 3) (m := beamModule) (mc := moduleContext)
    (source_projected table) (by with_unfolding_all rfl) (by with_unfolding_all rfl) (by with_unfolding_all rfl)
    (by with_unfolding_all rfl) (Option.some_get sp).symm (by with_unfolding_all decide)
    (by with_unfolding_all decide) (LiftSourceShadow.bifShadowed_false (link := ClosureCall.linkage) (m := 31) (f := 32) (a := 3) (sm := "m") (sf := "f")
      (by with_unfolding_all rfl) (by with_unfolding_all rfl) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide +kernel) (by decide +kernel))).trans ?_
  with_unfolding_all rfl

def sourceSelect : LiftGuard.SourceSelect :=
  ⟨.Exact, .reg 0, [(.lit (.int 1), 4), (.lit (.int 2), 7)], 10⟩

def sourceApply : FullBeam.Instr := .apply (.reg 1) (.reg 2) [.reg 0] (.keep 0)

private def sourceRows : Array LiftGuard.SourceInstruction :=
  let info := FullBeam.Instr.raise .error (.lit (.atom atomFunctionClause)) (.lit .nil)
  let ret := FullBeam.Instr.ret (.reg 0)
  #[.reference (.jump 1), .reference info, .reference (.jump 3), .select sourceSelect,
    .reference (.jump 5), .reference (.exec .move [.lit (.int 11)] [0]), .reference ret,
    .reference (.jump 8), .reference (.exec .move [.lit (.int 22)] [0]), .reference ret,
    .reference (.jump 11), .reference (.jump 12), .reference sourceApply,
    .reference (.exec .makeTuple [.reg 0] [0]), .reference (.jump 15), .reference ret,
    .reference (.jump 17), .reference info, .reference (.jump 19), .reference ret, .reference (.jump 21)]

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
    (decoded table).1.fetch ⟨31, 12⟩ = some (.reference sourceApply) :=
  ⟨source_fetch table 3, source_fetch table 12⟩

abbrev Step := State Unit → TracedStep (State Unit)

def sourceStep (table : ssa.atoms.AtomTable) : Step := LiftGuard.sourceStep ClosureCall.runtime (decoded table).1

def initial (entry : Nat) (value : Int) : State Unit :=
  State.initial ⟨31, entry⟩ ⟨⟨0, 0, 1, 0⟩, 10, #[], {}, ()⟩ [.int value, .atom 31, .atom 33]

def applyTrace (value : Int) : Trace := [.evApply 31 33 [.int value]]

def returned (value : FullVal) (events : Trace := []) : Trace × Option (Final ⊕ State Unit) :=
  (events ++ [.evReturn value], some (.inl (.returned value)))

/-- The dynamic call has entered the exported function with its supplied
argument, and preserved a continuation at the instruction after APPLY. -/
def Entered (step : Step) (fuel entry callee resume : Nat) (value : Int) : Prop :=
  ∃ s, TracedStep.run step fuel (initial entry value) = (applyTrace value, some (.inr s)) ∧
    s.frame.point = ⟨31, callee⟩ ∧ s.frame.regs 0 = some (.int value) ∧ s.stack.length = 1 ∧
    (s.stack.head?.map fun caller => caller.frame.point) = some ⟨31, resume⟩

def dispatch (value : Int) (first second fallback : α) : α :=
  if value = 1 then first else if value = 2 then second else fallback

theorem select_two (value : Int) (first second fallback : α) :
    LiftSsaExt.selectDestination .Exact (.int value) [(.int 1, first), (.int 2, second)] fallback =
      dispatch value first second fallback := by
  by_cases firstHit : value = 1 <;> by_cases secondHit : value = 2 <;>
    simp [LiftSsaExt.selectDestination, LiftSsaExt.selectMatches, FullVal.exactEq, dispatch, firstHit, secondHit]

section
attribute [local cbv_opaque] sourceStep sourceTables
attribute [local cbv_eval] source_export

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

private theorem source_start (table : ssa.atoms.AtomTable) (value : Int) :
    sourceStep table (initial 2 value) = .next [] ((initial 2 value).atPc 3) := by
  conv_lhs => cbv
  with_unfolding_all rfl

private theorem source_dispatch (table : ssa.atoms.AtomTable) (value : Int) :
    sourceStep table ((initial 2 value).atPc 3) =
      .next [] ((initial 2 value).atPc (dispatch value 4 7 10)) := by
  unfold sourceStep
  rw [LiftGuard.source_fetch_select ClosureCall.runtime (decoded table).1 _ (source_sites table).1]
  change jump ClosureCall.runtime ((initial 2 value).atPc 3)
    (LiftSsaExt.selectDestination .Exact (.int value) [(.int 1, 4), (.int 2, 7)] 10) = _
  rw [select_two]
  by_cases first : value = 1 <;> by_cases second : value = 2 <;>
    simp only [dispatch, first, second, ite_true, ite_false] <;> rfl

theorem source_route (table : ssa.atoms.AtomTable) (value : Int) (fuel : Nat) :
    TracedStep.run (sourceStep table) (fuel + 2) (initial 2 value) =
      TracedStep.run (sourceStep table) fuel ((initial 2 value).atPc (dispatch value 4 7 10)) := by
  simp only [TracedStep.run, source_start, source_dispatch, List.nil_append]

theorem source_first (table : ssa.atoms.AtomTable) :
    TracedStep.run (sourceStep table) 5 (initial 2 1) = returned (.int 11) := by
  refine (source_route table 1 3).trans ?_
  conv_lhs => cbv
  with_unfolding_all rfl

theorem source_second (table : ssa.atoms.AtomTable) :
    TracedStep.run (sourceStep table) 5 (initial 2 2) = returned (.int 22) := by
  refine (source_route table 2 3).trans ?_
  conv_lhs => cbv
  with_unfolding_all rfl

private def entered (value : Int) : State Unit :=
  let s := initial 2 value
  let caller : Continuation := ⟨(s.atPc 13).frame, 0, none, none⟩
  { State.initial ⟨31, 18⟩ { s.process with reds := 9 } [.int value] with stack := [caller] }

private theorem call_prefix (table : ssa.atoms.AtomTable) (value : Int) (fuel : Nat) :
    TracedStep.run (sourceStep table) (fuel + 3) ((initial 2 value).atPc 10) =
      let rest := TracedStep.run (sourceStep table) fuel (entered value)
      (applyTrace value ++ rest.1, rest.2) := by
  conv_lhs => cbv
  conv_rhs => cbv

private theorem default_prefix (table : ssa.atoms.AtomTable) (value : Int) (fuel : Nat)
    (first : value ≠ 1) (second : value ≠ 2) :
    TracedStep.run (sourceStep table) (fuel + 5) (initial 2 value) =
      let rest := TracedStep.run (sourceStep table) fuel (entered value)
      (applyTrace value ++ rest.1, rest.2) := by
  refine (source_route table value (fuel + 3)).trans ?_
  simpa only [dispatch, first, second, ite_false] using call_prefix table value fuel

theorem source_enters (table : ssa.atoms.AtomTable) (value : Int) (first : value ≠ 1) (second : value ≠ 2) :
    Entered (sourceStep table) 5 2 18 13 value :=
  ⟨entered value, default_prefix table value 0 first second, rfl, rfl, rfl, rfl⟩

theorem source_returns (table : ssa.atoms.AtomTable) (value : Int) (first : value ≠ 1) (second : value ≠ 2) :
    TracedStep.run (sourceStep table) 10 (initial 2 value) = returned (.tuple [.int value]) (applyTrace value) := by
  refine (default_prefix table value 5 first second).trans ?_
  conv_lhs => cbv
  with_unfolding_all rfl

end

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.SelectApply
