import BeamcProofs.Sim.BeamToSsa.LiftMapUpdateFixture
import BeamcProofs.Sim.BeamToSsa.LiftClosureTrace
import BeamcProofs.Sim.BeamToSsa.LiftSourceShadow

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.MapUpdate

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
  have sp : (LiftGuard.projectSource ClosureCall.linkage beamModule (ClosureCall.literals 0)).isSome = true := by with_unfolding_all rfl
  refine (LiftSourceShadow.exports_single (mod := 31) (f := 32) (a := 3) (m := beamModule) (mc := moduleContext)
    (source_projected table) (by with_unfolding_all rfl) (by with_unfolding_all rfl) (by with_unfolding_all rfl)
    (by with_unfolding_all rfl) (Option.some_get sp).symm (by with_unfolding_all decide)
    (by with_unfolding_all decide) (LiftSourceShadow.bifShadowed_false (link := ClosureCall.linkage) (m := 31) (f := 32) (a := 3) (sm := "m") (sf := "f")
      (by with_unfolding_all rfl) (by with_unfolding_all rfl) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide +kernel) (by decide +kernel))).trans ?_
  with_unfolding_all rfl

def sourcePut : FullBeam.Instr := .exec .putMapAssoc
  [.reg 0, .lit (.int 10), .reg 1, .lit (.int 20), .reg 2] [3]

def sourceGet : FullBeam.Instr := .exec .getMapElements
  [.reg 3, .lit (.int 10), .lit (.int 20), .lit (.int 30)] [0, 1, 2] (some 7)

private def sourceRows : Array LiftGuard.SourceInstruction :=
  let info := FullBeam.Instr.raise .error (.lit (.atom atomFunctionClause)) (.lit .nil)
  let ret := FullBeam.Instr.ret (.reg 0)
  #[.reference (.jump 1), .reference info, .reference (.jump 3), .reference sourcePut,
    .reference sourceGet, .reference (.exec .makeTuple [.reg 0, .reg 1, .reg 2, .reg 3] [0]), .reference ret,
    .reference (.jump 8), .reference (.exec .makeTuple [.reg 0, .reg 3] [0]), .reference ret, .reference (.jump 11)]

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
    (decoded table).1.fetch ⟨31, 3⟩ = some (.reference sourcePut) ∧
    (decoded table).1.fetch ⟨31, 4⟩ = some (.reference sourceGet) :=
  ⟨source_fetch table 3, source_fetch table 4⟩

structure Inputs where
  old : FullVal
  replacement : FullVal
  insertion : FullVal

private def untouched (kept : Option FullVal) : List (FullVal × FullVal) :=
  kept.toList.map fun value => (.int 30, value)

def Inputs.original (v : Inputs) (kept : Option FullVal) : FullVal := .map ((.int 10, v.old) :: untouched kept)

/-- `put_map` inserts the new key `20` in key order, before the untouched `30`. -/
def Inputs.updated (v : Inputs) (kept : Option FullVal) : FullVal :=
  .map ((.int 10, v.replacement) :: (.int 20, v.insertion) :: untouched kept)

def Inputs.found (v : Inputs) (kept : FullVal) : FullVal :=
  .tuple [v.replacement, v.insertion, kept, v.updated (some kept)]

def Inputs.missed (v : Inputs) : FullVal := .tuple [v.original none, v.updated none]

abbrev Step := State Unit → TracedStep (State Unit)

def sourceStep (table : ssa.atoms.AtomTable) : Step := LiftGuard.sourceStep ClosureCall.runtime (decoded table).1

def initial (entry : Nat) (v : Inputs) (kept : Option FullVal) : State Unit :=
  State.initial ⟨31, entry⟩ ⟨⟨0, 0, 1, 0⟩, 10, #[], {}, ()⟩ [v.original kept, v.replacement, v.insertion]

def returned (value : FullVal) : Trace × Option (Final ⊕ State Unit) :=
  ([.evReturn value], some (.inl (.returned value)))

/-- The observable registers at a production interpreter checkpoint. -/
def At (step : Step) (fuel entry : Nat) (v : Inputs) (kept : Option FullVal) (pc : Nat)
    (slots : List (Nat × Option FullVal)) : Prop :=
  ∃ s, TracedStep.run step fuel (initial entry v kept) = ([], some (.inr s)) ∧
    s.frame.point = ⟨31, pc⟩ ∧ slots.map (fun row => s.frame.regs row.1) = slots.map Prod.snd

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

private def beforeLookup (v : Inputs) (kept : Option FullVal) : State Unit :=
  let s := (initial 2 v kept).atPc 4
  s.withRegs (s.frame.regs.write 3 (v.updated kept))

private theorem put_prefix (table : ssa.atoms.AtomTable) (v : Inputs) (kept : Option FullVal) (fuel : Nat) :
    TracedStep.run (sourceStep table) (fuel + 2) (initial 2 v kept) =
      TracedStep.run (sourceStep table) fuel (beforeLookup v kept) := by
  cases kept
  all_goals conv_lhs => cbv
  all_goals conv_rhs => cbv

theorem source_updates (table : ssa.atoms.AtomTable) (v : Inputs) (kept : Option FullVal) :
    At (sourceStep table) 2 2 v kept 4 [(0, some (v.original kept)), (3, some (v.updated kept))] :=
  ⟨_, put_prefix table v kept 0, rfl, rfl⟩

private def afterHit (v : Inputs) (kept : FullVal) : State Unit :=
  let s := (beforeLookup v (some kept)).atPc 5
  s.withRegs (((s.frame.regs.write 0 v.replacement).write 1 v.insertion).write 2 kept)

private theorem hit_prefix (table : ssa.atoms.AtomTable) (v : Inputs) (kept : FullVal) (fuel : Nat) :
    TracedStep.run (sourceStep table) (fuel + 3) (initial 2 v (some kept)) =
      TracedStep.run (sourceStep table) fuel (afterHit v kept) := by
  refine (put_prefix table v (some kept) (fuel + 1)).trans ?_
  conv_lhs => cbv
  conv_rhs => cbv

theorem source_hits (table : ssa.atoms.AtomTable) (v : Inputs) (kept : FullVal) :
    At (sourceStep table) 3 2 v (some kept) 5
      [(0, some v.replacement), (1, some v.insertion), (2, some kept), (3, some (v.updated (some kept)))] ∧
    TracedStep.run (sourceStep table) 5 (initial 2 v (some kept)) = returned (v.found kept) := by
  refine ⟨⟨_, hit_prefix table v kept 0, rfl, rfl⟩, (hit_prefix table v kept 2).trans ?_⟩
  conv_lhs => cbv
  with_unfolding_all rfl

private theorem miss_prefix (table : ssa.atoms.AtomTable) (v : Inputs) (fuel : Nat) :
    TracedStep.run (sourceStep table) (fuel + 3) (initial 2 v none) =
      TracedStep.run (sourceStep table) fuel ((beforeLookup v none).atPc 7) := by
  refine (put_prefix table v none (fuel + 1)).trans ?_
  conv_lhs => cbv
  conv_rhs => cbv

theorem source_misses (table : ssa.atoms.AtomTable) (v : Inputs) :
    At (sourceStep table) 3 2 v none 7
      [(0, some (v.original none)), (1, some v.replacement), (2, some v.insertion), (3, some (v.updated none))] ∧
    TracedStep.run (sourceStep table) 6 (initial 2 v none) = returned v.missed := by
  refine ⟨⟨_, miss_prefix table v 0, rfl, rfl⟩, (miss_prefix table v 3).trans ?_⟩
  conv_lhs => cbv
  with_unfolding_all rfl

end

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.MapUpdate
