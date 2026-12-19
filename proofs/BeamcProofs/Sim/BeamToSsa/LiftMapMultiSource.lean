import BeamcProofs.Sim.BeamToSsa.LiftMapMultiResults
import BeamcProofs.Sim.BeamToSsa.LiftSourceShadow

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.MapMulti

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
  have sp : (LiftGuard.projectSource ClosureCall.linkage beamModule (ClosureCall.literals 0)).isSome = true := by with_unfolding_all rfl
  refine (LiftSourceShadow.exports_single (mod := 31) (f := 32) (a := 4) (m := beamModule) (mc := moduleContext)
    (source_projected table) (by with_unfolding_all rfl) (by with_unfolding_all rfl) (by with_unfolding_all rfl)
    (by with_unfolding_all rfl) (Option.some_get sp).symm (by with_unfolding_all decide)
    (by with_unfolding_all decide) (LiftSourceShadow.bifShadowed_false (link := ClosureCall.linkage) (m := 31) (f := 32) (a := 4) (sm := "m") (sf := "f")
      (by with_unfolding_all rfl) (by with_unfolding_all rfl) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide +kernel) (by decide +kernel))).trans ?_
  with_unfolding_all rfl

def sourceGuard : LiftGuard.SourceInstruction :=
  .reference (.exec .hasMapFields [.reg 0] [] (some 11))

def sourcePut : FullBeam.Instr := .exec .putMapAssoc [.reg 0, .reg 1, .reg 2] [4]

def sourceGet : FullBeam.Instr := .exec .getMapElements [.reg 4, .reg 1, .reg 3] [1, 2] (some 8)

def sourceBad : FullBeam.Instr := .exec .putMapAssoc [.reg 0, .reg 1, .reg 2] [0]

private def sourceRows : Array LiftGuard.SourceInstruction :=
  let info := FullBeam.Instr.raise .error (.lit (.atom atomFunctionClause)) (.lit .nil)
  let ret := FullBeam.Instr.ret (.reg 0)
  #[.reference (.jump 1), .reference info, .reference (.jump 3), sourceGuard,
    .reference sourcePut, .reference sourceGet,
    .reference (.exec .makeTuple [.reg 1, .reg 2, .reg 4] [0]), .reference ret,
    .reference (.jump 9), .reference (.exec .makeTuple [.reg 0, .reg 4] [0]), .reference ret,
    .reference (.jump 12), .reference sourceBad, .reference ret, .reference (.jump 15)]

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
    (decoded table).1.fetch ⟨31, 3⟩ = some sourceGuard ∧
    (decoded table).1.fetch ⟨31, 4⟩ = some (.reference sourcePut) ∧
    (decoded table).1.fetch ⟨31, 5⟩ = some (.reference sourceGet) ∧
    (decoded table).1.fetch ⟨31, 12⟩ = some (.reference sourceBad) :=
  ⟨source_fetch table 3, source_fetch table 4, source_fetch table 5, source_fetch table 12⟩

def sourceStep (table : ssa.atoms.AtomTable) : Step := LiftGuard.sourceStep ClosureCall.runtime (decoded table).1

private def sourceTables (table : ssa.atoms.AtomTable) : FullBeam.Program := (decoded table).1.tables

section
attribute [local cbv_opaque] sourceStep sourceTables updated lookupBoth isMap
  Prim.eval ClosureCall.runtime
attribute [local cbv_eval] eval_map_guard eval_put eval_get eval_tuple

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

private def beforeLookup (entries : Bindings) (key value probe : FullVal) : State Unit :=
  let s := (initial 2 (.map entries) key value probe).atPc 5
  s.withRegs (s.frame.regs.write 4 (.map (updated entries key value)))

private theorem update_prefix (table : ssa.atoms.AtomTable) (entries : Bindings)
    (key value probe : FullVal) (fuel : Nat) :
    TracedStep.run (sourceStep table) (fuel + 3) (initial 2 (.map entries) key value probe) =
      TracedStep.run (sourceStep table) fuel (beforeLookup entries key value probe) := by
  conv_lhs => cbv
  simp only [isMap, ite_true]
  all_goals conv_lhs => cbv
  all_goals conv_rhs => cbv
  all_goals with_unfolding_all rfl

theorem source_updated (table : ssa.atoms.AtomTable) (entries : Bindings) (key value probe : FullVal) :
    At (sourceStep table) 3 5 (initial 2 (.map entries) key value probe)
      [(0, some (.map entries)), (4, some (.map (updated entries key value)))] :=
  ⟨_, update_prefix table entries key value probe 0, rfl, rfl⟩

private def afterHit (entries : Bindings) (key value probe first second : FullVal) : State Unit :=
  let s := (beforeLookup entries key value probe).atPc 6
  s.withRegs ((s.frame.regs.write 1 first).write 2 second)

private theorem hit_prefix (table : ssa.atoms.AtomTable) (entries : Bindings)
    (key value probe first second : FullVal)
    (found : lookupBoth (updated entries key value) key probe = some [first, second]) (fuel : Nat) :
    TracedStep.run (sourceStep table) (fuel + 4) (initial 2 (.map entries) key value probe) =
      TracedStep.run (sourceStep table) fuel (afterHit entries key value probe first second) := by
  refine (update_prefix table entries key value probe (fuel + 1)).trans ?_
  conv_lhs => cbv
  simp only [found]
  all_goals conv_lhs => cbv
  all_goals conv_rhs => cbv
  all_goals with_unfolding_all rfl

theorem source_hit (table : ssa.atoms.AtomTable) (entries : Bindings) (key value probe first second : FullVal)
    (found : lookupBoth (updated entries key value) key probe = some [first, second]) :
    At (sourceStep table) 4 6 (initial 2 (.map entries) key value probe)
      [(1, some first), (2, some second), (4, some (.map (updated entries key value)))] ∧
    TracedStep.run (sourceStep table) 7 (initial 2 (.map entries) key value probe) =
      returned (.tuple [first, second, .map (updated entries key value)]) := by
  refine ⟨⟨_, hit_prefix table entries key value probe first second found 0, rfl, rfl⟩,
    (hit_prefix table entries key value probe first second found 3).trans ?_⟩
  conv_lhs => cbv
  with_unfolding_all rfl

private theorem miss_prefix (table : ssa.atoms.AtomTable) (entries : Bindings)
    (key value probe : FullVal)
    (missing : lookupBoth (updated entries key value) key probe = none) (fuel : Nat) :
    TracedStep.run (sourceStep table) (fuel + 4) (initial 2 (.map entries) key value probe) =
      TracedStep.run (sourceStep table) fuel ((beforeLookup entries key value probe).atPc 8) := by
  refine (update_prefix table entries key value probe (fuel + 1)).trans ?_
  conv_lhs => cbv
  simp only [missing]
  all_goals conv_lhs => cbv
  all_goals conv_rhs => cbv
  all_goals with_unfolding_all rfl

theorem source_miss (table : ssa.atoms.AtomTable) (entries : Bindings) (key value probe : FullVal)
    (missing : lookupBoth (updated entries key value) key probe = none) :
    At (sourceStep table) 4 8 (initial 2 (.map entries) key value probe)
      [(0, some (.map entries)), (1, some key), (2, some value), (4, some (.map (updated entries key value)))] ∧
    TracedStep.run (sourceStep table) 7 (initial 2 (.map entries) key value probe) =
      returned (.tuple [.map entries, .map (updated entries key value)]) := by
  refine ⟨⟨_, miss_prefix table entries key value probe missing 0, rfl, rfl⟩,
    (miss_prefix table entries key value probe missing 3).trans ?_⟩
  conv_lhs => cbv
  with_unfolding_all rfl

private theorem source_bad_prefix (table : ssa.atoms.AtomTable) (input key value probe : FullVal)
    (nonMap : isMap input = false) (fuel : Nat) :
    TracedStep.run (sourceStep table) (fuel + 3) (initial 2 input key value probe) =
      TracedStep.run (sourceStep table) fuel ((initial 2 input key value probe).atPc 12) := by
  conv_lhs => cbv
  simp only [nonMap, Bool.false_eq_true, ite_false]
  all_goals conv_lhs => cbv
  all_goals conv_rhs => cbv
  all_goals with_unfolding_all rfl

theorem source_bad (table : ssa.atoms.AtomTable) (input key value probe : FullVal)
    (nonMap : isMap input = false) :
    TracedStep.run (sourceStep table) 4 (initial 2 input key value probe) = rejected input := by
  rw [source_bad_prefix table input key value probe nonMap 1]
  let state := (initial 2 input key value probe).atPc 12
  have atPut : (decoded table).1.fetch state.frame.point = some (.reference sourceBad) := source_fetch table 12
  have fault : sourceStep table state = .done [.evExit (badmap input)] (.exited (badmap input)) := by
    rw [sourceStep, LiftGuard.source_fetch_reference ClosureCall.runtime (decoded table).1 state atPut]
    have read : ([.reg 0, .reg 1, .reg 2] : List FullBeam.Src).mapM
        (FullBeam.Src.read state.frame.regs) = some [input, key, value] := rfl
    have moduleId : state.currentModule = 31 := rfl
    simp only [sourceBad, FullBeam.exec, read, moduleId, eval_reject state.process input key value nonMap]
    simp [state, initial, State.initial, State.atPc, State.raise, unwind, TracedStep.prepend]
  change TracedStep.run (sourceStep table) 1 state = rejected input
  simp only [TracedStep.run, fault, rejected]

end

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.MapMulti
