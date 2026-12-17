import BeamcProofs.Sim.BeamToSsa.LiftMapUpdateSource

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.MapUpdate

open Spec FullMachine BeamcCore.Lift

set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option cbv.maxSteps 600000

private theorem target_some : (LiftSsaExt.program (funIndex := none) compiledProgram ClosureCall.external).isSome = true := by
  with_unfolding_all rfl

def target : LiftSsaExt.Program := (LiftSsaExt.program (funIndex := none) compiledProgram ClosureCall.external).get target_some

theorem target_projected : LiftSsaExt.program (funIndex := none) compiledProgram ClosureCall.external = some target :=
  (Option.some_get target_some).symm

theorem target_entry : target.tables.exports 31 32 3 = .function 0 := by
  with_unfolding_all rfl

def targetPut : LiftSsaExt.Block := .reference (.prim ⟨.putMapAssoc,
  [.param 7, .param 13, .param 8, .param 14, .param 9], [14], none⟩)

def targetGet : LiftSsaExt.Block := .reference (.prim ⟨.getMapElements,
  [.param 15, .param 16, .param 18, .param 20], [16, 18, 20], some 13⟩)

private def jumpRow (edge : FullSsa.Edge) : LiftSsaExt.Block :=
  .reference (.control (.condBr (.constant (.bool true)) edge edge))

def targetFailure : LiftSsaExt.Block := jumpRow ⟨11, [(9, .param 7), (10, .param 15)]⟩

private def constantRow (slot : Nat) (value : Int) : LiftSsaExt.Block :=
  .reference (.prim ⟨.move, [.constant (.int value)], [slot], none⟩)

private def targetRows : Array LiftSsaExt.Block :=
  #[.reference (.control (.checkReductions 1)), jumpRow ⟨2, [(6, .param 1), (7, .param 2), (8, .param 3)]⟩,
    constantRow 12 10, constantRow 13 20, targetPut, constantRow 15 10, constantRow 17 20, constantRow 19 30,
    targetGet, .reference (.prim ⟨.makeTuple, [.param 17, .param 19, .param 21, .param 15], [21], none⟩),
    .reference (.control (.retMany [.param 22])),
    .reference (.prim ⟨.makeTuple, [.param 10, .param 11], [22], none⟩),
    .reference (.control (.retMany [.param 23])), targetFailure]

private def codeAt31 : LiftSsaExt.Program → Array LiftSsaExt.Block
  | .reference p => (p.blocks 31).map .reference
  | .extended _ code => code 31

private theorem projected_rows : codeAt31 target = targetRows := by
  with_unfolding_all rfl

private theorem target_fetch (pc : Nat) : target.fetch ⟨31, pc⟩ = targetRows[pc]? := by
  rw [← projected_rows]
  generalize target = p
  cases p <;> simp [LiftSsaExt.Program.fetch, codeAt31]

theorem target_sites : target.fetch ⟨31, 4⟩ = some targetPut ∧ target.fetch ⟨31, 8⟩ = some targetGet ∧
    target.fetch ⟨31, 13⟩ = some targetFailure :=
  ⟨target_fetch 4, target_fetch 8, target_fetch 13⟩

def targetStep : Step := LiftSsaExt.step ClosureCall.runtime target

section
attribute [local cbv_opaque] targetStep target

@[local cbv_eval] private theorem step_at_module
    (pc : Nat) (regs : RegFile) (handlers : List Handler) (caught : Option (Handler × Exception))
    (stack : List Continuation) (process : Process Unit) :
    targetStep ⟨⟨⟨31, pc⟩, regs, handlers, caught⟩, stack, process⟩ =
      match targetRows[pc]? with
      | none => .stuck
      | some block => LiftSsaExt.exec ClosureCall.runtime target ⟨⟨⟨31, pc⟩, regs, handlers, caught⟩, stack, process⟩ block := by
  cases row : targetRows[pc]? with
  | some block =>
    exact LiftSsaExt.step_of_fetch ClosureCall.runtime target ⟨⟨⟨31, pc⟩, regs, handlers, caught⟩, stack, process⟩
      ((target_fetch pc).trans row)
  | none =>
    obtain ⟨code, projected⟩ : ∃ code, target = .reference code := ⟨_, rfl⟩
    have missing := (target_fetch pc).trans row
    rw [projected] at missing
    have empty : (code.blocks 31)[pc]? = none := Option.map_eq_none_iff.mp missing
    simp only [targetStep, projected, LiftSsaExt.step, FullSsa.step, State.currentModule, empty]

private def afterPut (v : Inputs) (kept : Option FullVal) : State Unit :=
  let s := (initial 0 v kept).atPc 5
  let rs := ((s.frame.regs.write 6 (v.original kept)).write 7 v.replacement).write 8 v.insertion
  let rs := ((rs.write 12 (.int 10)).write 13 (.int 20)).write 14 (v.updated kept)
  { (s.withRegs rs) with process := { s.process with reds := 9 } }

private theorem put_prefix (v : Inputs) (kept : Option FullVal) (fuel : Nat) :
    TracedStep.run targetStep (fuel + 5) (initial 0 v kept) = TracedStep.run targetStep fuel (afterPut v kept) := by
  cases kept
  all_goals conv_lhs => cbv
  all_goals conv_rhs => cbv
  all_goals with_unfolding_all rfl

theorem target_updates (v : Inputs) (kept : Option FullVal) :
    At targetStep 5 0 v kept 5 [(6, some (v.original kept)), (14, some (v.updated kept))] :=
  ⟨_, put_prefix v kept 0, rfl, rfl⟩

private def beforeGet (v : Inputs) (kept : Option FullVal) : State Unit :=
  let s := (afterPut v kept).atPc 8
  s.withRegs (((s.frame.regs.write 15 (.int 10)).write 17 (.int 20)).write 19 (.int 30))

private theorem get_prefix (v : Inputs) (kept : Option FullVal) (fuel : Nat) :
    TracedStep.run targetStep (fuel + 8) (initial 0 v kept) = TracedStep.run targetStep fuel (beforeGet v kept) := by
  refine (put_prefix v kept (fuel + 3)).trans ?_
  conv_lhs => cbv
  conv_rhs => cbv
  with_unfolding_all rfl

private def afterHit (v : Inputs) (kept : FullVal) : State Unit :=
  let s := (beforeGet v (some kept)).atPc 9
  s.withRegs (((s.frame.regs.write 16 v.replacement).write 18 v.insertion).write 20 kept)

private theorem hit_prefix (v : Inputs) (kept : FullVal) (fuel : Nat) :
    TracedStep.run targetStep (fuel + 9) (initial 0 v (some kept)) = TracedStep.run targetStep fuel (afterHit v kept) := by
  refine (get_prefix v (some kept) (fuel + 1)).trans ?_
  conv_lhs => cbv
  conv_rhs => cbv
  with_unfolding_all rfl

theorem target_hits (v : Inputs) (kept : FullVal) :
    At targetStep 9 0 v (some kept) 9
      [(16, some v.replacement), (18, some v.insertion), (20, some kept), (14, some (v.updated (some kept)))] ∧
    TracedStep.run targetStep 11 (initial 0 v (some kept)) = returned (v.found kept) := by
  refine ⟨⟨_, hit_prefix v kept 0, rfl, rfl⟩, (hit_prefix v kept 2).trans ?_⟩
  conv_lhs => cbv
  with_unfolding_all rfl

private def afterMiss (v : Inputs) : State Unit := (beforeGet v none).atPc 13

private theorem miss_prefix (v : Inputs) (fuel : Nat) :
    TracedStep.run targetStep (fuel + 9) (initial 0 v none) = TracedStep.run targetStep fuel (afterMiss v) := by
  refine (get_prefix v none (fuel + 1)).trans ?_
  conv_lhs => cbv
  conv_rhs => cbv

private def afterEdge (v : Inputs) : State Unit :=
  let s := (afterMiss v).atPc 11
  let rs := (s.frame.regs.write 9 (v.original none)).write 10 (v.updated none)
  { (s.withRegs rs) with process := { s.process with reds := 8 } }

private theorem miss_edge (v : Inputs) : targetStep (afterMiss v) = .next [] (afterEdge v) := by
  conv_lhs => cbv
  with_unfolding_all rfl

theorem target_misses (v : Inputs) :
    At targetStep 9 0 v none 13 [(16, none), (18, none), (20, none)] ∧
    At targetStep 10 0 v none 11 [(9, some (v.original none)), (10, some (v.updated none))] ∧
    TracedStep.run targetStep 12 (initial 0 v none) = returned v.missed := by
  refine ⟨⟨_, miss_prefix v 0, rfl, rfl⟩, ⟨afterEdge v, (miss_prefix v 1).trans ?_, rfl, rfl⟩,
    (miss_prefix v 3).trans ?_⟩
  · simp only [TracedStep.run, miss_edge, List.nil_append]
  · simp only [TracedStep.run, miss_edge, List.nil_append]
    conv_lhs => cbv
    with_unfolding_all rfl

end

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.MapUpdate
