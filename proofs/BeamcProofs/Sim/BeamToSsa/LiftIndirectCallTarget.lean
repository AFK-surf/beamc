import BeamcProofs.Sim.BeamToSsa.LiftIndirectCallSource

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.IndirectCall

open Spec FullMachine BeamcCore.Lift

set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option cbv.maxSteps 600000

private theorem target_some : (LiftSsaExt.program compiledProgram ClosureCall.external).isSome = true := by
  with_unfolding_all rfl

def target : LiftSsaExt.Program := (LiftSsaExt.program compiledProgram ClosureCall.external).get target_some

theorem target_projected : LiftSsaExt.program compiledProgram ClosureCall.external = some target :=
  (Option.some_get target_some).symm

theorem target_entry : target.tables.exports 31 32 2 = .function 0 := by
  with_unfolding_all rfl

def targetGuard : LiftSsaExt.Block := .primitive .isNil [.param 6] [9] none
def targetMake : LiftSsaExt.Block := .reference (.prim ⟨.makeFun (.local 31 1 0), [.param 5], [10], none⟩)
def targetCall : LiftSsaExt.Block := .reference (.control (.callClosure (.param 8) [] (.keep 11)))

private def jumpRow (edge : FullSsa.Edge) : LiftSsaExt.Block :=
  .reference (.control (.condBr (.constant (.bool true)) edge edge))

private def targetRows : Array LiftSsaExt.Block :=
  let check := LiftSsaExt.Block.reference (.control (.checkReductions 1))
  #[check, jumpRow ⟨2, [(4, .param 1), (5, .param 2)]⟩,
    targetGuard, .reference (.control (.condBr (.param 10) ⟨9, []⟩ ⟨4, [(6, .param 6)]⟩)),
    jumpRow ⟨5, [(7, .param 7)]⟩, targetCall,
    .reference (.prim ⟨.move, [.constant (.int 7)], [12], none⟩),
    .reference (.prim ⟨.makeTuple, [.param 12, .param 13], [13], none⟩),
    .reference (.control (.retMany [.param 14])),
    targetMake, jumpRow ⟨5, [(7, .param 11)]⟩,
    check, jumpRow ⟨13, [(2, .param 1)]⟩, .reference (.control (.retMany [.param 3]))]

private def codeAt31 : LiftSsaExt.Program → Array LiftSsaExt.Block
  | .reference p => (p.blocks 31).map .reference
  | .extended _ code => code 31

private theorem projected_rows : codeAt31 target = targetRows := by
  with_unfolding_all rfl

private theorem target_fetch (pc : Nat) : target.fetch ⟨31, pc⟩ = targetRows[pc]? := by
  rw [← projected_rows]
  generalize target = p
  cases p <;> simp [LiftSsaExt.Program.fetch, codeAt31]

theorem target_sites :
    target.fetch ⟨31, 2⟩ = some targetGuard ∧
    target.fetch ⟨31, 9⟩ = some targetMake ∧
    target.fetch ⟨31, 5⟩ = some targetCall :=
  ⟨target_fetch 2, target_fetch 9, target_fetch 5⟩

def targetStep : Step := LiftSsaExt.step ClosureCall.runtime target

section
attribute [local cbv_opaque] targetStep target LiftSsaExt.Program.tables

@[local cbv_eval] private theorem target_lambda :
    target.tables.funs 31 1 = some ⟨11, ⟨0, 1⟩⟩ := by
  with_unfolding_all rfl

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
    have missing := (target_fetch pc).trans row
    unfold targetStep
    generalize target = program at missing ⊢
    cases program with
    | reference code =>
      have empty : (code.blocks 31)[pc]? = none := Option.map_eq_none_iff.mp missing
      simp only [LiftSsaExt.step, FullSsa.step, State.currentModule, empty]
    | extended tables code =>
      change (code 31)[pc]? = none at missing
      simp only [LiftSsaExt.step, State.currentModule, missing]

theorem target_enters (capture : FullVal) :
    entryView (TracedStep.run targetStep 7 (initial 0 capture .nil)) =
      (callTrace, some (⟨31, 11⟩, some capture, [(⟨31, 6⟩, 11)])) := by
  conv_lhs => cbv
  with_unfolding_all rfl

theorem target_returns (capture : FullVal) :
    TracedStep.run targetStep 13 (initial 0 capture .nil) = returned capture := by
  conv_lhs => cbv
  with_unfolding_all rfl

theorem target_badfun (capture : FullVal) (value : Int) :
    TracedStep.run targetStep 6 (initial 0 capture (.int value)) = rejected [] (badFun value) := by
  conv_lhs => cbv
  with_unfolding_all rfl

theorem target_badarity (capture : FullVal) :
    TracedStep.run targetStep 6 (initial 0 capture suppliedFun) =
      rejected [.evFunCall (.exported 31 32 2) []] badArity := by
  conv_lhs => cbv
  with_unfolding_all rfl

end

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.IndirectCall
