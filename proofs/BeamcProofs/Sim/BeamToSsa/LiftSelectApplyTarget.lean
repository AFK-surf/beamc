import BeamcProofs.Sim.BeamToSsa.LiftSelectApplySource

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.SelectApply

open Spec FullMachine BeamcCore.Lift

set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option cbv.maxSteps 600000

def target : LiftSsaExt.Program :=
  (LiftSsaExt.program (funIndex := none) compiledProgram ClosureCall.external).get (by with_unfolding_all rfl)

theorem target_projected : LiftSsaExt.program (funIndex := none) compiledProgram ClosureCall.external = some target := by
  with_unfolding_all rfl

theorem target_exports : target.tables.exports 31 32 3 = .function 0 ∧ target.tables.exports 31 33 1 = .function 10 :=
  ⟨by with_unfolding_all rfl, by with_unfolding_all rfl⟩

def defaultEdge : FullSsa.Edge := ⟨7, [(9, .param 7), (10, .param 8), (11, .param 9)]⟩

def targetSelect : LiftSsaExt.Block :=
  .select .Exact (.param 7) [(.int 1, ⟨3, []⟩), (.int 2, ⟨5, []⟩)] defaultEdge

def targetApply : FullSsa.Term := .callApply (.param 11) (.param 12) [.param 10] (.keep 15)

theorem target_sites : target.fetch ⟨31, 2⟩ = some targetSelect ∧
    target.fetch ⟨31, 7⟩ = some (.reference (.control targetApply)) :=
  ⟨by with_unfolding_all rfl, by with_unfolding_all rfl⟩

def targetStep : Step := LiftSsaExt.step ClosureCall.runtime target

private def atSelect (value : Int) : State Unit :=
  let s := initial 0 value
  let regs := ((s.frame.regs.write 6 (.int value)).write 7 (.atom 31)).write 8 (.atom 33)
  { ((s.atPc 2).withRegs regs) with process := { s.process with reds := 9 } }

private def defaultState (value : Int) : State Unit :=
  let s := atSelect value
  let regs := ((s.frame.regs.write 9 (.int value)).write 10 (.atom 31)).write 11 (.atom 33)
  (s.atPc 7).withRegs regs

def targetRouted (value : Int) : State Unit :=
  dispatch value ((atSelect value).atPc 3) ((atSelect value).atPc 5) (defaultState value)

private theorem target_before_select (value : Int) (fuel : Nat) :
    TracedStep.run targetStep (fuel + 2) (initial 0 value) =
      TracedStep.run targetStep fuel (atSelect value) := by
  conv_lhs => cbv
  conv_rhs => cbv
  with_unfolding_all rfl

private theorem target_dispatch (value : Int) :
    targetStep (atSelect value) = .next [] (targetRouted value) := by
  rw [targetStep, LiftSsaExt.step_of_fetch ClosureCall.runtime target _ target_sites.1]
  change FullSsa.execEdge ClosureCall.runtime (atSelect value)
    (LiftSsaExt.selectDestination .Exact (.int value) [(.int 1, ⟨3, []⟩), (.int 2, ⟨5, []⟩)] defaultEdge) = _
  rw [select_two]
  unfold targetRouted
  by_cases first : value = 1 <;> by_cases second : value = 2 <;>
    simp only [dispatch, first, second, ite_true, ite_false] <;> with_unfolding_all rfl

theorem target_route (value : Int) (fuel : Nat) :
    TracedStep.run targetStep (fuel + 3) (initial 0 value) = TracedStep.run targetStep fuel (targetRouted value) := by
  refine (target_before_select value (fuel + 1)).trans ?_
  simp only [TracedStep.run, target_dispatch, List.nil_append]

theorem target_first : TracedStep.run targetStep 5 (initial 0 1) = returned (.int 11) := by
  refine (target_route 1 2).trans ?_
  conv_lhs => cbv
  with_unfolding_all rfl

theorem target_second : TracedStep.run targetStep 5 (initial 0 2) = returned (.int 22) := by
  refine (target_route 2 2).trans ?_
  conv_lhs => cbv
  with_unfolding_all rfl

private def entered (value : Int) : State Unit :=
  let s := defaultState value
  let caller : Continuation := ⟨(s.atPc 8).frame, 15, none, none⟩
  { State.initial ⟨31, 10⟩ { s.process with reds := 8 } [.int value] with stack := [caller] }

private theorem call_prefix (value : Int) (fuel : Nat) :
    TracedStep.run targetStep (fuel + 1) (defaultState value) =
      let rest := TracedStep.run targetStep fuel (entered value)
      (applyTrace value ++ rest.1, rest.2) := by
  conv_lhs => cbv
  conv_rhs => cbv

private theorem default_prefix (value : Int) (fuel : Nat) (first : value ≠ 1) (second : value ≠ 2) :
    TracedStep.run targetStep (fuel + 4) (initial 0 value) =
      let rest := TracedStep.run targetStep fuel (entered value)
      (applyTrace value ++ rest.1, rest.2) := by
  refine (target_route value (fuel + 1)).trans ?_
  simpa only [targetRouted, dispatch, first, second, ite_false] using call_prefix value fuel

theorem target_enters (value : Int) (first : value ≠ 1) (second : value ≠ 2) :
    Entered targetStep 4 0 10 8 value :=
  ⟨entered value, default_prefix value 0 first second, rfl, rfl, rfl, rfl⟩

theorem target_returns (value : Int) (first : value ≠ 1) (second : value ≠ 2) :
    TracedStep.run targetStep 9 (initial 0 value) = returned (.tuple [.int value]) (applyTrace value) := by
  refine (default_prefix value 5 first second).trans ?_
  conv_lhs => cbv
  with_unfolding_all rfl

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.SelectApply
