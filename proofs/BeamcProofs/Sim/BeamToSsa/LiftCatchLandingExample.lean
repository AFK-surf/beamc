import BeamcProofs.Sim.BeamToSsa.LiftCatchLandingFixture
import BeamcProofs.Sim.BeamToSsa.LiftCatchLandings
import Mathlib.Tactic.IntervalCases

/-! A production gc_bif2 under catch produces a CatchValue trampoline
that passes X0 to the handler's catch_end block. -/

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.CatchExample

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt Result Spec FullMachine
open BeamcProofs.Opt.Extracted LiftGuard LiftMixed LiftCatchLandings

private def runtime : Runtime Unit where
  atoms := ⟨25, 34⟩
  tryClauseAtom := 27
  exceptionExitAtom := 21
  infinityAtom := 0
  timeoutValueAtom := 0
  allAtom := 28
  invokeBif := fun w _ => (.returned .nil, w)
  send := fun w _ _ m => (.returned m, w)
  wait := fun w _ _ => (.blocked, w)

private def process : Process Unit := ⟨⟨0, 0, 1, 0⟩, 9, #[], {}, ()⟩
private def linkage : Frontend.Linkage := ⟨TryCall.atoms, fun _ _ _ => false, fun _ => none, fun _ => 0⟩
private def context : Frontend.Context :=
  (Frontend.moduleContext linkage beamModule []).get (by with_unfolding_all rfl)
private def source : SourceProgram :=
  (LiftGuard.projectSource linkage beamModule []).get (by with_unfolding_all rfl)

private def external : Exports := fun _ _ _ => .undefined
private def target : LiftSsaExt.Program :=
  (LiftSsaExt.program (funIndex := none) core external).get (by with_unfolding_all rfl)

private def exception : Exception := ⟨.error, .atom 6, .nil⟩
private def sourceHandler : Handler := ⟨1024, 6, .catchHandler⟩
private def exceptionEdge : LiftSsaExt.ExceptionTarget :=
  ⟨CoreToFullSsa.blockPc fn 0 3, .catchHandler⟩
private def sourceCaught : State Unit :=
  ⟨⟨⟨31, 7⟩, fun _ => none, [], some (sourceHandler, exception)⟩, [], process⟩
private def targetCaught : State Unit :=
  ⟨⟨⟨31, exceptionEdge.pc⟩, fun _ => none, [], some (exceptionEdge.handler, exception)⟩, [], process⟩

private def caughtValue : FullVal := catchValue runtime exception
private def readerSlot : Nat := CoreToFullSsa.slot fn.blocks.val[0].params.val 5#u32
private def destination : FullSsa.Edge := ⟨CoreToFullSsa.blockPc fn 0 2, [(3, .param 7)]⟩
private def writes : List (Nat × FullVal) := [(3, caughtValue)]

/-- Fixture core: claims no program (`LIFT-PLACEMENT-ORIGIN` is vacuous for it). -/
local instance progOfLiftCatchLandingExample : LiftMixed.ProgOf (core) := ⟨none⟩

private def placement : FramePlacement core
    { sourceCaught.frame with regs := sourceCaught.frame.regs.write 0 caughtValue }
    { resumedFrame fn 0 2#u32 fn.blocks.val[2] targetCaught.frame readerSlot caughtValue writes with
      caught := targetCaught.frame.caught } where
  fn := fn
  lifted := linked
  context := context
  block := 2#usize
  bytecode := 7#usize
  state := cursor
  base := 0
  offset := 0
  current := 3#u32
  dense := 2#u32
  original := landingRow true
  prefixRow := landingRow false
  row := fn.blocks.val[2]
  entry := fn.blocks.val[0]
  visited := visited
  sameModule := by with_unfolding_all rfl
  sourcePc := by with_unfolding_all rfl
  emission := catch_emits
  active := rfl
  prefixAt := rfl
  originalAt := rfl
  reachable := (visited_rows 3).mp (by change 3#u32 ≠ ssa.verify.NONE; with_unfolding_all decide)
  visitedWidth := rfl
  visitedRows := visited_rows
  rank := by with_unfolding_all rfl
  sourceMod := by with_unfolding_all rfl
  functionMod := by with_unfolding_all rfl
  linked := by with_unfolding_all rfl
  rowAt := rfl
  entryAt := rfl
  instructionPrefix := List.nil_prefix
  widthLower := by decide
  widthUpper := by decide
  offsetEq := rfl
  targetPc := by with_unfolding_all rfl
  registers := by
    constructor
    · intro i within id bound
      change i < 3 at within
      interval_cases i <;> cases bound
      with_unfolding_all rfl
    · intro i within id bound
      change i < 1 at within
      interval_cases i
      cases bound
    · intro i within id bound
      change i < 3 at within
      interval_cases i <;> cases bound
      with_unfolding_all rfl
    · intro i within id bound
      change i < 1 at within
      interval_cases i
      cases bound
    · intro i within id bound
      change i < 0 at within
      omega
    · intro i within id bound
      change i < 0 at within
      omega
  registerWidth := ⟨rfl, by change 4 ≤ U32.max; scalar_tac⟩
  handlers := ⟨.cons ⟨rfl, by with_unfolding_all rfl, rfl⟩ .nil, rfl, rfl⟩
  contextOrigin := fun _ h => nomatch h

/-- All premises of the production catch landing hold together for this
lifted example, including the pending exception on both placement frames. -/
theorem catch_landing_instance : ContinuingSite runtime source target core sourceCaught targetCaught := by
  apply catch_landing
    (runtime := runtime) (source := source) (external := external) (program := target) (core := core)
    (s := sourceCaught) (t := targetCaught)
    (f := fn) (base := 0) (edge := 3#u32) (pad := 2#u32)
    (row := fn.blocks.val[3]) (body := fn.blocks.val[2]) (entry := fn.blocks.val[0])
    (dsts := vec [5#u32]) (dst := 5#u32) (args := vec [5#u32])
    (destination := destination) (writes := writes)
    (handler := sourceHandler) (targetHandler := exceptionEdge.handler) (exc := exception) (slot := 1024)
    (site := placement) (ins := endCatch) (after := afterCatch) (skip := 0#usize) (stop := 10#usize)
  all_goals first
    | exact catch_dispatch
    | with_unfolding_all rfl
    | with_unfolding_all decide
    | exact List.mem_singleton.mpr rfl

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.CatchExample
