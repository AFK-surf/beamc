import BeamcProofs.Sim.BeamToSsa.LiftEchoRows
import BeamcProofs.Sim.BeamToSsa.LiftLiteral

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture

open Lean Meta
open Aeneas Aeneas.Std BeamcCore.Opt Result
open BeamcCore.Lift
open beamc_core
open BeamcCore.Lift.ssa.program

open scoped Evaluation
open Evaluation (replicateValTypes)

set_option cbv.maxSteps 1200000
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option pp.maxSteps 450
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Opt.Extracted

/-- The parameter rows that the echo, tail-call and non-tail schedules start
from. -/
theorem echoScheduledRowsNamed {state : FnLift}
    (blocks : state.blocks = vec [echoRawEntry, ⟨1#u32, vec [], vec [], .Unreachable⟩, echoRawBefore] := by rfl)
    (types : state.val_types = vec [.Term, .Term] := by rfl) : LiftLiteral.ParamsBelow state := by
  unfold LiftLiteral.ParamsBelow
  rw [blocks, types]
  with_unfolding_all decide

/-- Rows of block parameter registers listed without repetition. -/
theorem slotsDistinct {state : FnLift} (rows : alloc.vec.Vec (alloc.vec.Vec U32))
    (atRows : state.param_regs = rows := by rfl)
    (distinct : ∀ row ∈ rows.val, row.val.Nodup := by with_unfolding_all decide) :
    ∀ row ∈ state.param_regs.val, row.val.Nodup := by
  rw [atRows]
  exact distinct

/-- The two-block start rows: an empty entry row and one register. -/
theorem twoRowsDistinct :
    ∀ row ∈ (vec [vec [], vec [0#u32]] : alloc.vec.Vec (alloc.vec.Vec U32)).val, row.val.Nodup := by
  with_unfolding_all decide

/-- The four-block start rows of the branch example. -/
theorem fourRowsDistinct :
    ∀ row ∈ (vec [vec [], vec [0#u32], vec [], vec []] : alloc.vec.Vec (alloc.vec.Vec U32)).val,
      row.val.Nodup := by
  with_unfolding_all decide

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture
