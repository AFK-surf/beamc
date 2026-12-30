import BeamcProofs.Sim.BeamToSsa.LiftFixtureData

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TryCall

open Aeneas Aeneas.Std Result BeamcCore.Lift
open scoped LiftOptimizedEcho.Fixture.Evaluation

set_option cbv.maxSteps 1200000
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

local macro "bif_row" : tactic =>
  `(tactic| (simp only [Array.index_usize, Array.getElem?_Usize_eq, ssa.bifs.BIF_ROWS,
    Array.make_val]; with_unfolding_all rfl))

private theorem bifRow279 :
    ssa.bifs.BIF_ROWS.index_usize 279#usize =
      ok ⟨toStr "erlang", toStr "seq_trace_print", 2#u8⟩ := by
  bif_row

private theorem bifRow139 :
    ssa.bifs.BIF_ROWS.index_usize 139#usize =
      ok ⟨toStr "erlang", toStr "error", 2#u8⟩ := by
  bif_row

private theorem bifRow69 :
    ssa.bifs.BIF_ROWS.index_usize 69#usize =
      ok ⟨toStr "erlang", toStr "=<", 2#u8⟩ := by
  bif_row

private theorem bifRow34 :
    ssa.bifs.BIF_ROWS.index_usize 34#usize =
      ok ⟨toStr "code", toStr "reset_coverage", 1#u8⟩ := by
  bif_row

private theorem bifRow52 :
    ssa.bifs.BIF_ROWS.index_usize 52#usize =
      ok ⟨toStr "erl_debugger", toStr "toggle_instrumentations", 1#u8⟩ := by
  bif_row

private theorem bifRow61 :
    ssa.bifs.BIF_ROWS.index_usize 61#usize =
      ok ⟨toStr "erlang", toStr "-", 1#u8⟩ := by
  bif_row

private theorem bifRow57 :
    ssa.bifs.BIF_ROWS.index_usize 57#usize =
      ok ⟨toStr "erlang", toStr "*", 2#u8⟩ := by
  bif_row

private theorem bifRow59 :
    ssa.bifs.BIF_ROWS.index_usize 59#usize =
      ok ⟨toStr "erlang", toStr "+", 2#u8⟩ := by
  bif_row

attribute [local cbv_opaque] Array.index_usize ssa.bifs.BIF_ROWS

open Lean Meta in
local cbv_simproc ↓ useBifRow (Array.index_usize ssa.bifs.BIF_ROWS _) := fun call => do
  for rowTheorem in #[``bifRow279, ``bifRow139, ``bifRow69, ``bifRow34,
      ``bifRow52, ``bifRow61, ``bifRow57, ``bifRow59] do
    let proof := mkConst rowTheorem
    let some (_, input, output) := (← inferType proof).eq? | continue
    if ← withTransparency .all (isDefEq call input) then
      return .step output proof
  return .rfl

theorem plus_is_otp_bif :
    ssa.bifs.is_otp_bif (toStr "erlang") (toStr "+") 2#u32 = ok true := by
  rcases System.Platform.numBits_eq with bits | bits <;>
    (conv_lhs => cbv)

namespace PlusBifEvaluation

attribute [scoped cbv_opaque] ssa.bifs.is_otp_bif_loop

open Lean Meta in
scoped cbv_simproc ↓ usePlusLookup (ssa.bifs.is_otp_bif_loop _ _ _ _ _) := fun call => do
  let proof := mkConst ``plus_is_otp_bif
  let some (_, input, output) := (← inferType proof).eq? | return .rfl
  unless ← withTransparency .all (isDefEq call input) do return .rfl
  return .step output proof

end PlusBifEvaluation

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TryCall
