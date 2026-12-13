import BeamcCore.Lift.Funs
import BeamcProofs.Sim.BeamToSsa.LiftFixtureData

/-!
# `erlang:display/1` is an OTP BIF (the compiler's table)

The F0 builtin `erlang:display/1` (`Spec/F0Builtins.lean`) resolves BIF first: the extracted
`is_otp_bif` accepts it, so an `erlang` module in the program never exports it
(`LiftVisibleExports.exportId_none_of_shadowed`). The computation follows the binary search over
`BIF_ROWS` (rows 279, 139, 69, 104, 122, 113, 118), as `LiftGetModuleInfoBif` does for
`get_module_info/1,2`.
-/

namespace BeamcProofs.Sim.BeamToSsa.LiftDisplayBif

open Aeneas Aeneas.Std Result BeamcCore.Lift
open scoped BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.Evaluation

set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option cbv.maxSteps 1200000

section

local macro "bif_row" : tactic =>
  `(tactic| (simp only [Array.index_usize, Array.getElem?_Usize_eq, ssa.bifs.BIF_ROWS,
    Array.make_val]; with_unfolding_all rfl))

private theorem bifRow279 :
    ssa.bifs.BIF_ROWS.index_usize 279#usize = ok ⟨toStr "erlang", toStr "seq_trace_print", 2#u8⟩ := by
  bif_row

private theorem bifRow139 :
    ssa.bifs.BIF_ROWS.index_usize 139#usize = ok ⟨toStr "erlang", toStr "error", 2#u8⟩ := by
  bif_row

private theorem bifRow69 :
    ssa.bifs.BIF_ROWS.index_usize 69#usize = ok ⟨toStr "erlang", toStr "=<", 2#u8⟩ := by
  bif_row

private theorem bifRow104 :
    ssa.bifs.BIF_ROWS.index_usize 104#usize = ok ⟨toStr "erlang", toStr "call_on_load_function", 1#u8⟩ := by
  bif_row

private theorem bifRow122 :
    ssa.bifs.BIF_ROWS.index_usize 122#usize = ok ⟨toStr "erlang", toStr "dist_ctrl_get_opt", 2#u8⟩ := by
  bif_row

private theorem bifRow113 :
    ssa.bifs.BIF_ROWS.index_usize 113#usize = ok ⟨toStr "erlang", toStr "decode_packet", 3#u8⟩ := by
  bif_row

private theorem bifRow118 :
    ssa.bifs.BIF_ROWS.index_usize 118#usize = ok ⟨toStr "erlang", toStr "display", 1#u8⟩ := by
  bif_row

attribute [local cbv_opaque] Array.index_usize ssa.bifs.BIF_ROWS

open Lean Meta in
local cbv_simproc ↓ useBifRow (Array.index_usize ssa.bifs.BIF_ROWS _) := fun call => do
  for rowTheorem in #[``bifRow279, ``bifRow139, ``bifRow69, ``bifRow104, ``bifRow122, ``bifRow113, ``bifRow118] do
    let proof := mkConst rowTheorem
    let some (_, input, output) := (← inferType proof).eq? | continue
    if ← withTransparency .all (isDefEq call input) then
      return .step output proof
  return .rfl

private theorem loop1 :
    ssa.bifs.is_otp_bif_loop (toStr "erlang") (toStr "display") 1#u32 0#usize
      ssa.bifs.BIF_COUNT = ok true := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals conv_lhs => cbv

end

/-- `erlang:display/1` is an OTP BIF. -/
theorem display1 :
    ssa.bifs.is_otp_bif (toStr "erlang") (toStr "display") 1#u32 = ok true := by
  rw [ssa.bifs.is_otp_bif]
  exact loop1

/-- `erlang:display/1` resolves BIF first (`resolves_to_bif`). -/
theorem display1_resolves :
    ssa.bifs.resolves_to_bif (toStr "erlang") (toStr "display") 1#u32 = ok true := by
  unfold ssa.bifs.resolves_to_bif
  rw [display1, bind_ok]
  rfl

end BeamcProofs.Sim.BeamToSsa.LiftDisplayBif
