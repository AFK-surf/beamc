import BeamcCore.Lift.Funs
import BeamcProofs.Sim.BeamToSsa.LiftFixtureData

/-!
# `erlang:get_module_info/1,2` is an OTP BIF (the compiler's table)

The lifter keeps a module's export of a name OTP registers as a BIF out of the program's
exports (`ssa::program::visible_exports`): OTP's loader replaces the module's stub with the BIF,
and calls resolve it BIF first. F0's `module_info/0,1` tail-call `erlang:get_module_info/1,2`;
these two lemmas compute that the extracted `is_otp_bif` accepts both names, so an `erlang`
module in the program never exports them (`LiftVisibleExports.exportId_none_of_shadowed`; the
program's filter is `resolves_to_bif`, which accepts every OTP BIF).

The computation follows the binary search over `BIF_ROWS` (rows 279, 139, 209, 174, 157, 166, 162,
164 and, for arity 2, 165), as `LiftArithmeticGuardsPrepare` does for the arithmetic BIFs.
-/

namespace BeamcProofs.Sim.BeamToSsa.LiftGetModuleInfoBif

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

private theorem bifRow209 :
    ssa.bifs.BIF_ROWS.index_usize 209#usize = ok ⟨toStr "erlang", toStr "list_to_pid", 1#u8⟩ := by
  bif_row

private theorem bifRow174 :
    ssa.bifs.BIF_ROWS.index_usize 174#usize = ok ⟨toStr "erlang", toStr "integer_to_list", 1#u8⟩ := by
  bif_row

private theorem bifRow157 :
    ssa.bifs.BIF_ROWS.index_usize 157#usize = ok ⟨toStr "erlang", toStr "fun_info_mfa", 1#u8⟩ := by
  bif_row

private theorem bifRow166 :
    ssa.bifs.BIF_ROWS.index_usize 166#usize = ok ⟨toStr "erlang", toStr "group_leader", 0#u8⟩ := by
  bif_row

private theorem bifRow162 :
    ssa.bifs.BIF_ROWS.index_usize 162#usize = ok ⟨toStr "erlang", toStr "get_keys", 0#u8⟩ := by
  bif_row

private theorem bifRow164 :
    ssa.bifs.BIF_ROWS.index_usize 164#usize = ok ⟨toStr "erlang", toStr "get_module_info", 1#u8⟩ := by
  bif_row

private theorem bifRow165 :
    ssa.bifs.BIF_ROWS.index_usize 165#usize = ok ⟨toStr "erlang", toStr "get_module_info", 2#u8⟩ := by
  bif_row

attribute [local cbv_opaque] Array.index_usize ssa.bifs.BIF_ROWS

open Lean Meta in
local cbv_simproc ↓ useBifRow (Array.index_usize ssa.bifs.BIF_ROWS _) := fun call => do
  for rowTheorem in #[``bifRow279, ``bifRow139, ``bifRow209, ``bifRow174, ``bifRow157,
      ``bifRow166, ``bifRow162, ``bifRow164, ``bifRow165] do
    let proof := mkConst rowTheorem
    let some (_, input, output) := (← inferType proof).eq? | continue
    if ← withTransparency .all (isDefEq call input) then
      return .step output proof
  return .rfl

private theorem loop1 :
    ssa.bifs.is_otp_bif_loop (toStr "erlang") (toStr "get_module_info") 1#u32 0#usize
      ssa.bifs.BIF_COUNT = ok true := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals conv_lhs => cbv

set_option maxHeartbeats 3000000 in
private theorem loop2 :
    ssa.bifs.is_otp_bif_loop (toStr "erlang") (toStr "get_module_info") 2#u32 0#usize
      ssa.bifs.BIF_COUNT = ok true := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals conv_lhs => cbv

end

/-- `erlang:get_module_info/1` is an OTP BIF. -/
theorem get_module_info1 :
    ssa.bifs.is_otp_bif (toStr "erlang") (toStr "get_module_info") 1#u32 = ok true := by
  rw [ssa.bifs.is_otp_bif]
  exact loop1

/-- `erlang:get_module_info/2` is an OTP BIF. -/
theorem get_module_info2 :
    ssa.bifs.is_otp_bif (toStr "erlang") (toStr "get_module_info") 2#u32 = ok true := by
  rw [ssa.bifs.is_otp_bif]
  exact loop2

/-- `erlang:get_module_info/1` resolves BIF first (`resolves_to_bif`). -/
theorem get_module_info1_resolves :
    ssa.bifs.resolves_to_bif (toStr "erlang") (toStr "get_module_info") 1#u32 = ok true := by
  unfold ssa.bifs.resolves_to_bif
  rw [get_module_info1, bind_ok]
  rfl

/-- `erlang:get_module_info/2` resolves BIF first (`resolves_to_bif`). -/
theorem get_module_info2_resolves :
    ssa.bifs.resolves_to_bif (toStr "erlang") (toStr "get_module_info") 2#u32 = ok true := by
  unfold ssa.bifs.resolves_to_bif
  rw [get_module_info2, bind_ok]
  rfl

end BeamcProofs.Sim.BeamToSsa.LiftGetModuleInfoBif
