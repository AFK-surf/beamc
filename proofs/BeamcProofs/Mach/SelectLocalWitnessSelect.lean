import BeamcProofs.Mach.SelectLocalWitnessInput
import BeamcProofs.Mach.SelectLocalWitnessPipeline

namespace BeamcProofs.Mach.SelectRefinement.LocalWitness

open Aeneas Aeneas.Std Result BeamcCore.Mach BeamcCore.Opt beamc_core
open scoped BeamcProofs.Mach.SelectRefinement.SelectorEvaluation

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000
set_option cbv.maxSteps 2000000

def machine : mach.PhysMachFunction where
  id := 0#u32
  mod_atom := 0#u32
  fun_atom := 1#u32
  arity := 0#u16
  nparams := 0#u32
  nrets := 1#u32
  frame_size := 0#u32
  saved_csr_mask := 0#u8
  num_labels := 4#u32
  ops := vec [.MovRI 0#u8 383#u64, .Ret, .Trap]
  jump_tables := vec []
  safepoints := vec []
  safepoint_owners := vec []
  regalloc := answerAssignment
  regalloc_source := .Witness
  prims := vec []

attribute [local cbv_opaque] mach.peephole.run mach.peephole.elide_fallthrough_jmps
  mach.forward_spill_loads
open Lean Meta in
private def replayReceipt (e : Expr) (receipt : Name) : MetaM Lean.Meta.Sym.Simp.Result := do
  let proof := mkConst receipt
  let some (_, lhs, rhs) := (← inferType proof).eq? | return .rfl
  if ← withTransparency .all (isDefEq e lhs) then
    return .step rhs proof
  return .rfl

local cbv_simproc ↓ replayPeephole (mach.peephole.run _ _ _ _ _) := fun e =>
  replayReceipt e ``actual_peephole

local cbv_simproc ↓ replayElision (mach.peephole.elide_fallthrough_jmps _) := fun e =>
  replayReceipt e ``actual_elision

local cbv_simproc ↓ replayForwarding (mach.forward_spill_loads _ _ _ _ _) := fun e =>
  replayReceipt e ``actual_forwarding

/-- The nonempty source is selected by the actual entry point. -/
theorem selected_function :
    mach.select_function answerProgram 0#usize .LinuxX86_64 answerWitnesses flags true =
      ok (.Ok machine) := by
  simp only [mach.select_function, mach.select_function_with_match_ctx,
    atFunction, bind_ok, liveRun, websRun, chosenFixture,
    core.result.Result.Insts.CoreOpsTry.branch]
  selector_eval

end BeamcProofs.Mach.SelectRefinement.LocalWitness
