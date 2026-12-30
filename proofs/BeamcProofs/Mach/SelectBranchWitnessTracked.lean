import BeamcProofs.Mach.SelectFixtureEval
import BeamcProofs.Sim.SsaToMach.MachLowerLocations

namespace BeamcProofs.Mach.SelectRefinement.BranchWitness

open Aeneas Aeneas.Std Result BeamcCore.Mach beamc_core
open scoped BeamcProofs.Mach.SelectRefinement.SelectorEvaluation

set_option maxRecDepth 4096
set_option maxHeartbeats 2500000
set_option cbv.maxSteps 2000000

private def trackGpr (i : Nat) : Bool := decide (i ≤ 12 ∧ i ≠ 4)

private def trackAny (i : Nat) : Bool := trackGpr i || decide (32 ≤ i ∧ i ≤ 46)

private def mask (predicate : Nat → Bool) : Std.Array Bool 64#usize :=
  Std.Array.from ((List.range 64).map predicate) (by simp)

def anyMask : Std.Array Bool 64#usize := mask trackAny

attribute [local cbv_opaque] mach.register_allowed_loop

private theorem registerAllowed (registers : Slice U8) (reg : U8) :
    mach.register_allowed_loop registers reg 0#usize false =
      ok (decide (reg.val ∈ registers.val.map (·.val))) := by
  change mach.register_allowed registers reg = _
  obtain ⟨allowed, run, membership⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).mp
    (BeamcProofs.Sim.SsaToMach.MachLowerLocations.register_allowed_spec registers reg)
  rw [run]
  cases allowed <;> by_cases member : reg.val ∈ registers.val.map (·.val) <;> simp_all

open Lean Meta in
scoped cbv_simproc ↓ resolveRegister (mach.register_allowed_loop _ _ _ _) := fun e => do
  let #[regs, reg, _, _] := e.getAppArgs | return .rfl
  let proof := mkApp2 (mkConst ``registerAllowed) regs reg
  let some (_, lhs, rhs) := (← inferType proof).eq? | return .rfl
  if ← withTransparency .all (isDefEq e lhs) then
    return .step rhs proof
  return .rfl

private abbrev ri := mach.X86_REGS

theorem tracked :
    mach.peephole.tracked_registers ri.alloc ri.falloc ri.s0 ri.s1 ri.fs0 =
      ok (mask trackGpr, anyMask) := by
  rcases System.Platform.numBits_eq with h | h <;> (conv_lhs => cbv) <;> (conv_rhs => cbv)

end BeamcProofs.Mach.SelectRefinement.BranchWitness
