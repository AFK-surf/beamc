import BeamcProofs.Sim.SsaToMach.GCBridge

/-!
# Witnesses for `GcPoint` (R10)

`GcPoint` is decided by the extracted `lower_rt.instr_is_safepoint_w` on the function's own
tables, the predicate `lower_rt` allocates safepoints by. A reduction check, the safepoint every F0 function has, is one; a
constant is not.
-/

namespace BeamcProofs.Sim.SsaToMach.GcPointWitness

open Aeneas.Std Result BeamcCore.Opt BeamcCore.LowerRt

/-- A reduction check (F0's `RedsCheck`) is a safepoint, whatever the function's tables. -/
theorem redsCheck_safepoint (f : ssa.SsaFunction) (consts : Slice (Option U64))
    (webs : lower_rt.BsWebs) (cost : U32) :
    lower_rt.instr_is_safepoint_w f consts webs (.RedsCheck cost) = ok true := by
  unfold lower_rt.instr_is_safepoint_w lower_rt.instr_safepoint_count_w lower_rt.bs_inline_class
  split <;> first | rfl | decide | simp

/-- A constant is not. -/
theorem constSmall_not_safepoint (f : ssa.SsaFunction) (consts : Slice (Option U64))
    (webs : lower_rt.BsWebs) (dst : ssa.ValId) (value : I64) :
    lower_rt.instr_is_safepoint_w f consts webs (.ConstSmall dst value) = ok false := by
  unfold lower_rt.instr_is_safepoint_w lower_rt.instr_safepoint_count_w lower_rt.bs_inline_class
  split <;> first | rfl | decide | simp

end BeamcProofs.Sim.SsaToMach.GcPointWitness
