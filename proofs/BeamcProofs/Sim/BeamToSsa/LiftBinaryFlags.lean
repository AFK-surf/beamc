import Batteries.Tactic.OpenPrivate
import BeamcProofs.Sim.BeamToSsa.LiftBinaryEvalAgree
import BeamcProofs.Frontend.DecodeInstructions
import BeamcCore.Lift.Funs

/-! Binary flag words: the lifter's `bs_flags` and the source decoder's `bitsFlags` give the same
byte order and signedness.

An immediate flag word (`Unsigned`) and the empty list (`Nil`) are proved here. A literal flag
list (`LiteralRef`) needs the lifter to read the whole list; see the `bs_flags` fail-closed check
(E1). -/

set_option maxHeartbeats 400000

namespace BeamcProofs.Sim.BeamToSsa.LiftBinaryFlags

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open Spec
open BeamcProofs.Opt.Extracted
open BeamcProofs.Frontend
open private bitsFlags from BeamcProofs.Frontend.DecodeInstructions

/-- An immediate flag word: the source accepts only the bits `22` (little 2, signed 4,
native 16), so the lifter's `u32` cast keeps the word and both read the same bits. -/
theorem bs_flags_unsigned (self : FnLift) (input : LiftInput) (ctx : Context) (at' : Usize) {v : U64}
    {endian : Endian} {signed : Bool}
    (decoded : bitsFlags ctx (.Unsigned v) = some (endian, signed)) :
    ∃ w : U32, FnLift.bs_flags self input (.Unsigned v) at' = ok (.Ok w) ∧
      CoreToFullSsa.flagEndian w = endian ∧ w.val.testBit 2 = signed := by
  have unfolded : bitsFlags ctx (.Unsigned v) =
      if v.val &&& 22 = v.val then
        some (if v.val.testBit 1 || v.val.testBit 4 then .little else .big, v.val.testBit 2)
      else none := by
    unfold bitsFlags; rfl
  rw [unfolded] at decoded
  by_cases masked : v.val &&& 22 = v.val
  · rw [if_pos masked] at decoded
    simp only [Option.some.injEq, Prod.mk.injEq] at decoded
    obtain ⟨rfl, rfl⟩ := decoded
    have small : v.val < 2 ^ 32 := by
      have : v.val ≤ 22 := by
        rw [← masked]
        exact Nat.and_le_right
      omega
    have cast : (UScalar.cast .U32 v : U32).val = v.val := by
      rw [UScalar.cast_val_eq]
      exact Nat.mod_eq_of_lt (by simpa [UScalarTy.numBits] using small)
    have fits : ¬ v > 4294967295#u64 := by
      intro big
      have : v.val > 4294967295 := big
      omega
    refine ⟨UScalar.cast .U32 v, ?_, ?_, ?_⟩
    · simp only [FnLift.bs_flags, fits, ite_false, lift, bind_ok]
    · rw [LiftBinaryEvalAgree.flagEndian_eq, cast]
    · rw [cast]
  · rw [if_neg masked] at decoded
    cases decoded

/-- The empty flag list: big-endian, unsigned on both sides. -/
theorem bs_flags_nil (self : FnLift) (input : LiftInput) (ctx : Context) (at' : Usize) {endian : Endian}
    {signed : Bool} (decoded : bitsFlags ctx .Nil = some (endian, signed)) :
    ∃ w : U32, FnLift.bs_flags self input .Nil at' = ok (.Ok w) ∧
      CoreToFullSsa.flagEndian w = endian ∧ w.val.testBit 2 = signed := by
  have unfolded : bitsFlags ctx .Nil = some (.big, false) := by
    unfold bitsFlags; rfl
  rw [unfolded] at decoded
  simp only [Option.some.injEq, Prod.mk.injEq] at decoded
  obtain ⟨rfl, rfl⟩ := decoded
  exact ⟨0#u32, rfl, rfl, rfl⟩

end BeamcProofs.Sim.BeamToSsa.LiftBinaryFlags
