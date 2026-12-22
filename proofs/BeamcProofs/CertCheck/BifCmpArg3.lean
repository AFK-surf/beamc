import BeamcProofs.CertCheck.BifCmpEff
import BeamcProofs.RouteB.E2.T14MakeFunCall

/-!
# BIFCMP-ARG3-CONST: argument 3 of the comparison holds the constant the producer read

`one_op` takes the kind of a `CallRt BifCmp` from the constant `const_before` finds for argument 3.
`BifCmpEff.cohAtP_bifcmp_producer` asks that the register holds that constant at the call (`h3`).
`arg3_const` gives it on every straight-line run into the call from the op the look-back found
(`LookBack.const_before_sound`, and #1967's `lineRun_keeps`): no op between writes the register, and
none is a label or a call.
-/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.CertCheck.BifCmpArg3

open BeamcCore.CertCheck
open BeamcProofs.RouteB.E2 (LineRun NoWriter const_before_sound machStep_movRI lineRun_keeps)

/-- **BIFCMP-ARG3-CONST** (`h3` of `cohAtP_bifcmp_producer`): from the `MovRI` the look-back found (the
call itself when it found none), every straight-line run into the call leaves the constant in argument
3's register. No op between the two writes that register (`NoWriter`), so none is a label or a call:
what the composition cuts the run from the trace by (MAKEFUN-CALL-RUN (a)). -/
theorem arg3_const {args : List Std.U8} {mf : BeamcCore.Mach.mach.PhysMachFunction} {pos : Usize} :
    ∃ j, j ≤ pos.val ∧
      (j = pos.val ∨ ∃ r ex, mf.ops.val[j]? = some (.MovRI r ex) ∧ NoWriter mf r (j + 1) pos.val) ∧
      ∀ (st : Nat → BeamcProofs.Sim.MState) (m : BeamcProofs.Sim.MState),
        LineRun mf.ops.val st j pos.val → m = st pos.val → ∀ r ex, args[3]? = some r →
          mach_verify.segprod.const_before mf pos r = ok (some ex) →
          m.regs r.val = BitVec.ofNat 64 ex.val := by
  by_cases h : ∃ r ex, args[3]? = some r ∧
      mach_verify.segprod.const_before mf pos r = ok (some ex)
  · obtain ⟨r, ex, hr, hc⟩ := h
    obtain ⟨j, hj, hop, nw⟩ := const_before_sound hc
    refine ⟨j, hj.le, .inr ⟨r, ex, hop, nw⟩, fun st m run hm r' ex' hr' hc' => ?_⟩
    rw [hr] at hr'
    obtain rfl := Option.some.inj hr'
    rw [hc] at hc'
    obtain rfl := Option.some.inj (Result.ok_injective hc')
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hj)
    have hd' : pos.val = (j + 1) + d := hd
    have s := machStep_movRI (run.step j le_rfl hj) (by rw [run.pc j le_rfl hj.le]; exact hop)
    rw [hm]
    rw [hd'] at nw run ⊢
    rw [(lineRun_keeps d (run.mono (Nat.le_succ j)) nw).trans s]
    show ex.bv = BitVec.ofNat 64 ex.bv.toNat
    simp
  · exact ⟨pos.val, le_rfl, .inl rfl, fun st m _ _ r ex hr hc => absurd ⟨r, ex, hr, hc⟩ h⟩

end BeamcProofs.CertCheck.BifCmpArg3
