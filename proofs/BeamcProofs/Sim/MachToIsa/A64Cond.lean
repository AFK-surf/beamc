import BeamcProofs.Sim.MachToIsa.A64BlockCore

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim

open beamc_core BeamcProofs.A64

private theorem condBits_cmp {c a b r} (h : cmpCond c a b = some r) :
    condBits c = a64Cond c := by
  cases c <;> first | rfl | cases h

theorem a64_float_condition' {order : F64.Comparison} {c : mach.Cond} {r : Bool}
    (h : order.condition c = some r) : condHolds (a64FloatFlags order) (condBits c) = r := by
  cases order <;> cases c <;> simp [F64.Comparison.condition] at h <;> cases h <;> decide

/-- **Flag-source correspondence (AArch64)**: `add` reads Z/V (`adds`, or `subs` of the
negated immediate), `zero` reads Z, `fcmp` the NZCV of `FCMP` (unordered: `VS`). -/
theorem a64_flagSrc_condition {src : FlagSrc} {f : NZCV} {c r}
    (ha : A64FlagSrcAgree src f) (hc : src.condition c = some r) :
    condHolds f (condBits c) = r := by
  cases src with
  | add a b =>
    obtain ⟨hz, hv⟩ := ha
    cases c <;> simp only [FlagSrc.condition, reduceCtorEq] at hc <;> cases hc <;>
      simp [condHolds, condBits, hz, hv]
  | zero v =>
    have hz : f.z = decide (v = 0) := ha
    cases c <;> simp only [FlagSrc.condition, reduceCtorEq] at hc <;> cases hc <;>
      simp [condHolds, condBits, hz]
  | fcmp order =>
    rw [show f = a64FloatFlags order from ha]
    exact a64_float_condition' hc
  | mul ov =>
    change (!f.z) = ov at ha
    cases c <;> simp only [FlagSrc.condition, reduceCtorEq] at hc <;> cases hc <;>
      simp [condHolds, condBits] at ha ⊢ <;> omega

theorem a64_condition {m s c r} (hr : RegsRel m s) (hc : m.condition c = some r) :
    condHolds s.nzcv (condBits c) = r := by
  by_cases hm : c = .MulOvf
  · subst c
    cases hf : m.flags with
    | some _ => simp [MState.condition, hf] at hc
    | none =>
      cases hx : m.xflags with
      | none =>
        simp [MState.condition, hf, hx] at hc
        exact hr.overflow r hc
      | some src =>
        simp [MState.condition, hf, hx] at hc
        exact a64_flagSrc_condition (hr.xflags src hx) hc
  · cases hf : m.flags with
    | none =>
      cases hx : m.xflags with
      | none =>
        rw [MState.condition_cmp m c hm hx, hf] at hc
        cases hc
      | some src =>
        rw [MState.condition_of_xflags m c hm hf hx] at hc
        exact a64_flagSrc_condition (hr.xflags src hx) hc
    | some flags =>
      obtain ⟨a, b⟩ := flags
      rw [MState.condition_of_flags m c hm hf] at hc
      rw [hr.cmp a b hf, condBits_cmp hc]
      exact condHolds_sub _ _ _ _ hc

theorem a64_condition_flip (s : NZCV) (c : mach.Cond) :
    condHolds s (condBits c ^^^ 1) = !(condHolds s (condBits c)) := by
  cases c <;> simp [condHolds, condBits]

end BeamcProofs.Sim
