import BeamcProofs.Sim.MachToIsa.X86Block

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim

open beamc_core BeamcProofs.X86

theorem x86_float_condition' {order : F64.Comparison} {c : mach.Cond} {r : Bool}
    (h : order.condition c = some r) :
    x86CondHolds (x86FloatFlags order) (condX86 c) = some r := by
  cases order <;> cases c <;> simp [F64.Comparison.condition] at h <;> cases h <;> decide

/-- **Flag-source correspondence (x86-64)**: every condition a flag source answers is the
x86 condition code on flags agreeing with it (`add`: ZF/OF; `zero`: ZF; `fcmp`: ZF/PF/CF of
`UCOMISD`, unordered included). -/
theorem x86_flagSrc_condition {src : FlagSrc} {f : X86Flags} {c r}
    (ha : X86FlagSrcAgree src f) (hc : src.condition c = some r) :
    x86CondHolds f (condX86 c) = some r := by
  cases src with
  | add a b =>
    obtain ⟨hz, hv⟩ := ha
    cases c <;> simp only [FlagSrc.condition, reduceCtorEq] at hc <;> cases hc <;>
      simp [x86CondHolds, condX86, hz, hv]
  | zero v =>
    have hz : f.zf = some (decide (v = 0)) := ha
    cases c <;> simp only [FlagSrc.condition, reduceCtorEq] at hc <;> cases hc <;>
      simp [x86CondHolds, condX86, hz]
  | fcmp order =>
    change X86Flags at f
    rw [show f = x86FloatFlags order from ha]
    exact x86_float_condition' hc
  | mul ov =>
    change f.overflow = some ov at ha
    cases c <;> simp only [FlagSrc.condition, reduceCtorEq] at hc <;> cases hc <;>
      simpa [x86CondHolds, condX86] using ha

theorem x86_condition {m s c r} (hr : RegsRelX86 m s) (hc : m.condition c = some r) :
    x86CondHolds s.flags (condX86 c) = some r := by
  by_cases hm : c = .MulOvf
  · subst c
    change s.flags.overflow = some r
    cases hf : m.flags with
    | some _ => simp [MState.condition, hf] at hc
    | none =>
      cases hx : m.xflags with
      | none =>
        simp [MState.condition, hf, hx] at hc
        exact hr.overflow r hc
      | some src =>
        simp [MState.condition, hf, hx] at hc
        exact x86_flagSrc_condition (hr.xflags src hx) hc
  · cases hf : m.flags with
    | none =>
      cases hx : m.xflags with
      | none =>
        rw [MState.condition_cmp m c hm hx, hf] at hc
        cases hc
      | some src =>
        rw [MState.condition_of_xflags m c hm hf hx] at hc
        exact x86_flagSrc_condition (hr.xflags src hx) hc
    | some flags =>
      obtain ⟨a, b⟩ := flags
      rw [MState.condition_of_flags m c hm hf] at hc
      rw [hr.cmp a b hf]
      exact x86_cond_sub _ _ _ _ hc

end BeamcProofs.Sim
