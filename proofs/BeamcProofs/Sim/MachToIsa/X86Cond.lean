import BeamcProofs.Sim.MachToIsa.X86Block

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim

open beamc_core BeamcProofs.X86

theorem x86_condition {m s c r} (hr : RegsRelX86 m s) (hc : m.condition c = some r) :
    x86CondHolds s.flags (condX86 c) = some r := by
  by_cases hm : c = .MulOvf
  · subst c
    change some s.flags.overflow = some r
    rw [hr.overflow r hc]
  · rw [MState.condition_cmp m c hm] at hc
    cases hf : m.flags with
    | none => simp [hf] at hc
    | some flags =>
      obtain ⟨a, b⟩ := flags
      have hcmp : cmpCond c a b = some r := by simpa only [hf, Option.bind_some] using hc
      rw [hr.cmp a b hf]
      exact x86_cond_sub _ _ _ _ hcmp

end BeamcProofs.Sim
