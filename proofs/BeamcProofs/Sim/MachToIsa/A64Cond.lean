import BeamcProofs.Sim.MachToIsa.A64BlockCore

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim

open beamc_core BeamcProofs.A64

private theorem condBits_cmp {c a b r} (h : cmpCond c a b = some r) :
    condBits c = a64Cond c := by
  cases c <;> first | rfl | cases h

theorem a64_condition {m s c r} (hr : RegsRel m s) (hc : m.condition c = some r) :
    condHolds s.nzcv (condBits c) = r := by
  by_cases hm : c = .MulOvf
  · subst c
    exact hr.overflow r hc
  · rw [MState.condition_cmp m c hm] at hc
    cases hf : m.flags with
    | none => simp [hf] at hc
    | some flags =>
      obtain ⟨a, b⟩ := flags
      have hcmp : cmpCond c a b = some r := by simpa only [hf, Option.bind_some] using hc
      rw [hr.cmp a b hf, condBits_cmp hcmp]
      exact condHolds_sub _ _ _ _ hcmp

theorem a64_condition_flip (s : NZCV) (c : mach.Cond) :
    condHolds s (condBits c ^^^ 1) = !(condHolds s (condBits c)) := by
  cases c <;> simp [condHolds, condBits]

end BeamcProofs.Sim
