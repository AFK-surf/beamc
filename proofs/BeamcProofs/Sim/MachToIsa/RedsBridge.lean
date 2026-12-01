/- Bound raw ISA instructions during a quiet run starting from a Mach-related state. -/
import BeamcProofs.Sim.MachToIsa.A64Forward
import BeamcProofs.Sim.MachToIsa.X86Forward
import BeamcProofs.Sim.MachToIsa.A64Reds
import BeamcProofs.Sim.MachToIsa.X86Reds

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim

open BeamcProofs.Spec.Mach

theorem a64_quiet_instructions {code costs R addr m s s' n}
    (hcost : ∀ p c, costs p = some c → 1 ≤ c)
    (cert : ReductionCertificate ((a64RedsBackend code).machine costs) R)
    (hmatch : A64Match addr m s) (h : QuietRun ((a64RedsBackend code).machine costs) n s s') :
    ∃ insns, insns ≤ 2 * (redsNat (m.regs 27) * (R + 1) + R) ∧
      InstructionRun (a64LTS code) insns s s' := by
  have hn := (a64RedsBackend code).quiet_bound costs hcost R cert n s s' h
  obtain ⟨insns, hbound, hr⟩ := RedsBackend.expand_quiet (L := a64LTS code) (a64RedsBackend code) costs
    (by rintro _ _ ⟨w, i, hf, hd, _, he⟩; exact a64_step hf hd he)
    (fun _ _ _ he => a64_reduction_steps he) h
  change n ≤ redsNat (s.x 27) * (R + 1) + R at hn
  rw [hmatch.2.regs 27 (by norm_num [A64Reg])] at hn
  exact ⟨insns, by omega, hr⟩

theorem x86_quiet_instructions {code costs R addr m s s' n}
    (hcost : ∀ p c, costs p = some c → 1 ≤ c)
    (cert : ReductionCertificate ((x86RedsBackend code).machine costs) R)
    (hmatch : X86Match addr m s) (h : QuietRun ((x86RedsBackend code).machine costs) n s s') :
    ∃ insns, insns ≤ 2 * (redsNat (m.regs 14) * (R + 1) + R) ∧
      InstructionRun (x86LTS code) insns s s' := by
  have hn := (x86RedsBackend code).quiet_bound costs hcost R cert n s s' h
  obtain ⟨insns, hbound, hr⟩ := RedsBackend.expand_quiet (L := x86LTS code) (x86RedsBackend code) costs
    (by rintro _ _ ⟨bs, i, hf, hd, _, he⟩; exact x86_step hf hd he)
    (fun _ _ _ he => x86_reduction_steps he) h
  change n ≤ redsNat (s.r 14) * (R + 1) + R at hn
  rw [hmatch.2.regs 14 (by decide)] at hn
  exact ⟨insns, by omega, hr⟩

end BeamcProofs.Sim
