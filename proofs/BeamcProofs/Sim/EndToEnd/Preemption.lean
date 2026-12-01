/- Lift extracted verifier evidence through allocated control to decoded instructions. -/
import BeamcProofs.Sim.EndToEnd.Rank
import BeamcProofs.Sim.SsaToMach.Preemption
import BeamcProofs.Sim.MachToIsa.RedsBridge

namespace BeamcProofs.Sim.EndToEnd

open Aeneas Aeneas.Std
open Spec.Mach
abbrev VerifiedFunction := BeamcCore.Opt.ssa.SsaFunction

def Verified (f : VerifiedFunction) : Prop := BeamcCore.Opt.ssa.verify.verify_code f = Aeneas.Std.Result.ok 0#u8

theorem a64_verified_quiet {p : Spec.Ssa.Program} {l : SsaToMach.Placement} {fid : Nat}
    {f : VerifiedFunction} (hcfg : SsaToMach.CfgProjection p fid f) (hv : Verified f)
    {code costs} (hcost : ∀ pc c, costs pc = some c → 1 ≤ c)
    (hp : PhaseProjection (SsaToMach.localRedsMachine (SsaToMach.lower p l) fid)
      ((a64RedsBackend code).machine costs)) :
    ∃ R, ∀ {addr m s s' n reds₀}, A64Match addr m s → redsNat (m.regs 27) = reds₀ →
      QuietRun ((a64RedsBackend code).machine costs) n s s' →
      ∃ insns, insns ≤ 2 * (reds₀ * (R + 1) + R) ∧ InstructionRun (a64LTS code) insns s s' := by
  obtain ⟨R, ⟨cert⟩⟩ := SsaToMach.lower_reduction_certificate (l := l) hcfg hv
  refine ⟨hp.bound R, fun {addr m s s' n reds₀} hr hb hrun => ?_⟩
  simpa only [hb] using a64_quiet_instructions hcost (hp.liftCertificate cert) hr hrun

theorem x86_verified_quiet {p : Spec.Ssa.Program} {l : SsaToMach.Placement} {fid : Nat}
    {f : VerifiedFunction} (hcfg : SsaToMach.CfgProjection p fid f) (hv : Verified f)
    {code costs} (hcost : ∀ pc c, costs pc = some c → 1 ≤ c)
    (hp : PhaseProjection (SsaToMach.localRedsMachine (SsaToMach.lower p l) fid)
      ((x86RedsBackend code).machine costs)) :
    ∃ R, ∀ {addr m s s' n reds₀}, X86Match addr m s → redsNat (m.regs 14) = reds₀ →
      QuietRun ((x86RedsBackend code).machine costs) n s s' →
      ∃ insns, insns ≤ 2 * (reds₀ * (R + 1) + R) ∧ InstructionRun (x86LTS code) insns s s' := by
  obtain ⟨R, ⟨cert⟩⟩ := SsaToMach.lower_reduction_certificate (l := l) hcfg hv
  refine ⟨hp.bound R, fun {addr m s s' n reds₀} hr hb hrun => ?_⟩
  simpa only [hb] using x86_quiet_instructions hcost (hp.liftCertificate cert) hr hrun

end BeamcProofs.Sim.EndToEnd
