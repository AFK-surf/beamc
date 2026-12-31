/- Observe the yield transfer provided by an instruction-level reduction check. -/
import BeamcProofs.Sim.EndToEnd.Observe
import BeamcProofs.Sim.MachToIsa.A64Reds
import BeamcProofs.Sim.MachToIsa.X86Reds

namespace BeamcProofs.Sim.EndToEnd

open Spec.Mach (Obs)

theorem a64_yield_path {code s c slow t} {k : Convention (a64LTS code)}
    (hc : A64Reduction code s c true slow)
    (hmark : ∀ mid, (a64LTS code).step s none mid → (a64LTS code).step mid none slow →
      k.result s = none ∧ k.result mid = none ∧
      k.mark (k.pc s) (k.pc mid) = none ∧ k.mark (k.pc mid) (k.pc slow) = some .yield)
    (hr : BytePath (a64LTS code) k slow [] t) : BytePath (a64LTS code) k s [.yield] t := by
  obtain ⟨mid, ha, hb⟩ := a64_reduction_steps hc
  obtain ⟨hs, hm, hq, hy⟩ := hmark mid ha hb
  exact debit_branch_resume ha hb hs hm hq hy hr

theorem x86_yield_path {code s c slow t} {k : Convention (x86LTS code)}
    (hc : X86Reduction code s c true slow)
    (hmark : ∀ mid, (x86LTS code).step s none mid → (x86LTS code).step mid none slow →
      k.result s = none ∧ k.result mid = none ∧
      k.mark (k.pc s) (k.pc mid) = none ∧ k.mark (k.pc mid) (k.pc slow) = some .yield)
    (hr : BytePath (x86LTS code) k slow [] t) : BytePath (x86LTS code) k s [.yield] t := by
  obtain ⟨mid, ha, hb⟩ := x86_reduction_steps hc
  obtain ⟨hs, hm, hq, hy⟩ := hmark mid ha hb
  exact debit_branch_resume ha hb hs hm hq hy hr

/-- Zero after native debit agrees with exhaustion on the next reference tick. -/
theorem debit_yield_iff (reds cost : Nat) :
    reds < cost ↔ (reds : Int) + 1 ≤ (cost : Int) := by omega

end BeamcProofs.Sim.EndToEnd
