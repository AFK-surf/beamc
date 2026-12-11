/-
**The reduction model holds on the F0 image's real bytes.** Every reduction site the certified
image annotates (`imgF0.redsSites`, `imgF0A64.redsSites`: both `[(12, 1), (64, 1)]`) is a
reduction check of the native model (`x86RedsBackend.check` / `a64RedsBackend.check`) from every
state standing there, whichever way its branch goes:

* x86-64: `49 83 EE 01` (`sub r14, 1`) then `7E 1B` / `7E 1F` (`jle rel8`, after `x86_relax`),
  the `X86Reduction8` form (`x86Reduction8_of`);
* AArch64: `subs x27, x27, #1` then `b.le` (`A64Reduction`, `a64Reduction_of`). The AArch64 image
  is the encoder's own output; the trace has no AArch64 build to check it against (RunDataA64).

This is the obligation `Obligations.redsSites` (a site the model annotates is a check) on F0, by
evaluation on the bytes. Only the x86-64 witness may close the `redsSites` field of the wiring:
`f0_reds_sites_a64` counts toward no number until the AArch64 image is checked against a build.
-/
import BeamcProofs.Top.F0.RunDataA64
import BeamcProofs.Sim.MachToIsa.X86Reds
import BeamcProofs.Sim.MachToIsa.A64Reds

open Aeneas Aeneas.Std

namespace BeamcProofs.Top.F0.RedsSitesWitness

set_option maxRecDepth 100000

open beamc_core BeamcProofs BeamcProofs.X86 BeamcProofs.Sim BeamcProofs.Top.F0.RunData

/-- The F0 sites, both targets. -/
private theorem sites_of {t : CompiledTables} (h : t.redsSites = some [(12, 1), (64, 1)])
    {p c : Nat} (site : (Image.ofCompiled t).redsSites p = some c) :
    (p = 12 ∨ p = 64) ∧ c = 1 := by
  change (((t.redsSites.getD []).find? (fun s => s.1 == p)).map (·.2)) = some c at site
  rw [h] at site
  by_cases h12 : p = 12
  · subst h12; simp at site; exact ⟨Or.inl rfl, site⟩
  · by_cases h64 : p = 64
    · subst h64; simp at site; exact ⟨Or.inr rfl, site⟩
    · simp [List.find?, Ne.symm h12] at site
      obtain ⟨a, site⟩ := site
      split at site
      · rename_i hb
        exact absurd (beq_iff_eq.mp hb).symm h64
      · simp at site

/-- **x86-64**: every F0 reduction site is a reduction check from every state there. -/
theorem f0_reds_sites_x86 {p c : Nat} (site : imgF0.redsSites p = some c) (s : X86St)
    (at_ : s.pc = p) : ∃ taken t, X86Reduction imgF0.text s c taken t := by
  obtain ⟨p12 | p64, rfl⟩ := sites_of (t := CompiledData.tablesF0) rfl site
  · subst p12
    exact x86Reduction8_of (first := [73#u8, 131#u8, 238#u8, 1#u8]) (second := [126#u8, 27#u8])
      (opcode := 0x83) (imm := [1]) (d0 := 27) (by decide) rfl
      ⟨imgF0.text.take 12, imgF0.text.drop 16, by rfl, by rw [at_]; rfl⟩
      (by decide)
      ⟨imgF0.text.take 16, imgF0.text.drop 18, by rfl, by rw [at_]; rfl⟩
      (by decide) ⟨45, by rw [at_]; decide⟩
  · subst p64
    exact x86Reduction8_of (first := [73#u8, 131#u8, 238#u8, 1#u8]) (second := [126#u8, 31#u8])
      (opcode := 0x83) (imm := [1]) (d0 := 31) (by decide) rfl
      ⟨imgF0.text.take 64, imgF0.text.drop 68, by rfl, by rw [at_]; rfl⟩
      (by decide)
      ⟨imgF0.text.take 68, imgF0.text.drop 70, by rfl, by rw [at_]; rfl⟩
      (by decide) ⟨101, by rw [at_]; decide⟩

/-- **AArch64**: every F0 reduction site is a reduction check from every state there. -/
theorem f0_reds_sites_a64 {p c : Nat} (site : imgF0A64.redsSites p = some c) (s : A64St)
    (at_ : s.pc = p) : ∃ taken t, A64Reduction imgF0A64.text s c taken t := by
  obtain ⟨p12 | p64, rfl⟩ := sites_of (t := CompiledData.tablesF0A64) rfl site
  · subst p12
    exact a64Reduction_of (imm := 1) (disp := 7) (w1 := 0xF100077B) (w2 := 0x540000ED)
      (by rw [at_]; decide) (by decide) (by rw [at_]; decide) (by decide) ⟨44, by rw [at_]; decide⟩
  · subst p64
    exact a64Reduction_of (imm := 1) (disp := 8) (w1 := 0xF100077B) (w2 := 0x5400010D)
      (by rw [at_]; decide) (by decide) (by rw [at_]; decide) (by decide) ⟨100, by rw [at_]; decide⟩

end BeamcProofs.Top.F0.RedsSitesWitness
