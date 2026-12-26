import BeamcProofs.CertCheck.SegprodGcSite

/-!
# The producer's register roles (P4)

`produce` accepts only x86-64 (`ERR_TARGET`, `produce_target`), so the register roles `p0.ri` it
runs with (`produce_link`) are `X86_REGS`'s: SP is `rsp` and `ctx` is `r15` (`ri_of_produce`).
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.SegprodRi

open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.Sim.MachEv (Arch)

variable {mf : BeamcCore.Mach.mach.PhysMachFunction} {sigs : Slice (U32 × U32)}
  {atoms : Slice String}

/-- **`produce` accepts only x86-64** (`ERR_TARGET`). -/
theorem produce_target {ar arF : BeamcCore.Opt.ssa_sym.sym.Arena} {target : BeamcCore.Opt.Target}
    {nb : Usize} {cuts : Slice (U32 × U32)} {out : mach_verify.segprod.SegOut}
    (h : mach_verify.segprod.produce ar mf target nb cuts sigs atoms = ok (.Ok out, arF)) :
    target = .LinuxX86_64 := by
  unfold mach_verify.segprod.produce at h
  obtain ⟨b, hb0, h⟩ := (bind_eq_ok _ _ _).mp h
  by_cases hb : b = true
  · rw [if_pos hb] at h; simp at h
  · cases target
    · rfl
    all_goals
      exfalso
      apply hb
      simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
        Target.Insts.CoreCmpPartialEqTarget, Target.Insts.CoreCmpPartialEqTarget.eq,
        read_discriminant, BeamcCore.Opt.Target.read_discriminant] at hb0
      first
        | exact hb0.symm
        | (subst hb0; rfl)
        | simp_all


/-- **The producer's registers** (`produce` with its `p0`, `produce_link`): `rsp` and `r15`. -/
theorem ri_of_produce {ar arF : BeamcCore.Opt.ssa_sym.sym.Arena} {target : BeamcCore.Opt.Target}
    {nb : Usize} {cuts : Slice (U32 × U32)} {out : mach_verify.segprod.SegOut} {p0 : mach_verify.segprod.Prod}
    (h : mach_verify.segprod.produce ar mf target nb cuts sigs atoms = ok (.Ok out, arF))
    (hri : ∃ ri, BeamcCore.CertCheck.mach.reg_info target = ok ri ∧
      mach_verify.segprod.regs_of ri = ok p0.ri) :
    p0.ri.sp.val = Arch.x86.spReg ∧ p0.ri.ctx.val = Arch.x86.ctxReg := by
  have ht := produce_target h
  subst ht
  obtain ⟨ri, h1, h2⟩ := hri
  have hx : BeamcCore.CertCheck.mach.reg_info .LinuxX86_64 = ok beamc_core.mach.X86_REGS := rfl
  rw [hx] at h1
  have e : ri = beamc_core.mach.X86_REGS := (Result.ok_injective h1).symm
  subst e
  obtain ⟨-, hs, hc⟩ := SegprodGcSite.ri_x86 h2
  exact ⟨hs, hc⟩


end BeamcProofs.CertCheck.SegprodRi
