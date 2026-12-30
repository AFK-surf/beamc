/-
`CERT-X86-ONLY`: the certified orchestration refuses every target but linux-x86_64.

`compile_program_with` starts with `certified_target mode target?` (`crates/beamc-core/src/lib.rs`):
in a mode with the `CERTIFIED` bit and a target other than `LinuxX86_64` it returns
`(Err ce, ends)` before reading any input or calling any end, so no run of the extracted
orchestration at the certified mode is `Ok` there, whatever the ends (`Production.ends`, `ends0`).
`compileProgram_certified_nonX86` is the statement `Stmt.certifiedX86Only` of `Top/General.lean`
(`General.certifiedX86Only_all`), through which the AArch64 half of the headline holds
vacuously until the AArch64 backend is proved (SCOPE `TARGET-X86-ONLY`).
-/
import BeamcProofs.Top.Orch

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.Top.Orch
open BeamcCore.Opt BeamcProofs.Top

/-- At the certified mode, `certified_target` accepts only `LinuxX86_64`. -/
theorem certified_target_ok {target : Target}
    (h : BeamcCore.Orch.certified_target certifiedMode target = ok (.Ok ())) :
    target = .LinuxX86_64 := by
  unfold BeamcCore.Orch.certified_target at h
  rw [bind_eq_ok] at h
  obtain ⟨i, hi, h⟩ := h
  rw [bind_eq_ok] at h
  obtain ⟨b, hb, h⟩ := h
  split at h
  · rw [bind_eq_ok] at h
    obtain ⟨_, _, h⟩ := h
    rw [bind_eq_ok] at h
    obtain ⟨_, _, h⟩ := h
    simp at h
  · rename_i hc
    have hi1 : (i != 0#u64) = true := by
      simp only [lift] at hi
      have := Result.ok_injective hi
      subst this
      unfold certifiedMode BeamcCore.Lift.build_mode.CERTIFIED_BUILD BeamcCore.Lift.build_mode.CERTIFIED
        BeamcCore.Lift.build_mode.OPT_VERIFY BeamcCore.Orch.build_mode.CERTIFIED
      decide
    rw [hi1, Bool.true_and] at hc
    have key : ∀ t : Target, t ≠ .LinuxX86_64 →
        core.cmp.PartialEq.ne.trait_default BeamcCore.Orch.Target.Insts.CoreCmpPartialEqTarget t
          BeamcCore.Opt.Target.LinuxX86_64 = ok true := by
      intro t ht
      cases t
      · exact absurd rfl ht
      all_goals
        simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
          BeamcCore.Orch.Target.Insts.CoreCmpPartialEqTarget.eq, read_discriminant,
          BeamcCore.Opt.Target.read_discriminant]
    by_contra hne
    have := Result.ok_injective (hb.symm.trans (key target hne))
    subst this
    exact hc rfl

/-- **`CERT-X86-ONLY`**: the extracted orchestration at the certified mode returns no image for a
target other than linux-x86_64, for any production ends. -/
theorem compileProgram_certified_nonX86 (prod : Production) (raw : List (Slice Std.U8))
    (target : Target) (witness : BeamcCore.Opt.witness.ProgramWitness)
    (h : target ≠ .LinuxX86_64) :
    prod.compileProgram certifiedMode raw target witness = none := by
  unfold Production.compileProgram
  rw [dif_neg]
  rintro ⟨out, e, hrun⟩
  unfold BeamcCore.Orch.compile_program_with at hrun
  rw [bind_eq_ok] at hrun
  obtain ⟨rc, hrc, hrun⟩ := hrun
  rw [bind_eq_ok] at hrun
  obtain ⟨cfc, hcfc, hrun⟩ := hrun
  cases rc
  case Err ce =>
    have hcf' := Result.ok_injective ((branch_err ce).symm.trans hcfc)
    subst hcf'
    simp [residual_err, bind_ok] at hrun
  case Ok u =>
    cases u
    exact h (certified_target_ok hrc)

end BeamcProofs.Top.Orch
