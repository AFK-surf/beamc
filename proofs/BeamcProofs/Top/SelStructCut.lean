import BeamcProofs.CertCheck.ProgOfMach
import BeamcProofs.Top.CutCtxOf
import BeamcProofs.Top.CutStmt
import BeamcProofs.Top.SelFactsX86

/-!
# CUT-STRUCT-UNCHECKED: `SelStructX86` from an accepted CUT check (V1b)

The structural facts of the selected program the x86-64 native hop reads (`SelStructX86`), from
`check_program_cut` accepting it: the strict route's `selFactsX86_of_compileSpec` for a CUT build.
`selStructX86_of_run` states it for a CUT run: `ComposeCut.composeCut_of` reads it there.
-/

open Aeneas Aeneas.Std

namespace BeamcProofs.Top.General

open beamc_core
open BeamcCore.Opt
open BeamcCore.CertCheck
open BeamcProofs.Sim BeamcProofs.Sim.MachEv BeamcProofs.Sim.F0 BeamcProofs.Sim.F0.CertCheck
open BeamcProofs.Sim.F0.CertBridge
open BeamcProofs.CertCheck.StructProg

/-- Every selected function passes `check_func_struct`: the hop's structural facts. -/
theorem selStructX86_of_progStruct {low : BeamcCore.Mach.lower_rt.LowProgram}
    {mach : BeamcCore.Mach.mach.PhysMachProgram} (h : ProgStruct low mach) : SelStructX86 mach where
  csrRows g f hf := by
    have hm : BeamcProofs.Top.ProgOfImageX86.isCsrMask = isCsrMask := by
      funext r; unfold BeamcProofs.Top.ProgOfImageX86.isCsrMask isCsrMask; rfl
    unfold BeamcProofs.Top.ProgOfImageX86.CsrMaskRowsAt
    rw [hm]
    exact h.csrRows g f hf
  hmask := h.hmask
  hfr := h.hfr
  hreg := h.hreg
  hpreg := h.hpreg
  hfreg := h.hfreg
  hleaSym := h.hleaSym
  depth hf := h.depth_of_funcs hf
  pinned hf := h.pinned_of_funcs hf
  regLt hf := h.regLt_of_funcs hf
  frameFits hframe hmask := h.frameFits_of_frames hframe hmask
  frameOk hin hP := h.frameOk_of_mfIn hin hP
  movesJump hin hP := h.movesJump_of_mfIn hin hP

/-- **An accepted `check_program_cut` on x86-64** gives them. -/
theorem selStructX86_of_cut {low : BeamcCore.Mach.lower_rt.LowProgram}
    {mach : BeamcCore.Mach.mach.PhysMachProgram} {certs : Slice BeamcCore.Opt.certfmt.Cert}
    {k : Std.Usize}
    (h : certcheck_mach.path_check.check_program_cut low .LinuxX86_64 mach certs =
      .ok (k, BeamcCore.CertCheck.opt_verify.VALID)) : SelStructX86 mach :=
  selStructX86_of_progStruct (BeamcProofs.Top.CutCtxOf.progStruct_of_cut h)

/-- **A CUT run on x86-64** gives them (`CompileSpec.cutChecked`). -/
theorem selStructX86_of_run {prod : BeamcProofs.Top.Production} {raw : List (Slice Std.U8)}
    {witness : BeamcCore.Opt.witness.ProgramWitness} {st : BeamcProofs.Top.Stages}
    {img : BeamcProofs.Top.Image}
    (run : CertifiedRunCut prod raw .LinuxX86_64 witness st img) : SelStructX86 st.mach := by
  obtain ⟨_, -, fi, code, h, hv⟩ := run.cutChecked
  have e : code = BeamcCore.CertCheck.opt_verify.VALID := by
    have e1 : code = BeamcCore.Orch.opt_verify.VALID := by simpa using hv
    rw [e1]
    first
    | rfl
    | (unfold BeamcCore.Orch.opt_verify.VALID BeamcCore.CertCheck.opt_verify.VALID <;> rfl)
  subst e
  exact selStructX86_of_cut h

end BeamcProofs.Top.General
