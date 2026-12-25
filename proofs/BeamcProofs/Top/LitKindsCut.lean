import BeamcProofs.Top.LitValue
import BeamcProofs.Top.CutCtxOf
import BeamcProofs.CertCheck.LitSlice
import BeamcProofs.Sim.F0.CertBridgeLitKinds

/-!
# The kinds of every literal a `LeaSym` names, on the CUT-SWITCH route

`nativeMachEv_x86_sel` takes `litKinds`, the conclusion of the strict route's `litKinds_of_strict`
(`Top/LitSeesRun.lean`). An accepted `check_function_cut` passed `literal_lea_ok` (`CUT_LITERAL_LEA`),
so every literal's `LeaSym` names a literal of admitted kinds (`CertCheck/LitSlice.lean`).
-/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.Top.General

open BeamcCore.Opt BeamcCore.Mach
open BeamcProofs.Top
open BeamcProofs.Ssa (bind_eq_ok vidx_ok)
open BeamcProofs.Top.LitValue (LitKindsCovered)

/-- `check_function_cut` accepting function `fi` passed `literal_lea_ok`. -/
theorem literalLeaOk_of_checkFunctionCut {low : lower_rt.LowProgram} {target : Target}
    {mach : mach.PhysMachProgram} {certs : Slice certfmt.Cert} {sigs : Slice (Std.U32 × Std.U32)}
    {fi : Std.Usize} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.check_function_cut low target mach certs sigs
      fi = ok BeamcCore.CertCheck.opt_verify.VALID)
    (hmf : mach.functions.val[fi.val]? = some mf) :
    BeamcCore.CertCheck.mach_verify.cert.literal_lea_ok low target mf = ok true := by
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.check_function_cut at h
  obtain ⟨lf, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨mf', hmf', h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨hi, e⟩ := vidx_ok _ _ _ hmf'
  rw [List.getElem?_eq_getElem hi, ← e] at hmf
  cases hmf
  dsimp only at h
  split at h
  · exact absurd (Result.ok_injective h) CutCtxOf.valid_ne_noCert
  obtain ⟨b, hb, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · rename_i hbt
    subst hbt
    exact hb
  · exact absurd (Result.ok_injective h) CutCtxOf.valid_ne_literalLea

/-- `litKinds_of_strict`'s conclusion from an accepted `check_program_cut`. -/
theorem litKinds_of_cut {st : Stages} {certs : Slice certfmt.Cert} {fi : Std.Usize}
    (hcut : BeamcCore.CertCheck.certcheck_mach.path_check.check_program_cut st.low .LinuxX86_64
      st.mach certs = .ok (fi, BeamcCore.CertCheck.opt_verify.VALID))
    (lowLits : st.low.literals = st.optimized.literals) :
    ∀ (g : Nat) (mf : mach.PhysMachFunction), st.mach.functions.val[g]? = some mf →
      ∀ (k : Nat) (d : Std.U8) (lit : Std.U32),
      mf.ops.val[k]? = some (.LeaSym d (.Literal lit)) →
      LitKindsCovered (loweredProgram st.optimized st.low) lit.val := by
  intro g mf hmf k d lit hop
  obtain ⟨sigs, -, hall⟩ := CutCtxOf.checkFunctionCut_of_checkProgramCut hcut
  obtain ⟨gg, hgg, hc⟩ := hall g (List.getElem?_eq_some_iff.mp hmf).1
  obtain ⟨_, -, ops⟩ :=
    CertCheck.LitSlice.literal_lea_kinds (literalLeaOk_of_checkFunctionCut hc (hgg ▸ hmf))
  apply Sim.F0.LitKinds.litKindsCovered_of_ok
  have e : (alloc.vec.Vec.deref (loweredProgram st.optimized st.low).literals) =
      alloc.vec.Vec.deref st.low.literals := by
    simp [loweredProgram, lowLits]
  rw [e]
  exact (ops k _ hop d lit rfl).2

end BeamcProofs.Top.General
