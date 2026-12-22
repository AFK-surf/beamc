import BeamcProofs.Top.LitValue
import BeamcProofs.Top.NoLiteralLeaCut

/-!
# The kinds of every literal a `LeaSym` names, on the CUT-SWITCH route

`nativeMachEv_x86_sel` takes `litKinds`, the conclusion of the strict route's `litKinds_of_strict`
(`Top/LitSeesRun.lean`). An accepted `check_program_cut` has no literal's `LeaSym` at all
(`noLiteralLea_of_cut`, `CUT_LITERAL_LEA`), so on the cut route it holds of no op.
-/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.Top.General

open BeamcCore.Opt BeamcCore.Mach
open BeamcProofs.Top
open BeamcProofs.Top.LitValue (LitKindsCovered)

/-- `litKinds_of_strict`'s conclusion from an accepted `check_program_cut`. -/
theorem litKinds_of_cut {st : Stages} {certs : Slice certfmt.Cert} {fi : Std.Usize}
    (hcut : BeamcCore.CertCheck.certcheck_mach.path_check.check_program_cut st.low .LinuxX86_64
      st.mach certs = .ok (fi, BeamcCore.CertCheck.opt_verify.VALID)) :
    ∀ (g : Nat) (mf : mach.PhysMachFunction), st.mach.functions.val[g]? = some mf →
      ∀ (k : Nat) (d : Std.U8) (lit : Std.U32),
      mf.ops.val[k]? = some (.LeaSym d (.Literal lit)) →
      LitKindsCovered (loweredProgram st.optimized st.low) lit.val :=
  fun g mf hmf k d lit hop =>
    absurd hop (NoLiteralLeaCut.noLiteralLea_of_cut hcut rfl g mf hmf k d lit)

end BeamcProofs.Top.General
