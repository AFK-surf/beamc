import BeamcProofs.CertCheck.EnvSideLit
import BeamcProofs.Top.LitAddr
import BeamcProofs.Top.NoLiteralLeaCut

/-!
# `LitFacts` on the CUT-SWITCH route (`CutProg.FnOwes.lits`; LIT-NONIMM of the image; B3)

`CutCtx.LitFacts` asks three facts of every literal the image has an address for: its index is a
`U32`, the word there represents its value, and the address is no immediate. An accepted
`check_program_cut` has no literal's `LeaSym` (`CUT_LITERAL_LEA`, 73), so `litAddr` is `none`
everywhere (`litAddr_none_of_cut`) and all three hold with nothing to show.

Whoever lifts 73 replaces this file: `index` is then `litAddr_lt`, `repr` is `litAddr_repr`, and
`ptr` needs a proof from the object check (`lits.rs` `object`: a literal's place has the list or
boxed tag).
-/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.Top.General

open BeamcCore.Opt BeamcCore.Mach
open BeamcProofs.CertCheck.CutWalk (CutCtx)

/-- **No literal has an address in an accepted cut build.** -/
theorem litAddr_none_of_cut {st : Stages} {certs : Slice certfmt.Cert} {fi : Std.Usize}
    (hcut : BeamcCore.CertCheck.certcheck_mach.path_check.check_program_cut st.low .LinuxX86_64
      st.mach certs = .ok (fi, BeamcCore.CertCheck.opt_verify.VALID))
    (dataAddr : String → Option (BitVec 64)) (n : Nat) : litAddr st dataAddr n = none := by
  unfold litAddr
  refine dif_neg ?_
  rintro ⟨l, -, ⟨g, f, k, d, hf, hop⟩, -⟩
  exact NoLiteralLeaCut.noLiteralLea_of_cut hcut rfl g f hf k d l hop

/-- **`LitFacts` of an accepted cut build**, at a walk whose literal addresses are the image's. -/
theorem litFacts_of_cut {World : Type} {X : CutCtx World} {st : Stages}
    {certs : Slice certfmt.Cert} {fi : Std.Usize}
    (hcut : BeamcCore.CertCheck.certcheck_mach.path_check.check_program_cut st.low .LinuxX86_64
      st.mach certs = .ok (fi, BeamcCore.CertCheck.opt_verify.VALID))
    {dataAddr : String → Option (BitVec 64)} (hX : X.litAddr = litAddr st dataAddr) :
    X.LitFacts := by
  have no : ∀ n, X.litAddr n = none := fun n => by rw [hX]; exact litAddr_none_of_cut hcut _ n
  refine ⟨fun n hn => ?_, fun n a v h => ?_, fun n a h => ?_⟩
  · have hn : (X.litAddr n).isSome = true := hn
    rw [no n] at hn; cases hn
  · rw [no n.val] at h; cases h
  · rw [no n.val] at h; cases h

end BeamcProofs.Top.General
