import BeamcProofs.CertCheck.SegprodLink
import BeamcProofs.RouteB.E2.ApplyMfaProd

/-! # A tail resolver call (SEGPROD, P4)

`segprod`'s `TailMfa` arm (`CallFunc` on the packed resolver, returning `Done`) pushes three steps
in one call. Like every call it is entered at the first of them (`Inv.ent`), the `Barrier`
(`TailFirst.tail_steps`). -/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.CertCheck.SegprodTrace

open BeamcCore.CertCheck

variable {mf : BeamcCore.Mach.mach.PhysMachFunction} {sigs : Slice (U32 × U32)}
  {atoms : Slice String}

/-- A tail resolver call: `CallFunc` on the packed resolver thunk, returning `Done`. -/
def TailCall (c : Call mf sigs atoms) : Prop :=
  c.r = .Ok .Done ∧ ∃ (func k : U32),
    mach_verify.segprod.THUNK_APPLY_MFA_PACKED = ok func ∧ c.op = .CallFunc func k

end BeamcProofs.CertCheck.SegprodTrace
