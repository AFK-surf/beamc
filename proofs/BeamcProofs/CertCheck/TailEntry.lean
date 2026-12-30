import BeamcProofs.CertCheck.SegprodLink
import BeamcProofs.RouteB.E2.ApplyMfaProd

/-! # A tail resolver call (SEGPROD, P4)

`segprod`'s `TailMfa` arms (`CallFunc` on the packed resolver, `CallRt ApplyMfa`; returning `Done`) push three steps
in one call. Like every call it is entered at the first of them (`Inv.ent`), the `Barrier`
(`TailFirst.tail_steps`). -/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.CertCheck.SegprodTrace

open BeamcCore.CertCheck

variable {mf : BeamcCore.Mach.mach.PhysMachFunction} {sigs : Slice (U32 × U32)}
  {atoms : Slice String}

/-- A tail resolver call: `CallFunc` on the packed resolver thunk or `CallRt ApplyMfa`, returning `Done`. -/
def TailCall (c : Call mf sigs atoms) : Prop :=
  c.r = .Ok .Done ∧ BeamcProofs.RouteB.E2.ResOp c.op

end BeamcProofs.CertCheck.SegprodTrace
