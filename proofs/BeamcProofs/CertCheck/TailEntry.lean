import BeamcProofs.CertCheck.SegprodLink
import BeamcProofs.RouteB.E2.ApplyMfaProd

/-! # A tail resolver call and its first step (SEGPROD, P4)

`segprod`'s `TailMfa` arm (`CallFunc` on the packed resolver, returning `Done`) pushes three steps
in one call. Whatever is linked to the call (the walk's pending step, or the arm whose walk it
starts, through the walk's `first`) is linked to the first of them, the `Barrier` at `n` (`n` the
step count at the call's start): the walk enters the call at its `Barrier`. -/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.CertCheck.SegprodTrace

open BeamcCore.CertCheck

variable {mf : BeamcCore.Mach.mach.PhysMachFunction} {sigs : Slice (U32 × U32)}
  {atoms : Slice String}

/-- A tail resolver call: `CallFunc` on the packed resolver thunk, returning `Done`. -/
def TailCall (c : Call mf sigs atoms) : Prop :=
  c.r = .Ok .Done ∧ ∃ (func k : U32),
    mach_verify.segprod.THUNK_APPLY_MFA_PACKED = ok func ∧ c.op = .CallFunc func k

/-- **A tail resolver call is entered at its first step**: the pending step it links gets
`next = n`, and the walk's `first`, if it was not set, becomes `n`. -/
theorem tail_entry {c : Call mf sigs atoms} (ht : TailCall c) :
    (c.prev ≠ opt_verify.seg.NONE → ∀ a, c.pB.steps.val[c.prev.val]? = some a →
      ∃ a', c.pA.steps.val[c.prev.val]? = some a' ∧ a'.next.val = c.pB.steps.val.length) ∧
    (c.first = opt_verify.seg.NONE → c.first'.val = c.pB.steps.val.length) := by
  obtain ⟨hr, func, k, hf, hop⟩ := ht
  have heq := c.eq
  rw [hr, hop] at heq
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, hb, _, _, _, _, _, _, _, hfirst, _, hprev⟩ :=
    BeamcProofs.RouteB.E2.one_op_applyMfaPacked_tail hf heq
  refine ⟨fun hp a ha => ⟨_, hprev hp a ha, hb⟩, fun h0 => ?_⟩
  rw [hfirst, if_pos h0]
  exact hb

end BeamcProofs.CertCheck.SegprodTrace
