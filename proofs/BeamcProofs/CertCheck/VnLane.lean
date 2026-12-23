import BeamcProofs.CertCheck.BootSrc

/-!
# The walk's value map tags a value with its own lane (UNBOXED-LANE)

`ValLinkV` fixes the value a node of the walk's value map `vn` means, not the lane tag beside it.
`VnLane` fixes the tag. The map is one along a path, so it is enough to have it at the start: the
entry's map (`vnLane_vnOf`, `vnLane_boot`).
-/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.CertCheck.VnLane

open BeamcProofs.SsaSym (Env EnvTyped valLane)
open BeamcProofs.CertCheck.BootSrc (vnOf)

/-- **The value map's lane tag is its value's.** -/
def VnLane (vn : Nat → Option (BeamcCore.Opt.ssa.ValType × BeamcProofs.Spec.FullVal)) : Prop :=
  ∀ i t v, vn i = some (t, v) → t = valLane v

/-- The entry's meanings: a parameter's declared lane is its value's. -/
theorem vnLane_vnOf {f : BeamcCore.Opt.ssa.SsaFunction} {Es : Env} {P : Nat → Prop}
    (envT : EnvTyped f Es) : VnLane (vnOf f Es P) := by
  intro u t v h
  unfold vnOf at h
  split at h
  · split at h
    · rename_i t' x ht hx
      cases h
      exact (envT.1 u t v ht hx).1.symm
    · cases h
  · cases h

/-- The entry's map over the arena's nodes (`bootValNode`). -/
theorem vnLane_boot {A : BeamcProofs.SsaSym.W.WArena}
    {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × BeamcProofs.Spec.FullVal)} (h : VnLane vn) :
    VnLane (BeamcProofs.CertCheck.BootStart.bootValNode A vn) := by
  intro i t v hi
  unfold BeamcProofs.CertCheck.BootStart.bootValNode at hi
  split at hi
  · exact h _ t v hi
  · cases hi

end BeamcProofs.CertCheck.VnLane
