import BeamcProofs.CertCheck.SegprodAbsorbStep

/-!
# The producer's label table at a jump (SEGPROD `LabelPosOK`, P4)

Every call the walk records reads `produce`'s table, which meets `LP` (SegprodLinkWalk:
`produce_label_lp`, carried by `Inv.lp` and `Absorb.goto`'s `lp`). With the function's labels
below its label count (`LabelsBelow`: the certificate checker's `ProgOk.labels` check, `cert.rs`
why 54), the table's entry for a label the function binds is that label's position
(`labelPosOK_of_lp`), the premise of `absorb_jmp_step`.
-/

open Aeneas Aeneas.Std
open BeamcCore.CertCheck

namespace BeamcProofs.CertCheck.SegprodTrace

/-- **`LP` gives `LabelPosOK`** for a function whose labels are below its label count. -/
theorem labelPosOK_of_lp {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    (h : LP mf p.label_pos) (below : LabelsBelow mf) (l : U32) : LabelPosOK p mf l := by
  intro hne ⟨k, hk⟩
  unfold labelAt at hne ⊢
  split at hne
  · rename_i x hx
    have hne' : x ≠ mach_verify.segprod.NOPOS := fun e => hne (congrArg _ e)
    obtain ⟨l', hl', hv⟩ := h.2 l.val x hx hne'
    have hlb := below k l hk
    have hlen : l.val < p.label_pos.val.length := (List.getElem?_eq_some_iff.mp hx).1
    rcases hv with hv | hv
    · have : l' = l := UScalar.eq_of_val_eq hv
      subst this
      exact hl'
    · have := h.1
      omega
  · exact absurd rfl hne

end BeamcProofs.CertCheck.SegprodTrace
