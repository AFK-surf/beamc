import BeamcProofs.CertCheck.SegprodAbsorbStep

/-!
# The producer's label table (SEGPROD `LabelPosOK`, P4)

`produce` fills `label_pos` by one scan of the function's ops (`produce_loop0`, `segprod.rs`
`label_pos[l] = i` for each `Label l` at `i`), from a table of `NOPOS`. **`LP v lp`**: every entry
that is not `NOPOS` is the position of a `Label` with that id. The scan keeps it
(`produce_loop0_lp`), so the table the producer's calls read meets `LabelPosOK` at every label
(`labelPosOK_of_lp`), the premise of `absorb_jmp_step`.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.SegprodTrace

open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok)

/-- **`LP` gives `LabelPosOK`** for a product whose table meets `LP` on the function's ops. -/
theorem labelPosOK_of_lp {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    (h : LP mf.ops p.label_pos) (l : U32) : LabelPosOK p mf l := by
  intro hne
  unfold labelAt at hne ⊢
  split at hne
  · rename_i x hx
    have hne' : x ≠ mach_verify.segprod.NOPOS := fun e => hne (congrArg _ e)
    obtain ⟨l', hl', hv⟩ := h l.val x hx hne'
    have : l' = l := UScalar.eq_of_val_eq hv
    subst this
    exact hl'
  · exact absurd rfl hne

end BeamcProofs.CertCheck.SegprodTrace
