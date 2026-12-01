/- Resolving a reference to a uniquely defined source label. -/
import BeamcProofs.Sim.MachToIsa.A64History

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim

open beamc_core

theorem A64Emission.label_other {op e st e' st' phaseIn phaseOut} (h : A64Emission op e st e' st' phaseIn phaseOut)
    (l : Std.U32) (hne : op ≠ .Label l) :
    st'.labels.val[l.val]? = st.labels.val[l.val]? := by
  cases h with
  | @label k _ _ p _ =>
    have hk : k.val ≠ l.val := by
      exact fun heq => hne (congrArg mach.MachOp.Label (UScalar.eq_of_val_eq heq))
    rw [alloc.vec.Vec.set_val_eq, List.getElem?_set]
    simp [hk, Ne.symm hk]
  | @branch _ _ _ _ _ _ _ _ _ _ _ _ hl _ _ _ _ => rw [hl]
  | straight => rfl

private theorem labels_len {op e st e' st' phaseIn phaseOut} (he : A64Emission op e st e' st' phaseIn phaseOut) :
    st'.labels.val.length = st.labels.val.length := by
  cases he with
  | label => simp
  | branch _ _ _ _ _ hlabels _ _ _ _ => rw [hlabels]
  | straight => rfl

private theorem label_emission {l e st e' st' phaseIn phaseOut} (he : A64Emission (.Label l) e st e' st' phaseIn phaseOut)
    (hrange : l.val < st.labels.val.length) :
    ∃ p : Std.U32, st'.labels.val[l.val]? = some p ∧ p.val = e.buf.val.length ∧ e' = e := by
  generalize heq : mach.MachOp.Label l = op at he
  cases he with
  | @label k _ _ p hv =>
    cases heq
    refine ⟨p, ?_, hv, rfl⟩
    rw [alloc.vec.Vec.set_val_eq, List.getElem?_set, U32.cast_Usize_val_eq]
    simp [hrange]
  | @branch cc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => cases cc <;> cases heq
  | straight hs => subst op; exact False.elim hs

theorem A64History.label_at {ops start finish} (h : A64History ops ops.length start finish)
    {i l} (hl : LabelAt ops l i) (huniq : ∀ j, LabelAt ops l j → j = i)
    (hrange : l.val < start.2.labels.val.length) :
    ∃ p : Std.U32, finish.2.labels.val[l.val]? = some p ∧ p.val = h.addr i ∧
      h.addr (i + 1) = h.addr i := by
  have hi : i < ops.length := by
    by_contra hn
    unfold LabelAt at hl
    rw [List.getElem?_eq_none (by omega)] at hl
    cases hl
  have labelLen : ∀ j, j ≤ ops.length →
      (h.atOp j).2.labels.val.length = start.2.labels.val.length := by
    intro j hj
    induction j with
    | zero => rw [h.first]
    | succ j ih =>
      have hjlt : j < ops.length := by omega
      have hh := h.step j ops[j] hjlt (List.getElem?_eq_getElem hjlt)
      exact (labels_len hh).trans (ih (by omega))
  have hstep := h.step i (.Label l) hi hl
  have hlen := labelLen i (by omega)
  obtain ⟨p, hp, hpos, he⟩ := label_emission hstep (by rw [hlen]; exact hrange)
  have hsame : h.addr (i + 1) = h.addr i := congrArg (fun e : encode.aarch64.A64Emitter => e.buf.val.length) he
  have hkeep : ∀ j, i + 1 ≤ j → j ≤ ops.length → (h.atOp j).2.labels.val[l.val]? = some p := by
    intro j hij hj
    induction j, hij using Nat.le_induction with
    | base => exact hp
    | succ j hij ih =>
      have hjlt : j < ops.length := by omega
      let op := ops[j]'hjlt
      have hget : ops[j]? = some op := List.getElem?_eq_getElem hjlt
      have hne : op ≠ .Label l := by
        intro he
        rw [he] at hget
        have := huniq j hget
        omega
      exact ((h.step j op hjlt hget).label_other l hne).trans (ih (by omega))
  have hp' := hkeep ops.length (by omega) (by omega)
  rw [h.last] at hp'
  exact ⟨p, hp', hpos, hsame⟩

end BeamcProofs.Sim
