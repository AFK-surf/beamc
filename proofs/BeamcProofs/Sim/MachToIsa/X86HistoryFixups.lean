/- Rel32 records and their source positions in the x86 first pass. -/
import BeamcProofs.Sim.MachToIsa.X86History

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim

open beamc_core BeamcProofs
open encode.x86_64 (OpsState)

structure X86Recorded (st : OpsState) (k : Nat) (p l : Std.U32) : Prop where
  pos : st.fix_pos.val[k]? = some p
  label : st.fix_label.val[k]? = some l

theorem X86Emission.fix_arrays {op e st e' st'} (h : X86Emission op e st e' st') :
    ∃ pos labels, st'.fix_pos.val = st.fix_pos.val ++ pos ∧
      st'.fix_label.val = st.fix_label.val ++ labels ∧ pos.length = labels.length := by
  cases h with
  | label => exact ⟨[], [], by simp⟩
  | straight => exact ⟨[], [], by simp⟩
  | branch _ _ hp hl _ _ => exact ⟨[_], [_], hp, hl, rfl⟩

theorem X86Recorded.extend {e e' op st st' k p l} (old : X86Recorded st k p l)
    (h : X86Emission op e st e' st') : X86Recorded st' k p l := by
  obtain ⟨pos, labels, hp, hl, _⟩ := h.fix_arrays
  exact ⟨by rw [hp, List.getElem?_append_left (getSome_lt old.pos)]; exact old.pos,
    by rw [hl, List.getElem?_append_left (getSome_lt old.label)]; exact old.label⟩

theorem X86History.fix_lengths {ops start finish} (h : X86History ops ops.length start finish)
    (hlabel : start.2.fix_label.val.length = start.2.fix_pos.val.length)
    {i : Nat} (hi : i ≤ ops.length) :
    (h.atOp i).2.fix_label.val.length = (h.atOp i).2.fix_pos.val.length := by
  induction i with
  | zero => rw [h.first]; exact hlabel
  | succ i ih =>
    have hi' : i < ops.length := by omega
    obtain ⟨pos, labels, hp, hl, heq⟩ := (h.step i ops[i] hi' (List.getElem?_eq_getElem hi')).fix_arrays
    simp only [hp, hl, List.length_append, ih (by omega), heq]

theorem X86History.keep_fix {ops start finish} (h : X86History ops ops.length start finish)
    {i j k p l} (hij : i ≤ j) (hj : j ≤ ops.length) (hr : X86Recorded (h.atOp i).2 k p l) :
    X86Recorded (h.atOp j).2 k p l := by
  induction j, hij using Nat.le_induction with
  | base => exact hr
  | succ j _ ih =>
    have hlt : j < ops.length := by omega
    exact (ih (by omega)).extend (h.step j ops[j] hlt (List.getElem?_eq_getElem hlt))

private theorem branch_emission {e st e' st' cc l} (he : X86Emission (localBranchOp cc l) e st e' st') :
    ∃ p : Std.U32, p.val = e.buf.val.length + (x86BranchOpcode cc).length ∧
      e'.buf.val = e.buf.val ++ x86BranchBytes cc 0 ∧ st'.fix_pos.val = st.fix_pos.val ++ [p] ∧
      st'.fix_label.val = st.fix_label.val ++ [l] := by
  generalize heq : localBranchOp cc l = op at he
  cases he with
  | label => cases cc <;> cases heq
  | straight hs => subst op; cases cc <;> exact False.elim hs
  | @branch cc' l' _ _ _ _ p hb vp hp hl _ _ =>
    obtain ⟨rfl, rfl⟩ := branch_op_inj heq
    exact ⟨p, vp, hb, hp, hl⟩

private theorem fix_pos_update {op e st e' st'} (he : X86Emission op e st e' st') :
    st'.fix_pos.val = st.fix_pos.val ∨
      ∃ cc l p, op = localBranchOp cc l ∧ st'.fix_pos.val = st.fix_pos.val ++ [p] := by
  cases he with
  | label => exact Or.inl rfl
  | straight => exact Or.inl rfl
  | branch _ _ hp _ _ _ => exact Or.inr ⟨_, _, _, rfl, hp⟩

theorem X86History.branch_at {ops start finish} (h : X86History ops ops.length start finish)
    (hlabel : start.2.fix_label.val.length = start.2.fix_pos.val.length)
    {i l cc} (hi : i < ops.length) (hop : ops[i]? = some (localBranchOp cc l)) :
    ∃ p : Std.U32, p.val = h.addr i + (x86BranchOpcode cc).length ∧ h.addr (i + 1) = p.val + 4 ∧
      X86Recorded (h.atOp (i + 1)).2 (h.atOp i).2.fix_pos.val.length p l ∧
      X86BytesAt finish.1.buf.val (h.addr i) (x86BranchBytes cc 0) := by
  have hl := h.fix_lengths hlabel (i := i) (by omega)
  obtain ⟨p, vp, hb, hpos, hlabels⟩ := branch_emission (h.step i _ hi hop)
  refine ⟨p, vp, ?_, ⟨?_, ?_⟩, h.final_bytes hi hb⟩
  · change (h.atOp (i + 1)).1.buf.val.length = _
    rw [hb, List.length_append, x86_branch_len, vp, Nat.add_assoc]
  · rw [hpos, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
  · rw [hlabels, ← hl, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl

theorem X86History.fix_origin {ops start finish} (h : X86History ops ops.length start finish)
    (hpos : start.2.fix_pos.val = []) (hlabel : start.2.fix_label.val.length = start.2.fix_pos.val.length)
    {i k p} (hi : i ≤ ops.length) (hp : (h.atOp i).2.fix_pos.val[k]? = some p) :
    ∃ j < i, ∃ cc l, k = (h.atOp j).2.fix_pos.val.length ∧ ops[j]? = some (localBranchOp cc l) ∧
      p.val = h.addr j + (x86BranchOpcode cc).length ∧ h.addr (j + 1) = p.val + 4 ∧
      X86Recorded (h.atOp i).2 k p l ∧ X86BytesAt finish.1.buf.val (h.addr j) (x86BranchBytes cc 0) := by
  induction i with
  | zero => rw [h.first, hpos] at hp; cases k <;> cases hp
  | succ i ih =>
    have hlt : i < ops.length := by omega
    let op := ops[i]'hlt
    have hget : ops[i]? = some op := List.getElem?_eq_getElem hlt
    have he := h.step i op hlt hget
    by_cases hk : k < (h.atOp i).2.fix_pos.val.length
    · obtain ⟨pos, _, hps, _, _⟩ := he.fix_arrays
      rw [hps, List.getElem?_append_left hk] at hp
      obtain ⟨j, hj, cc, l, hidx, hop, hv, hn, hr, hw⟩ := ih (by omega) hp
      exact ⟨j, by omega, cc, l, hidx, hop, hv, hn, hr.extend he, hw⟩
    · rcases fix_pos_update he with hsame | ⟨cc, l, p', heq, hps⟩
      · rw [hsame, List.getElem?_eq_none (by omega)] at hp
        cases hp
      · have hlen : k = (h.atOp i).2.fix_pos.val.length := by
          by_contra hne
          rw [hps, List.getElem?_eq_none (by simp; omega)] at hp
          cases hp
        subst k
        rw [heq] at hget
        obtain ⟨q, hv, hn, hr, hw⟩ := h.branch_at hlabel hlt hget
        have hpq := Option.some.inj (hp.symm.trans hr.pos)
        subst p
        exact ⟨i, by omega, cc, l, rfl, hget, hv, hn, hr, hw⟩

end BeamcProofs.Sim
