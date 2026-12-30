/- Each fixup is recorded at the position of a particular source branch. -/
import BeamcProofs.Sim.MachToIsa.A64History

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim

open beamc_core BeamcProofs
open encode.aarch64 (A64Emitter OpsState)

structure A64Recorded (st : OpsState) (k : Nat) (p l : Std.U32) (cc : Option mach.Cond) : Prop where
  pos : st.fix_pos.val[k]? = some p
  label : st.fix_label.val[k]? = some l
  kind : st.fix_kind.val[k]? = some (a64FixKind cc)

theorem A64Emission.fix_arrays {op e st e' st' phaseIn phaseOut} (h : A64Emission op e st e' st' phaseIn phaseOut) :
    ∃ pos labels kinds, st'.fix_pos.val = st.fix_pos.val ++ pos ∧
      st'.fix_label.val = st.fix_label.val ++ labels ∧ st'.fix_kind.val = st.fix_kind.val ++ kinds ∧
      pos.length = labels.length ∧ pos.length = kinds.length := by
  cases h with
  | label => exact ⟨[], [], [], by simp⟩
  | straight => exact ⟨[], [], [], by simp⟩
  | branch _ _ hp hl hk _ _ _ _ _ => exact ⟨[_], [_], [_], hp, hl, hk, rfl, rfl⟩

theorem A64Recorded.extend {e e' op st st' k p l cc phaseIn phaseOut} (old : A64Recorded st k p l cc)
    (h : A64Emission op e st e' st' phaseIn phaseOut) : A64Recorded st' k p l cc := by
  obtain ⟨pos, labels, kinds, hp, hl, hk, _, _⟩ := h.fix_arrays
  have get_lt {α} {xs : List α} {x : α} (hx : xs[k]? = some x) : k < xs.length := by
    by_contra hn
    rw [List.getElem?_eq_none (by omega)] at hx
    cases hx
  exact ⟨by rw [hp, List.getElem?_append_left (get_lt old.pos)]; exact old.pos,
    by rw [hl, List.getElem?_append_left (get_lt old.label)]; exact old.label,
    by rw [hk, List.getElem?_append_left (get_lt old.kind)]; exact old.kind⟩

theorem A64History.fix_lengths {ops start finish} (h : A64History ops ops.length start finish)
    (hlabel : start.2.fix_label.val.length = start.2.fix_pos.val.length)
    (hkind : start.2.fix_kind.val.length = start.2.fix_pos.val.length)
    {i : Nat} (hi : i ≤ ops.length) :
    (h.atOp i).2.fix_label.val.length = (h.atOp i).2.fix_pos.val.length ∧
      (h.atOp i).2.fix_kind.val.length = (h.atOp i).2.fix_pos.val.length := by
  induction i with
  | zero => rw [h.first]; exact ⟨hlabel, hkind⟩
  | succ i ih =>
    have hi' : i < ops.length := by omega
    obtain ⟨pos, labels, kinds, hp, hl, hk, pl, pk⟩ :=
      (h.step i ops[i] hi' (List.getElem?_eq_getElem hi')).fix_arrays
    obtain ⟨il, ik⟩ := ih (by omega)
    simp only [hp, hl, hk, List.length_append, il, ik, ← pl, ← pk, and_self]

theorem A64History.keep_fix {ops start finish} (h : A64History ops ops.length start finish)
    {i j k p l cc} (hij : i ≤ j) (hj : j ≤ ops.length) (hr : A64Recorded (h.atOp i).2 k p l cc) :
    A64Recorded (h.atOp j).2 k p l cc := by
  induction j, hij using Nat.le_induction with
  | base => exact hr
  | succ j _ ih =>
    have hlt : j < ops.length := by omega
    exact (ih (by omega)).extend (h.step j ops[j] hlt (List.getElem?_eq_getElem hlt))

private theorem branch_emission {e st e' st' cc l phaseIn phaseOut} (he : A64Emission (localBranchOp cc l) e st e' st' phaseIn phaseOut) :
    ∃ p : Std.U32, p.val = e.buf.val.length ∧ e'.buf.val = e.buf.val ++ le32 (a64Placeholder cc) ∧
      st'.fix_pos.val = st.fix_pos.val ++ [p] ∧ st'.fix_label.val = st.fix_label.val ++ [l] ∧
      st'.fix_kind.val = st.fix_kind.val ++ [a64FixKind cc] := by
  generalize heq : localBranchOp cc l = op at he
  cases he with
  | label => cases cc <;> cases heq
  | straight hs => subst op; cases cc <;> exact False.elim hs
  | @branch cc' l' _ _ _ _ p hb vp hp hl hk _ _ _ _ _ =>
    obtain ⟨rfl, rfl⟩ := branch_op_inj heq
    exact ⟨p, vp, hb, hp, hl, hk⟩

private theorem fix_pos_update {op e st e' st' phaseIn phaseOut} (he : A64Emission op e st e' st' phaseIn phaseOut) :
    st'.fix_pos.val = st.fix_pos.val ∨
      ∃ cc l p, op = localBranchOp cc l ∧ st'.fix_pos.val = st.fix_pos.val ++ [p] := by
  cases he with
  | label => exact Or.inl rfl
  | straight => exact Or.inl rfl
  | branch _ _ hp _ _ _ _ _ _ _ => exact Or.inr ⟨_, _, _, rfl, hp⟩

theorem A64History.branch_at {ops start finish} (h : A64History ops ops.length start finish)
    (hlabel : start.2.fix_label.val.length = start.2.fix_pos.val.length)
    (hkind : start.2.fix_kind.val.length = start.2.fix_pos.val.length)
    {i l cc} (hi : i < ops.length) (hop : ops[i]? = some (localBranchOp cc l)) :
    ∃ p, p.val = h.addr i ∧ h.addr (i + 1) = h.addr i + 4 ∧
      A64Recorded (h.atOp (i + 1)).2 (h.atOp i).2.fix_pos.val.length p l cc ∧
      CodeAt finish.1.buf.val (h.addr i) [a64Placeholder cc] := by
  obtain ⟨hl, hk⟩ := h.fix_lengths hlabel hkind (i := i) (by omega)
  obtain ⟨p, vp, hb, hpos, hlabels, hkind⟩ := branch_emission (h.step i _ hi hop)
  refine ⟨p, vp, ?_, ⟨?_, ?_, ?_⟩, h.final_bytes hi (by simpa using hb)⟩
  · change (h.atOp (i + 1)).1.buf.val.length = (h.atOp i).1.buf.val.length + 4
    simp [hb, le32]
  · rw [hpos, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
    rfl
  · rw [hlabels, ← hl, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
    rfl
  · rw [hkind, ← hk, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
    rfl

/-- Every fixup present after emitting i ops originates at a branch in that prefix. -/
theorem A64History.fix_origin {ops start finish} (h : A64History ops ops.length start finish)
    (hpos : start.2.fix_pos.val = []) (hlabel : start.2.fix_label.val.length = start.2.fix_pos.val.length)
    (hkind : start.2.fix_kind.val.length = start.2.fix_pos.val.length)
    {i k p} (hi : i ≤ ops.length) (hp : (h.atOp i).2.fix_pos.val[k]? = some p) :
    ∃ j < i, ∃ cc l, k = (h.atOp j).2.fix_pos.val.length ∧
      ops[j]? = some (localBranchOp cc l) ∧ p.val = h.addr j ∧
      h.addr (j + 1) = h.addr j + 4 ∧ A64Recorded (h.atOp i).2 k p l cc ∧
      CodeAt finish.1.buf.val p.val [a64Placeholder cc] := by
  induction i with
  | zero => rw [h.first, hpos] at hp; cases k <;> cases hp
  | succ i ih =>
    have hlt : i < ops.length := by omega
    let op := ops[i]'hlt
    have hget : ops[i]? = some op := List.getElem?_eq_getElem hlt
    have he := h.step i op hlt hget
    by_cases hk : k < (h.atOp i).2.fix_pos.val.length
    · obtain ⟨pos, _, _, hps, _, _, _, _⟩ := he.fix_arrays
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
        obtain ⟨q, hv, hn, hr, hw⟩ := h.branch_at hlabel hkind hlt hget
        have hpq := Option.some.inj (hp.symm.trans hr.pos)
        subst p
        exact ⟨i, by omega, cc, l, rfl, hget, hv, hn, hr, hv.symm ▸ hw⟩

end BeamcProofs.Sim
