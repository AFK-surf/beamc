/- Recover the ISA layout after all resolved branch words have been written. -/
import BeamcProofs.Sim.MachToIsa.A64Plan
import BeamcProofs.Sim.MachToIsa.A64Forward

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim

open beamc_core BeamcProofs BeamcProofs.A64

private theorem straight_emission {op e e' st st' phaseIn phaseOut} (h : A64Emission op e st e' st' phaseIn phaseOut) (hs : Straight op) :
    ∃ ws, e'.buf.val = e.buf.val ++ (ws.map le32).flatten ∧ A64StraightEffect op phaseIn phaseOut ws ∧
      (phaseIn = none → A64DebitEncoding op ws) := by
  cases h with
  | label => exact False.elim hs
  | @branch cc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => cases cc <;> exact False.elim hs
  | straight _ hblock _ hb debit => exact ⟨_, hb, hblock, debit⟩

private theorem narrow_disp {w : Nat} (hw : 0 < w) (hle : w ≤ 32) (d : Int)
    (hneg : -2 ^ (w - 1) ≤ d) (hpos : d < 2 ^ (w - 1)) :
    ((BitVec.ofInt 32 d).setWidth w).toInt = d := by
  rw [← BitVec.signExtend_eq_setWidth_of_le _ hle,
    BitVec.toInt_signExtend_eq_toInt_bmod_of_le _ hle, BitVec.toInt_ofInt]
  rw [Int.bmod_bmod_of_dvd (Nat.pow_dvd_pow _ hle)]
  simpa only [BitVec.toInt_ofInt] using BitVec.toInt_ofInt_eq_self hw hneg hpos

private theorem target_of_disp {p t : Nat} {d : Int} (h : (t : Int) - p = 4 * d) :
    brTarget p d = some t := by
  have ht : (p : Int) + 4 * d = t := by omega
  simp [brTarget, ht]

theorem a64_layout_after_patch {ops start finish} (h : A64History ops ops.length start finish)
    (hlabels : LocalLabels ops start.2.labels.val.length)
    (hl : start.2.fix_label.val.length = start.2.fix_pos.val.length)
    (hk : start.2.fix_kind.val.length = start.2.fix_pos.val.length)
    (r : A64Plan h) {code : List Std.U8} (hp : A64Patched r.fixups finish.2.fix_pos.val.length code) :
    A64Layout ops code h.addr h.pending := by
  have branch (i : Nat) (cc : Option mach.Cond) (l : Std.U32)
      (hop : ops[i]? = some (localBranchOp cc l)) :
      h.pending i = none ∧ h.pending (i + 1) = none ∧
      ∃ b : Fin finish.2.fix_pos.val.length,
        (r b).pos.val = h.addr i ∧ (r b).cond = cc ∧ (r b).label = l ∧
        h.addr (i + 1) = h.addr i + 4 ∧
        CodeAt code (h.addr i) [a64PatchedWord cc (BitVec.ofInt 32 (r b).disp)] := by
    have hi := getSome_lt hop
    obtain ⟨p, vp, hn, hr, _⟩ := h.branch_at hl hk hi hop
    have hrecord := h.keep_fix (j := ops.length) (by omega) (by omega) hr
    rw [h.last] at hrecord
    let b : Fin finish.2.fix_pos.val.length := ⟨_, getSome_lt hrecord.pos⟩
    obtain ⟨_, hc, hla⟩ := r.origin_eq (k := b) hi hop hrecord vp hn
    have hv := congrArg UScalar.val (Option.some.inj ((r b).valid.pos.symm.trans hrecord.pos))
    have hcode := hp.words b.val b.isLt
    have hb : b.val < finish.2.fix_pos.val.length := b.isLt
    simp only [A64Fixups.word, A64Plan.fixups, dite_eq_left hb, hc, hv, vp] at hcode
    have phase := (h.step i _ hi hop).control_phase (by cases cc <;> exact id)
    exact ⟨phase.1, phase.2, b, hv.trans vp, hc, hla, hn, hcode⟩
  constructor
  · intro i l hget
    obtain ⟨_, _, _, hsame⟩ := h.label_at hget
      (fun j hj => hlabels.unique _ _ _ hj hget) (hlabels.inRange _ _ hget)
    have phase := (h.step i _ (getSome_lt hget) hget).control_phase id
    exact ⟨phase.1, phase.2, hsame⟩
  · intro i op hget hs
    have hi := getSome_lt hget
    obtain ⟨ws, hb, hblock, debit⟩ := straight_emission (h.step i op hi hget) hs
    have hn : h.addr (i + 1) = h.addr i + 4 * ws.length := by
      change (h.atOp (i + 1)).1.buf.val.length = (h.atOp i).1.buf.val.length + _
      rw [hb, List.length_append, flat_len]
    have hw : BytesAt finish.1.buf.val (h.addr i) (ws.map le32).flatten := h.final_bytes hi hb
    refine ⟨ws, hw.preserve hp.len ?_, hn, hblock, debit⟩
    intro j hj hj'
    rw [flat_len] at hj'
    apply hp.unchanged
    intro k hlt hc
    let b := r ⟨k, hlt⟩
    simp only [A64Plan.fixups, dite_eq_left hlt] at hc
    change b.pos.val ≤ j ∧ j < b.pos.val + 4 at hc
    have hne : b.origin ≠ i := by
      intro heq
      have hsource := b.source
      rw [heq] at hsource
      have hop := Option.some.inj (hget.symm.trans hsource)
      rw [hop] at hs
      have notStraight (cc : Option mach.Cond) (l : Std.U32) : ¬ Straight (localBranchOp cc l) :=
        by cases cc <;> exact id
      exact notStraight _ _ hs
    rcases Nat.lt_or_gt_of_ne hne with hbefore | hafter
    · have hm := h.addr_mono (i := b.origin + 1) (j := i) (by omega) (by omega)
      rw [b.next, ← b.addrPos] at hm
      omega
    · have hm := h.addr_mono (i := i + 1) (j := b.origin) (by omega) (by have := b.originLt; omega)
      rw [hn, ← b.addrPos] at hm
      omega
  · intro i l hj
    obtain ⟨hbefore, _, b, vp, hc, hl, _, hw⟩ := branch i none l hj
    let d := BitVec.ofInt 32 (r b).disp
    refine ⟨hbefore, a64PatchedWord none d, d.setWidth 26, codeAt_head hw, decode_patched_b d, ?_⟩
    intro j hj'
    have htarget := hlabels.unique _ _ l (hl ▸ (r b).targetLabel) hj'
    have hrange := (r b).valid.range
    rw [hc] at hrange
    rw [narrow_disp (by decide) (by decide) _ hrange.1 hrange.2]
    apply target_of_disp
    rw [← htarget, ← (r b).addrDest, ← vp]
    exact (r b).valid.aligned
  · intro i c l hj
    obtain ⟨hbefore, hafter, b, vp, hc, hl, hn, hw⟩ := branch i (some c) l hj
    let d := BitVec.ofInt 32 (r b).disp
    refine ⟨hbefore, hafter, a64PatchedWord (some c) d, d.setWidth 19, codeAt_head hw, decode_patched_bcond c d, hn, ?_⟩
    intro j hj'
    have htarget := hlabels.unique _ _ l (hl ▸ (r b).targetLabel) hj'
    have hrange := (r b).valid.range
    rw [hc] at hrange
    rw [narrow_disp (by decide) (by decide) _ hrange.1 hrange.2]
    apply target_of_disp
    rw [← htarget, ← (r b).addrDest, ← vp]
    exact (r b).valid.aligned

end BeamcProofs.Sim
