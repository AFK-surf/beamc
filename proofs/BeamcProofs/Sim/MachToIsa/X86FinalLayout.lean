/- The x86-64 byte layout after backpatching. -/
import BeamcProofs.Sim.MachToIsa.X86FinalBytes

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim

open beamc_core BeamcProofs BeamcProofs.X86

private theorem straight_emission {op e e' st st'} (h : X86Emission op e st e' st') (hs : Straight op) :
    ∃ bs, e'.buf.val = e.buf.val ++ bs ∧ BlockX86 bs (effOp op) (EffPre op) ∧ X86DebitEncoding op bs := by
  cases h with
  | label => exact False.elim hs
  | @branch cc _ _ _ _ _ _ _ _ _ _ _ _ => cases cc <;> exact False.elim hs
  | straight _ hblock _ hb debit => exact ⟨_, hb, hblock, debit⟩

theorem x86_layout_after_patch {ops start finish} (h : X86History ops ops.length start finish)
    (hlabels : LocalLabels ops start.2.labels.val.length)
    (hl : start.2.fix_label.val.length = start.2.fix_pos.val.length)
    (r : X86Plan h) {code} (hp : X86Patched r finish.2.fix_pos.val.length code) :
    X86Layout ops code h.addr := by
  have branch (i : Nat) (cc : Option mach.Cond) (l : Std.U32)
      (hop : ops[i]? = some (localBranchOp cc l)) :
      ∃ d : BitVec 32, X86BytesAt code (h.addr i) (x86BranchBytes cc d) ∧
        h.addr (i + 1) = h.addr i + (x86BranchBytes cc d).length ∧
        ∀ j, LabelAt ops l j → x86Target (h.addr i) (x86BranchBytes cc d).length d = some (h.addr j) := by
    have hi := getSome_lt hop
    obtain ⟨p, vp, hn, hr, _⟩ := h.branch_at hl hi hop
    have hrecord := h.keep_fix (j := ops.length) (by omega) (by omega) hr
    rw [h.last] at hrecord
    let k : Fin finish.2.fix_pos.val.length := ⟨_, getSome_lt hrecord.pos⟩
    obtain ⟨ho, hc, hla⟩ := r.origin_eq (k := k) hi hop hrecord vp hn
    let b := r k
    let d := x86Displacement b.pos b.dest
    have hbytes := r.branch_bytes hp k
    rw [ho, hc] at hbytes
    have hval := congrArg UScalar.val (Option.some.inj (b.valid.pos.symm.trans hrecord.pos))
    have hlen : h.addr i + (x86BranchBytes cc d).length = b.pos.val + 4 := by
      rw [x86_branch_len, hval, vp, Nat.add_assoc]
    refine ⟨d, hbytes, hn.trans (by rw [hlen, hval]), ?_⟩
    intro j hj
    have ht := hlabels.unique _ _ l (hla ▸ b.targetLabel) hj
    rw [← ht, ← b.addrDest]
    exact x86_branch_target _ _ b.pos b.dest hlen b.range
  constructor
  · intro i l hget
    obtain ⟨_, _, _, hsame⟩ := h.label_at hget
      (fun j hj => hlabels.unique _ _ _ hj hget) (hlabels.inRange _ _ hget)
    exact hsame
  · intro i op hget hs
    have hi := getSome_lt hget
    obtain ⟨bs, hb, hblock, debit⟩ := straight_emission (h.step i op hi hget) hs
    have hn : h.addr (i + 1) = h.addr i + bs.length := by
      change (h.atOp (i + 1)).1.buf.val.length = (h.atOp i).1.buf.val.length + _
      rw [hb, List.length_append]
    have hw : BytesAt finish.1.buf.val (h.addr i) bs := h.final_bytes hi hb
    refine ⟨bs, hw.preserve hp.len ?_, hn, hblock, debit⟩
    intro j hj hj'
    apply hp.unchanged
    intro k hlt hc
    let b := r ⟨k, hlt⟩
    simp only [X86Plan.pos, dite_eq_left hlt] at hc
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
      rw [b.next] at hm
      omega
    · have hm := h.addr_mono (i := i + 1) (j := b.origin) (by omega) (by have := b.originLt; omega)
      rw [hn] at hm
      have hb := b.addrPos
      omega
  · intro i l hj
    obtain ⟨d, hw, _, ht⟩ := branch i none l hj
    refine ⟨x86BranchBytes none d, d.setWidth 8, (d >>> 8).setWidth 8, (d >>> 16).setWidth 8,
      (d >>> 24).setWidth 8, hw, x86_decode_branch none d, ?_⟩
    rw [le32val_le32]
    exact ht
  · intro i c l hj
    obtain ⟨d, hw, hn, ht⟩ := branch i (some c) l hj
    refine ⟨x86BranchBytes (some c) d, d.setWidth 8, (d >>> 8).setWidth 8, (d >>> 16).setWidth 8,
      (d >>> 24).setWidth 8, hw, x86_decode_branch (some c) d, hn, ?_⟩
    rw [le32val_le32]
    exact ht

end BeamcProofs.Sim
