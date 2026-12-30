/- Disjoint resolved fixups and their relation to source op positions. -/
import BeamcProofs.Sim.MachToIsa.A64Resolve

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim

open beamc_core BeamcProofs

abbrev A64Plan {ops start finish} (h : A64History ops ops.length start finish) :=
  (k : Fin finish.2.fix_pos.val.length) → A64ResolvedBranch h k.val

def A64Plan.fixups {ops start finish} {h : A64History ops ops.length start finish} (r : A64Plan h) :
    A64Fixups finish.2 finish.1.buf.val where
  pos k := if hk : k < finish.2.fix_pos.val.length then (r ⟨k, hk⟩).pos else 0#u32
  dest k := if hk : k < finish.2.fix_pos.val.length then (r ⟨k, hk⟩).dest else 0#u32
  cond k := if hk : k < finish.2.fix_pos.val.length then (r ⟨k, hk⟩).cond else none
  disp k := if hk : k < finish.2.fix_pos.val.length then (r ⟨k, hk⟩).disp else 0
  valid k hk := by simpa only [dite_eq_left hk] using (r ⟨k, hk⟩).valid
  words k hk := by simpa only [dite_eq_left hk] using (r ⟨k, hk⟩).word
  disjoint k l hk hl hne := by
    simp only [dite_eq_left hk, dite_eq_left hl]
    let a := r ⟨k, hk⟩
    let b := r ⟨l, hl⟩
    change a.pos.val + 4 ≤ b.pos.val ∨ b.pos.val + 4 ≤ a.pos.val
    have hon : a.origin ≠ b.origin := by
      intro he
      apply hne
      have ha : k = (h.atOp a.origin).2.fix_pos.val.length := a.index
      have hb : l = (h.atOp b.origin).2.fix_pos.val.length := b.index
      rw [ha, hb, he]
    rw [a.addrPos, b.addrPos, ← a.next, ← b.next]
    rcases Nat.lt_or_gt_of_ne hon with hlt | hlt
    · exact Or.inl (h.addr_mono (by omega) (by have := b.originLt; omega))
    · exact Or.inr (h.addr_mono (by omega) (by have := a.originLt; omega))

theorem A64Plan.origin_eq {ops start finish} {h : A64History ops ops.length start finish}
    (r : A64Plan h) {k : Fin finish.2.fix_pos.val.length} {i} {cc l p}
    (hi : i < ops.length) (hget : ops[i]? = some (localBranchOp cc l))
    (hrecord : A64Recorded finish.2 k.val p l cc)
    (hv : p.val = h.addr i) (hn : h.addr (i + 1) = h.addr i + 4) :
    (r k).origin = i ∧ (r k).cond = cc ∧ (r k).label = l := by
  let b := r k
  have hp := Option.some.inj (b.valid.pos.symm.trans hrecord.pos)
  have had : h.addr b.origin = h.addr i := by rw [← b.addrPos, hp, hv]
  have hj : b.origin = i := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have hm := h.addr_mono (i := b.origin + 1) (j := i) (by omega) (by omega)
      rw [b.next, had] at hm
      omega
    · have hm := h.addr_mono (i := i + 1) (j := b.origin) (by omega) (by have := b.originLt; omega)
      rw [hn, had] at hm
      omega
  have hok := b.source
  rw [hj] at hok
  exact ⟨hj, branch_op_inj (Option.some.inj (hok.symm.trans hget))⟩

end BeamcProofs.Sim
