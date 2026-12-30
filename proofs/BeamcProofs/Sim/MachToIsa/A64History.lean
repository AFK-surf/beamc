/- Snapshots of the first encoding pass, indexed by source operation. -/
import BeamcProofs.Sim.MachToIsa.A64EmitPass

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim

open beamc_core BeamcProofs
open encode.aarch64 (A64Emitter OpsState)

structure A64History (ops : List mach.MachOp) (n : Nat) (start finish : A64Emitter × OpsState) where
  atOp : Nat → A64Emitter × OpsState
  pending : Nat → A64PendingMove
  firstPending : pending 0 = none
  first : atOp 0 = start
  last : atOp n = finish
  step : ∀ (i : Nat) (op : mach.MachOp), i < n → ops[i]? = some op →
    A64Emission op (atOp i).1 (atOp i).2 (atOp (i + 1)).1 (atOp (i + 1)).2
      (pending i) (pending (i + 1))

theorem A64Prefix.history {ops e0 st0 n e st pending} (h : A64Prefix ops e0 st0 n e st pending) :
    ∃ hist : A64History ops n (e0, st0) (e, st), hist.pending n = pending := by
  induction h with
  | nil =>
    exact ⟨⟨fun _ => (e0, st0), fun _ => none, rfl, rfl, rfl, by omega⟩, rfl⟩
  | @snoc i ei sti op ej stj phaseIn phaseOut _ hop he ih =>
    obtain ⟨old, hp⟩ := ih
    let snapshots (j : Nat) := if j ≤ i then old.atOp j else (ej, stj)
    let pending (j : Nat) := if j ≤ i then old.pending j else phaseOut
    refine ⟨⟨snapshots, pending, by simp [pending, old.firstPending],
      by simp [snapshots, old.first], by simp [snapshots], ?_⟩, by simp [pending]⟩
    intro j op' hj hget
    by_cases hj' : j = i
    · subst j
      have heq := Option.some.inj (hop.symm.trans hget)
      subst op'
      simpa [snapshots, pending, old.last, hp] using he
    · have hjlt : j < i := by omega
      simpa [snapshots, pending, Nat.le_of_lt hjlt, Nat.succ_le_of_lt hjlt] using old.step j op' hjlt hget

def A64History.addr {ops n start finish} (h : A64History ops n start finish) (i : Nat) : Nat :=
  (h.atOp i).1.buf.val.length

theorem A64Emission.extension {op e st e' st' phaseIn phaseOut} (h : A64Emission op e st e' st' phaseIn phaseOut) :
    ∃ ws : List (BitVec 32), e'.buf.val = e.buf.val ++ (ws.map le32).flatten := by
  cases h with
  | label => exact ⟨[], by simp⟩
  | @branch cc _ _ _ _ _ _ hb _ _ _ _ _ _ _ _ _ => exact ⟨[a64Placeholder cc], by simpa using hb⟩
  | @straight _ _ _ _ ws _ _ _ _ _ hb _ => exact ⟨ws, hb⟩

theorem A64Emission.control_phase {op e st e' st' phaseIn phaseOut}
    (h : A64Emission op e st e' st' phaseIn phaseOut) (hcontrol : ¬ Straight op) : phaseIn = none ∧ phaseOut = none := by
  cases h with
  | label | branch => exact ⟨rfl, rfl⟩
  | straight hs => exact False.elim (hcontrol hs)

theorem A64History.extension {ops start finish} (h : A64History ops ops.length start finish)
    {i j : Nat} (hij : i ≤ j) (hj : j ≤ ops.length) :
    ∃ ws : List (BitVec 32), (h.atOp j).1.buf.val =
      (h.atOp i).1.buf.val ++ (ws.map le32).flatten := by
  induction j, hij using Nat.le_induction with
  | base => exact ⟨[], by simp⟩
  | succ j hij ih =>
    have hlt : j < ops.length := by omega
    let op := ops[j]'hlt
    obtain ⟨ws, hw⟩ := ih (by omega)
    obtain ⟨next, hn⟩ := (h.step j op hlt (List.getElem?_eq_getElem hlt)).extension
    refine ⟨ws ++ next, ?_⟩
    rw [hn, hw]
    simp [List.append_assoc]

theorem A64History.addr_mono {ops start finish} (h : A64History ops ops.length start finish)
    {i j : Nat} (hij : i ≤ j) (hj : j ≤ ops.length) : h.addr i ≤ h.addr j := by
  obtain ⟨ws, hw⟩ := h.extension hij hj
  show _ ≤ (h.atOp j).1.buf.val.length
  rw [hw, List.length_append]
  exact Nat.le_add_right _ _

theorem A64History.addr_aligned {ops start finish} (h : A64History ops ops.length start finish)
    {i j : Nat} (hij : i ≤ j) (hj : j ≤ ops.length) :
    h.addr j % 4 = h.addr i % 4 := by
  obtain ⟨ws, hw⟩ := h.extension hij hj
  change (h.atOp j).1.buf.val.length % 4 = (h.atOp i).1.buf.val.length % 4
  rw [hw, List.length_append, BeamcProofs.A64.flat_len]
  omega

theorem A64History.final_bytes {ops start finish} (h : A64History ops ops.length start finish)
    {i : Nat} (hi : i < ops.length) {ws : List (BitVec 32)}
    (hb : (h.atOp (i + 1)).1.buf.val = (h.atOp i).1.buf.val ++ (ws.map le32).flatten) :
    CodeAt finish.1.buf.val (h.addr i) ws := by
  obtain ⟨rest, hr⟩ := h.extension (i := i + 1) (j := ops.length) (by omega) (by omega)
  rw [h.last, hb] at hr
  exact ⟨_, _, hr, rfl⟩

end BeamcProofs.Sim
