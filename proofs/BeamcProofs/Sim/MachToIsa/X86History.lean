/- Snapshots of the first encoding pass, indexed by source operation. -/
import BeamcProofs.Sim.MachToIsa.X86EmitPass

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim

open beamc_core BeamcProofs
open BeamcProofs.X86
open encode.x86_64 (OpsState)

structure X86History (ops : List mach.MachOp) (n : Nat) (start finish : Em × OpsState) where
  atOp : Nat → Em × OpsState
  first : atOp 0 = start
  last : atOp n = finish
  step : ∀ (i : Nat) (op : mach.MachOp), i < n → ops[i]? = some op →
    X86Emission op (atOp i).1 (atOp i).2 (atOp (i + 1)).1 (atOp (i + 1)).2

theorem X86Prefix.history {ops e0 st0 n e st} (h : X86Prefix ops e0 st0 n e st) :
    Nonempty (X86History ops n (e0, st0) (e, st)) := by
  induction h with
  | nil =>
    exact ⟨⟨fun _ => (e0, st0), rfl, rfl, by omega⟩⟩
  | @snoc i ei sti op ej stj _ hop he ih =>
    obtain ⟨old⟩ := ih
    let snapshots (j : Nat) := if j ≤ i then old.atOp j else (ej, stj)
    refine ⟨⟨snapshots, by simp [snapshots, old.first], by simp [snapshots], ?_⟩⟩
    intro j op' hj hget
    by_cases hj' : j = i
    · subst j
      have heq := Option.some.inj (hop.symm.trans hget)
      subst op'
      simpa [snapshots, old.last] using he
    · have hjlt : j < i := by omega
      simpa [snapshots, Nat.le_of_lt hjlt, Nat.succ_le_of_lt hjlt] using old.step j op' hjlt hget

def X86History.addr {ops n start finish} (h : X86History ops n start finish) (i : Nat) : Nat :=
  (h.atOp i).1.buf.val.length

theorem X86Emission.extension {op e st e' st'} (h : X86Emission op e st e' st') :
    ∃ bs : List Std.U8, e'.buf.val = e.buf.val ++ bs := by
  cases h with
  | label => exact ⟨[], by simp⟩
  | @branch cc _ _ _ _ _ _ hb _ _ _ _ _ => exact ⟨x86BranchBytes cc 0, hb⟩
  | @straight _ _ _ _ ws _ _ _ hb _ => exact ⟨ws, hb⟩

theorem X86History.extension {ops start finish} (h : X86History ops ops.length start finish)
    {i j : Nat} (hij : i ≤ j) (hj : j ≤ ops.length) :
    ∃ bs : List Std.U8, (h.atOp j).1.buf.val =
      (h.atOp i).1.buf.val ++ bs := by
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

theorem X86History.addr_mono {ops start finish} (h : X86History ops ops.length start finish)
    {i j : Nat} (hij : i ≤ j) (hj : j ≤ ops.length) : h.addr i ≤ h.addr j := by
  obtain ⟨ws, hw⟩ := h.extension hij hj
  show _ ≤ (h.atOp j).1.buf.val.length
  rw [hw, List.length_append]
  exact Nat.le_add_right _ _

theorem X86History.final_bytes {ops start finish} (h : X86History ops ops.length start finish)
    {i : Nat} (hi : i < ops.length) {bs : List Std.U8}
    (hb : (h.atOp (i + 1)).1.buf.val = (h.atOp i).1.buf.val ++ bs) :
    X86BytesAt finish.1.buf.val (h.addr i) bs := by
  obtain ⟨rest, hr⟩ := h.extension (i := i + 1) (j := ops.length) (by omega) (by omega)
  rw [h.last, hb] at hr
  exact ⟨_, _, hr, rfl⟩

end BeamcProofs.Sim
