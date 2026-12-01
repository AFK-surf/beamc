/- Forward simulation from the byte layout of the AArch64 integer fragment. -/
import BeamcProofs.Sim.MachToIsa.A64EmitOp

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim

open beamc_core BeamcProofs.A64 BeamcProofs.Spec.Mach

/-- The byte layout used by the simulation. Each local branch targets every matching
source label, so distinct label occurrences cannot silently introduce nondeterminism. -/
structure A64Layout (ops : List mach.MachOp) (code : List Std.U8) (addr : Nat → Nat) : Prop where
  label : ∀ i l, LabelAt ops l i → addr (i + 1) = addr i
  straight : ∀ i op, ops[i]? = some op → Straight op → ∃ ws,
    CodeAt code (addr i) ws ∧ addr (i + 1) = addr i + 4 * ws.length ∧ BlockA64 ws (effOp op)
  jmp : ∀ i l, ops[i]? = some (.Jmp l) → ∃ w d,
    fetch32 code (addr i) = some w ∧ decodeA64 w = some (.branch false d) ∧
    ∀ k, LabelAt ops l k → brTarget (addr i) d.toInt = some (addr k)
  jcc : ∀ i c l, ops[i]? = some (.Jcc c l) → ∃ w d,
    fetch32 code (addr i) = some w ∧ decodeA64 w = some (.bcond (condBits c) d) ∧
    addr (i + 1) = addr i + 4 ∧
    ∀ k, LabelAt ops l k → brTarget (addr i) d.toInt = some (addr k)

/-- Address-map correspondence and agreement on registers and readable flags. -/
def A64Match (addr : Nat → Nat) (m : MState) (s : A64St) : Prop :=
  s.pc = addr m.pc ∧ RegsRel m s

private theorem a64_straight_match {ops code addr} (h : A64Layout ops code addr)
    {i op} (hi : ops[i]? = some op) (hop : Straight op)
    {m s} (hm : m.pc = i) (hs : A64Match addr m s) :
    ∃ s', Star (a64LTS code) s [] s' ∧ s'.pc = addr (i + 1) ∧ RegsRel (effOp op m) s' := by
  obtain ⟨ws, hcode, hlen, hblock⟩ := h.straight _ _ hi hop
  obtain ⟨s', hrun, hpc, hr⟩ := hblock code (addr i) s m hcode (hm ▸ hs.1) hs.2
  exact ⟨s', hrun, hpc.trans hlen.symm, hr⟩

private theorem condBits_eq {c a b r} (h : cmpCond c a b = some r) :
    condBits c = a64Cond c := by
  cases c <;> first | rfl | cases h

theorem sim_a64_of_layout {ops code addr} (h : A64Layout ops code addr) :
    SimMachToIsa (machLTS ops) (a64LTS code) (A64Match addr) := by
  constructor
  · intro m s hs e m' he
    obtain ⟨rfl, hstep⟩ := he
    cases hstep with
    | label hl =>
      exact ⟨s, Star.refl _, hs.1.trans (h.label _ _ hl).symm, hs.2⟩
    | movRR hl _ _ | movRI hl _ | aluRR hl _ _ | aluRI hl _ | cmpRR hl _ _ | cmpRI hl _ =>
      exact a64_straight_match h hl trivial (m := m) rfl hs
    | jmp hj ht =>
      obtain ⟨w, d, hf, hd, hb⟩ := h.jmp _ _ hj
      have hpc := hs.1
      exact ⟨{ s with pc := _ }, star_one (a64_step (hpc.symm ▸ hf) hd
        (ExecA64.branch (hpc.symm ▸ hb _ ht))), rfl, hs.2⟩
    | jccTaken hj hflags hc ht =>
      obtain ⟨w, d, hf, hd, _, hb⟩ := h.jcc _ _ _ hj
      have hpc := hs.1
      have hc' := condHolds_sub _ _ _ _ hc
      rw [← hs.2.2 _ _ hflags, ← condBits_eq hc] at hc'
      exact ⟨{ s with pc := _ }, star_one (a64_step (hpc.symm ▸ hf) hd
        (ExecA64.bcondTaken hc' (hpc.symm ▸ hb _ ht))), rfl, hs.2⟩
    | jccNot hj hflags hc =>
      obtain ⟨w, d, hf, hd, hnext, _⟩ := h.jcc _ _ _ hj
      have hpc := hs.1
      have hc' := condHolds_sub _ _ _ _ hc
      rw [← hs.2.2 _ _ hflags, ← condBits_eq hc] at hc'
      exact ⟨s.adv, star_one (a64_step (hpc.symm ▸ hf) hd (ExecA64.bcondNot hc')),
        by change s.pc + 4 = addr (m.pc + 1); rw [hpc, hnext], hs.2⟩
  · intro _ _ _ _ hfin
    exact False.elim hfin

end BeamcProofs.Sim
