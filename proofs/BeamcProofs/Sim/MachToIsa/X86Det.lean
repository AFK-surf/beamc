/-
Determinism of the x86-64 ISA model. `ExecX86` is functional except for
`ExecX86.subSDNonfiniteSelf` (`SUBSD x, x` on a nonfinite operand yields an arbitrary NaN):
`execX86Step` (`BeamcProofs.DiffFuzz.X86Step`) is sound and complete for every other rule.
Together with `x86_decode_boundary` this makes `x86LTS` deterministic at every state whose
decoded instruction is not that NaN case, and two quiet runs from one state are then comparable.
-/
import BeamcProofs.DiffFuzz.X86Step
import BeamcProofs.Sim.MachToIsa.X86DecodeBoundary
import BeamcProofs.Sim.MachToIsa.FloatArithmetic

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim

open beamc_core BeamcProofs BeamcProofs.X86 BeamcProofs.Spec.Mach BeamcProofs.DiffFuzz

/-! ## Generic: comparable quiet runs under determinism -/

/-- A quiet run is either empty or starts with a silent step. -/
theorem star_nil_inv {L : LTS} {s t : L.St} (h : Star L s [] t) :
    s = t ∨ ∃ s', L.step s none s' ∧ Star L s' [] t := by
  generalize hn : ([] : List Obs) = tr at h
  cases h with
  | refl => exact Or.inl rfl
  | step hs hr =>
    rename_i e tr
    cases e with
    | none =>
      simp only [Option.toList_none, List.nil_append] at hn
      subst hn
      exact Or.inr ⟨_, hs, hr⟩
    | some o => simp at hn

/-- Determinism of the steps out of every state reachable by a quiet run from `s` makes any
two quiet runs from `s` comparable: one is a prefix of the other. -/
theorem star_nil_comparable {L : LTS} {s t₁ t₂ : L.St}
    (hdet : ∀ u, Star L s [] u → ∀ e₁ e₂ u₁ u₂, L.step u e₁ u₁ → L.step u e₂ u₂ → u₁ = u₂)
    (h₁ : Star L s [] t₁) (h₂ : Star L s [] t₂) : Star L t₁ [] t₂ ∨ Star L t₂ [] t₁ := by
  generalize hn : ([] : List Obs) = tr at h₁
  induction h₁ generalizing t₂ with
  | refl u => exact Or.inl h₂
  | @step u u' v e tr hst hrest ih =>
    obtain ⟨rfl, rfl⟩ : e = none ∧ tr = [] := by
      cases e with
      | none => simpa using hn.symm
      | some o => simp at hn
    rcases star_nil_inv h₂ with rfl | ⟨w, hw, hw'⟩
    · exact Or.inr (by simpa using Star.step hst hrest)
    · have huw : u' = w := hdet u (Star.refl u) _ _ _ _ hst hw
      subst huw
      exact ih (fun x hx => hdet x (by simpa using Star.step hst hx)) hw' rfl

/-! ## x86-64 -/

/-- `ExecX86` is deterministic outside the arbitrary-NaN `SUBSD x, x` case. -/
theorem x86_exec_det {n : Nat} {s s₁ s₂ : X86St} {i : Inst}
    (h₁ : ExecX86 n s i s₁) (h₂ : ExecX86 n s i s₂) (hn : ¬ X86NanSelf s i) : s₁ = s₂ :=
  Option.some.inj ((execX86Step_complete h₁ hn).symm.trans (execX86Step_complete h₂ hn))

/-- The Mach float enabledness (`F64.binEnabled`, which requires finite operands) rules out the
nonfinite premise of `ExecX86.subSDNonfiniteSelf` (and of `ExecA64.fsubNonfiniteSelf`). -/
theorem subSD_nonfinite_not_enabled {op : mach.FloatBin} {a b : BitVec 64}
    (h : F64.binEnabled op a b) : F64.finite a :=
  h.1

/-- An enabled `addsd`/`subsd`/`mulsd`/`divsd` is never the NaN case. -/
theorem x86_floatSD_not_nanSelf {op : mach.FloatBin} {s : X86St} {d r : BitVec 4}
    (h : F64.binEnabled op (s.xmm d) (s.xmm r)) :
    ¬ X86NanSelf s ⟨0xF2, false, [0x0F, sdOpcode op], d, some (.reg r), []⟩ := by
  rintro ⟨d', r', heq, -, hnf⟩
  obtain ⟨-, -, -, rfl, -, -⟩ := Inst.mk.inj heq
  exact hnf (subSD_nonfinite_not_enabled h)

/-- The instruction decoded at `s.pc` is the arbitrary-NaN `SUBSD x, x` case. -/
def X86NanSelfAt (code : List Std.U8) (s : X86St) : Prop :=
  ∃ bs i, X86BytesAt code s.pc bs ∧ decodeX86 (bs.map (·.bv)) = some i ∧ X86NanSelf s i

/-- `x86LTS` is deterministic at every state outside the NaN case. -/
theorem x86_step_det {code : List Std.U8} {s s₁ s₂ : X86St} {e₁ e₂ : Option Obs}
    (h₁ : (x86LTS code).step s e₁ s₁) (h₂ : (x86LTS code).step s e₂ s₂)
    (hn : ¬ X86NanSelfAt code s) : s₁ = s₂ := by
  obtain ⟨-, bs, i, hat, hdec, hex⟩ := h₁
  obtain ⟨-, bs', i', hat', hdec', hex'⟩ := h₂
  obtain ⟨rfl, rfl⟩ := x86_decode_boundary hat hdec hat' hdec'
  exact x86_exec_det hex hex' (fun hs => hn ⟨bs, i, hat, hdec, hs⟩)

/-- Two quiet `x86LTS` runs from one state are comparable when no state reached on the way
decodes the NaN case. -/
theorem x86_star_comparable {code : List Std.U8} {s t₁ t₂ : X86St}
    (hn : ∀ u, Star (x86LTS code) s [] u → ¬ X86NanSelfAt code u)
    (h₁ : Star (x86LTS code) s [] t₁) (h₂ : Star (x86LTS code) s [] t₂) :
    Star (x86LTS code) t₁ [] t₂ ∨ Star (x86LTS code) t₂ [] t₁ :=
  star_nil_comparable (fun u hu _ _ _ _ hs₁ hs₂ => x86_step_det hs₁ hs₂ (hn u hu)) h₁ h₂

end BeamcProofs.Sim
