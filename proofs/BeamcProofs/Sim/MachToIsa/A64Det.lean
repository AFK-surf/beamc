/-
Determinism of the AArch64 ISA model. `ExecA64` is functional except for
`ExecA64.fsubNonfiniteSelf` (`FSUB Dd, Dn, Dn` on a nonfinite `Dn` yields an arbitrary NaN):
`execA64Step` (`BeamcProofs.DiffFuzz.A64Step`) is sound and complete for every other rule.
Fetch and decode are functions, so `a64LTS` is deterministic at every state whose decoded
instruction is not that NaN case, and two quiet runs from one state are then comparable.
-/
import BeamcProofs.DiffFuzz.A64Step
import BeamcProofs.Sim.MachToIsa.X86Det

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim

open beamc_core BeamcProofs BeamcProofs.A64 BeamcProofs.Spec.Mach BeamcProofs.DiffFuzz

/-- `ExecA64` is deterministic outside the arbitrary-NaN `FSUB Dd, Dn, Dn` case. -/
theorem a64_exec_det {s s₁ s₂ : A64St} {i : A64.Inst}
    (h₁ : ExecA64 s i s₁) (h₂ : ExecA64 s i s₂) (hn : ¬ A64NanSelf s i) : s₁ = s₂ :=
  Option.some.inj ((execA64Step_complete h₁ hn).symm.trans (execA64Step_complete h₂ hn))

/-- An enabled `fadd`/`fsub`/`fmul`/`fdiv` is never the NaN case (`F64.binEnabled` requires
finite operands). -/
theorem a64_fpBin_not_nanSelf {op : mach.FloatBin} {s : A64St} {rd rn rm : Reg}
    (h : F64.binEnabled op (s.d rn) (s.d rm)) : ¬ A64NanSelf s (.fpBin (fpOpcode op) rd rn rm) := by
  rintro ⟨d, a, heq, hnf⟩
  obtain ⟨-, -, rfl, -⟩ := Inst.fpBin.inj heq
  exact hnf (subSD_nonfinite_not_enabled h)

/-- The instruction fetched and decoded at `s.pc` is the arbitrary-NaN `FSUB` case. -/
def A64NanSelfAt (code : List Std.U8) (s : A64St) : Prop :=
  ∃ w i, fetch32 code s.pc = some w ∧ decodeA64 w = some i ∧ A64NanSelf s i

/-- `a64LTS` is deterministic at every state outside the NaN case. -/
theorem a64_step_det {code : List Std.U8} {s s₁ s₂ : A64St} {e₁ e₂ : Option Obs}
    (h₁ : (a64LTS code).step s e₁ s₁) (h₂ : (a64LTS code).step s e₂ s₂)
    (hn : ¬ A64NanSelfAt code s) : s₁ = s₂ := by
  obtain ⟨-, w, i, hf, hd, hex⟩ := h₁
  obtain ⟨-, w', i', hf', hd', hex'⟩ := h₂
  rw [hf] at hf'
  cases hf'
  rw [hd] at hd'
  cases hd'
  exact a64_exec_det hex hex' (fun hs => hn ⟨w, i, hf, hd, hs⟩)

/-- Two quiet `a64LTS` runs from one state are comparable when no state reached on the way
decodes the NaN case. -/
theorem a64_star_comparable {code : List Std.U8} {s t₁ t₂ : A64St}
    (hn : ∀ u, Star (a64LTS code) s [] u → ¬ A64NanSelfAt code u)
    (h₁ : Star (a64LTS code) s [] t₁) (h₂ : Star (a64LTS code) s [] t₂) :
    Star (a64LTS code) t₁ [] t₂ ∨ Star (a64LTS code) t₂ [] t₁ :=
  star_nil_comparable (fun u hu _ _ _ _ hs₁ hs₂ => a64_step_det hs₁ hs₂ (hn u hu)) h₁ h₂

end BeamcProofs.Sim
