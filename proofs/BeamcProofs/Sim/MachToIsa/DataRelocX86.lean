import BeamcProofs.Top.EnvBlock
import BeamcProofs.Sim.MachToIsa.X86BlockSym
import BeamcProofs.Sim.MachToIsa.X86DecodeBoundary

/-!
# ISA-DATA-RELOC, x86-64: a literal's `lea` on the linked image (B3)

`x86LTSR` is stuck on an instruction any relocation other than an external branch patches
(fail-closed). A literal's `LeaSym` is `lea r, [rip + d]` whose displacement field (at `pc + 3`) is
an `X86Pc32` data relocation (addend −4) to the literal's symbol `S` (`X86EnvLayout.leaSym`); the
linker writes `d` so that `pc + 7 + d` is `S`'s linked address. With the linked data addresses
`dataAddr` (the `TCB-LINK` data clause: the linker places `S` at `dataAddr S`),

* `x86LTSRD code relocs dataAddr` is `x86LTSR code relocs` plus one step: a `lea r, [rip + d]` at
  `pc` whose only relocation is that field (`X86DataLeaAt`) writes `dataAddr S` into `r` and moves
  on 7 bytes, the hardware result on the linked image;
* every `x86LTSR` step and run is one of `x86LTSRD` (`x86LTSRD_step_of`, `x86LTSRD_star_of`), so
  the existing lemmas carry over unchanged; the new step happens only where `x86LTSR` is stuck
  (`x86LTSR_not_step_of_dataLea`), so determinism carries over too (`x86LTSRD_step_det`).
-/

namespace BeamcProofs.Sim

open Aeneas Aeneas.Std
open beamc_core BeamcProofs BeamcProofs.X86 BeamcProofs.Spec.Mach

/-- **A literal's `lea r, [rip + d]` at `pc`** whose displacement field is an `X86Pc32` data
relocation to `S`, linked at `a` (`dataAddr S = some a`), and no other relocation patches its
seven bytes. -/
def X86DataLeaAt (code : List Std.U8) (relocs : List Reloc)
    (dataAddr : String → Option (BitVec 64)) (pc : Nat) (r : Std.U8) (a : BitVec 64) : Prop :=
  r.val < 16 ∧ ∃ (disp : BitVec 32) (S : String),
    X86BytesAt code pc (leaRipBytes r disp) ∧ RelocAtX86Pc32 relocs (pc + 3) S ∧
    dataAddr S = some a ∧
    ∀ rr ∈ relocs, (rr.offset.val = pc + 3 ∧ rr.symbol = S ∧ rr.kind = .X86Pc32 ∧
        rr.addend.val = -4) ∨
      rr.offset.val + relocWidth rr.kind ≤ pc ∨ pc + 7 ≤ rr.offset.val

/-- **The x86-64 machine over a pre-link code buffer, its relocations and the linked data
addresses**: `x86LTSR`, plus a literal's `lea` (`X86DataLeaAt`). -/
def x86LTSRD (code : List Std.U8) (relocs : List Reloc)
    (dataAddr : String → Option (BitVec 64)) : LTS where
  St := X86St
  step s e s' := (x86LTSR code relocs).step s e s' ∨
    (e = none ∧ ∃ r a, X86DataLeaAt code relocs dataAddr s.pc r a ∧
      s' = (s.write (r.bv.setWidth 4) a).adv 7)
  final _ _ := False

/-- Every `x86LTSR` step is an `x86LTSRD` step. -/
theorem x86LTSRD_step_of {code : List Std.U8} {relocs : List Reloc}
    {dataAddr : String → Option (BitVec 64)} {s s' : X86St} {e : Option Obs}
    (h : (x86LTSR code relocs).step s e s') : (x86LTSRD code relocs dataAddr).step s e s' :=
  Or.inl h

/-- Every `x86LTSR` run is an `x86LTSRD` run. -/
theorem x86LTSRD_star_of {code : List Std.U8} {relocs : List Reloc}
    {dataAddr : String → Option (BitVec 64)} {s t : (x86LTSR code relocs).St} {tr : List Obs}
    (h : Star (x86LTSR code relocs) s tr t) : Star (x86LTSRD code relocs dataAddr) s tr t := by
  induction h with
  | refl u => exact Star.refl _
  | step hst _ ih => exact Star.step (x86LTSRD_step_of hst) ih

/-- **A literal's `lea`** steps to its result. -/
theorem x86LTSRD_dataLea_step {code : List Std.U8} {relocs : List Reloc}
    {dataAddr : String → Option (BitVec 64)} {s : X86St} {r : Std.U8} {a : BitVec 64}
    (h : X86DataLeaAt code relocs dataAddr s.pc r a) :
    (x86LTSRD code relocs dataAddr).step s none ((s.write (r.bv.setWidth 4) a).adv 7) :=
  Or.inr ⟨rfl, r, a, h, rfl⟩

/-- `x86LTSR` is stuck at a literal's `lea`: its field is relocated, and the only decode there is
the `lea` (no external branch: the only relocation in its bytes is the data field). -/
theorem x86LTSR_not_step_of_dataLea {code : List Std.U8} {relocs : List Reloc}
    {dataAddr : String → Option (BitVec 64)} {s s' : X86St} {e : Option Obs} {r : Std.U8}
    {a : BitVec 64} (h : X86DataLeaAt code relocs dataAddr s.pc r a) :
    ¬ (x86LTSR code relocs).step s e s' := by
  obtain ⟨-, disp, S, hb, ⟨rr, hrr, hoff, -, hkind, -⟩, -, hall⟩ := h
  rintro ⟨-, ⟨⟨⟨S', r1, hr1, ho1, -, hk1, -⟩, -⟩, -⟩ | ⟨-, bs, i, hbs, hd, hno, -⟩⟩
  · rcases hall r1 hr1 with ⟨ho, -, hk, -⟩ | h1 | h1
    · omega
    · rw [hk1] at h1; simp [relocWidth] at h1; omega
    · omega
  · obtain ⟨rfl, -⟩ := x86_decode_boundary hbs hd hb (lea_rip_decode r disp)
    rw [leaRipBytes_length] at hno
    rcases hno rr hrr with h1 | h1
    · rw [hkind] at h1; simp [relocWidth] at h1; omega
    · omega

/-- `x86LTSRD` is deterministic wherever `x86LTS` is. -/
theorem x86LTSRD_step_det {code : List Std.U8} {relocs : List Reloc}
    {dataAddr : String → Option (BitVec 64)} {s s₁ s₂ : X86St} {e₁ e₂ : Option Obs}
    (h₁ : (x86LTSRD code relocs dataAddr).step s e₁ s₁)
    (h₂ : (x86LTSRD code relocs dataAddr).step s e₂ s₂) (hn : ¬ X86NanSelfAt code s) : s₁ = s₂ := by
  rcases h₁ with h₁ | ⟨-, r₁, a₁, hl₁, rfl⟩ <;> rcases h₂ with h₂ | ⟨-, r₂, a₂, hl₂, rfl⟩
  · exact x86LTSR_step_det h₁ h₂ hn
  · exact absurd h₁ (x86LTSR_not_step_of_dataLea hl₂)
  · exact absurd h₂ (x86LTSR_not_step_of_dataLea hl₁)
  · obtain ⟨-, disp₁, S₁, hb₁, ⟨q₁, hq₁, hoff₁, hsym₁, hk₁, -⟩, ha₁, -⟩ := hl₁
    obtain ⟨-, disp₂, S₂, hb₂, -, ha₂, hall₂⟩ := hl₂
    -- one decode at `pc`: the same register
    obtain ⟨-, hi⟩ := x86_decode_boundary hb₁ (lea_rip_decode r₁ disp₁) hb₂ (lea_rip_decode r₂ disp₂)
    simp only [Inst.mk.injEq] at hi
    obtain ⟨-, -, -, hr, -⟩ := hi
    -- one relocation at the field: the same symbol
    have hS : S₁ = S₂ := by
      rcases hall₂ q₁ hq₁ with ⟨-, h, -⟩ | h | h
      · rw [← hsym₁, h]
      · rw [hk₁] at h; simp [relocWidth] at h; omega
      · omega
    subst hS
    rw [ha₁, Option.some.injEq] at ha₂
    rw [hr, ha₂]

end BeamcProofs.Sim
