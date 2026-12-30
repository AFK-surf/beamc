/-
**The relocation-aware machines change only relocated instructions** (lead's ruling A, 12-11:
the top theorems run the object on `x86LTSR` / `a64LTSR`). At a pc that is neither an external
branch nor an instruction holding a relocated field, a step of `x86LTSR code relocs dataAddr` /
`a64LTSR code relocs` is exactly a step of `x86LTS code` / `a64LTS code`: the change of the
top-level ISA semantics is confined to relocation sites, where `x86LTS` / `a64LTS` would run the
linker's placeholder bytes. At a pc that is not an external branch but whose instruction overlaps a
relocated field, both machines are stuck (`x86LTSR_stuck_reloc` / `a64LTSR_stuck_reloc`): the
fail-closed rule as a statement.
-/
import BeamcProofs.Sim.MachToIsa.ExternReloc

namespace BeamcProofs.Sim

variable {dataAddr : String → Option (BitVec 64)}

open Aeneas Aeneas.Std BeamcProofs.Spec.Mach

theorem x86LTSR_step_iff {code : List Std.U8} {relocs : List Reloc} {s s' : X86St}
    {e : Option Obs} (hn : ¬ X86ExternAt code relocs s.pc) (hr : X86NoRelocAt code relocs s.pc) :
    (x86LTSR code relocs dataAddr).step s e s' ↔ (x86LTS code).step s e s' := by
  refine ⟨fun h => ?_, x86LTSR_step_of hn hr⟩
  obtain ⟨he, ⟨ha, -⟩ | ⟨-, bs, i, hb, hd, -, hx⟩ | ⟨r, a, hl, -⟩⟩ := h
  · exact absurd ha hn
  · exact ⟨he, bs, i, hb, hd, hx⟩
  · exfalso
    have hl' := hl
    obtain ⟨-, disp, S, hbl, -⟩ := hl'
    exact reloc_of_dataLea hl _ _ hbl (X86.lea_rip_decode r disp) (hr _ _ hbl (X86.lea_rip_decode r disp))

theorem a64LTSR_step_iff {code : List Std.U8} {relocs : List Reloc} {s s' : A64St}
    {e : Option Obs} (hn : ¬ A64ExternAt code relocs s.pc) (hr : NoRelocIn relocs s.pc 4) :
    (a64LTSR code relocs).step s e s' ↔ (a64LTS code).step s e s' := by
  refine ⟨fun h => ?_, a64LTSR_step_of hn hr⟩
  obtain ⟨he, ⟨ha, -⟩ | ⟨-, -, hs⟩⟩ := h
  · exact absurd ha hn
  · subst he; exact hs

/-- **Fail-closed on x86-64**: an instruction that is not an external branch and holds a relocated
field has no step. -/
theorem x86LTSR_stuck_reloc {code : List Std.U8} {relocs : List Reloc} {s s' : X86St}
    {e : Option Obs} (hn : ¬ X86ExternAt code relocs s.pc) (hr : ¬ X86NoRelocAt code relocs s.pc)
    (hdl : ∀ r a, ¬ X86DataLeaAt code relocs dataAddr s.pc r a) :
    ¬ (x86LTSR code relocs dataAddr).step s e s' := by
  rintro ⟨-, ⟨ha, -⟩ | ⟨-, bs, i, hb, hd, hno, -⟩ | ⟨r, a, hl, -⟩⟩
  · exact hn ha
  rotate_left
  · exact hdl r a hl
  · apply hr
    intro bs' i' hb' hd'
    obtain ⟨rfl, rfl⟩ := x86_decode_boundary hb hd hb' hd'
    exact hno

/-- **Fail-closed on AArch64**: a word that is not an external branch and holds a relocated field
has no step. -/
theorem a64LTSR_stuck_reloc {code : List Std.U8} {relocs : List Reloc} {s s' : A64St}
    {e : Option Obs} (hn : ¬ A64ExternAt code relocs s.pc) (hr : ¬ NoRelocIn relocs s.pc 4) :
    ¬ (a64LTSR code relocs).step s e s' := by
  rintro ⟨-, ⟨ha, -⟩ | ⟨-, hno, -⟩⟩
  · exact hn ha
  · exact hr hno

end BeamcProofs.Sim
