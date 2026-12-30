/-
**Every F0 branch relocation sits on a `call` / `jmp` (`b` / `bl`)** (B0b, #1160 review P2-3;
the rest of #1164 landed with #1145).

The pre-link ISA models (`x86LTSR` / `a64LTSR`, `Sim/MachToIsa/ExternReloc.lean`) send only an
`E8` / `E9` (`b` / `bl`) whose field is relocated to `externPc`. A relocation on any other
instruction (a `0F 8x` `jcc rel32`, say) would leave the model decoding the placeholder
displacement. On the F0 image this cannot happen: every `X86PcRel32` relocation's field follows
an `E8` / `E9` byte, and every `AArch64Call26` relocation is at a `b` / `bl` word
(`fetch32 code off = some w` with `w &&& 0x7C000000 = 0x14000000`, the form of #1160's
`A64ExternAt`), with the addend the models assume (−4 / 0). Both are checked by the kernel on the certified image's
tables (`Top/F0/CompiledData.lean`, generated from the compiler's output), whose `relocs` the
object's `.rela.text` equals (read back and compared row by row in `tests/f0_compiled_data.rs`).
-/
import BeamcProofs.Top.F0.CompiledData
import BeamcProofs.Sim.MachToIsa.A64Isa

namespace BeamcProofs.Top.F0.RelocBranches

open Aeneas Aeneas.Std beamc_core BeamcCore.Verify BeamcProofs.Top BeamcProofs.Top.F0.CompiledData

/-- The relocation kind is `X86PcRel32` (a `Bool`: the extracted `RelocKind` has no
`DecidableEq`). -/
def isX86PcRel32 : encode.RelocKind → Bool
  | .X86PcRel32 => true
  | _ => false

/-- The relocation kind is `AArch64Call26`. -/
def isA64Call26 : encode.RelocKind → Bool
  | .AArch64Call26 => true
  | _ => false

theorem isX86PcRel32_iff (k : encode.RelocKind) : isX86PcRel32 k = true ↔ k = .X86PcRel32 := by
  cases k <;> simp [isX86PcRel32]

theorem isA64Call26_iff (k : encode.RelocKind) : isA64Call26 k = true ↔ k = .AArch64Call26 := by
  cases k <;> simp [isA64Call26]

/-- x86-64, checked by the kernel: each relocation of the F0 image is an `X86PcRel32` one with
addend −4 whose 4-byte field lies in the text right after an `E8` (`call rel32`) or `E9`
(`jmp rel32`) byte. -/
theorem relocsF0_on_branch_b :
    ∀ r ∈ tablesF0.relocs, isX86PcRel32 r.kind = true ∧
      r.addend.val = -4 ∧ 1 ≤ r.offset.val ∧ r.offset.val + 4 ≤ tablesF0.text.length ∧
      (tablesF0.text[r.offset.val - 1]? = some 232#u8 ∨
        tablesF0.text[r.offset.val - 1]? = some 233#u8) := by
  decide +kernel

theorem relocsF0_on_branch :
    ∀ r ∈ tablesF0.relocs, r.kind = .X86PcRel32 ∧
      r.addend.val = -4 ∧ 1 ≤ r.offset.val ∧ r.offset.val + 4 ≤ tablesF0.text.length ∧
      (tablesF0.text[r.offset.val - 1]? = some 232#u8 ∨
        tablesF0.text[r.offset.val - 1]? = some 233#u8) := by
  intro r hr
  obtain ⟨hk, h⟩ := relocsF0_on_branch_b r hr
  exact ⟨(isX86PcRel32_iff _).1 hk, h⟩

/-- AArch64, checked by the kernel: each relocation of the F0 image is an `AArch64Call26` one
with addend 0 at a 4-aligned word of the text that is a `b` / `bl`
(`w &&& 0x7C000000 = 0x14000000`). -/
theorem relocsF0A64_on_branch_b :
    ∀ r ∈ tablesF0A64.relocs, isA64Call26 r.kind = true ∧
      r.addend.val = 0 ∧ r.offset.val % 4 = 0 ∧
      (BeamcProofs.Sim.fetch32 tablesF0A64.text r.offset.val).any
        (fun w => w &&& 0x7C000000#32 == 0x14000000#32) = true := by
  decide +kernel

theorem relocsF0A64_on_branch :
    ∀ r ∈ tablesF0A64.relocs, r.kind = .AArch64Call26 ∧
      r.addend.val = 0 ∧ r.offset.val % 4 = 0 ∧
      ∃ w, BeamcProofs.Sim.fetch32 tablesF0A64.text r.offset.val = some w ∧
        w &&& 0x7C000000#32 = 0x14000000#32 := by
  intro r hr
  obtain ⟨hk, ha, h4, hw⟩ := relocsF0A64_on_branch_b r hr
  refine ⟨(isA64Call26_iff _).1 hk, ha, h4, ?_⟩
  cases h : BeamcProofs.Sim.fetch32 tablesF0A64.text r.offset.val with
  | none => simp [h] at hw
  | some w => exact ⟨w, rfl, by simpa [h] using hw⟩

end BeamcProofs.Top.F0.RelocBranches
