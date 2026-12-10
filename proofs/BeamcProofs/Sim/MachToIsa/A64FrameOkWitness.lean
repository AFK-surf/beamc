/- R10 witness for `A64FrameOk` (`A64Frame.lean`): the hypothesis bundle of the AArch64 frame lemmas
is met by the frames the production selector builds. `mach::frame_size_for_csr` (`mach.rs:8836`)
on AArch64 is `((content + extra + 15) / 16) * 16` with `extra = 16` when no callee-saved register is
saved and `8 · |saved| + 8` (the CSR slots plus the LR slot) otherwise; `|saved|` is
`saved_csr_mask.count_ones()`, which is `(selCsrs a64CsrList mask).length` for a 7-bit mask. -/
import BeamcProofs.Sim.MachToIsa.A64Frame

namespace BeamcProofs.Sim

/-- `mach::frame_size_for_csr` for `Target::LinuxAArch64` / `MacOSAArch64`, with `n` saved CSRs. -/
def a64FrameSize (content n : Nat) : Nat :=
  ((content + (if n = 0 then 16 else 8 * n + 8) + 15) / 16) * 16

/-- Every frame `frame_size_for_csr` produces satisfies `A64FrameOk` as long as it fits the
`STP`/`LDP` offset range (`mach::MAX_FRAME_BYTES = 32752` keeps it there). -/
theorem a64FrameOk_of_frameSize (content mask : Nat)
    (hle : a64FrameSize content (selCsrs a64CsrList mask).length ≤ 32768) :
    A64FrameOk (a64FrameSize content (selCsrs a64CsrList mask).length) mask := by
  unfold a64FrameSize at *
  constructor
  · split <;> omega
  · omega
  · split <;> omega
  · exact hle

/-- Concrete production frames: a leaf with no CSRs and no spill content (16 bytes), a function
saving x19/x20 with 16 bytes of spills (48 bytes), and one saving all seven CSRs (64 bytes). -/
example : A64FrameOk 16 0 := ⟨by decide, by decide, by decide, by decide⟩
example : A64FrameOk 48 0b11 := ⟨by decide, by decide, by decide, by decide⟩
example : A64FrameOk 64 0b1111111 := ⟨by decide, by decide, by decide, by decide⟩
example : a64FrameSize 0 (selCsrs a64CsrList 0).length = 16 := by decide
example : a64FrameSize 16 (selCsrs a64CsrList 0b11).length = 48 := by decide
example : a64FrameSize 0 (selCsrs a64CsrList 0b1111111).length = 64 := by decide

end BeamcProofs.Sim
