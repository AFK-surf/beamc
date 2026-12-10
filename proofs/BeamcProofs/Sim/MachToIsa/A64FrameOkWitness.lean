/- R10 witnesses for the V1.4 frame-lemma side conditions: `A64FrameOk` (`A64Frame.lean`), and at the
end the x86-64 ones (`x86FrameOk_production`). `A64FrameOk`, the hypothesis bundle of the AArch64 frame lemmas,
is met by the frames the production selector builds. `mach::frame_size_for_csr` (`mach.rs:8836`)
on AArch64 is `((content + extra + 15) / 16) * 16` with `extra = 16` when no callee-saved register is
saved and `8 · |saved| + 8` (the CSR slots plus the LR slot) otherwise; `|saved|` is
`saved_csr_mask.count_ones()`, which is `(selCsrs a64CsrList mask).length` for a 7-bit mask. -/
import BeamcProofs.Sim.MachToIsa.A64Frame
import BeamcProofs.Sim.MachToIsa.X86FrameEmit
import BeamcCore.Mach.Funs
import BeamcProofs.Ssa.VerifyCommon

open Aeneas Aeneas.Std Aeneas.Std.Result Aeneas.Std.WP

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


/-! ## The production function itself (R10 on the real `mach::frame_size_for_csr`) -/

open BeamcCore.Mach beamc_core BeamcCore.Opt in
/-- `count_ones` of a 7-bit mask is the number of AArch64 CSRs it selects. -/
theorem a64_count_ones (mask : Std.U8) (hm : mask.val < 128) :
    core.num.U8.count_ones mask = ok ⟨BitVec.ofNat 32 (selCsrs a64CsrList mask.val).length⟩ := by
  unfold core.num.U8.count_ones
  have hb : mask.bv = BitVec.ofNat 8 mask.val := by
    apply BitVec.eq_of_toNat_eq
    show mask.bv.toNat = (BitVec.ofNat 8 mask.bv.toNat).toNat
    simp
  rw [hb]
  generalize mask.val = n at hm ⊢
  interval_cases n <;> rfl

open BeamcCore.Mach beamc_core BeamcCore.Opt in
/-- The extracted `mach::frame_size_for_csr` on AArch64 computes `a64FrameSize`. -/
theorem a64_frame_size_for_csr_spec (target : Target)
    (ht : target = .LinuxAArch64 ∨ target = .MacOSAArch64) (content : Std.U32) (mask : Std.U8)
    (hm : mask.val < 128) (fits : content.val + 80 ≤ Std.U32.max) :
    mach.frame_size_for_csr target content mask ⦃ f =>
      f.val = a64FrameSize content.val (selCsrs a64CsrList mask.val).length ⦄ := by
  obtain ⟨n, hn⟩ : ∃ n, n = (selCsrs a64CsrList mask.val).length := ⟨_, rfl⟩
  have hn7 : n ≤ 7 := hn ▸ selCsrs_len7 _
  rw [← hn]
  have hc : core.num.U8.count_ones mask = ok ⟨BitVec.ofNat 32 n⟩ := hn ▸ a64_count_ones mask hm
  have hv : (⟨BitVec.ofNat 32 n⟩ : Std.U32).val = n := by
    show (BitVec.ofNat 32 n).toNat = n
    simp; omega
  have hmax : Std.U32.max = 4294967295 := U32.max_eq
  rw [hmax] at fits
  clear hn
  rcases ht with rfl | rfl <;>
    simp only [mach.frame_size_for_csr, hc, bind_ok] <;> step* <;> split <;> step* <;>
    simp_all [a64FrameSize, U32.max_eq, UScalar.max_UScalarTy_U32_eq] <;> (try split_ifs at * ) <;>
    omega

open BeamcCore.Mach beamc_core BeamcCore.Opt in
/-- **R10 on the production function**: every frame the AArch64 selector computes with
`frame_size_for_csr` (7-bit CSR mask, contents that fit) satisfies `A64FrameOk`, given the
`≤ 32768` bound `mach::MAX_FRAME_BYTES` keeps. -/
theorem a64FrameOk_production (target : Target)
    (ht : target = .LinuxAArch64 ∨ target = .MacOSAArch64) (content : Std.U32) (mask : Std.U8)
    (hm : mask.val < 128) (fits : content.val + 80 ≤ Std.U32.max) :
    ∃ f, mach.frame_size_for_csr target content mask = ok f ∧
      (f.val ≤ 32768 → A64FrameOk f.val mask.val) := by
  obtain ⟨f, hf, hval⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).mp
    (a64_frame_size_for_csr_spec target ht content mask hm fits)
  refine ⟨f, hf, fun hle => ?_⟩
  rw [hval] at hle ⊢
  exact a64FrameOk_of_frameSize content.val mask.val hle


/-! ## x86-64: the frame side conditions of the V1.4 lemmas on the production function -/

open BeamcCore.Mach beamc_core BeamcCore.Opt in
/-- The extracted `mach::frame_size_for_csr` on x86-64 (3-bit CSR mask). -/
theorem x86_frame_size_for_csr_spec (content : Std.U32) (mask : Std.U8) (hm : mask.val < 8)
    (fits : content.val + 80 ≤ Std.U32.max) :
    mach.frame_size_for_csr .LinuxX86_64 content mask ⦃ f =>
      f.val = (content.val + 8 * (x86CsrSaved mask.val).length + 8 + 15) / 16 * 16 - 8 ⦄ := by
  obtain ⟨n, hn⟩ : ∃ n, n = (x86CsrSaved mask.val).length := ⟨_, rfl⟩
  have hn3 : n ≤ 3 := hn ▸ x86_csrSaved_length _
  rw [← hn]
  have hc : core.num.U8.count_ones mask = ok ⟨BitVec.ofNat 32 n⟩ := hn ▸ count_ones_spec mask hm
  have hv : (⟨BitVec.ofNat 32 n⟩ : Std.U32).val = n := by
    show (BitVec.ofNat 32 n).toNat = n
    simp; omega
  have hmax : Std.U32.max = 4294967295 := U32.max_eq
  rw [hmax] at fits
  clear hn
  simp only [mach.frame_size_for_csr, hc, bind_ok]
  step*

open BeamcCore.Mach beamc_core BeamcCore.Opt in
/-- **R10 on the production function (x86-64)**: every frame `frame_size_for_csr` computes meets
the side conditions of the V1.4 frame lemmas (`x86_frameEnter_run` & co.) that do not depend on
the selector: nonzero and room for the saved CSRs (the mask is 3 bits wide; `< 2^31` comes from
`mach::MAX_FRAME_BYTES`, not proved here). -/
theorem x86FrameOk_production (content : Std.U32) (mask : Std.U8) (hm : mask.val < 8)
    (fits : content.val + 80 ≤ Std.U32.max) :
    ∃ f, mach.frame_size_for_csr .LinuxX86_64 content mask = ok f ∧ f.val ≠ 0 ∧
      8 * (x86CsrSaved mask.val).length ≤ f.val := by
  obtain ⟨f, hf, hval⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).mp
    (x86_frame_size_for_csr_spec content mask hm fits)
  refine ⟨f, hf, ?_, ?_⟩ <;> rw [hval] <;> omega

end BeamcProofs.Sim
