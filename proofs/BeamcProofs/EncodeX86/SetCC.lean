/- Encoding of SETcc / MOVZX and the REX byte needed by SPL–DIL. -/
import BeamcProofs.EncodeX86.RR2

open Aeneas Aeneas.Std Result

namespace BeamcProofs.X86

open beamc_core

def setCCBytes (c : mach.Cond) (d : Std.U8) : List Std.U8 :=
  rr2Bytes false ⟨(0x90#8 + condX86 c : BitVec 8)⟩ 0#u8 d (decide (4 ≤ d.val ∧ d.val < 8))

def movzxBytes (d : Std.U8) : List Std.U8 :=
  rr2Bytes true 182#u8 d d false

theorem setCC_bytes_decode (c : mach.Cond) (d : Std.U8) :
    decodeX86 ((setCCBytes c d).map (·.bv)) =
      some ⟨0, false, [0x0F, 0x90#8 + condX86 c], 0, some (.reg (d.bv.setWidth 4)), []⟩ :=
  rr2_bytes_decode false ⟨(0x90#8 + condX86 c : BitVec 8)⟩ 0#u8 d _ (by intro w; cases c <;> cases w <;> decide)

theorem movzx_bytes_decode (d : Std.U8) :
    decodeX86 ((movzxBytes d).map (·.bv)) =
      some ⟨0, true, [0x0F, 0xB6], d.bv.setWidth 4, some (.reg (d.bv.setWidth 4)), []⟩ :=
  rr2_bytes_decode true 182#u8 d d false (by intro w; cases w <;> decide)

theorem setCC_low_encoding (c : mach.Cond) (d : Std.U8) (hd : d.val < 16) :
    d.val < 4 ∨ 8 ≤ d.val ∨ (setCCBytes c d).length = 4 := by
  by_cases h : 4 ≤ d.val ∧ d.val < 8
  · right; right
    have hforce : decide (4 ≤ d.val ∧ d.val < 8) = true := decide_eq_true h
    simp only [setCCBytes, hforce, rr2Bytes_force]
  · omega

theorem setcc_spec (e : Em) (c : mach.Cond) (d : Std.U8)
    (h : e.buf.val.length + 8 ≤ U32.max) :
    Emits (encode.x86_64.X86Emitter.setcc e c d) e (setCCBytes c d ++ movzxBytes d) := by
  have hop : (144#u8 + (⟨condX86 c⟩ : Std.U8) : Result Std.U8) = ok ⟨(0x90#8 + condX86 c : BitVec 8)⟩ := by
    cases c <;> rfl
  let force := decide (4 ≤ d.val ∧ d.val < 8)
  have hforce : (if d ≥ 4#u8 then decide (d < 8#u8) else false) = force := by
    by_cases h4 : 4 ≤ d.val
    · have h4' : d ≥ 4#u8 := h4
      simp [h4', force, h4, show (d < 8#u8) ↔ d.val < 8 from Iff.rfl]
    · have h4' : ¬ d ≥ 4#u8 := h4
      simp [h4', force, h4]
  have hw : (setCCBytes c d).length ≤ 4 := rr2Bytes_bound _ _ _ _ _
  have he : encode.x86_64.X86Emitter.setcc e c d =
      Aeneas.Std.bind (e.op_rr false (Array.to_slice (Array.make 2#usize [15#u8, ⟨(0x90#8 + condX86 c : BitVec 8)⟩]))
        0#u8 d force)
        (fun e' => e'.op_rr true (Array.to_slice (Array.make 2#usize [15#u8, 182#u8])) d d false) := by
    unfold encode.x86_64.X86Emitter.setcc
    simp only [x86_cond_code_spec, hop, bind_ok, lift]
    rw [← hforce]
    split <;> rfl
  rw [he]
  refine emits_bind (op_rr2_emits e false 15#u8 ⟨(0x90#8 + condX86 c : BitVec 8)⟩ 0#u8 d force (by omega)) ?_
  intro e' hb
  exact op_rr2_emits e' true 15#u8 182#u8 d d false (by
    change e'.buf.val = e.buf.val ++ setCCBytes c d at hb
    rw [hb, List.length_append]; omega)

end BeamcProofs.X86
