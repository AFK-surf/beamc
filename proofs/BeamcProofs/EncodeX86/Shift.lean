import BeamcProofs.EncodeX86.Emitter

open Aeneas Aeneas.Std Result

namespace BeamcProofs.X86

open beamc_core BeamcProofs

def shiftDigit : mach.ShiftOp → Std.U8
  | .Shl => 4#u8
  | .Shr => 5#u8
  | .Sar => 7#u8

/-- Group-2 immediate shift, including the 64-bit count mask. -/
theorem shift_spec (e : Em) (op : mach.ShiftOp) (d amt : Std.U8)
    (h : e.buf.val.length + 4 ≤ U32.max) :
    ∃ bs, Emits (encode.x86_64.X86Emitter.shift e op d amt) e bs ∧ bs.length = 4 ∧
      decodeX86 (bs.map (·.bv)) = some
        ⟨0, true, [0xC1], (shiftDigit op).bv.setWidth 4, some (.reg (d.bv.setWidth 4)),
          [(amt &&& 63#u8).bv]⟩ := by
  let digit := shiftDigit op
  have he : encode.x86_64.X86Emitter.shift e op d amt =
      Aeneas.Std.bind (encode.x86_64.X86Emitter.op_rr e true
        (Array.to_slice (Array.make 1#usize [193#u8])) digit d false)
        (fun x => x.b (amt &&& 63#u8)) := by
    cases op <;> simp only [encode.x86_64.X86Emitter.shift, shiftDigit, digit, lift, bind_ok]
  rw [he]
  have hl := rexBytes_length true digit 0#u8 d false
  refine ⟨_, emits_bind (op_rr1_emits e true 193#u8 digit d false (by omega))
    (fun e' hp => b_emits e' (amt &&& 63#u8) (by rw [hp]; simp; omega)), ?_, ?_⟩
  · rw [rexBytes_w]; rfl
  · rw [rexBytes_w]
    simp only [List.map_cons, List.map_nil, List.nil_append, List.cons_append, U8.ofNat_bv,
      UScalarTy.U8_numBits_eq, List.singleton_append]
    rw [show ∀ a b c v : BitVec 8, [a, b, c, v] = [a, b, c] ++ [v] from fun _ _ _ _ => rfl]
    rw [decode_rex_op_rr _ _ _ _ (by simp only [rexByte]; bitblast)
      (by simp only [modrmRR]; bitblast) (by decide) (by rw [List.length_singleton]; decide)]
    dsimp only [digit]
    x86_fields

end BeamcProofs.X86
