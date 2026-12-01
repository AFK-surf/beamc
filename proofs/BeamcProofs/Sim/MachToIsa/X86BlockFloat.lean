/- Scalar conversions and bit-preserving moves between the scalar-double and general register files. -/
import BeamcProofs.Sim.MachToIsa.X86BlockMemory
import BeamcProofs.EncodeX86.Float

open Aeneas Aeneas.Std Result

namespace BeamcProofs.Sim

open beamc_core BeamcProofs BeamcProofs.X86 BeamcProofs.Spec.Mach

theorem x86_movaps_block {bs d r} (hd : X86Fpr d.val) (hr : X86Fpr r.val)
    (dec : decodeX86 (bs.map (·.bv)) = some (movapsInst d r)) :
    BlockX86 bs (effOp (.MovRR d r)) := by
  intro code s m hf h _
  refine ⟨_, x86_run_one hf dec ExecX86.movaps, rfl, ?_⟩
  simpa only [RegsRelX86, effOp, xmm_rel h hr, X86St.adv] using xmm_write_keep h d (m.regs r.val) hd

theorem x86_movq_fg_block {bs d r} (hd : X86Fpr d.val) (hr : r.val < 16)
    (dec : decodeX86 (bs.map (·.bv)) = some
      ⟨0x66, true, [0x0F, 0x6E], d.bv.setWidth 4, some (.reg (r.bv.setWidth 4)), []⟩) :
    BlockX86 bs (effOp (.MovRR d r)) := by
  intro code s m hf h _
  refine ⟨_, x86_run_one hf dec ExecX86.movqFG, rfl, ?_⟩
  simpa only [RegsRelX86, effOp, x86_reg4 r hr, h.regs _ hr, X86St.adv] using
    xmm_write_keep h d (m.regs r.val) hd

theorem x86_movq_gf_block {bs d r} (hd : d.val < 16) (hr : X86Fpr r.val)
    (dec : decodeX86 (bs.map (·.bv)) = some
      ⟨0x66, true, [0x0F, 0x7E], r.bv.setWidth 4, some (.reg (d.bv.setWidth 4)), []⟩) :
    BlockX86 bs (effOp (.MovRR d r)) := by
  intro code s m hf h _
  refine ⟨_, x86_run_one hf dec ExecX86.movqGF, rfl, ?_⟩
  simpa only [RegsRelX86, effOp, xmm_rel h hr, X86St.adv] using x86_write_keep h d (m.regs r.val) hd


theorem x86_int_to_float_block {bs d r} (hd : X86Fpr d.val) (hr : r.val < 16)
    (dec : decodeX86 (bs.map (·.bv)) = some
      ⟨0xF2, true, [0x0F, 0x2A], d.bv.setWidth 4, some (.reg (r.bv.setWidth 4)), []⟩) :
    BlockX86 bs (effOp (.IntToFloat d r)) := by
  intro code s m hf h _
  refine ⟨_, x86_run_one hf dec ExecX86.cvtsi2sd, rfl, ?_⟩
  simpa only [RegsRelX86, effOp, x86_reg4 r hr, h.regs _ hr, X86St.adv] using
    xmm_write_keep h d (F64.ofSigned (m.regs r.val)) hd

theorem x86_float_to_int_block {bs d r} (hd : d.val < 16) (hr : X86Fpr r.val)
    (dec : decodeX86 (bs.map (·.bv)) = some
      ⟨0xF2, true, [0x0F, 0x2C], d.bv.setWidth 4, some (.reg (r.bv.setWidth 4)), []⟩) :
    BlockX86 bs (effOp (.FloatToInt d r)) (EffPre (.FloatToInt d r)) := by
  intro code s m hf h hv
  have hin : F64.truncInRange (s.xmm (r.bv.setWidth 4)) := by
    rw [xmm_rel h hr]
    exact hv
  refine ⟨_, x86_run_one hf dec (ExecX86.cvttsd2si hin), rfl, ?_⟩
  simpa only [RegsRelX86, effOp, xmm_rel h hr, X86St.adv] using
    x86_write_keep h d (F64.truncWord (m.regs r.val)) hd


/-- Clearing the lane with XORPS breaks the conversion's false dependency
on the old destination. The low lane is overwritten by CVTSI2SD next. -/
theorem xorps_self_spec (e : Em) (d : Std.U8) (h : e.buf.val.length + 4 ≤ U32.max) :
    Emits (encode.x86_64.X86Emitter.xorps e d d) e (rr2Bytes false 87#u8 d d false) ∧
      decodeX86 ((rr2Bytes false 87#u8 d d false).map (·.bv)) =
        some ⟨0, false, [0x0F, 0x57], d.bv.setWidth 4, some (.reg (d.bv.setWidth 4)), []⟩ := by
  refine ⟨?_, rr2_bytes_decode false 87#u8 d d false (by intro w; cases w <;> decide)⟩
  have hl := rexBytes_length false d 0#u8 d false
  unfold encode.x86_64.X86Emitter.xorps rr2Bytes
  simp (disch := decide) only [ushl_lit, lift, bind_ok]
  refine emits_bind (rex_emits e false d 0#u8 d false (by omega)) (fun e1 he1 => ?_)
  refine emits_bind (b_emits e1 15#u8 (by rw [he1]; simp; omega)) (fun e2 he2 => ?_)
  refine emits_bind (b_emits e2 87#u8 (by rw [he2, he1]; simp; omega)) (fun e3 he3 => ?_)
  apply emits_congr (b_emits e3 _ (by rw [he3, he2, he1]; simp; omega))
  congr 1

theorem x86_cleared_int_to_float_block {first second d r} (hd : X86Fpr d.val) (hr : r.val < 16)
    (hfirst : decodeX86 (first.map (·.bv)) = some
      ⟨0, false, [0x0F, 0x57], d.bv.setWidth 4, some (.reg (d.bv.setWidth 4)), []⟩)
    (hsecond : decodeX86 (second.map (·.bv)) = some
      ⟨0xF2, true, [0x0F, 0x2A], d.bv.setWidth 4, some (.reg (r.bv.setWidth 4)), []⟩) :
    BlockX86 (first ++ second) (effOp (.IntToFloat d r)) := by
  intro code s m hall h _
  obtain ⟨pre, post, hcode, hpc⟩ := hall
  let t := (s.writeXmm (d.bv.setWidth 4) 0).adv first.length
  have ht : t.pc = s.pc + first.length := rfl
  have h1 : X86BytesAt code s.pc first := ⟨pre, second ++ post, by simpa [List.append_assoc] using hcode, hpc⟩
  have h2 : X86BytesAt code t.pc second := ⟨pre ++ first, post,
    by simpa [List.append_assoc] using hcode, by simp [ht, hpc]⟩
  have hreg : RegsRelX86 (m.set d.val 0) t := xmm_write_keep h d 0 hd
  obtain ⟨u, hrun, hu, hrel⟩ := x86_int_to_float_block hd hr hsecond code t (m.set d.val 0) h2 hreg trivial
  refine ⟨u, (x86_run_one h1 hfirst ExecX86.xorpsSelf).trans hrun,
    by rw [hu, ht, List.length_append, Nat.add_assoc], ?_⟩
  have hne : r.val ≠ d.val := by have := hd.1; omega
  simpa only [effOp, MState.set, Function.update_of_ne hne, update_update] using hrel

end BeamcProofs.Sim
