/- What the extracted `emit_primitive_id` (Verify slice; the emitter production and
`verify_encoded` use for `MachOp::PrimDesc`) writes on both backends. Kept apart from the per-op
block files so that importing the Verify slice does not reach the encoder proofs. -/
import BeamcProofs.Sim.MachToIsa.X86BlockSym
import BeamcProofs.Sim.MachToIsa.A64BlockSym
import BeamcCore.Verify.Funs

open Aeneas Aeneas.Std Result

namespace BeamcProofs.Sim

open beamc_core BeamcProofs BeamcProofs.X86 BeamcProofs.A64

/-- `emit_primitive_id` (the emitter production and `verify_encoded` use for `PrimDesc`) writes
`primIdBytes dst 0` and records the id field for `PrimTable::patch`. -/
theorem x86_emit_primitive_id (e : Em) (fixups : alloc.vec.Vec BeamcCore.Verify.encode.prim_table.PrimFixup)
    (d : Std.U8) (l : Std.U32) (h : e.buf.val.length + 6 ≤ U32.max)
    (hf : fixups.val.length + 1 ≤ U32.max) :
    ∃ e' fixups', BeamcCore.Verify.encode.x86_64.emit_primitive_id e fixups d l = ok (e', fixups') ∧
      e'.buf.val = e.buf.val ++ primIdBytes d 0 := by
  obtain ⟨e1, he1, hb1⟩ := mov_ri_zero_emits e d h
  have hl : 5 ≤ (primIdBytes d 0).length := by simp [primIdBytes, le32]
  have hlen : (primIdBytes d 0).length ≤ 6 := by
    have := rexBytes_length false 0#u8 0#u8 d false
    simp [primIdBytes, le32]; omega
  have hc : (UScalar.cast .U32 (alloc.vec.Vec.len e1.buf)).val = e1.buf.val.length := by
    have : e1.buf.val.length ≤ U32.max := by rw [hb1, List.length_append]; omega
    simp only [alloc.vec.Vec.len] at *; scalar_tac
  obtain ⟨q, hq, _⟩ := usub_ok (UScalar.cast .U32 (alloc.vec.Vec.len e1.buf)) 4#u32 (by
    rw [hc, hb1, List.length_append]; change 4 ≤ _; omega)
  exact ⟨e1, _, by
    simp only [BeamcCore.Verify.encode.x86_64.emit_primitive_id, he1, bind_ok, lift, hq,
      push_ok _ _ hf]
    rfl, hb1⟩


/-- `emit_primitive_id dst _ wide` writes `movz dst, #0` (and `movk dst, #0, lsl 16` for wide
ids), the id fields `PrimTable::patch` fills. -/
theorem a64_emit_primitive_id (e : encode.aarch64.A64Emitter)
    (fixups : alloc.vec.Vec BeamcCore.Verify.encode.prim_table.PrimFixup) (d : Std.U8) (l : Std.U32) (wide : Bool)
    (h : e.buf.val.length + 8 ≤ U32.max) (hf : fixups.val.length + 1 ≤ U32.max) :
    ∃ (e' : encode.aarch64.A64Emitter) (fixups' : alloc.vec.Vec BeamcCore.Verify.encode.prim_table.PrimFixup)
      (ws : List (BitVec 32)), BeamcCore.Verify.encode.aarch64.emit_primitive_id e fixups d l wide =
        ok (e', fixups') ∧ e'.buf.val = e.buf.val ++ (ws.map le32).flatten ∧
      ws.map decodeA64 = (a64PrimInsts (d.bv.setWidth 5) 0 0 wide).map some := by
  obtain ⟨a, ha, hda⟩ := movz_spec d 0#u32 0#u32 (by decide)
  obtain ⟨e1, he1, hb1⟩ := w_spec e a (by omega)
  cases wide
  · exact ⟨e1, _, [a.bv], by
      simp only [BeamcCore.Verify.encode.aarch64.emit_primitive_id, encode.aarch64.A64Emitter.pos,
        bind_ok, push_ok _ _ hf, ha, he1, Bool.false_eq_true, ite_false]
      rfl, by rw [hb1]; simp, by simpa [a64PrimInsts] using hda⟩
  · obtain ⟨b, hb, hdb⟩ := movk_spec d 0#u32 1#u32 (by decide)
    obtain ⟨e2, he2, hb2⟩ := w_spec e1 b (by rw [hb1]; simp [le32]; omega)
    exact ⟨e2, _, [a.bv, b.bv], by
      simp only [BeamcCore.Verify.encode.aarch64.emit_primitive_id, encode.aarch64.A64Emitter.pos,
        bind_ok, push_ok _ _ hf, ha, he1, hb, he2, ite_true]
      rfl, by rw [hb2, hb1]; simp, by simp [a64PrimInsts, hda, hdb]⟩


end BeamcProofs.Sim
