/-
`encode::aarch64::emit_op` on the integer fragment: what one op appends to the code buffer and
to the label / fixup bookkeeping, with the block semantics of the appended words.
-/
import BeamcProofs.Sim.MachToIsa.A64Block
import BeamcProofs.Sim.MachToIsa.A64BlockShift
import BeamcProofs.Sim.MachToIsa.A64BlockLea
import BeamcProofs.Sim.MachToIsa.A64BlockMul
import BeamcProofs.Sim.MachToIsa.A64BlockSetCC
import BeamcProofs.Sim.MachToIsa.A64BlockFloat
import BeamcProofs.Sim.MachToIsa.A64BlockBitops
import BeamcProofs.Sim.MachToIsa.A64BlockSym
import BeamcProofs.Sim.MachToIsa.A64BlockLoadIdx
import BeamcProofs.Sim.MachToIsa.A64BlockFloatNeg

open Aeneas Aeneas.Std Result

namespace BeamcProofs.Sim

open beamc_core BeamcProofs BeamcProofs.A64 BeamcProofs.Spec.Mach

/-- Integer-fragment ops with AArch64 fragment registers. -/
def FragA64 : mach.MachOp → Prop
  | .Label _ => True
  | .MovRR d s => A64Tracked d.val ∧ A64Tracked s.val
  | .MovRI d _ => A64Reg d.val
  | .Load t b _ | .Store t b _ => A64Tracked t.val ∧ A64Base b.val
  | .Lea d b _ => A64Base d.val ∧ A64Base b.val
  | .AluRR _ d s | .MulOvf d s => A64Reg d.val ∧ A64Reg s.val
  | .AluRI _ d _ => A64Reg d.val
  | .Shift _ d _ | .Bswap d _ | .RorRI d _ => A64Reg d.val
  | .CmpRR a b => A64Reg a.val ∧ A64Reg b.val
  | .CmpRI a _ => A64Reg a.val
  | .Jmp _ => True
  | .FloatBin _ d a b => A64Fpr d.val ∧ A64Fpr a.val ∧ A64Fpr b.val
  | .FloatSqrt d a => A64Fpr d.val ∧ A64Fpr a.val
  | .IntToFloat d s => A64Fpr d.val ∧ A64Reg s.val
  | .FloatToInt d s => A64Reg d.val ∧ A64Fpr s.val
  | .SetCC c d => A64Reg d.val ∧ MachIntCond c
  | .Jcc c _ => MachIntCond c
  | _ => False

/-- `FragA64` with `x17` admitted where the encoding borrows only `x16` (`Lea`'s destination,
`CmpRR`'s operands; PROBE-SCRATCH-A64): the class `emit_op_straight` needs. -/
def FragA64S : mach.MachOp → Prop
  | .Label _ => True
  | .MovRR d s => A64Tracked d.val ∧ A64Tracked s.val
  | .MovRI d _ => A64Reg d.val
  | .Load t b _ | .Store t b _ => A64Tracked t.val ∧ A64Base b.val
  | .Lea d b _ => A64LeaReg d.val ∧ A64Base b.val
  | .AluRR _ d s | .MulOvf d s => A64Reg d.val ∧ A64Reg s.val
  | .AluRI _ d _ => A64Reg d.val
  | .Shift _ d _ | .Bswap d _ | .RorRI d _ => A64Reg d.val
  | .CmpRR a b => A64RegS a.val ∧ A64RegS b.val
  | .CmpRI a _ => A64Reg a.val
  | .Jmp _ => True
  | .FloatBin _ d a b => A64Fpr d.val ∧ A64Fpr a.val ∧ A64Fpr b.val
  | .FloatSqrt d a => A64Fpr d.val ∧ A64Fpr a.val
  | .IntToFloat d s => A64Fpr d.val ∧ A64Reg s.val
  | .FloatToInt d s => A64Reg d.val ∧ A64Fpr s.val
  | .SetCC c d => A64Reg d.val ∧ MachIntCond c
  | .Jcc c _ => MachIntCond c
  | _ => False

theorem FragA64.toS {op : mach.MachOp} (h : FragA64 op) : FragA64S op := by
  cases op <;> unfold FragA64 at h <;> unfold FragA64S <;>
    first
    | exact h
    | exact ⟨Or.inl h.1, h.2⟩
    | exact ⟨Or.inl h.1, Or.inl h.2⟩

theorem fpr_lt (r : Std.U8) (h : r.val < 31) : ¬ (r >= mach.FPR_BASE) := by
  intro hc; have : (mach.FPR_BASE : Std.U8).val ≤ r.val := hc
  simp only [mach.FPR_BASE] at this; simp at this; omega

/-- A straight-line fragment op appends words that implement `effOp` and leaves the
bookkeeping unchanged. -/
theorem emit_op_straight (e : encode.aarch64.A64Emitter) (st : encode.aarch64.OpsState)
    (ops : Slice mach.MachOp) (i : Std.Usize) (pb : Std.U32) (op : mach.MachOp)
    (hop : ops.val[i.val]? = some op) (hs : Straight op) (hf : FragA64S op)
    (hnf : ∀ d s next, op = .MovRR d s → ops.val[i.val + 1]? = some next →
      encode.aarch64.A64Emitter.fuse_mov e d s next = ok (false, e))
    (h : e.buf.val.length + 20 ≤ U32.max) :
    ∃ e' ws, encode.aarch64.emit_op e st ops i pb = ok (1#usize, e', st) ∧
      e'.buf.val = e.buf.val ++ (ws.map le32).flatten ∧ ws.length ≤ 5 ∧ BlockA64 ws (effOp op) (EffPre op) := by
  unfold encode.aarch64.emit_op
  rw [slice_index_ok' ops i op hop, bind_ok]
  cases op with
  | MovRI d imm =>
    obtain ⟨e', ws, he, hb, hl, hblk⟩ := mov_ri_block e d imm hf (by omega)
    exact ⟨e', ws, by simp only [he, bind_ok], hb, by omega, hblk⟩
  | Load t b off =>
    have hmem := hf.1.elim
      (fun hg => a64_mem_block e true t b off hg hf.2 h)
      (fun hp => a64_mem_d_block e true t b off hp hf.2 h)
    obtain ⟨e', ws, he, hb, hl, hrun⟩ := hmem
    simp only [↓reduceIte] at he
    exact ⟨e', ws, by simp only [he, bind_ok], hb, hl, hrun⟩
  | Store t b off =>
    have hmem := hf.1.elim
      (fun hg => a64_mem_block e false t b off hg hf.2 h)
      (fun hp => a64_mem_d_block e false t b off hp hf.2 h)
    obtain ⟨e', ws, he, hb, hl, hrun⟩ := hmem
    simp only [Bool.false_eq_true, ↓reduceIte] at he
    exact ⟨e', ws, by simp only [he, bind_ok], hb, hl, hrun⟩
  | Lea d b off =>
    obtain ⟨e', ws, he, hb, hl, hrun⟩ := a64_lea_block e d b off hf.1 hf.2 h
    exact ⟨e', ws, by simp only [he, bind_ok], hb, hl, hrun⟩
  | AluRR op d s =>
    obtain ⟨e', ws, he, hb, hl, hblk⟩ := alu_rr_block e op d s hf.1 hf.2 (by omega)
    exact ⟨e', ws, by simp only [he, bind_ok], hb, by omega, hblk⟩
  | AluRI op d imm =>
    cases op
    · obtain ⟨e', ws, he, hb, hl, hblk⟩ := alu_ri_addsub_block e false d imm hf h
      exact ⟨e', ws, by simp only [addSubOp] at he; simp only [he, bind_ok], hb, hl, hblk⟩
    · obtain ⟨e', ws, he, hb, hl, hblk⟩ := alu_ri_addsub_block e true d imm hf h
      exact ⟨e', ws, by simp only [addSubOp] at he; simp only [he, bind_ok], hb, hl, hblk⟩
    · obtain ⟨e', ws, he, hb, hl, hblk⟩ := alu_ri_logic_block e .And 0 rfl d imm hf h
      exact ⟨e', ws, by simp only [he, bind_ok], hb, hl, hblk⟩
    · obtain ⟨e', ws, he, hb, hl, hblk⟩ := alu_ri_logic_block e .Or 1 rfl d imm hf h
      exact ⟨e', ws, by simp only [he, bind_ok], hb, hl, hblk⟩
    · obtain ⟨e', ws, he, hb, hl, hblk⟩ := alu_ri_logic_block e .Xor 2 rfl d imm hf h
      exact ⟨e', ws, by simp only [he, bind_ok], hb, hl, hblk⟩
    · obtain ⟨e', ws, he, hb, hl, hblk⟩ := alu_ri_mul_block e d imm hf h
      exact ⟨e', ws, by simp only [he, bind_ok], hb, hl, hblk⟩
  | MulOvf d r =>
    obtain ⟨e', ws, he, hb, hl, hrun⟩ := a64_mul_ovf_block e d r hf.1 hf.2 (by omega)
    refine ⟨e', ws, ?_, hb, by omega, hrun⟩
    have hrun := congrArg (fun x : Result encode.aarch64.A64Emitter =>
      Aeneas.Std.bind x (fun out => ok (1#usize, out, st))) he
    simpa only [Aeneas.Std.bind_assoc, Aeneas.Std.bind_assoc_eq, bind_ok] using hrun
  | SetCC c d =>
    obtain ⟨e', w, he, hb, hrun⟩ := a64_setcc_block e c d hf.1 (by omega)
    refine ⟨e', [w], ?_, by simp [hb], by simp, hrun⟩
    have hrun := congrArg (fun x : Result encode.aarch64.A64Emitter =>
      Aeneas.Std.bind x (fun out => ok (1#usize, out, st))) he
    simpa only [Aeneas.Std.bind_assoc, Aeneas.Std.bind_assoc_eq, bind_ok] using hrun
  | Shift op d amt =>
    obtain ⟨e', w, he, hb, hblk⟩ := shift3_block e op d d amt hf hf (by omega)
    exact ⟨e', [w], by simp [encode.aarch64.A64Emitter.shift, he], by simp [hb], by simp, hblk⟩
  | Bswap d wide =>
    obtain ⟨w, hw, hdec⟩ := rev_spec d d wide
    obtain ⟨e', he, hb⟩ := w_spec e w (by omega)
    exact ⟨e', [w.bv], by simp only [hw, he, bind_ok], by simp [hb], by simp,
      a64_bswap_block hf hdec⟩
  | RorRI d amt =>
    obtain ⟨w, hw, hdec⟩ := ror_imm_spec d d amt
    obtain ⟨e', he, hb⟩ := w_spec e w (by omega)
    exact ⟨e', [w.bv], by simp only [hw, he, bind_ok], by simp [hb], by simp,
      a64_ror_block hf hdec⟩
  | FloatBin bin d a b =>
    obtain ⟨e', w, he, bytes, dec⟩ := float_emit_op_spec e st ops i pb _ _ hop
      (rfl : floatInst (.FloatBin bin d a b) = some _) (by omega)
    refine ⟨e', [w], ?_, by simpa using bytes, by simp, a64_float_bin_block hf.1 hf.2.1 hf.2.2 dec⟩
    simpa only [encode.aarch64.emit_op, slice_index_ok' ops i _ hop, bind_ok] using he
  | FloatSqrt d a =>
    obtain ⟨e', w, he, bytes, dec⟩ := float_emit_op_spec e st ops i pb _ _ hop
      (rfl : floatInst (.FloatSqrt d a) = some _) (by omega)
    refine ⟨e', [w], ?_, by simpa using bytes, by simp, a64_float_sqrt_block hf.1 hf.2 dec⟩
    simpa only [encode.aarch64.emit_op, slice_index_ok' ops i _ hop, bind_ok] using he
  | IntToFloat d s =>
    obtain ⟨e', w, he, bytes, dec⟩ := float_emit_op_spec e st ops i pb _ _ hop
      (rfl : floatInst (.IntToFloat d s) = some _) (by omega)
    refine ⟨e', [w], ?_, by simpa using bytes, by simp, a64_int_to_float_block hf.1 hf.2 dec⟩
    simpa only [encode.aarch64.emit_op, slice_index_ok' ops i _ hop, bind_ok] using he
  | FloatToInt d s =>
    obtain ⟨e', w, he, bytes, dec⟩ := float_emit_op_spec e st ops i pb _ _ hop
      (rfl : floatInst (.FloatToInt d s) = some _) (by omega)
    refine ⟨e', [w], ?_, by simpa using bytes, by simp, a64_float_to_int_block hf.1 hf.2 dec⟩
    simpa only [encode.aarch64.emit_op, slice_index_ok' ops i _ hop, bind_ok] using he
  | CmpRR a b =>
    obtain ⟨e', ws, he, hb, hl, hblk⟩ := cmp_rr_block e a b hf.1 hf.2 (by omega)
    refine ⟨e', ws, ?_, hb, by omega, hblk⟩
    obtain ⟨w, hw, -⟩ := addsub_reg_spec true true encode.aarch64.XZR a b 0#u32 0#u32 (by decide)
    simp only [hw, bind_ok] at he ⊢; simp only [he, bind_ok]
  | CmpRI a imm =>
    obtain ⟨e', ws, he, hb, hl, hblk⟩ := cmp_ri_block e a imm hf h
    exact ⟨e', ws, by simp only [he, bind_ok], hb, hl, hblk⟩
  | MovRR d s =>
    by_cases fp : A64Fpr d.val ∨ A64Fpr s.val
    · obtain ⟨e', w, he, bytes, block⟩ := a64_emit_float_move e st ops i pb d s hop hf.1 hf.2 fp (by omega)
      refine ⟨e', [w], ?_, by simpa using bytes, by simp, block⟩
      simpa only [encode.aarch64.emit_op, slice_index_ok' ops i _ hop, bind_ok] using he
    · have dg : A64Reg d.val := hf.1.resolve_right (fun h => fp (.inl h))
      have sg : A64Reg s.val := hf.2.resolve_right (fun h => fp (.inr h))
      obtain ⟨e', ws, he, hb, hl, hblk⟩ := mov_rr_block e d s dg sg (by omega)
      refine ⟨e', ws, ?_, hb, by omega, hblk⟩
      have c1 := fpr_lt d dg.1
      have c2 := fpr_lt s sg.1
      simp only [c1, c2, ↓reduceIte]
      obtain ⟨i1, hi1, vi1⟩ := uadd_ok i 1#usize (by
        have hp := ops.property; have : i.val < ops.val.length := by
          by_contra hc; rw [List.getElem?_eq_none (by omega)] at hop; cases hop
        rw [show (1#usize : Std.Usize).val = 1 from rfl, UScalar.max_USize_eq]; omega)
      change i1.val = i.val + 1 at vi1
      rw [hi1, bind_ok]
      obtain ⟨w, hw, -⟩ := mov_reg_spec d s
      simp only [hw, bind_ok] at he
      by_cases hlt : i1 < Slice.len ops
      · have hlen : i1.val < ops.val.length := hlt
        have hget : ops.val[i1.val]? = some ops.val[i1.val] := List.getElem?_eq_getElem hlen
        rw [ite_eq_left hlt, slice_index_ok' ops i1 _ hget, bind_ok,
          hnf d s _ rfl (by rw [← vi1]; exact hget)]
        simp [hw, he]
      · rw [ite_eq_right hlt]; simp [hw, he]
  | _ => exact False.elim (by first | exact hs | exact hf)

/-! ## Ops consumed by `ENCODE`

`FragA64` is frozen for the legacy whole-function `emit_ops` layout (kept for differential
fuzzing). `EncodedA64` is the set of straight ops with a block lemma for the production per-op
emitter `emit_op` (the shape `verify_encoded` re-emits); new ops are added here only. The
`fuse_mov` side condition stays: a fused `MovRR` pair is one of B2's group rules. -/

/-- Straight ops whose `emit_op` words implement them (`a64_emit_op_block`). -/
def EncodedA64 : mach.MachOp → Prop
  | .Label _ => True
  | .MovRR d s => A64Tracked d.val ∧ A64Tracked s.val
  | .MovRI d _ => A64Reg d.val
  | .Load t b _ | .Store t b _ => A64Tracked t.val ∧ A64Base b.val
  | .Lea d b _ => A64LeaReg d.val ∧ A64Base b.val
  | .AluRR _ d s | .MulOvf d s => A64Reg d.val ∧ A64Reg s.val
  | .AluRI _ d _ => A64Reg d.val
  | .Shift _ d _ | .Bswap d _ | .RorRI d _ => A64Reg d.val
  | .CmpRR a b => A64RegS a.val ∧ A64RegS b.val
  | .CmpRI a _ => A64Reg a.val
  | .Jmp _ => True
  | .FloatBin _ d a b => A64Fpr d.val ∧ A64Fpr a.val ∧ A64Fpr b.val
  | .FloatSqrt d a => A64Fpr d.val ∧ A64Fpr a.val
  | .IntToFloat d s => A64Fpr d.val ∧ A64Reg s.val
  | .FloatToInt d s => A64Reg d.val ∧ A64Fpr s.val
  | .SetCC c d => A64Reg d.val ∧ MachIntCond c
  | .Jcc c _ => MachIntCond c
  | .LoadIdx d b i _ => A64Reg d.val ∧ A64Base b.val ∧ A64Reg i.val
  | .FloatCmp a b => A64Fpr a.val ∧ A64Fpr b.val
  | _ => False

/-- The extracted per-op emitter appends words that implement an encoded straight op. -/
theorem a64_emit_op_block (e : encode.aarch64.A64Emitter) (st : encode.aarch64.OpsState)
    (ops : Slice mach.MachOp) (i : Std.Usize) (pb : Std.U32) (op : mach.MachOp)
    (hop : ops.val[i.val]? = some op) (hs : Straight op) (hf : EncodedA64 op)
    (hnf : ∀ d s next, op = .MovRR d s → ops.val[i.val + 1]? = some next →
      encode.aarch64.A64Emitter.fuse_mov e d s next = ok (false, e))
    (h : e.buf.val.length + 20 ≤ U32.max) :
    ∃ e' ws, encode.aarch64.emit_op e st ops i pb = ok (1#usize, e', st) ∧
      e'.buf.val = e.buf.val ++ (ws.map le32).flatten ∧ BlockA64 ws (effOp op) (EffPre op) := by
  cases op
  case LoadIdx d b x size =>
    obtain ⟨e', w, run, bytes, block⟩ :=
      a64_emit_loadIdx e st ops i pb d b x size hop hf.1 hf.2.1 hf.2.2 (by omega)
    exact ⟨e', [w], run, by simpa using bytes, block⟩
  case FloatCmp a b =>
    obtain ⟨e', w, he, bytes, dec⟩ := float_emit_op_spec e st ops i pb _ _ hop
      (rfl : floatInst (.FloatCmp a b) = some _) (by omega)
    exact ⟨e', [w], he, by simpa using bytes, a64_float_cmp_block hf.1 hf.2 dec⟩
  all_goals
    obtain ⟨e', ws, run, bytes, _, block⟩ := emit_op_straight e st ops i pb _ hop hs hf hnf h
    exact ⟨e', ws, run, bytes, block⟩

/-- Ops whose block lemma runs on the words after the encoder's fixups are patched (the field
values `verify_encoded` checks), enabled by the Mach env agreeing with those values:
`a64_divrem_block` (`env.div = some ⟨17, 15, false⟩`), `a64_leaSym_block` (`env.syms`),
`a64_primDesc_block` (`env.prims`, words of `emit_primitive_id`), `a64_emit_floatNeg`
(`env.fneg = some ⟨none⟩`). -/
def EncodedPatchedA64 : mach.MachOp → Prop
  | .DivRem _ => True
  | .LeaSym d _ | .PrimDesc d _ => A64Reg d.val
  | .FloatNeg d s => A64Fpr d.val ∧ A64Fpr s.val
  | _ => False

end BeamcProofs.Sim
