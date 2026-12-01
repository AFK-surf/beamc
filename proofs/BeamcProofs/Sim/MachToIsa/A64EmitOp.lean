/-
`encode::aarch64::emit_op` on the integer fragment: what one op appends to the code buffer and
to the label / fixup bookkeeping, with the block semantics of the appended words.
-/
import BeamcProofs.Sim.MachToIsa.A64Block

open Aeneas Aeneas.Std Result

namespace BeamcProofs.Sim

open beamc_core BeamcProofs BeamcProofs.A64 BeamcProofs.Spec.Mach

/-- Integer-fragment ops with AArch64 fragment registers. -/
def FragA64 : mach.MachOp → Prop
  | .Label _ => True
  | .MovRR d s => A64Reg d.val ∧ A64Reg s.val
  | .MovRI d _ => A64Reg d.val
  | .AluRR _ d s => A64Reg d.val ∧ A64Reg s.val
  | .AluRI _ d _ => A64Reg d.val
  | .CmpRR a b => A64Reg a.val ∧ A64Reg b.val
  | .CmpRI a _ => A64Reg a.val
  | .Jmp _ => True
  | .Jcc c _ => ∀ a b, (cmpCond c a b).isSome
  | _ => False

/-- `fuse_mov` folds a register move into the next op only when that op writes the same
register; this first cut of the simulation requires no fusion. -/
def NoFuse (d : Std.U8) : Option mach.MachOp → Prop
  | some (.AluRR _ dst _) => dst ≠ d
  | some (.AluRI _ dst _) => dst ≠ d
  | some (.Shift _ dst _) => dst ≠ d
  | _ => True

theorem fpr_lt (r : Std.U8) (h : r.val < 31) : ¬ (r >= mach.FPR_BASE) := by
  intro hc; have : (mach.FPR_BASE : Std.U8).val ≤ r.val := hc
  simp only [mach.FPR_BASE] at this; simp at this; omega

theorem fuse_mov_no (e : encode.aarch64.A64Emitter) (d a : Std.U8) (hd : A64Reg d.val)
    (ha : A64Reg a.val) (next : mach.MachOp) (hn : NoFuse d (some next)) :
    encode.aarch64.A64Emitter.fuse_mov e d a next = ok (false, e) := by
  have h1 := hd.1
  have h2 := ha.1
  have c1 : ¬ d >= 31#u8 := by scalar_tac
  have c2 : ¬ a >= 31#u8 := by scalar_tac
  have c3 : ¬ d = encode.aarch64.IP0 := by
    rw [encode.aarch64.IP0]; intro h; have := hd.2.1; subst h; exact this rfl
  have c4 : ¬ a = encode.aarch64.IP0 := by
    rw [encode.aarch64.IP0]; intro h; have := ha.2.1; subst h; exact this rfl
  unfold encode.aarch64.A64Emitter.fuse_mov
  rw [ite_eq_right c1, ite_eq_right c2, ite_eq_right c3, ite_eq_right c4]
  cases next <;> simp only [NoFuse] at hn <;> simp [hn]

/-- A straight-line fragment op appends words that implement `effOp` and leaves the
bookkeeping unchanged. -/
theorem emit_op_straight (e : encode.aarch64.A64Emitter) (st : encode.aarch64.OpsState)
    (ops : Slice mach.MachOp) (i : Std.Usize) (pb : Std.U32) (op : mach.MachOp)
    (hop : ops.val[i.val]? = some op) (hs : Straight op) (hf : FragA64 op)
    (hnf : ∀ d s, op = .MovRR d s → NoFuse d (ops.val[i.val + 1]?))
    (h : e.buf.val.length + 20 ≤ U32.max) :
    ∃ e' ws, encode.aarch64.emit_op e st ops i pb = ok (1#usize, e', st) ∧
      e'.buf.val = e.buf.val ++ (ws.map le32).flatten ∧ ws.length ≤ 5 ∧ BlockA64 ws (effOp op) := by
  unfold encode.aarch64.emit_op
  rw [slice_index_ok' ops i op hop, bind_ok]
  cases op with
  | MovRI d imm =>
    obtain ⟨e', ws, he, hb, hl, hblk⟩ := mov_ri_block e d imm hf (by omega)
    exact ⟨e', ws, by simp only [he, bind_ok], hb, by omega, hblk⟩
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
  | CmpRR a b =>
    obtain ⟨e', ws, he, hb, hl, hblk⟩ := cmp_rr_block e a b hf.1 hf.2 (by omega)
    refine ⟨e', ws, ?_, hb, by omega, hblk⟩
    obtain ⟨w, hw, -⟩ := addsub_reg_spec true true encode.aarch64.XZR a b 0#u32 0#u32 (by decide)
    simp only [hw, bind_ok] at he ⊢; simp only [he, bind_ok]
  | CmpRI a imm =>
    obtain ⟨e', ws, he, hb, hl, hblk⟩ := cmp_ri_block e a imm hf h
    exact ⟨e', ws, by simp only [he, bind_ok], hb, hl, hblk⟩
  | MovRR d s =>
    obtain ⟨e', ws, he, hb, hl, hblk⟩ := mov_rr_block e d s hf.1 hf.2 (by omega)
    refine ⟨e', ws, ?_, hb, by omega, hblk⟩
    have c1 := fpr_lt d hf.1.1
    have c2 := fpr_lt s hf.2.1
    simp only [c1, c2, ↓reduceIte]
    obtain ⟨i1, hi1, vi1⟩ := uadd_ok i 1#usize (by
      have hp := ops.property; have : i.val < ops.val.length := by
        by_contra hc; rw [List.getElem?_eq_none (by omega)] at hop; cases hop
      rw [show (1#usize : Std.Usize).val = 1 from rfl, UScalar.max_USize_eq]; omega)
    rw [hi1, bind_ok]
    have hnf' := hnf d s rfl
    obtain ⟨w, hw, -⟩ := mov_reg_spec d s
    simp only [hw, bind_ok] at he
    by_cases hlt : i1 < Slice.len ops
    · have hlen : i1.val < ops.val.length := hlt
      have hget : ops.val[i1.val]? = some ops.val[i1.val] := List.getElem?_eq_getElem hlen
      rw [ite_eq_left hlt, slice_index_ok' ops i1 _ hget, bind_ok,
        fuse_mov_no e d s hf.1 hf.2 _ (by rw [← hget, vi1]; simpa using hnf')]
      simp [hw, he]
    · rw [ite_eq_right hlt]; simp [hw, he]
  | _ => exact False.elim (by first | exact hs | exact hf)

end BeamcProofs.Sim
