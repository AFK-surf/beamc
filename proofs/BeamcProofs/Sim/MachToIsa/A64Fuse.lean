/- Exact byte and state effects of the extracted move-fusion helper. -/
import BeamcProofs.Sim.MachToIsa.A64EmitOp

open Aeneas Aeneas.Std Result

namespace BeamcProofs.Sim

open beamc_core BeamcProofs BeamcProofs.A64
open encode.aarch64 (A64Emitter OpsState)

/-- The source effect of the whole pair, evaluated before the deferred move. -/
def effFusedMove (d a : Std.U8) (next : mach.MachOp) (m : MState) : MState :=
  effOp next (m.set d.val (m.regs a.val))

private theorem move_source (m : MState) (d a s : Std.U8) (h : s ≠ d ∨ a = d) :
    (m.set d.val (m.regs a.val)).regs s.val = m.regs s.val := by
  rcases h with h | h
  · have hs : s.val ≠ d.val := fun he => h (UScalar.eq_of_val_eq he)
    simp [MState.set, Function.update, hs]
  · subst a
    by_cases hs : s.val = d.val <;> simp [MState.set, Function.update, hs]

theorem effFusedMove_aluRR (op : mach.AluOp) (d a s : Std.U8) (h : s ≠ d ∨ a = d) :
    effFusedMove d a (.AluRR op d s) = effAluRR3 op d.val a.val s.val := by
  funext m
  have hr := move_source m d a s h
  simp only [effFusedMove, effOp, effAluRR, effAluRR3, hr]
  simp only [MState.set, Function.update_self]
  exact MState.alu_set_same m op d.val _ _ _

theorem effFusedMove_aluRI (op : mach.AluOp) (d a : Std.U8) (imm : Std.I32) :
    effFusedMove d a (.AluRI op d imm) = effAluRI3 op d.val a.val imm := by
  funext m
  simp only [effFusedMove, effOp, effAluRI, effAluRI3, MState.set, Function.update_self]
  exact MState.alu_set_same m op d.val _ _ _

theorem effFusedMove_shift (op : mach.ShiftOp) (d a amt : Std.U8) :
    effFusedMove d a (.Shift op d amt) = (fun m => m.shift op d.val a.val amt) := by
  funext m
  simp only [effFusedMove, effOp, MState.shift, MState.set, MState.setFlags,
    Function.update_self, update_update]

private theorem alu_ri3_block (e : A64Emitter) (op : mach.AluOp) (d a : Std.U8)
    (imm : Std.I32) (hd : A64Reg d.val) (ha : A64Reg a.val)
    (h : e.buf.val.length + 20 ≤ U32.max) :
    ∃ e' ws, A64Emitter.alu_ri3 e op d a imm = ok e' ∧
      e'.buf.val = e.buf.val ++ (ws.map le32).flatten ∧ ws.length ≤ 5 ∧
      BlockA64 ws (effAluRI3 op d.val a.val imm) := by
  cases op
  · exact alu_ri3_addsub_block e false d a imm hd ha h
  · exact alu_ri3_addsub_block e true d a imm hd ha h
  · exact alu_ri3_logic_block e .And 0 rfl d a imm hd ha h
  · exact alu_ri3_logic_block e .Or 1 rfl d a imm hd ha h
  · exact alu_ri3_logic_block e .Xor 2 rfl d a imm hd ha h
  · exact alu_ri3_mul_block e d a imm hd ha h

/-- A successful fusion appends a block for both source ops. A failed test emits no bytes. -/
theorem a64_fuse_mov (e : A64Emitter) (d a : Std.U8) (next : mach.MachOp)
    (hd : A64Reg d.val) (ha : A64Reg a.val) (hn : FragA64 next) (h : e.buf.val.length + 20 ≤ U32.max) :
    A64Emitter.fuse_mov e d a next = ok (false, e) ∨
    ∃ e' ws, A64Emitter.fuse_mov e d a next = ok (true, e') ∧
      e'.buf.val = e.buf.val ++ (ws.map le32).flatten ∧ ws.length ≤ 5 ∧
      Straight next ∧ BlockA64 ws (effFusedMove d a next) := by
  have h1 := hd.1
  have h2 := ha.1
  have c1 : ¬ d >= 31#u8 := by scalar_tac
  have c2 : ¬ a >= 31#u8 := by scalar_tac
  have c3 : d ≠ encode.aarch64.IP0 := by
    rw [encode.aarch64.IP0]; intro h; have := hd.2.1; subst h; exact this rfl
  have c4 : a ≠ encode.aarch64.IP0 := by
    rw [encode.aarch64.IP0]; intro h; have := ha.2.1; subst h; exact this rfl
  unfold A64Emitter.fuse_mov
  rw [ite_eq_right c1, ite_eq_right c2, ite_eq_right c3, ite_eq_right c4]
  cases next with
  | AluRR op dst src =>
    by_cases hdst : dst = d
    · subst dst
      have hsr := hn.2
      have hs : src < 31#u8 := hsr.1
      by_cases huse : src ≠ d ∨ a = d
      · obtain ⟨e', ws, he, hb, hl, hblock⟩ := alu_rr3_block e op d a src hd ha hsr (by omega)
        refine Or.inr ⟨e', ws, ?_, hb, by omega, trivial, ?_⟩
        · rcases huse with hs' | hsame
          · simp [hs', hs, he]
          · subst a
            by_cases hsd : src = d
            · subst src
              have hlt : d < 31#u8 := hd.1
              simp [hlt, he]
            · simp [hsd, hs, he]
        · rwa [effFusedMove_aluRR op d a src huse]
      · have hn' : src = d ∧ a ≠ d := ⟨Classical.byContradiction (fun hn => huse (.inl hn)),
          fun he => huse (.inr he)⟩
        exact Or.inl (by simp [hn'.1, hn'.2])
    · exact Or.inl (by simp [hdst])
  | AluRI op dst imm =>
    by_cases hdst : dst = d
    · subst dst
      obtain ⟨e', ws, he, hb, hl, hblock⟩ := alu_ri3_block e op d a imm hd ha h
      exact Or.inr ⟨e', ws, by simp [he], hb, hl, trivial,
        by rwa [effFusedMove_aluRI op d a imm]⟩
    · exact Or.inl (by simp [hdst])
  | Shift op dst amt =>
    by_cases hdst : dst = d
    · subst dst
      obtain ⟨e', w, he, hb, hblock⟩ := shift3_block e op d a amt hd ha (by omega)
      exact Or.inr ⟨e', [w], by simp [he], by simp [hb], by simp, trivial,
        by rwa [effFusedMove_shift op d a amt]⟩
    · exact Or.inl (by simp [hdst])
  | _ => exact Or.inl rfl

/-- When the helper succeeds, the real `emit_op` advances over both source ops. -/
theorem a64_emit_fused (e e' : A64Emitter) (st : OpsState) (ops : Slice mach.MachOp)
    (i : Std.Usize) (pb : Std.U32) (d a : Std.U8) (next : mach.MachOp)
    (hd : A64Reg d.val) (ha : A64Reg a.val)
    (hop : ops.val[i.val]? = some (.MovRR d a)) (hn : ops.val[i.val + 1]? = some next)
    (h : A64Emitter.fuse_mov e d a next = ok (true, e')) :
    encode.aarch64.emit_op e st ops i pb = ok (2#usize, e', st) := by
  have hlt := getSome_lt hn
  obtain ⟨j, hj, vj⟩ := uadd_ok i 1#usize (by
    have hp := ops.property
    rw [UScalar.max_USize_eq]
    change i.val + 1 ≤ Usize.max
    omega)
  change j.val = i.val + 1 at vj
  have hlo : j < ops.len := by change j.val < ops.val.length; omega
  unfold encode.aarch64.emit_op
  rw [slice_index_ok' _ _ _ hop, bind_ok]
  simp only [fpr_lt d hd.1, fpr_lt a ha.1, ↓reduceIte, hj, bind_ok, hlo,
    slice_index_ok' ops j next (by rwa [vj]), h]
  let tail : A64Emitter × Bool → Result (Std.Usize × A64Emitter × OpsState) := fun (owner, fused) =>
    if fused then ok (2#usize, owner, st)
    else do
      let w ← encode.aarch64.mov_reg d a
      let owner' ← owner.w w
      ok (1#usize, owner', st)
  change Aeneas.Std.bind (ok (e', true)) tail = _
  exact bind_ok (e', true) tail

end BeamcProofs.Sim
