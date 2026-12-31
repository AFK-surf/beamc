import BeamcProofs.Opt.EscapeReadOnly

open Aeneas Aeneas.Std Result

namespace BeamcProofs.Opt.Escape
open BeamcCore.Opt BeamcProofs.Ssa

def ReadsWithoutCapture (ins : ssa.SsaInstr) : Prop :=
  match ins with
  | .TupleGet .. | .CmpEq .. | .CmpLt .. => True
  | _ => False

def ReuseUseOK (dead_src : ssa.ValId) (b i : Nat) (rb ri : Std.U32) (ins : ssa.SsaInstr) : Prop :=
  ∃ operands, opt.ir.instr_uses ins (alloc.vec.Vec.new _) = ok operands ∧
    (dead_src ∈ operands.val → b % (2 ^ U32.numBits) = rb.val ∧
      i % (2 ^ U32.numBits) < ri.val ∧ ReadsWithoutCapture ins)

theorem reuse_use_allowed_sound (ins : ssa.SsaInstr) (dead_src : ssa.ValId)
    (b i : Std.Usize) (rb ri : Std.U32) (uses out : OperandBuffer)
    (h : opt.escape.reuse_use_allowed ins dead_src b i rb ri uses = ok (true, out)) :
    ReuseUseOK dead_src b.val i.val rb ri ins := by
  unfold opt.escape.reuse_use_allowed at h
  rw [bind_eq_ok] at h; obtain ⟨empty, hempty, h⟩ := h
  rw [uses_buffer_empty _ _ hempty] at h
  rw [bind_eq_ok] at h; obtain ⟨operands, hop, h⟩ := h
  rw [bind_eq_ok] at h; obtain ⟨found, hfound, h⟩ := h
  refine ⟨operands, hop, fun hv => ?_⟩
  have htrue := (has_spec _ dead_src found hfound).2 (by simpa only [deref_val] using hv)
  subst found
  simp only [↓reduceIte, lift, bind_ok] at h
  split at h
  · simp at h
  · rename_i hblock
    split at h
    · simp at h
    · rename_i hpos
      have hb : (UScalar.cast .U32 b).val = rb.val := by simpa using hblock
      have hi : (UScalar.cast .U32 i).val < ri.val := by
        have : ¬ ri.val ≤ (UScalar.cast .U32 i).val := by simpa using hpos
        omega
      refine ⟨by simpa only [UScalar.cast_val_eq, U32.numBits] using hb,
        by simpa only [UScalar.cast_val_eq, U32.numBits] using hi, ?_⟩
      cases ins <;> simp [ReadsWithoutCapture] at h ⊢

def ReuseBlockOK (dead_src : ssa.ValId) (b : Nat) (rb ri : Std.U32) (blk : ssa.SsaBlock) : Prop :=
  AbsentFromTerm blk.term dead_src ∧
    ∀ i (hi : i < blk.instrs.val.length), ReuseUseOK dead_src b i rb ri blk.instrs.val[i]

theorem reuse_block_sound (blk : ssa.SsaBlock) (dead_src : ssa.ValId)
    (b : Std.Usize) (rb ri : Std.U32) (uses out : OperandBuffer)
    (h : opt.escape.reuse_block blk dead_src b rb ri uses = ok (true, out)) :
    ReuseBlockOK dead_src b.val rb ri blk := by
  let check : InstructionCheck := fun i ins scratch => opt.escape.reuse_use_allowed ins dead_src b i rb ri scratch
  have hscan : scanBlock blk dead_src check uses = ok (true, out) := h
  obtain ⟨hterm, hins⟩ := scan_block_sound blk dead_src check
    (fun i => ReuseUseOK dead_src b.val i rb ri)
    (fun i ins buf out h => reuse_use_allowed_sound ins dead_src b i rb ri buf out h) uses out hscan
  exact ⟨hterm, fun i hi => hins i hi hi⟩

theorem reuse_reads_sound (f : ssa.SsaFunction) (dead_src : ssa.ValId) (rb ri : Std.U32)
    (h : opt.escape.reuse_reads f dead_src rb ri = ok true) :
    ∀ b (hb : b < f.blocks.val.length), ReuseBlockOK dead_src b rb ri f.blocks.val[b] := by
  let check : BlockCheck := fun b blk uses => opt.escape.reuse_block blk dead_src b rb ri uses
  have hscan : scanFunction f check = ok true := h
  have hblocks := scan_function_sound f check (fun b => ReuseBlockOK dead_src b rb ri)
    (fun b blk uses out h => reuse_block_sound blk dead_src b rb ri uses out h) hscan
  exact fun b hb => hblocks b hb hb

end BeamcProofs.Opt.Escape
