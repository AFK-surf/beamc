import BeamcProofs.Opt.EscapeArgs
import BeamcProofs.Opt.EscapeCommon

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.Opt.Escape
open BeamcCore.Opt BeamcProofs.Ssa

def AbsentFromInstr (ins : ssa.SsaInstr) (v : ssa.ValId) : Prop :=
  ∃ uses, opt.ir.instr_uses ins (alloc.vec.Vec.new ssa.ValId) = ok uses ∧ v ∉ uses.val

def AbsentFromTerm (term : ssa.SsaTerm) (v : ssa.ValId) : Prop :=
  ∃ uses, opt.ir.term_uses term (alloc.vec.Vec.new ssa.ValId) = ok uses ∧ v ∉ uses.val

/-- Projection and comparisons only read the value. Any direct argument that uses the
value needs live evidence. All other instruction families must omit it from their operands. -/
def ReadOnlyInstr (claims : Slice witness.NoEscapeParam) (idx : ClaimIndex) (indexed : Bool)
    (live : Slice Bool) (v : ssa.ValId) (ins : ssa.SsaInstr) : Prop :=
  match ins with
  | .TupleGet .. | .CmpEq .. | .CmpLt .. => True
  | .CallDirect _ callee args _ => CallArgsOK (alloc.vec.Vec.deref args) v callee claims idx indexed live
  | _ => AbsentFromInstr ins v

private theorem other_instr_sound (ins : ssa.SsaInstr) (v : ssa.ValId)
    (uses out : alloc.vec.Vec ssa.ValId)
    (h : (do
      let cleared ← alloc.vec.Vec.resize ssa.ValId.Insts.CoreCloneClone uses 0#usize 0#u32
      let operands ← opt.ir.instr_uses ins cleared
      let found ← opt.escape.has (alloc.vec.Vec.deref operands) v
      ok (!found, operands)) = ok (true, out)) : AbsentFromInstr ins v := by
  rw [bind_eq_ok] at h; obtain ⟨empty, hempty, h⟩ := h
  rw [uses_buffer_empty _ _ hempty] at h
  rw [bind_eq_ok] at h; obtain ⟨operands, hop, h⟩ := h
  rw [bind_eq_ok] at h; obtain ⟨found, hfound, h⟩ := h
  have hfalse : found = false := by cases found <;> simp_all
  subst found
  exact ⟨operands, hop, by simpa only [deref_val] using has_false _ _ hfound⟩

theorem read_only_instr_sound (ins : ssa.SsaInstr) (v : ssa.ValId)
    (claims : Slice witness.NoEscapeParam) (idx : ClaimIndex) (indexed : Bool) (live : Slice Bool)
    (uses out : alloc.vec.Vec ssa.ValId)
    (h : opt.escape.read_only_instr ins v claims idx indexed live uses = ok (true, out)) :
    ReadOnlyInstr claims idx indexed live v ins := by
  cases ins <;> simp only [opt.escape.read_only_instr, ReadOnlyInstr] at h ⊢
  all_goals first
  | exact other_instr_sound _ _ _ _ h
  | rw [bind_eq_ok] at h
    obtain ⟨allowed, hallowed, h⟩ := h
    have htrue : allowed = true := congrArg Prod.fst (Result.ok_injective h)
    rw [htrue] at hallowed
    exact direct_args_read_only_sound _ _ _ _ _ _ _ hallowed

end BeamcProofs.Opt.Escape
