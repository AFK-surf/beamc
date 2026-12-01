import BeamcProofs.Opt.EscapeCommon

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.Opt.Escape
open BeamcCore.Opt BeamcProofs.Ssa

theorem count_uses_sound (uses : Slice ssa.ValId) (v : ssa.ValId) (n result : Std.U32)
    (h : opt.escape.count_uses uses v n = ok result) :
    result.val = n.val + uses.val.count v := by
  unfold opt.escape.count_uses opt.escape.count_uses_loop at h
  refine loop_success _ (fun (s : Std.U32 × Std.Usize) =>
    s.1.val = n.val + (uses.val.take s.2.val).count v)
    (fun k : Std.U32 => k.val = n.val + uses.val.count v) ?_ ?_ _ result (by simp) h
  · rintro ⟨count, i⟩ next hinv hstep
    simp only at hinv
    simp only [opt.escape.count_uses_loop.body] at hstep
    split at hstep
    · rw [bind_eq_ok] at hstep; obtain ⟨x, hx, hstep⟩ := hstep
      obtain ⟨hi, rfl⟩ := sidx_ok _ _ _ hx
      simp only [ssa.ValId.Insts.CoreCmpPartialEqValId.eq, bind_ok] at hstep
      rw [bind_eq_ok] at hstep; obtain ⟨count', hcount', hstep⟩ := hstep
      rw [bind_eq_ok] at hstep; obtain ⟨i', hi', hstep⟩ := hstep
      simp at hstep
      subst next
      have hi' := add1_ok _ _ hi'
      simp only [hi', List.take_succ_eq_append_getElem hi, List.count_append]
      by_cases he : uses.val[i.val] = v
      · simp only [he, decide_true, ↓reduceIte] at hcount'
        have hinc := UScalar.add_equiv count 1#u32
        rw [hcount'] at hinc
        simp at hinc
        have hsum := hinc.2.1
        simp [he, hsum, hinv, Nat.add_assoc]
      · have heq : count = count' := by simpa [he] using hcount'
        subst count'
        simp [he, hinv]
    · simp at hstep
  · rintro ⟨count, i⟩ out hinv hdone
    simp only at hinv
    simp only [opt.escape.count_uses_loop.body] at hdone
    split at hdone
    · simp [bind_eq_ok] at hdone
    · rename_i hge
      simp at hdone
      subst out
      have hlen : uses.val.length ≤ i.val := by simp [Slice.len] at hge; scalar_tac
      simpa only [List.take_of_length_le hlen] using hinv

abbrev UsesVec := alloc.vec.Vec ssa.ValId

def operandList (r : Result UsesVec) : List ssa.ValId :=
  match r.match with
  | .ok v => v.val
  | _ => []

theorem operand_list_ok {r : Result UsesVec} {v : UsesVec} (h : r = ok v) : operandList r = v.val := by
  simp [operandList, h, Result.match.ok]

def instrOperands (ins : ssa.SsaInstr) : List ssa.ValId :=
  operandList (opt.ir.instr_uses ins (alloc.vec.Vec.new _))

def termOperands (term : ssa.SsaTerm) : List ssa.ValId :=
  operandList (opt.ir.term_uses term (alloc.vec.Vec.new _))

def countInBlock (blk : ssa.SsaBlock) (v : ssa.ValId) : Nat :=
  (blk.instrs.val.map (fun ins => (instrOperands ins).count v)).sum + (termOperands blk.term).count v

def countInFunction (f : ssa.SsaFunction) (v : ssa.ValId) : Nat :=
  (f.blocks.val.map (fun blk => countInBlock blk v)).sum

end BeamcProofs.Opt.Escape
