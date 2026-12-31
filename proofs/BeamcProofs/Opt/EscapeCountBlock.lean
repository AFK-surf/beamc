import BeamcProofs.Opt.EscapeCount

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.Opt.Escape
open BeamcCore.Opt BeamcProofs.Ssa

def prefixSum {α : Type} (items : List α) (n : Nat) (weight : α → Nat) : Nat :=
  ((items.take n).map weight).sum

theorem prefix_sum_succ {α : Type} (xs : List α) {i : Nat} (hi : i < xs.length) (weight : α → Nat) :
    prefixSum xs (i + 1) weight = prefixSum xs i weight + weight xs[i] := by
  unfold prefixSum
  rw [List.take_succ_eq_append_getElem hi, List.map_append, List.sum_append]
  rfl

theorem block_use_count_sound (blk : ssa.SsaBlock) (v : ssa.ValId) (n result : Std.U32)
    (uses out : UsesVec) (h : opt.escape.block_use_count blk v n uses = ok (result, out)) :
    result.val = n.val + countInBlock blk v := by
  unfold opt.escape.block_use_count at h
  rw [bind_eq_ok] at h; obtain ⟨⟨term, count, buffer⟩, hloop, h⟩ := h
  let weight := fun ins => (instrOperands ins).count v
  have hinstr : term = blk.term ∧ count.val = n.val + (blk.instrs.val.map weight).sum := by
    unfold opt.escape.block_use_count_loop at hloop
    refine loop_success _ (fun (s : Std.U32 × UsesVec × Std.Usize) =>
        s.1.val = n.val + prefixSum blk.instrs.val s.2.2.val weight)
      (fun (s : ssa.SsaTerm × Std.U32 × UsesVec) => s.1 = blk.term ∧
        s.2.1.val = n.val + (blk.instrs.val.map weight).sum) ?_ ?_ _ _ (by simp [prefixSum]) hloop
    · rintro ⟨acc, scratch, i⟩ next hinv hstep
      simp only at hinv
      simp only [opt.escape.block_use_count_loop.body] at hstep
      split at hstep
      · rw [bind_eq_ok] at hstep; obtain ⟨empty, he, hstep⟩ := hstep
        rw [uses_buffer_empty _ _ he] at hstep
        rw [bind_eq_ok] at hstep; obtain ⟨ins, hins, hstep⟩ := hstep
        obtain ⟨hi, rfl⟩ := vidx_ok _ _ _ hins
        rw [bind_eq_ok] at hstep; obtain ⟨operands, hop, hstep⟩ := hstep
        rw [bind_eq_ok] at hstep; obtain ⟨acc', hacc', hstep⟩ := hstep
        rw [bind_eq_ok] at hstep; obtain ⟨j, hj, hstep⟩ := hstep
        simp at hstep
        subst next
        have hj := add1_ok _ _ hj
        have hnew := count_uses_sound _ v _ _ hacc'
        have hop' : instrOperands blk.instrs.val[i.val] = operands.val := operand_list_ok hop
        have hweight : weight blk.instrs.val[i.val] = operands.val.count v := by simp only [weight, hop']
        simp only [hj, prefix_sum_succ _ hi, hweight, deref_val] at hnew ⊢
        omega
      · simp at hstep
    · rintro ⟨acc, scratch, i⟩ output hinv hdone
      simp only at hinv
      simp only [opt.escape.block_use_count_loop.body] at hdone
      split at hdone
      · simp [bind_eq_ok] at hdone
      · rename_i hge
        simp at hdone
        subst output
        have hlen : blk.instrs.val.length ≤ i.val := by simp at hge; scalar_tac
        exact ⟨rfl, by simpa only [prefixSum, List.take_of_length_le hlen] using hinv⟩
  change Std.bind _ _ = ok (result, out) at h
  rw [hinstr.1] at h
  rw [bind_eq_ok] at h; obtain ⟨empty, he, h⟩ := h
  rw [uses_buffer_empty _ _ he] at h
  rw [bind_eq_ok] at h; obtain ⟨operands, hop, h⟩ := h
  rw [bind_eq_ok] at h; obtain ⟨final, hfinal, h⟩ := h
  have hresult : final = result := congrArg Prod.fst (Result.ok_injective h)
  subst final
  have hterm := count_uses_sound _ v _ _ hfinal
  have hop' : termOperands blk.term = operands.val := operand_list_ok hop
  simpa only [countInBlock, ← hop', deref_val, hinstr.2, weight, Nat.add_assoc] using hterm

theorem use_count_sound (f : ssa.SsaFunction) (v : ssa.ValId) (result : Std.U32)
    (h : opt.escape.use_count f v = ok result) : result.val = countInFunction f v := by
  unfold opt.escape.use_count opt.escape.use_count_loop at h
  let weight := fun blk => countInBlock blk v
  refine loop_success _ (fun (s : Std.U32 × UsesVec × Std.Usize) =>
      s.1.val = prefixSum f.blocks.val s.2.2.val weight)
    (fun r : Std.U32 => r.val = countInFunction f v) ?_ ?_ _ _ (by simp [prefixSum]) h
  · rintro ⟨acc, scratch, b⟩ next hinv hstep
    simp only at hinv
    simp only [opt.escape.use_count_loop.body] at hstep
    split at hstep
    · rw [bind_eq_ok] at hstep; obtain ⟨blk, hblk, hstep⟩ := hstep
      obtain ⟨hb, rfl⟩ := vidx_ok _ _ _ hblk
      rw [bind_eq_ok] at hstep; obtain ⟨⟨n', scratch'⟩, hacc, hstep⟩ := hstep
      change Std.bind (b + 1#usize) (fun j => ok (cont (n', scratch', j))) = _ at hstep
      rw [bind_eq_ok] at hstep; obtain ⟨j, hj, hstep⟩ := hstep
      simp at hstep
      subst next
      have hj := add1_ok _ _ hj
      have hnew := block_use_count_sound _ v _ _ _ _ hacc
      simpa only [hj, prefix_sum_succ _ hb, weight, ← hinv] using hnew
    · simp at hstep
  · rintro ⟨acc, scratch, b⟩ out hinv hdone
    simp only at hinv
    simp only [opt.escape.use_count_loop.body] at hdone
    split at hdone
    · simp [bind_eq_ok] at hdone
    · rename_i hge
      simp at hdone
      subst out
      have hlen : f.blocks.val.length ≤ b.val := by simp at hge; scalar_tac
      simpa only [prefixSum, List.take_of_length_le hlen, countInFunction, weight] using hinv

end BeamcProofs.Opt.Escape
