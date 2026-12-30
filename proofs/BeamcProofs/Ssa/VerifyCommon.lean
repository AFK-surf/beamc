/-
  Shared lemmas for the proofs about the extracted CoreSSA verifier `ssa::verify`
  (`BeamcCore.Opt.ssa.verify.*`): reasoning from a successful run (`= ok`), loops, vector
  access, and pure views of the CFG helpers (`instr_edge`, `term_succs`).
-/
import BeamcCore.Opt.Funs

open Aeneas Aeneas.Std Result ControlFlow

set_option linter.unusedSimpArgs false

namespace BeamcProofs.Ssa
open BeamcCore.Opt

/-! ## Results and loops -/

theorem spec_iff_ok {α} (m : Result α) (p : α → Prop) : WP.spec m p ↔ ∃ v, m = ok v ∧ p v := by
  constructor
  · intro h
    cases m with
    | ret v => exact ⟨v, rfl, by simpa using h⟩
    | vis e k => simp at h
    | div => simp at h
  · rintro ⟨v, rfl, hv⟩; simpa using hv

theorem bind_eq_ok {α β} (x : Result α) (g : α → Result β) (y : β) :
    Std.bind x g = ok y ↔ ∃ a, x = ok a ∧ g a = ok y := by
  cases x with
  | ret a => simp
  | vis e k => simp
  | div => simp

/-- Partial-correctness induction for a loop, reasoning from `= ok` (strong induction on a
measure that every `cont` step decreases). -/
theorem loop_ind {α β} (body : α → Result (ControlFlow α β)) (μ : α → Nat) (I : α → Prop)
    (Q : β → Prop)
    (hstep : ∀ x, I x → (∀ y, body x = ok (done y) → Q y) ∧
      (∀ x', body x = ok (cont x') → I x' ∧ μ x' < μ x)) :
    ∀ x y, I x → loop body x = ok y → Q y := by
  intro x
  induction h : μ x using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    intro y hx hl
    rw [loop.eq_1] at hl
    rw [bind_eq_ok] at hl
    obtain ⟨r, hr, hl⟩ := hl
    cases r with
    | done z => simp at hl; subst hl; exact (hstep x hx).1 z hr
    | cont x' =>
      simp only at hl
      obtain ⟨hi, hμ⟩ := (hstep x hx).2 x' hr
      exact ih (μ x') (h ▸ hμ) x' rfl y hi hl

theorem vidx_ok {α} (v : alloc.vec.Vec α) (i : Std.Usize) (x : α)
    (h : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok x) :
    ∃ hi : i.val < v.val.length, x = v.val[i.val] := by
  rw [alloc.vec.Vec.index_slice_index] at h
  unfold alloc.vec.Vec.index_usize at h
  split at h
  · simp at h
  · rename_i y hy; simp at h; subst h
    have hi : i.val < v.val.length := by
      by_contra hc; simp [List.getElem?_eq_none (by omega : v.val.length ≤ i.val)] at hy
    refine ⟨hi, ?_⟩
    simp [List.getElem?_eq_getElem hi] at hy; exact hy.symm

theorem sidx_ok {α} (v : Slice α) (i : Std.Usize) (x : α) (h : Slice.index_usize v i = ok x) :
    ∃ hi : i.val < v.val.length, x = v.val[i.val] := by
  unfold Slice.index_usize at h
  split at h
  · simp at h
  · rename_i y hy; simp at h; subst h
    have hi : i.val < v.val.length := by
      by_contra hc; simp [List.getElem?_eq_none (by omega : v.val.length ≤ i.val)] at hy
    refine ⟨hi, ?_⟩
    simp [List.getElem?_eq_getElem hi] at hy; exact hy.symm

theorem push_ok {α} (v : alloc.vec.Vec α) (x : α) (w : alloc.vec.Vec α)
    (h : alloc.vec.Vec.push v x = ok w) : w.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push at h
  dsimp only at h
  split at h
  · simp at h; subst h; simp
  · simp at h

theorem add1_ok (k k1 : Std.Usize) (h : k + 1#usize = ok k1) : k1.val = k.val + 1 := by
  have := UScalar.add_equiv k 1#usize
  rw [h] at this; simp at this; simpa using this.2.1

@[simp] theorem deref_val {α} (v : alloc.vec.Vec α) : (alloc.vec.Vec.deref v).val = v.val := by
  simp [alloc.vec.Vec.deref]

theorem cast_usize (x : Std.U32) : (UScalar.cast .Usize x).val = x.val := by simp

theorem none_val : ssa.verify.NONE.val = U32.max := by
  unfold ssa.verify.NONE; simp [U32.max, U32.rMax, U32.numBits]

theorem c_ok : ssa.verify.VERIFY_OK = 0#u8 := by unfold ssa.verify.VERIFY_OK; rfl
theorem c_cycle : ssa.verify.VERIFY_CYCLE = 14#u8 := by unfold ssa.verify.VERIFY_CYCLE; rfl

/-! ## Pure views of the CFG helpers -/

/-- The mid-block (exceptional / failure / overflow / timeout) edge of an instruction. -/
def edgeOf : ssa.SsaInstr → Option ssa.BlockId
  | .UnboxI64 _ _ f => some f
  | .Add _ _ _ o | .Sub _ _ _ o | .Mul _ _ _ o => o
  | .IntDiv _ _ _ f | .IntRem _ _ _ f => some f
  | .CallDirect _ _ _ e | .CallBif _ _ _ _ e | .CallApply _ _ _ _ e | .CallFun _ _ _ e => e
  | .RecvWait _ t => t
  | .Prim _ _ _ f => f
  | _ => none

theorem instr_edge_eq (ins : ssa.SsaInstr) : ssa.verify.instr_edge ins = ok (edgeOf ins) := by
  cases ins <;> rfl

/-- Block targets of a terminator. -/
def termTargets : ssa.SsaTerm → List ssa.BlockId
  | .Jump t _ => [t]
  | .Branch _ a _ b _ => [a, b]
  | .Switch _ _ cases d _ => cases.val.map (·.target) ++ [d]
  | _ => []

def succOfCase (c : ssa.SwitchCase) : ssa.BlockId × Std.Usize := (c.target, alloc.vec.Vec.len c.args)

theorem term_succs_loop_eq (cases : alloc.vec.Vec ssa.SwitchCase)
    (out : alloc.vec.Vec (ssa.BlockId × Std.Usize))
    (r : alloc.vec.Vec (ssa.BlockId × Std.Usize))
    (h : ssa.verify.term_succs_loop cases out 0#usize = ok r) :
    r.val = out.val ++ cases.val.map succOfCase := by
  unfold ssa.verify.term_succs_loop at h
  refine loop_ind _ (fun (z : alloc.vec.Vec (ssa.BlockId × Std.Usize) × Std.Usize) =>
      cases.val.length - z.2.val)
    (fun z => z.2.val ≤ cases.val.length ∧ z.1.val = out.val ++ (cases.val.take z.2.val).map succOfCase)
    (fun r => r.val = out.val ++ cases.val.map succOfCase) ?_ _ _ ⟨by simp, by simp⟩ h
  rintro ⟨o, k⟩ ⟨hk, ho⟩
  simp only at hk ho
  constructor
  · intro y hy
    simp only [ssa.verify.term_succs_loop.body] at hy
    split at hy
    · simp [bind_eq_ok] at hy
    · rename_i hge; simp at hy; subst hy
      have : k.val = cases.val.length := by
        have : ¬ k.val < cases.val.length := by simpa using hge
        omega
      rw [ho, this, List.take_length]
  · intro x' hx'
    simp only [ssa.verify.term_succs_loop.body] at hx'
    split at hx'
    · rename_i hlt
      rw [bind_eq_ok] at hx'; obtain ⟨sc, hsc, hx'⟩ := hx'
      obtain ⟨hil, rfl⟩ := vidx_ok _ _ _ hsc
      rw [bind_eq_ok] at hx'; obtain ⟨o1, ho1, hx'⟩ := hx'
      rw [bind_eq_ok] at hx'; obtain ⟨k1, hk1, hx'⟩ := hx'
      simp at hx'; subst hx'
      have hk1v := add1_ok _ _ hk1
      refine ⟨⟨by simp only; omega, ?_⟩, by simp only; omega⟩
      simp only
      rw [push_ok _ _ _ ho1, ho, hk1v, List.take_add_one, List.getElem?_eq_getElem hil,
        Option.toList_some, List.map_append, List.map_cons, List.map_nil, List.append_assoc]
      rfl
    · simp at hx'

theorem term_succs_eq (t : ssa.SsaTerm) (r : alloc.vec.Vec (ssa.BlockId × Std.Usize))
    (h : ssa.verify.term_succs t (alloc.vec.Vec.new _) = ok r) :
    ∀ x ∈ termTargets t, ∃ m, (x, m) ∈ r.val := by
  intro x hx
  cases t with
  | Jump tg args =>
    simp only [ssa.verify.term_succs] at h
    simp [termTargets] at hx; subst hx
    exact ⟨alloc.vec.Vec.len args, by rw [push_ok _ _ _ h]; simp⟩
  | Branch c a aa b ba =>
    simp only [ssa.verify.term_succs] at h
    rw [bind_eq_ok] at h; obtain ⟨o1, ho1, h⟩ := h
    have e := push_ok _ _ _ h; rw [push_ok _ _ _ ho1] at e
    simp [termTargets] at hx
    rcases hx with rfl | rfl
    · exact ⟨alloc.vec.Vec.len aa, by rw [e]; simp⟩
    · exact ⟨alloc.vec.Vec.len ba, by rw [e]; simp⟩
  | Switch v kd cases d da =>
    simp only [ssa.verify.term_succs] at h
    rw [bind_eq_ok] at h; obtain ⟨o1, ho1, h⟩ := h
    have e := push_ok _ _ _ h; rw [term_succs_loop_eq _ _ _ ho1] at e
    simp [termTargets] at hx
    rcases hx with ⟨c, hc, rfl⟩ | rfl
    · exact ⟨alloc.vec.Vec.len c.args, by
        rw [e]; exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨c, hc, rfl⟩))⟩
    · exact ⟨alloc.vec.Vec.len da, by rw [e]; simp⟩
  | _ => simp [termTargets] at hx

end BeamcProofs.Ssa
