import BeamcProofs.Opt.Extracted.EscapeSanitizeStep

namespace BeamcProofs.Opt.Extracted.EscapeFlags

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open Specret (Values)


theorem row_pair {α : Type} {rel : α → α → Prop} {left right : List α}
    (rows : List.Forall₂ rel left right) (i : Nat) :
    match left[i]?, right[i]? with
    | none, none => True
    | some a, some b => rel a b
    | _, _ => False := by
  induction rows generalizing i with
  | nil => trivial
  | cons first _ ih =>
    cases i with
    | zero => exact first
    | succ i => exact ih i

theorem index_pair {α : Type} {rel : α → α → Prop} {left right : alloc.vec.Vec α}
    (rows : List.Forall₂ rel left.val right.val) (i : Usize) {a : α}
    (read : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) left i = ok a) :
    ∃ b, alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) right i = ok b ∧ rel a b := by
  have pair := row_pair rows i.val
  rw [Specret.read_row read] at pair
  rw [alloc.vec.Vec.index_slice_index]
  unfold alloc.vec.Vec.index_usize
  split
  · rename_i missing
    change right.val[i.val]? = none at missing
    rw [missing] at pair
    contradiction
  · rename_i b found
    change right.val[i.val]? = some b at found
    rw [found] at pair
    exact ⟨b, rfl, pair⟩

theorem bind_rows {α β : Type} {rel : α → α → Prop} {left right : alloc.vec.Vec α}
    (rows : List.Forall₂ rel left.val right.val) (i : Usize) {f g : α → Result β}
    (step : ∀ a b, rel a b → f a = g b) :
    (do let a ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) left i; f a) =
    (do let b ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) right i; g b) := by
  simp only [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize]
  have pair := row_pair rows i.val
  cases lhs : left.val[i.val]? <;> cases rhs : right.val[i.val]? <;>
    simp only [lhs, rhs] at pair
  case none.none => simp
  case some.some a b =>
    change Std.bind (ok a) f = Std.bind (ok b) g
    simpa only [bind_ok] using step a b pair

theorem instr_uses_same {a b : ssa.SsaInstr} (related : SameOperands a b) (uses : Values) :
    opt.ir.instr_uses a uses = opt.ir.instr_uses b uses := by
  have invariant (i : ssa.SsaInstr) : opt.ir.instr_uses i uses = opt.ir.instr_uses (clear i) uses := by
    cases i <;> rfl
  exact (invariant a).trans ((congrArg (fun i => opt.ir.instr_uses i uses) related).trans (invariant b).symm)

private theorem read_only_instr_same {a b : ssa.SsaInstr} (related : SameOperands a b)
    (v : ssa.ValId) (claims : Slice witness.NoEscapeParam) (idx : ClaimIndex)
    (indexed : Bool) (live : Slice Bool) (uses : Values) :
    opt.escape.read_only_instr a v claims idx indexed live uses =
      opt.escape.read_only_instr b v claims idx indexed live uses := by
  have invariant (i : ssa.SsaInstr) :
      opt.escape.read_only_instr i v claims idx indexed live uses =
        opt.escape.read_only_instr (clear i) v claims idx indexed live uses := by
    cases i <;> rfl
  exact (invariant a).trans ((congrArg (fun i => opt.escape.read_only_instr i v claims idx indexed live uses)
    related).trans (invariant b).symm)

theorem BlockRows.term_eq {r : ssa.SsaInstr → ssa.SsaInstr → Prop} {a b : ssa.SsaBlock}
    (rows : BlockRows r a b) : b.term = a.term := by
  have equal := congrArg ssa.SsaBlock.term rows.1
  exact equal

theorem len_eq_of_rows {α : Type} {r : α → α → Prop} {a b : alloc.vec.Vec α}
    (rows : List.Forall₂ r a.val b.val) : a.len = b.len :=
  UScalar.eq_of_val_eq (by simpa using rows.length_eq)

private theorem read_only_block_same {a b : ssa.SsaBlock} (rows : BlockRows SameOperands a b)
    (v : ssa.ValId) (claims : Slice witness.NoEscapeParam) (idx : ClaimIndex)
    (indexed : Bool) (live : Slice Bool) (uses : Values) :
    opt.escape.read_only_block a v claims idx indexed live uses =
      opt.escape.read_only_block b v claims idx indexed live uses := by
  unfold opt.escape.read_only_block opt.escape.read_only_block_loop
  congr 1
  apply congrArg (fun step => loop step (uses, true, 0#usize))
  funext state
  obtain ⟨buffer, accepted, i⟩ := state
  unfold opt.escape.read_only_block_loop.body
  dsimp only
  rw [len_eq_of_rows rows.2, rows.term_eq]
  split
  · apply bind_rows rows.2
    intro left right same
    rw [read_only_instr_same same]
  · rfl

theorem read_only_uses_with_same {a b : ssa.SsaFunction} (rows : FunctionRows SameOperands a b)
    (v : ssa.ValId) (claims : Slice witness.NoEscapeParam) (idx : ClaimIndex) (indexed : Bool) (live : Slice Bool) :
    opt.escape.read_only_uses_with a v claims idx indexed live =
      opt.escape.read_only_uses_with b v claims idx indexed live := by
  unfold opt.escape.read_only_uses_with opt.escape.read_only_uses_with_loop
  apply congrArg (fun step => loop step (true, alloc.vec.Vec.new ssa.ValId, 0#usize))
  funext state
  obtain ⟨accepted, buffer, i⟩ := state
  unfold opt.escape.read_only_uses_with_loop.body
  dsimp only
  rw [len_eq_of_rows rows.2]
  split
  · apply bind_rows rows.2
    intro left right same
    rw [read_only_block_same same]
  · rfl

theorem read_only_uses_idx_same {a b : ssa.SsaFunction} (rows : FunctionRows SameOperands a b)
    (v : ssa.ValId) (idx : ClaimIndex) (live : Slice Bool) :
    opt.escape.read_only_uses_idx a v idx live = opt.escape.read_only_uses_idx b v idx live := by
  unfold opt.escape.read_only_uses_idx
  congr 1
  funext claims
  exact read_only_uses_with_same rows v claims idx true live

private theorem block_use_count_same {a b : ssa.SsaBlock} (rows : BlockRows SameOperands a b)
    (v : ssa.ValId) (count : U32) (uses : Values) :
    opt.escape.block_use_count a v count uses = opt.escape.block_use_count b v count uses := by
  unfold opt.escape.block_use_count opt.escape.block_use_count_loop
  congr 1
  apply congrArg (fun step => loop step (count, uses, 0#usize))
  funext state
  obtain ⟨n, buffer, i⟩ := state
  unfold opt.escape.block_use_count_loop.body
  dsimp only
  rw [len_eq_of_rows rows.2, rows.term_eq]
  split
  · congr 1
    funext resized
    apply bind_rows rows.2
    intro left right same
    rw [instr_uses_same same]
  · rfl

theorem use_count_same {a b : ssa.SsaFunction} (rows : FunctionRows SameOperands a b) (v : ssa.ValId) :
    opt.escape.use_count a v = opt.escape.use_count b v := by
  unfold opt.escape.use_count opt.escape.use_count_loop
  apply congrArg (fun step => loop step (0#u32, alloc.vec.Vec.new ssa.ValId, 0#usize))
  funext state
  obtain ⟨n, buffer, i⟩ := state
  unfold opt.escape.use_count_loop.body
  dsimp only
  rw [len_eq_of_rows rows.2]
  split
  · apply bind_rows rows.2
    intro left right same
    rw [block_use_count_same same]
  · rfl

end BeamcProofs.Opt.Extracted.EscapeFlags
