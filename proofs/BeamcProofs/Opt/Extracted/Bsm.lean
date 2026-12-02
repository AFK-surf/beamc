import BeamcCore.Opt.Funs

namespace BeamcProofs.Opt.Extracted.Bsm

open Aeneas Aeneas.Std Result BeamcCore.Opt

/-- The binary-match hoister recognizes only a start with one destination,
one argument, and an explicit failure block. -/
theorem is_start_sound {instr : ssa.SsaInstr}
    (accepted : opt.bsm.is_start instr = ok true) :
    ∃ dsts args fail, instr = .Prim dsts .BsStartMatch args (some fail) ∧
      alloc.vec.Vec.len dsts = 1#usize ∧ alloc.vec.Vec.len args = 1#usize := by
  cases instr <;> simp [opt.bsm.is_start] at accepted
  rename_i dsts op args exit
  cases op <;> simp at accepted
  cases exit with
  | none => simp at accepted
  | some fail =>
    by_cases single : alloc.vec.Vec.len dsts = 1#usize
    · exact ⟨dsts, args, fail, rfl, single, by simpa [single] using accepted⟩
    · simp [single] at accepted

/-- The scan can pass only a reductions check or a line marker on its way
to a header's match start. -/
theorem can_precede_start_sound {instr : ssa.SsaInstr}
    (accepted : opt.bsm.can_precede_start instr = ok true) :
    (∃ cost, instr = .RedsCheck cost) ∨ (∃ line, instr = .Line line) := by
  cases instr <;> simp_all [opt.bsm.can_precede_start]

/-- A block whose header scan rejects it leaves the function and its facts
unchanged in the actual transformation. -/
theorem hoist_one_rejected_header {f : ssa.SsaFunction} {fx : opt.facts.Facts}
    {fi header : Usize} {block : ssa.SsaBlock}
    (read : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SsaBlock)
      f.blocks header = ok block)
    (rejected : opt.bsm.header_start (alloc.vec.Vec.deref block.instrs) = ok none) :
    opt.bsm.hoist_one f fx fi header = ok (false, f, fx) := by
  simp [opt.bsm.hoist_one, read, rejected, lift, bind_ok]

/-- The production pass only considers non-entry blocks as hoist headers. -/
theorem hoist_starts_no_nonentry_blocks {f : ssa.SsaFunction} {fx : opt.facts.Facts}
    {fi : Usize} (noHeader : ¬ (1#usize < alloc.vec.Vec.len f.blocks)) :
    opt.bsm.hoist_starts f fx fi = ok (0#u32, f, fx) := by
  unfold opt.bsm.hoist_starts opt.bsm.hoist_starts_loop
  rw [loop.eq_1]
  simp only [opt.bsm.hoist_starts_loop.body, noHeader, ite_false, bind_ok]
  rfl

end BeamcProofs.Opt.Extracted.Bsm
