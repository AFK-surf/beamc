import BeamcProofs.Opt.Extracted.SpecretLayout

namespace BeamcProofs.Opt.Extracted.SpecLoop

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Ssa (add1_ok bind_eq_ok vidx_ok)
open Specret (Blocks read_row)

/-- The selected body is read at the index of an actual matching natural
loop header. The search keeps the previous index when a header differs. -/
theorem find_header {loops : opt.cfg.Loops} {h selected : Usize}
    {bodies : alloc.vec.Vec opt.util.BitSet}
    (run : opt.spec.spec_one_loop0 h loops core.num.Usize.MAX 0#usize = ok (bodies, selected)) :
    bodies = loops.bodies ∧ (selected = core.num.Usize.MAX ∨
      ∃ header, loops.headers.val[selected.val]? = some header ∧ UScalar.cast .Usize header = h) := by
  let found (index : Usize) := index = core.num.Usize.MAX ∨
    ∃ header, loops.headers.val[index.val]? = some header ∧ UScalar.cast .Usize header = h
  unfold opt.spec.spec_one_loop0 at run
  refine loop_partial _ (fun (picked, _) => found picked)
    (fun (rows, index) => rows = loops.bodies ∧ found index) ?_ _ (.inl rfl) _ run
  rintro ⟨picked, i⟩ prior
  constructor
  · intro out stop
    simp only [opt.spec.spec_one_loop0.body, lift, bind_ok] at stop
    split at stop
    · simp [bind_eq_ok] at stop
    · cases Result.ok_injective stop
      exact ⟨rfl, prior⟩
  · rintro ⟨next, _⟩ step
    simp only [opt.spec.spec_one_loop0.body, lift, bind_ok] at step
    split at step
    · obtain ⟨header, read, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, branch, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
      split at branch
      · rename_i same
        cases Result.ok_injective branch
        exact .inr ⟨header, read_row read, same⟩
      · cases Result.ok_injective branch
        exact prior
    · cases Result.ok_injective step

/-- The production scanner admits replayable rows, read-only bitstring
operations and operations with an identified match context to restore. -/
def Replayable (instr : ssa.SsaInstr) : Prop :=
  opt.spec.replayable instr = ok true ∨ opt.spec.bs_readonly instr = ok true ∨
    ∃ context, opt.spec.bs_mutated_ctx instr = ok (some context)

private theorem instruction_check {blocks : Blocks} {row : ssa.SsaBlock} {b i j : Usize} {prior : Bool}
    (rowRead : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SsaBlock) blocks b = ok row)
    (run : opt.spec.spec_one_loop1_loop0.body blocks b prior i = ok (.cont (true, j))) :
    prior = true ∧ j.val = i.val + 1 ∧ ∃ instr, row.instrs.val[i.val]? = some instr ∧ Replayable instr := by
  simp only [opt.spec.spec_one_loop1_loop0.body, rowRead, bind_ok] at run
  split at run
  · obtain ⟨instr, read, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨replayable, checked, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, allowed, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, inc, run⟩ := (bind_eq_ok _ _ _).mp run
    cases Result.ok_injective run
    refine ⟨?_, add1_ok _ _ inc, instr, read_row read, ?_⟩
    all_goals cases replayable <;> simp only [Bool.false_eq_true, ↓reduceIte] at allowed
    · obtain ⟨bit, _, allowed⟩ := (bind_eq_ok _ _ _).mp allowed
      cases bit
      · simp only [Bool.false_eq_true, ↓reduceIte] at allowed
        obtain ⟨context, _, allowed⟩ := (bind_eq_ok _ _ _).mp allowed
        cases context <;> simp_all [core.option.Option.is_none]
      · exact Result.ok_injective allowed
    · exact Result.ok_injective allowed
    · obtain ⟨bit, readonly, allowed⟩ := (bind_eq_ok _ _ _).mp allowed
      cases bit
      · simp only [Bool.false_eq_true, ↓reduceIte] at allowed
        obtain ⟨context, mutated, allowed⟩ := (bind_eq_ok _ _ _).mp allowed
        cases context with
        | none => simp [core.option.Option.is_none] at allowed
        | some c => exact .inr (.inr ⟨c, mutated⟩)
      · exact .inr (.inl readonly)
    · exact .inl checked
  · cases Result.ok_injective run

theorem replayable_block {blocks : Blocks} {row : ssa.SsaBlock} {b : Usize}
    (rowRead : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SsaBlock) blocks b = ok row)
    (run : opt.spec.spec_one_loop1_loop0 true blocks b 0#usize = ok true) :
    ∀ (i : Nat) instr, row.instrs.val[i]? = some instr → Replayable instr := by
  let checked (n : Nat) := ∀ i instr, i < n → row.instrs.val[i]? = some instr → Replayable instr
  unfold opt.spec.spec_one_loop1_loop0 at run
  refine loop_partial _ (fun (good, i) => good = true → checked i.val)
    (fun good => good = true → ∀ (i : Nat) instr, row.instrs.val[i]? = some instr → Replayable instr)
    ?_ _ (by simp [checked]) _ run rfl
  rintro ⟨good, i⟩ prior
  constructor
  · intro out stop passed j instr rowAt
    simp only [opt.spec.spec_one_loop1_loop0.body, rowRead, bind_ok] at stop
    split at stop
    · simp [bind_eq_ok] at stop
    · rename_i outside
      cases Result.ok_injective stop
      have below : j < row.instrs.val.length := (List.getElem?_eq_some_iff.mp rowAt).1
      have upto : row.instrs.val.length ≤ i.val := by simpa using outside
      exact prior passed j instr (by omega) rowAt
  · rintro ⟨flag, j⟩ step passed
    subst flag
    obtain ⟨goodSoFar, advance, emitted, read, okay⟩ := instruction_check rowRead step
    intro k instr seen rowAt
    by_cases earlier : k < i.val
    · exact prior goodSoFar k instr earlier rowAt
    · have same : k = i.val := by omega
      subst k
      cases Option.some.inj (read.symm.trans rowAt)
      exact okay

/-- The successful production precheck has inspected every instruction
of each block in the selected loop body. -/
theorem replayable_body {body : opt.util.BitSet} {f : ssa.SsaFunction}
    (run : opt.spec.spec_one_loop1 body true f 0#usize = ok true) :
    ∀ (b : Usize) (row : ssa.SsaBlock) (i : Nat) instr, opt.util.BitSet.contains body b = ok true →
      f.blocks.val[b.val]? = some row → row.instrs.val[i]? = some instr → Replayable instr := by
  let checked (n : Nat) := ∀ (b : Usize) (row : ssa.SsaBlock) (i : Nat) instr, b.val < n →
    opt.util.BitSet.contains body b = ok true → f.blocks.val[b.val]? = some row →
    row.instrs.val[i]? = some instr → Replayable instr
  unfold opt.spec.spec_one_loop1 at run
  refine loop_partial _ (fun (good, index) => good = true → checked index.val)
    (fun good => good = true → ∀ (b : Usize) (row : ssa.SsaBlock) (i : Nat) instr,
      opt.util.BitSet.contains body b = ok true →
      f.blocks.val[b.val]? = some row → row.instrs.val[i]? = some instr → Replayable instr)
    ?_ _ (by simp [checked]) _ run rfl
  rintro ⟨good, index⟩ prior
  constructor
  · intro out stop goodEnd b row i instr member atBlock atInstr
    simp only [opt.spec.spec_one_loop1.body] at stop
    split at stop
    · split at stop
      · obtain ⟨memberHere, _, stop⟩ := (bind_eq_ok _ _ _).mp stop
        cases memberHere <;> simp [bind_eq_ok] at stop
      · rename_i negative
        cases Result.ok_injective stop
        exact False.elim (negative goodEnd)
    · rename_i outside
      cases Result.ok_injective stop
      have bounded := (List.getElem?_eq_some_iff.mp atBlock).1
      have complete : f.blocks.val.length ≤ index.val := by simpa using outside
      exact prior goodEnd b row i instr (by omega) member atBlock atInstr
  · rintro ⟨flag, next⟩ step goodEnd b row i instr beforeNext member atBlock atInstr
    simp only [opt.spec.spec_one_loop1.body] at step
    split at step
    · split at step
      · rename_i goodStart
        obtain ⟨memberHere, membership, step⟩ := (bind_eq_ok _ _ _).mp step
        cases memberHere <;> simp only [Bool.false_eq_true, ↓reduceIte] at step
        · obtain ⟨_, inc, step⟩ := (bind_eq_ok _ _ _).mp step
          cases Result.ok_injective step
          have moved := add1_ok _ _ inc
          by_cases earlier : b.val < index.val
          · exact prior goodStart b row i instr earlier member atBlock atInstr
          · have same : b = index := UScalar.eq_of_val_eq (by omega)
            rw [same, membership] at member
            cases Result.ok_injective member
        · obtain ⟨_, blockPassed, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain ⟨_, inc, step⟩ := (bind_eq_ok _ _ _).mp step
          cases Result.ok_injective step
          have moved := add1_ok _ _ inc
          by_cases earlier : b.val < index.val
          · exact prior goodStart b row i instr earlier member atBlock atInstr
          · have same : b = index := UScalar.eq_of_val_eq (by omega)
            subst b
            have read : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SsaBlock)
                f.blocks index = ok row := by
              rw [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize, alloc.vec.Vec.getElem?_Nat_eq, atBlock]
            cases goodStart
            cases goodEnd
            exact replayable_block read blockPassed i instr atInstr
      · cases Result.ok_injective step
    · cases Result.ok_injective step

end BeamcProofs.Opt.Extracted.SpecLoop
