import BeamcProofs.Opt.Extracted.EscapeClaimStep

namespace BeamcProofs.Opt.Extracted.EscapeFlags

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok)

private theorem add_target_same {a b : ssa.SsaInstr} (rows : SameOperands a b) (targets : alloc.vec.Vec U32) :
    opt.escape.add_call_target a targets = opt.escape.add_call_target b targets := by
  have invariant (i : ssa.SsaInstr) :
      opt.escape.add_call_target i targets = opt.escape.add_call_target (clear i) targets := by
    cases i <;> rfl
  rw [invariant a, invariant b, rows]

private theorem block_targets_same {a b : ssa.SsaBlock} (rows : BlockRows SameOperands a b)
    (targets : alloc.vec.Vec U32) :
    opt.escape.block_call_targets a targets = opt.escape.block_call_targets b targets := by
  unfold opt.escape.block_call_targets opt.escape.block_call_targets_loop
  apply congrArg (fun step => loop step (targets, 0#usize))
  funext state
  obtain ⟨called, i⟩ := state
  unfold opt.escape.block_call_targets_loop.body
  dsimp only
  rw [len_eq_of_rows rows.2]
  split
  · apply bind_rows rows.2
    intro left right same
    rw [add_target_same same]
  · rfl

private theorem function_targets_same {f g : ssa.SsaFunction} (rows : FunctionRows SameOperands f g)
    (targets : alloc.vec.Vec U32) :
    opt.escape.call_targets_loop f targets 0#usize = opt.escape.call_targets_loop g targets 0#usize := by
  unfold opt.escape.call_targets_loop
  apply congrArg (fun step => loop step (targets, 0#usize))
  funext state
  obtain ⟨called, b⟩ := state
  unfold opt.escape.call_targets_loop.body
  dsimp only
  rw [len_eq_of_rows rows.2]
  split
  · apply bind_rows rows.2
    intro left right same
    rw [block_targets_same same]
  · rfl

private theorem call_targets_same {p q : ssa.SsaProgram} (rows : ProgramRows SameOperands p q) (fi : Usize) :
    opt.escape.call_targets p fi = opt.escape.call_targets q fi := by
  unfold opt.escape.call_targets
  apply bind_rows rows.2
  intro f g same
  rw [function_targets_same same]

private theorem callers_same {p q : ssa.SsaProgram} (rows : ProgramRows SameOperands p q)
    (calls : alloc.vec.Vec opt.escape.CallTargets) :
    opt.escape.callers_from_targets p calls = opt.escape.callers_from_targets q calls := by
  unfold opt.escape.callers_from_targets
  dsimp only
  rw [len_eq_of_rows rows.2]
  congr 1
  funext out
  unfold opt.escape.callers_from_targets_loop1
  apply congrArg (fun step => loop step (out, 0#usize))
  funext state
  obtain ⟨buffer, i⟩ := state
  unfold opt.escape.callers_from_targets_loop1.body
  dsimp only
  have same : ProgramRows SameOperands
      ⟨p.atom_table, p.functions, p.exports, p.literals, p.on_load, p.records⟩
      ⟨q.atom_table, q.functions, q.exports, q.literals, q.on_load, q.records⟩ := rows
  simp only [call_targets_same same]

private theorem new_targets_same {p q : ssa.SsaProgram} (rows : ProgramRows SameOperands p q) :
    opt.escape.NoescapeRun.new_loop p.atom_table p.functions p.exports p.literals p.on_load p.records
      p.functions.len (alloc.vec.Vec.with_capacity opt.escape.CallTargets p.functions.len) 0#usize =
    opt.escape.NoescapeRun.new_loop q.atom_table q.functions q.exports q.literals q.on_load q.records
      q.functions.len (alloc.vec.Vec.with_capacity opt.escape.CallTargets q.functions.len) 0#usize := by
  unfold opt.escape.NoescapeRun.new_loop
  rw [len_eq_of_rows rows.2]
  apply congrArg (fun step => loop step (alloc.vec.Vec.with_capacity opt.escape.CallTargets q.functions.len, 0#usize))
  funext state
  obtain ⟨called, i⟩ := state
  unfold opt.escape.NoescapeRun.new_loop.body
  dsimp only
  have same : ProgramRows SameOperands
      ⟨p.atom_table, p.functions, p.exports, p.literals, p.on_load, p.records⟩
      ⟨q.atom_table, q.functions, q.exports, q.literals, q.on_load, q.records⟩ := rows
  rw [call_targets_same same]

private theorem initial_claim_step {p q : ssa.SsaProgram} (rows : ProgramRows SameOperands p q)
    (claims : Slice witness.NoEscapeParam) (live : alloc.vec.Vec Bool) (i : Usize)
    {next : alloc.vec.Vec Bool × Usize}
    (step : opt.escape.NoescapeRun.with_calls_loop0.body p claims live i = ok (.cont next)) :
    opt.escape.NoescapeRun.with_calls_loop0.body q claims live i = ok (.cont next) := by
  simp only [opt.escape.NoescapeRun.with_calls_loop0.body] at step ⊢
  split at step
  · rename_i inside
    rw [ite_eq_left inside]
    have check : (do
      let claim ← Slice.index_usize claims i
      let fi ← lift (UScalar.cast .Usize claim.func)
      if fi < p.functions.len then
        let f ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SsaFunction) p.functions fi
        let empty ← alloc.vec.Vec.is_empty f.blocks
        if empty then
          let buf ← alloc.vec.Vec.push live false
          let j ← i + 1#usize
          ok (cont (β := ssa.SsaProgram × alloc.vec.Vec Bool) (buf, j))
        else
          let param ← lift (UScalar.cast .Usize claim.param)
          let b ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SsaBlock) f.blocks 0#usize
          let buf ← alloc.vec.Vec.push live (param < b.params.len)
          let j ← i + 1#usize
          ok (cont (β := ssa.SsaProgram × alloc.vec.Vec Bool) (buf, j))
      else
        let buf ← alloc.vec.Vec.push live false
        let j ← i + 1#usize
        ok (cont (β := ssa.SsaProgram × alloc.vec.Vec Bool) (buf, j))) =
      (do
      let claim ← Slice.index_usize claims i
      let fi ← lift (UScalar.cast .Usize claim.func)
      if fi < q.functions.len then
        let f ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SsaFunction) q.functions fi
        let empty ← alloc.vec.Vec.is_empty f.blocks
        if empty then
          let buf ← alloc.vec.Vec.push live false
          let j ← i + 1#usize
          ok (cont (β := ssa.SsaProgram × alloc.vec.Vec Bool) (buf, j))
        else
          let param ← lift (UScalar.cast .Usize claim.param)
          let b ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SsaBlock) f.blocks 0#usize
          let buf ← alloc.vec.Vec.push live (param < b.params.len)
          let j ← i + 1#usize
          ok (cont (β := ssa.SsaProgram × alloc.vec.Vec Bool) (buf, j))
      else
        let buf ← alloc.vec.Vec.push live false
        let j ← i + 1#usize
        ok (cont (β := ssa.SsaProgram × alloc.vec.Vec Bool) (buf, j))) := by
      apply congrArg (Std.bind (Slice.index_usize claims i))
      funext claim
      apply congrArg (Std.bind (lift (UScalar.cast .Usize claim.func)))
      funext fi
      rw [len_eq_of_rows rows.2]
      split
      · apply bind_rows rows.2
        intro f g related
        have empty : alloc.vec.Vec.is_empty f.blocks = alloc.vec.Vec.is_empty g.blocks := by
          simp only [alloc.vec.Vec.is_empty, related.2.length_eq]
        rw [empty]
        apply congrArg (Std.bind (alloc.vec.Vec.is_empty g.blocks))
        funext skip
        cases skip
        · simp only [Bool.false_eq_true, ↓reduceIte]
          apply congrArg (Std.bind (lift (UScalar.cast .Usize claim.param)))
          funext parameter
          apply bind_rows related.2
          intro a b same
          rw [same.params_eq]
          rfl
        · rfl
      · rfl
    exact check ▸ step
  · cases Result.ok_injective step

private theorem initial_claims_preserved {p q : ssa.SsaProgram} (rows : ProgramRows SameOperands p q)
    {claims : Slice witness.NoEscapeParam} {returned : ssa.SsaProgram} {live : alloc.vec.Vec Bool}
    (run : opt.escape.NoescapeRun.with_calls_loop0 p claims (alloc.vec.Vec.new Bool) 0#usize =
      ok (returned, live)) :
    returned = p ∧ opt.escape.NoescapeRun.with_calls_loop0 q claims (alloc.vec.Vec.new Bool) 0#usize =
      ok (q, live) := by
  unfold opt.escape.NoescapeRun.with_calls_loop0 at run ⊢
  let left (state : alloc.vec.Vec Bool × Usize) :=
    opt.escape.NoescapeRun.with_calls_loop0.body p claims state.1 state.2
  let right (state : alloc.vec.Vec Bool × Usize) :=
    opt.escape.NoescapeRun.with_calls_loop0.body q claims state.1 state.2
  have doneStep : ∀ state target value, state = target → left state = ok (.done value) →
      ∃ result, right target = ok (.done result) ∧ value.1 = p ∧ result.1 = q ∧ value.2 = result.2 := by
    rintro ⟨buffer, i⟩ _ ⟨_, _⟩ rfl stop
    simp only [left, right, opt.escape.NoescapeRun.with_calls_loop0.body] at stop ⊢
    split at stop
    · obtain ⟨_, _, stop⟩ := (bind_eq_ok _ _ _).mp stop
      obtain ⟨_, _, stop⟩ := (bind_eq_ok _ _ _).mp stop
      split at stop
      · obtain ⟨_, _, stop⟩ := (bind_eq_ok _ _ _).mp stop
        obtain ⟨_, _, stop⟩ := (bind_eq_ok _ _ _).mp stop
        split at stop
        · obtain ⟨_, _, stop⟩ := (bind_eq_ok _ _ _).mp stop
          obtain ⟨_, _, stop⟩ := (bind_eq_ok _ _ _).mp stop
          cases Result.ok_injective stop
        · obtain ⟨_, _, stop⟩ := (bind_eq_ok _ _ _).mp stop
          obtain ⟨_, _, stop⟩ := (bind_eq_ok _ _ _).mp stop
          obtain ⟨_, _, stop⟩ := (bind_eq_ok _ _ _).mp stop
          obtain ⟨_, _, stop⟩ := (bind_eq_ok _ _ _).mp stop
          cases Result.ok_injective stop
      · obtain ⟨_, _, stop⟩ := (bind_eq_ok _ _ _).mp stop
        obtain ⟨_, _, stop⟩ := (bind_eq_ok _ _ _).mp stop
        cases Result.ok_injective stop
    · rename_i outside
      rw [ite_eq_right outside]
      cases Result.ok_injective stop
      exact ⟨_, rfl, rfl, rfl, rfl⟩
  have contStep : ∀ state target next, state = target → left state = ok (.cont next) →
      ∃ next', right target = ok (.cont next') ∧ next = next' := by
    rintro ⟨buffer, i⟩ _ next rfl step
    exact ⟨_, initial_claim_step rows _ _ _ step, rfl⟩
  obtain ⟨⟨result, out⟩, translated, a, b, same⟩ := loop_transfer left right Eq
    (fun x y => x.1 = p ∧ y.1 = q ∧ x.2 = y.2) doneStep contStep _ _ (returned, live) rfl run
  change result = q at b
  change live = out at same
  subst result
  subst out
  exact ⟨a, translated⟩

private theorem new_preserved {p q : ssa.SsaProgram} (rows : ProgramRows SameOperands p q)
    {claims : Slice witness.NoEscapeParam} {state : opt.escape.NoescapeRun}
    (prepared : opt.escape.NoescapeRun.new p claims = ok state) :
    opt.escape.NoescapeRun.new q claims = ok state := by
  unfold opt.escape.NoescapeRun.new at prepared ⊢
  dsimp only at prepared ⊢
  rw [← new_targets_same rows]
  obtain ⟨calls, called, prepared⟩ := (bind_eq_ok _ _ _).mp prepared
  rw [called, bind_ok]
  unfold opt.escape.NoescapeRun.with_calls at prepared ⊢
  obtain ⟨⟨_, live⟩, initial, prepared⟩ := (bind_eq_ok _ _ _).mp prepared
  obtain ⟨sameSource, copied⟩ := initial_claims_preserved rows initial
  rw [sameSource] at prepared
  rw [copied, bind_ok]
  let finishSetup (size : Usize) (program : ssa.SsaProgram) : Result opt.escape.NoescapeRun := do
    let idx ← opt.escape.build_claim_index claims size
    let callers ← opt.escape.callers_from_targets program calls
    let queued ← alloc.vec.Vec.resize core.clone.CloneBool (alloc.vec.Vec.new Bool) claims.len true
    let buffer ← alloc.vec.Vec.resize core.clone.CloneU32 (alloc.vec.Vec.new U32) claims.len 0#u32
    let (work, tail) ← opt.escape.NoescapeRun.with_calls_loop1 claims 0#usize buffer 0#usize
    let dirty ← alloc.vec.Vec.resize core.clone.CloneBool (alloc.vec.Vec.new Bool) size false
    ok { live, idx, callers_of_fn := callers, queued, work, head := 0#usize, tail, dirty }
  change finishSetup p.functions.len p = ok state at prepared
  change finishSetup q.functions.len q = ok state
  unfold finishSetup at prepared ⊢
  rw [← len_eq_of_rows rows.2, ← callers_same rows]
  exact prepared

theorem verify_noescape_preserved {p q : ssa.SsaProgram} (rows : ProgramRows SameOperands p q)
    {claims : Slice witness.NoEscapeParam} {live : alloc.vec.Vec Bool}
    (verified : opt.escape.verify_noescape p claims = ok live) :
    opt.escape.verify_noescape q claims = ok live := by
  unfold opt.escape.verify_noescape at verified ⊢
  obtain ⟨state, prepared, verified⟩ := (bind_eq_ok _ _ _).mp verified
  rw [new_preserved rows prepared, bind_ok]
  exact finish_preserved rows verified

end BeamcProofs.Opt.Extracted.EscapeFlags
