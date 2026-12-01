import BeamcProofs.Ssa.VerifyCommon

namespace BeamcProofs.Opt.Extracted.Sink

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.Opt
open BeamcProofs.Ssa (add1_ok bind_eq_ok cast_usize loop_ind sidx_ok vidx_ok)

private theorem successor_scan {target : Usize} {succs : alloc.vec.Vec ssa.BlockId}
    {found : Bool} {start : Usize}
    (initial : found = true → ∃ id ∈ succs.val, id.val = target.val)
    (scan : opt.sink.only_pred_is_loop target succs found start = ok true) :
    ∃ id ∈ succs.val, id.val = target.val := by
  unfold opt.sink.only_pred_is_loop at scan
  refine loop_ind _ (fun (st : Bool × Usize) => succs.val.length - st.2.val)
    (fun st => st.1 = true → ∃ id ∈ succs.val, id.val = target.val)
    (fun result => result = true → ∃ id ∈ succs.val, id.val = target.val)
    ?_ _ _ initial scan rfl
  rintro ⟨previous, i⟩ invariant
  constructor
  · intro result step correct
    simp only [opt.sink.only_pred_is_loop.body] at step
    split at step
    · simp [bind_eq_ok] at step
    · have same := Result.ok_injective step
      injection same with same
      exact invariant (same.trans correct)
  · rintro ⟨next, j⟩ step
    simp only [opt.sink.only_pred_is_loop.body] at step
    split at step
    · rename_i inside
      rw [bind_eq_ok] at step
      obtain ⟨id, read, step⟩ := step
      obtain ⟨bound, value⟩ := vidx_ok succs i id read
      simp only [lift, bind_ok] at step
      rw [bind_eq_ok] at step
      obtain ⟨new, decideHit, step⟩ := step
      rw [bind_eq_ok] at step
      obtain ⟨inc, increment, step⟩ := step
      have same := Result.ok_injective step
      injection same with same
      rcases Prod.mk.inj same with ⟨rfl, rfl⟩
      constructor
      · intro found
        split at decideHit
        · rename_i hit
          have sameValue := congrArg UScalar.val hit
          exact ⟨id, value.symm ▸ List.getElem_mem bound, by simpa only [cast_usize] using sameValue⟩
        · exact invariant ((Result.ok_injective decideHit).trans found)
      · have advance := add1_ok i inc increment
        change succs.val.length - inc.val < succs.val.length - i.val
        omega
    · simp at step

/-- The production predecessor test admits a non-entry successor of the
source block with exactly one recorded incoming edge. -/
theorem only_pred_is_true {f : ssa.SsaFunction} {indeg : Slice U32} {source target : Usize}
    (accepted : opt.sink.only_pred_is f indeg source target = ok true) :
    target ≠ source ∧ target ≠ 0#usize ∧ indeg.val[target.val]? = some 1#u32 ∧
      ∃ block succs,
        f.blocks.val[source.val]? = some block ∧
        opt.ir.term_succs block.term (alloc.vec.Vec.new ssa.BlockId) = ok succs ∧
        ∃ id ∈ succs.val, id.val = target.val := by
  unfold opt.sink.only_pred_is at accepted
  split at accepted
  · simp at accepted
  · rename_i distinct
    split at accepted
    · simp at accepted
    · rename_i nonentry
      rw [bind_eq_ok] at accepted
      obtain ⟨count, read, accepted⟩ := accepted
      obtain ⟨bound, value⟩ := sidx_ok indeg target count read
      split at accepted
      · simp at accepted
      · rename_i singleton
        have one : count = 1#u32 := UScalar.eq_of_val_eq (by simpa using singleton)
        rw [bind_eq_ok] at accepted
        obtain ⟨block, readBlock, accepted⟩ := accepted
        obtain ⟨inBlocks, readRow⟩ := vidx_ok f.blocks source block readBlock
        rw [bind_eq_ok] at accepted
        obtain ⟨succs, enumerate, accepted⟩ := accepted
        exact ⟨distinct, nonentry, (List.getElem?_eq_getElem bound).trans
          (congrArg some (value.symm.trans one)), block, succs,
          (List.getElem?_eq_getElem inBlocks).trans (congrArg some readRow.symm),
          enumerate, successor_scan (by simp) accepted⟩

/-- The match-context position check admits a suffix only if every
instruction in the actual input slice passes the production classifier. -/
theorem rest_keeps_positions_spec {instrs : Slice ssa.SsaInstr} {start : Usize}
    (accepted : opt.sink.rest_keeps_positions instrs start = ok true) :
    ∀ i, start.val ≤ i → i < instrs.val.length → ∃ instr,
      instrs.val[i]? = some instr ∧ opt.sink.keeps_position instr = ok true := by
  unfold opt.sink.rest_keeps_positions opt.sink.rest_keeps_positions_loop at accepted
  let checked (endIndex : Nat) := ∀ i, start.val ≤ i → i < endIndex → ∃ instr,
    instrs.val[i]? = some instr ∧ opt.sink.keeps_position instr = ok true
  refine loop_ind _ (fun (st : Bool × Usize) => instrs.val.length - st.2.val)
    (fun st => st.1 = true → checked st.2.val)
    (fun result => result = true → checked instrs.val.length)
    ?_ _ _ (by
      intro _ i low high
      change i < start.val at high
      omega) accepted rfl
  rintro ⟨previous, k⟩ invariant
  change previous = true → checked k.val at invariant
  constructor
  · intro result step correct
    simp only [opt.sink.rest_keeps_positions_loop.body] at step
    split at step
    · simp [bind_eq_ok] at step
    · rename_i outside
      have same := Result.ok_injective step
      injection same with same
      have covered : instrs.val.length ≤ k.val := by simpa using outside
      exact fun i lo hi => invariant (same.trans correct) i lo (by omega)
  · rintro ⟨next, j⟩ step
    simp only [opt.sink.rest_keeps_positions_loop.body] at step
    split at step
    · rw [bind_eq_ok] at step
      obtain ⟨instr, read, step⟩ := step
      obtain ⟨inside, value⟩ := sidx_ok instrs k instr read
      rw [bind_eq_ok] at step
      obtain ⟨keeps, classifier, step⟩ := step
      rw [bind_eq_ok] at step
      obtain ⟨checkedPrefix, accumulate, step⟩ := step
      rw [bind_eq_ok] at step
      obtain ⟨inc, increment, step⟩ := step
      have same := Result.ok_injective step
      injection same with same
      rcases Prod.mk.inj same with ⟨rfl, rfl⟩
      have advance := add1_ok k inc increment
      constructor
      · intro good i lo hi
        change checkedPrefix = true at good
        have noFailure : keeps = true := by
          cases keeps
          · simp at accumulate
            exact Bool.noConfusion (accumulate.symm.trans good)
          · rfl
        have before : previous = true := by
          simp [noFailure] at accumulate
          exact accumulate.trans good
        by_cases earlier : i < k.val
        · exact invariant before i lo earlier
        · have index : i = k.val := by
            change i < inc.val at hi
            omega
          subst i
          exact ⟨instr, (List.getElem?_eq_getElem inside).trans (congrArg some value.symm),
            by simpa only [noFailure] using classifier⟩
      · change instrs.val.length - inc.val < instrs.val.length - k.val
        omega
    · simp at step

/-- Sinking leaves the function signature, identity and value types unchanged.
The extracted loop can update the block table at each sweep. -/
theorem sink_boxes_preserves_metadata {f out : ssa.SsaFunction} {moves : U32}
    (run : opt.sink.sink_boxes f = ok (moves, out)) : { out with blocks := f.blocks } = f := by
  have sweep {old next : ssa.SsaFunction} {count : U32}
      (step : opt.sink.sink_once old = ok (count, next)) :
      { next with blocks := f.blocks } = { old with blocks := f.blocks } := by
    unfold opt.sink.sink_once at step
    rw [bind_eq_ok] at step
    obtain ⟨_, _, step⟩ := step
    rw [bind_eq_ok] at step
    obtain ⟨_, _, step⟩ := step
    rw [bind_eq_ok] at step
    obtain ⟨_, _, step⟩ := step
    rw [bind_eq_ok] at step
    obtain ⟨⟨kept, delayed, _⟩, _, step⟩ := step
    change Std.bind (opt.sink.sink_once_loop2 kept old.blocks.len delayed 0#usize) _ = _ at step
    rw [bind_eq_ok] at step
    obtain ⟨_, _, step⟩ := step
    have result := congrArg Prod.snd (Result.ok_injective step)
    change _ = next at result
    subst next
    rfl
  unfold opt.sink.sink_boxes opt.sink.sink_boxes_loop at run
  let measure (st : ssa.SsaFunction × U32 × Usize × Bool) :=
    Usize.max - st.2.2.1.val
  refine loop_ind _ measure (fun st => { st.1 with blocks := f.blocks } = f)
    (fun result => { result.2 with blocks := f.blocks } = f) ?_ _ _ rfl run
  rintro ⟨current, total, rounds, again⟩ metadata
  constructor
  · rintro ⟨count, result⟩ step
    simp only [opt.sink.sink_boxes_loop.body] at step
    split at step
    · split at step
      · simp only [bind_eq_ok] at step
        obtain ⟨⟨_, _⟩, _, step⟩ := step
        simp [bind_eq_ok] at step
      · simp at step
        simpa only [step.2] using metadata
    · simp at step
      simpa only [step.2] using metadata
  · rintro ⟨next, count, index, go⟩ step
    simp only [opt.sink.sink_boxes_loop.body] at step
    split at step
    · split at step
      · rw [bind_eq_ok] at step
        obtain ⟨⟨moves, changed⟩, moved, step⟩ := step
        change Std.bind (total + moves) _ = _ at step
        rw [bind_eq_ok] at step
        obtain ⟨total', _, step⟩ := step
        rw [bind_eq_ok] at step
        obtain ⟨rounds', increment, step⟩ := step
        have same := Result.ok_injective step
        injection same with same
        rcases Prod.mk.inj same with ⟨rfl, _⟩
        have roundEq := congrArg (fun st : ssa.SsaFunction × U32 × Usize × Bool => st.2.2.1) same
        change rounds' = index at roundEq
        subst index
        refine ⟨(sweep moved).trans metadata, ?_⟩
        have advance := add1_ok rounds rounds' increment
        have upper : rounds'.val ≤ Usize.max := by scalar_tac
        dsimp [measure]
        omega
      · simp at step
    · simp at step

end BeamcProofs.Opt.Extracted.Sink
