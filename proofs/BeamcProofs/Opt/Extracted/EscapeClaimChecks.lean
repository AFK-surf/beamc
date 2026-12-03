import BeamcProofs.Opt.Extracted.EscapeDefinitions

namespace BeamcProofs.Opt.Extracted.EscapeFlags

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt

private def drop_claim (live : Slice Bool) (i : Usize) : Result (Bool × Slice Bool) := do
  let updated ← Slice.update live i false
  ok (true, updated)

private def check_parameter (f : ssa.SsaFunction) (idx : ClaimIndex)
    (live : Slice Bool) (i param : Usize) : Result (Bool × Slice Bool) := do
  let b ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SsaBlock) f.blocks 0#usize
  if param < b.params.len then
    let v ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.ValId) b.params param
    let accepted ← opt.escape.read_only_uses_idx f v idx live
    if accepted then ok (false, live)
    else drop_claim live i
  else drop_claim live i

private theorem check_parameter_same {f g : ssa.SsaFunction}
    (rows : FunctionRows SameOperands f g) (idx : ClaimIndex)
    (live : Slice Bool) (i param : Usize) :
    check_parameter f idx live i param = check_parameter g idx live i param := by
  unfold check_parameter
  apply bind_rows rows.2
  intro a b aligned
  rw [aligned.params_eq]
  apply congrArg (fun checked => if param < a.params.len then checked else drop_claim live i)
  apply congrArg (Std.bind
    (alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.ValId) a.params param))
  funext value
  exact congrArg (fun checked => Std.bind checked
    (fun accepted => if accepted then ok (false, live) else drop_claim live i))
    (read_only_uses_idx_same rows value idx live)

private def check_nonempty (f : ssa.SsaFunction) (idx : ClaimIndex)
    (live : Slice Bool) (i param : Usize) : Result (Bool × Slice Bool) := do
  let empty ← alloc.vec.Vec.is_empty f.blocks
  if empty then drop_claim live i
  else check_parameter f idx live i param

private theorem check_nonempty_same {f g : ssa.SsaFunction}
    (rows : FunctionRows SameOperands f g) (idx : ClaimIndex)
    (live : Slice Bool) (i param : Usize) :
    check_nonempty f idx live i param = check_nonempty g idx live i param := by
  have same : decide (f.blocks.val.length = 0) = decide (g.blocks.val.length = 0) :=
    congrArg (fun n : Nat => decide (n = 0)) rows.2.length_eq
  unfold check_nonempty
  simp only [alloc.vec.Vec.is_empty, bind_ok, same]
  exact congrArg (fun result => if (decide (g.blocks.val.length = 0) : Bool)
    then drop_claim live i else result) (check_parameter_same rows idx live i param)

private theorem prune_claim_same {p q : ssa.SsaProgram} (rows : ProgramRows SameOperands p q)
    (claims : Slice witness.NoEscapeParam) (idx : ClaimIndex) (live : Slice Bool) (i : Usize) :
    opt.escape.prune_live_claim p claims idx live i =
      opt.escape.prune_live_claim q claims idx live i := by
  simp only [opt.escape.prune_live_claim, len_eq_of_rows rows.2]
  apply congrArg (Std.bind (Slice.index_usize live i))
  funext active
  cases active
  · rfl
  · simp only [↓reduceIte]
    apply congrArg (Std.bind (Slice.index_usize claims i))
    funext claim
    apply congrArg (Std.bind (lift (UScalar.cast .Usize claim.func)))
    funext fi
    apply congrArg (Std.bind (lift (UScalar.cast .Usize claim.param)))
    funext param
    apply congrArg (fun checked => if fi < q.functions.len then checked else drop_claim live i)
    apply bind_rows rows.2
    intro f g related
    change check_nonempty f idx live i param = check_nonempty g idx live i param
    exact check_nonempty_same related idx live i param

private theorem prune_round_same {p q : ssa.SsaProgram} (rows : ProgramRows SameOperands p q)
    (claims : Slice witness.NoEscapeParam) (idx : ClaimIndex) (live : alloc.vec.Vec Bool) :
    opt.escape.prune_live_round p claims idx live = opt.escape.prune_live_round q claims idx live := by
  unfold opt.escape.prune_live_round opt.escape.prune_live_round_loop
  apply congrArg (fun step => loop step (live, false, 0#usize))
  funext state
  obtain ⟨buffer, changed, i⟩ := state
  simp only [opt.escape.prune_live_round_loop.body]
  by_cases inside : i < buffer.len
  · simp only [ite_eq_left inside]
    apply congrArg (Std.bind (lift buffer.deref_mut))
    funext pair
    obtain ⟨snapshot, setter⟩ := pair
    let continueRound (checked : Result (Bool × Slice Bool)) :
        Result (ControlFlow (alloc.vec.Vec Bool × Bool × Usize) (Bool × alloc.vec.Vec Bool)) := do
      let (cleared, updated) ← checked
      let next ← i + 1#usize
      ok (cont (setter updated, changed || cleared, next))
    exact congrArg continueRound (prune_claim_same rows claims idx snapshot i)
  · simp only [ite_eq_right inside]

theorem close_live_same {p q : ssa.SsaProgram} (rows : ProgramRows SameOperands p q)
    (claims : Slice witness.NoEscapeParam) (idx : ClaimIndex) (live : alloc.vec.Vec Bool) :
    opt.escape.close_live_claims p claims idx live = opt.escape.close_live_claims q claims idx live := by
  unfold opt.escape.close_live_claims opt.escape.close_live_claims_loop
  apply congrArg (fun step => loop step (live, true))
  funext state
  obtain ⟨buffer, changed⟩ := state
  simp only [opt.escape.close_live_claims_loop.body, prune_round_same rows]

end BeamcProofs.Opt.Extracted.EscapeFlags
