import BeamcProofs.Opt.FullPassSound.Licm.Preheader

namespace BeamcProofs.Opt.FullPassSound.Licm

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.Opt
open BeamcProofs.Ssa (add1_ok bind_eq_ok cast_usize vidx_ok)
open BeamcProofs.Opt.Escape (vidx_mut_ok)
open Extracted (loop_partial)

private abbrev Blocks := alloc.vec.Vec ssa.SsaBlock

def replaceDestination (old fresh target : ssa.BlockId) : ssa.BlockId :=
  if target = old then fresh else target

@[simp] private theorem replaceDestination_twice (old fresh target : ssa.BlockId) :
    replaceDestination old fresh (replaceDestination old fresh target) =
      replaceDestination old fresh target := by
  by_cases h : target = old
  · subst target
    by_cases h : fresh = old <;> simp [replaceDestination, h]
  · simp [replaceDestination, h]

def retargetInstruction (old fresh : ssa.BlockId) : ssa.SsaInstr → ssa.SsaInstr
  | .UnboxI64 d s exit => .UnboxI64 d s (replaceDestination old fresh exit)
  | .Add d a b exit => .Add d a b (exit.map (replaceDestination old fresh))
  | .Sub d a b exit => .Sub d a b (exit.map (replaceDestination old fresh))
  | .Mul d a b exit => .Mul d a b (exit.map (replaceDestination old fresh))
  | .IntDiv d a b exit => .IntDiv d a b (replaceDestination old fresh exit)
  | .IntRem d a b exit => .IntRem d a b (replaceDestination old fresh exit)
  | .CallDirect ds id args exit => .CallDirect ds id args (exit.map (replaceDestination old fresh))
  | .CallBif d m n args exit => .CallBif d m n args (exit.map (replaceDestination old fresh))
  | .CallApply d m n args exit => .CallApply d m n args (exit.map (replaceDestination old fresh))
  | .CallFun d id args exit => .CallFun d id args (exit.map (replaceDestination old fresh))
  | .RecvWait t exit => .RecvWait t (exit.map (replaceDestination old fresh))
  | .Prim ds op args exit => .Prim ds op args (exit.map (replaceDestination old fresh))
  | i => i

theorem instruction_retarget_result (old fresh : ssa.BlockId) (i : ssa.SsaInstr) :
    opt.ir.instr_retarget i old fresh = ok (retargetInstruction old fresh i) := by
  cases i
  all_goals
    simp only [retargetInstruction, opt.ir.instr_retarget, opt.ir.instr_side_exit, bind_ok]
  all_goals
    try split
  all_goals
    simp [ssa.BlockId.Insts.CoreCmpPartialEqBlockId.eq, bind_ok,
      opt.ir.set_side_exit, core.option.Option.is_some, replaceDestination, Option.map_some]
  all_goals
    split <;> simp_all

theorem retarget_no_side_exit (old fresh : ssa.BlockId) (i : ssa.SsaInstr)
    (noExit : opt.ir.instr_side_exit i = ok none) :
    retargetInstruction old fresh i = i := by
  have same := instruction_retarget_result old fresh i
  simp only [opt.ir.instr_retarget, noExit, bind_ok] at same
  exact (Result.ok_injective same).symm

@[simp] private theorem retargetInstruction_twice (old fresh : ssa.BlockId) (i : ssa.SsaInstr) :
    retargetInstruction old fresh (retargetInstruction old fresh i) = retargetInstruction old fresh i := by
  cases i <;> try rfl
  all_goals
    simp only [retargetInstruction, Option.map_map, Function.comp_def, replaceDestination_twice]

def ReferenceTerm : ssa.SsaTerm → Prop
  | .Switch .. => False
  | _ => True

def retargetTerm (old fresh : ssa.BlockId) : ssa.SsaTerm → ssa.SsaTerm
  | .Jump target args => .Jump (replaceDestination old fresh target) args
  | .Branch cond yes ys no ns =>
    .Branch cond (replaceDestination old fresh yes) ys (replaceDestination old fresh no) ns
  | term => term

theorem term_retarget_result (old fresh : ssa.BlockId) (t : ssa.SsaTerm) (supported : ReferenceTerm t) :
    opt.ir.term_retarget t old fresh = ok (retargetTerm old fresh t) := by
  cases t
  case Jump n vals =>
    by_cases h : n = old <;>
      simp [opt.ir.term_retarget, ssa.BlockId.Insts.CoreCmpPartialEqBlockId.eq, bind_ok, retargetTerm,
        replaceDestination, h]
  case Branch v yes ys no ns =>
    by_cases h1 : yes = old <;> by_cases h2 : no = old <;>
      simp [opt.ir.term_retarget, ssa.BlockId.Insts.CoreCmpPartialEqBlockId.eq, bind_ok, retargetTerm,
        replaceDestination, h1, h2]
  case Switch => exact False.elim supported
  all_goals rfl

private theorem retargetTerm_supported (old fresh : ssa.BlockId) (t : ssa.SsaTerm)
    (supported : ReferenceTerm t) : ReferenceTerm (retargetTerm old fresh t) := by
  cases t <;> trivial

@[simp] private theorem retargetTerm_twice (old fresh : ssa.BlockId) (t : ssa.SsaTerm) :
    retargetTerm old fresh (retargetTerm old fresh t) = retargetTerm old fresh t := by
  cases t <;> simp [retargetTerm]

private structure InstructionSweep (old fresh : ssa.BlockId) (pred : Usize)
    (before after : Blocks) (block : ssa.SsaBlock) (done : Nat) : Prop where
  others : ∀ r, r ≠ pred.val → after.val[r]? = before.val[r]?
  changed : ∃ actual, after.val[pred.val]? = some actual ∧
    actual.id = block.id ∧ actual.params = block.params ∧ actual.term = block.term ∧
    ∀ j, actual.instrs.val[j]? = block.instrs.val[j]?.map
      (if j < done then retargetInstruction old fresh else id)

private theorem rewrite_instructions {header ph pred : Usize} {before after : Blocks}
    {block : ssa.SsaBlock} (atBlock : before.val[pred.val]? = some block)
    (run : opt.licm.preheader_loop2_loop0 header before ph pred 0#usize = ok after) :
    InstructionSweep (UScalar.cast .U32 header) (UScalar.cast .U32 ph) pred
      before after block block.instrs.val.length := by
  let old := UScalar.cast .U32 header
  let fresh := UScalar.cast .U32 ph
  unfold opt.licm.preheader_loop2_loop0 at run
  refine loop_partial _
    (fun (blocks, cursor) => InstructionSweep old fresh pred before blocks block cursor.val)
    (InstructionSweep old fresh pred before · block block.instrs.val.length) ?_ _
    ⟨fun _ _ => rfl, ⟨block, atBlock, rfl, rfl, rfl, by simp⟩⟩ _ run
  rintro ⟨blocks, cursor⟩ ⟨others, actual, current, hid, hparams, hterm, instructions⟩
  have atActual := (List.getElem?_eq_some_iff.mp current)
  have sameLength : actual.instrs.val.length = block.instrs.val.length := by
    apply Nat.le_antisymm
    · by_contra! h
      have present := instructions block.instrs.val.length
      rw [List.getElem?_eq_getElem h] at present
      simp at present
    · by_contra! h
      have absent := instructions actual.instrs.val.length
      rw [List.getElem?_eq_getElem h] at absent
      simp at absent
  constructor
  · intro output done
    simp only [opt.licm.preheader_loop2_loop0.body, bind_eq_ok] at done
    obtain ⟨present, read, done⟩ := done
    obtain ⟨_, equal⟩ := vidx_ok _ _ _ read
    have same : present = actual := equal.trans atActual.2
    rw [same] at done
    split at done
    · simp [bind_eq_ok] at done
    · rename_i finished
      cases Result.ok_injective done
      refine ⟨others, actual, current, hid, hparams, hterm, fun j => ?_⟩
      rw [instructions]
      by_cases inside : j < block.instrs.val.length
      · have finished' : block.instrs.val.length ≤ cursor.val := by
          simpa [sameLength] using finished
        simp [inside, inside.trans_le finished']
      · simp [List.getElem?_eq_none (Nat.le_of_not_gt inside)]
  · rintro ⟨output, following⟩ step
    simp only [opt.licm.preheader_loop2_loop0.body, lift, bind_ok, bind_eq_ok] at step
    obtain ⟨present, _, step⟩ := step
    split at step
    swap
    · cases Result.ok_injective step
    rw [bind_eq_ok] at step
    obtain ⟨⟨row, put⟩, access, step⟩ := step
    obtain ⟨bound, found, rfl⟩ := vidx_mut_ok _ _ _ _ access
    have rowEq : row = actual := found.trans atActual.2
    rw [rowEq] at step
    change Std.bind (alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice _) actual.instrs cursor) _ = _ at step
    rw [bind_eq_ok] at step
    obtain ⟨⟨inst, putInst⟩, readInst, step⟩ := step
    obtain ⟨inside, atInst, rfl⟩ := vidx_mut_ok _ _ _ _ readInst
    change Std.bind (opt.ir.instr_retarget inst old fresh) _ = _ at step
    rw [bind_eq_ok] at step
    obtain ⟨moved, edit, step⟩ := step
    rw [bind_eq_ok] at step
    obtain ⟨advanced, increase, step⟩ := step
    have changed : moved = retargetInstruction old fresh inst := Result.ok_injective
      (edit.symm.trans (instruction_retarget_result old fresh inst))
    subst moved
    cases Result.ok_injective step
    have next := add1_ok _ _ increase
    refine ⟨?_, { actual with instrs := actual.instrs.set cursor (retargetInstruction old fresh inst) },
      ?_, hid, hparams, hterm, ?_⟩
    · intro r different
      rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_ne (Ne.symm different), others r different]
    · rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_self bound]
    · intro j
      change (actual.instrs.set cursor _).val[j]? = _
      rw [alloc.vec.Vec.set_val_eq, next]
      by_cases current : j = cursor.val
      · subst j
        rw [List.getElem?_set_self inside, ite_eq_left (Nat.lt_succ_self _)]
        have original := instructions cursor.val
        rw [List.getElem?_eq_getElem inside, ← atInst, ite_eq_right (Nat.lt_irrefl _)] at original
        have source : block.instrs.val[cursor.val]? = some inst := by
          simpa only [Option.map_id, id_eq] using original.symm
        rw [source]
        rfl
      · rw [List.getElem?_set_ne (Ne.symm current), instructions]
        have same : j < cursor.val + 1 ↔ j < cursor.val := by omega
        simp only [same]


/-- The arguments and data instructions of a redirected row keep their
order. Only normal destinations and explicit side exits can change. -/
structure RetargetedRow (old fresh : ssa.BlockId) (before after : ssa.SsaBlock) : Prop where
  id : after.id = before.id
  params : after.params = before.params
  term : after.term = retargetTerm old fresh before.term
  instructions : after.instrs.val = before.instrs.val.map (retargetInstruction old fresh)

private theorem RetargetedRow.trans {old fresh : ssa.BlockId} {a b c : ssa.SsaBlock}
    (one : RetargetedRow old fresh a b) (two : RetargetedRow old fresh b c) :
    RetargetedRow old fresh a c := by
  refine ⟨two.id.trans one.id, two.params.trans one.params, ?_, ?_⟩
  · rw [two.term, one.term, retargetTerm_twice]
  · rw [two.instructions, one.instructions, List.map_map]
    exact List.map_congr_left (fun i _ => retargetInstruction_twice old fresh i)

private def RetargetedRows (old fresh : ssa.BlockId) (preds : List U32) (before after : Blocks) : Prop :=
  ∀ j, match before.val[j]? with
  | none => after.val[j]? = none
  | some row =>
    if preds.any (fun b => b.val == j) then
      ∃ changed, after.val[j]? = some changed ∧ RetargetedRow old fresh row changed
    else after.val[j]? = some row

private theorem selected_any (preds : List U32) (prior : U32) (j : Nat) :
    (preds ++ [prior]).any (fun b => b.val == j) =
      (preds.any (fun b => b.val == j) || (prior.val == j)) := by
  simp

private theorem retargets_one {header ph pred : Usize} {before after : Blocks} {block : ssa.SsaBlock}
    {term : ssa.SsaTerm}
    (atBlock : before.val[pred.val]? = some block)
    (supported : ReferenceTerm block.term)
    (rewritten : opt.ir.term_retarget block.term (UScalar.cast .U32 header) (UScalar.cast .U32 ph) =
      ok term)
    (swept : opt.licm.preheader_loop2_loop0 header (before.set pred { block with term := term })
      ph pred 0#usize = ok after) :
    (∀ j, j ≠ pred.val → after.val[j]? = before.val[j]?) ∧
      ∃ changed, after.val[pred.val]? = some changed ∧
        RetargetedRow (UScalar.cast .U32 header) (UScalar.cast .U32 ph) block changed := by
  let middle := { block with term := term }
  have atMiddle : (before.set pred middle).val[pred.val]? = some middle := by
    rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_self (List.getElem?_eq_some_iff.mp atBlock).1]
  obtain ⟨unchanged, actual, moved, hid, params, newTerm, instructions⟩ :=
    rewrite_instructions atMiddle swept
  refine ⟨?_, actual, moved, hid, params, ?_, ?_⟩
  · intro j different
    rw [unchanged j different, alloc.vec.Vec.set_val_eq, List.getElem?_set_ne (Ne.symm different)]
  · exact newTerm.trans (Result.ok_injective
      (rewritten.symm.trans (term_retarget_result _ _ _ supported)))
  · apply List.ext_getElem?
    intro j
    rw [instructions, List.getElem?_map]
    by_cases inside : j < block.instrs.val.length
    · simp [middle, inside]
    · have absent : block.instrs.val[j]? = none := List.getElem?_eq_none (Nat.le_of_not_gt inside)
      simp [middle, absent]

/-- An actual preheader retargeting scan changes exactly the listed rows,
and rewrites only occurrences of the header destination inside each row. -/
theorem preheader_retargets_outside {header ph : Usize} {outside : alloc.vec.Vec U32}
    {before after : Blocks}
    (supported : ∀ row ∈ before.val, ReferenceTerm row.term)
    (run : opt.licm.preheader_loop2 header outside 0#usize before ph = ok after) :
    RetargetedRows (UScalar.cast .U32 header) (UScalar.cast .U32 ph) outside.val before after := by
  let old := UScalar.cast .U32 header
  let fresh := UScalar.cast .U32 ph
  have initial : RetargetedRows old fresh [] before before := by
    intro j
    cases atSlot : before.val[j]? <;> simp
  unfold opt.licm.preheader_loop2 at run
  refine loop_partial _
    (fun (cursor, blocks) => RetargetedRows old fresh (outside.val.take cursor.val) before blocks)
    (RetargetedRows old fresh outside.val before) ?_ _ initial _ run
  rintro ⟨cursor, blocks⟩ inv
  constructor
  · intro output stopped
    simp only [opt.licm.preheader_loop2.body] at stopped
    split at stopped
    · simp [bind_eq_ok] at stopped
    · rename_i bound
      cases Result.ok_injective stopped
      have past : outside.val.length ≤ cursor.val := by simpa using bound
      simpa only [List.take_of_length_le past] using inv
  · rintro ⟨next, output⟩ ran
    simp only [opt.licm.preheader_loop2.body] at ran
    split at ran
    swap
    · cases Result.ok_injective ran
    simp only [lift, bind_ok] at ran
    rw [bind_eq_ok] at ran
    obtain ⟨pred, current, ran⟩ := ran
    let predIdx := UScalar.cast .Usize pred
    rw [bind_eq_ok] at ran
    obtain ⟨⟨prior, put⟩, focus, ran⟩ := ran
    obtain ⟨inBounds, previous, rfl⟩ := vidx_mut_ok _ _ _ _ focus
    have atPrior : blocks.val[predIdx.val]? = some prior :=
      List.getElem?_eq_some_iff.mpr ⟨inBounds, previous.symm⟩
    have jValue : predIdx.val = pred.val := cast_usize pred
    have pre := inv predIdx.val
    cases oldRow : before.val[predIdx.val]? with
    | none =>
      rw [oldRow] at pre
      rw [atPrior] at pre
      contradiction
    | some row =>
      rw [oldRow] at pre
      have wasSupported : ReferenceTerm row.term := supported row (List.mem_of_getElem? oldRow)
      let priorSet := outside.val.take cursor.val
      have oldOrMoved : prior = row ∨ RetargetedRow old fresh row prior := by
        by_cases tested : priorSet.any (fun b => b.val == predIdx.val)
        · have moved : ∃ changed, blocks.val[predIdx.val]? = some changed ∧
              RetargetedRow old fresh row changed := by simpa [priorSet, tested] using pre
          obtain ⟨changed, observed, moved⟩ := moved
          exact Or.inr ((Option.some.inj (observed.symm.trans atPrior)) ▸ moved)
        · have same : blocks.val[predIdx.val]? = some row := by simpa [priorSet, tested] using pre
          exact Or.inl (Option.some.inj (atPrior.symm.trans same))
      have isSupported : ReferenceTerm prior.term := by
        rcases oldOrMoved with same | moved
        · rw [same]
          exact wasSupported
        · rw [moved.term]
          exact retargetTerm_supported old fresh row.term wasSupported
      change Std.bind (opt.ir.term_retarget prior.term old fresh) _ = _ at ran
      rw [bind_eq_ok] at ran
      obtain ⟨editedTerm, changedTerm, ran⟩ := ran
      change Std.bind (opt.licm.preheader_loop2_loop0 header
        (blocks.set predIdx { prior with term := editedTerm }) ph predIdx 0#usize) _ = _ at ran
      rw [bind_eq_ok] at ran
      obtain ⟨movedBlocks, scan, ran⟩ := ran
      rw [bind_eq_ok] at ran
      obtain ⟨advanced, inc, ran⟩ := ran
      cases Result.ok_injective ran
      obtain ⟨stable, changed, atChanged, changedRow⟩ :=
        retargets_one atPrior isSupported changedTerm scan
      have exactChanged : RetargetedRow old fresh row changed := by
        rcases oldOrMoved with same | moved
        · simpa only [same] using changedRow
        · exact moved.trans changedRow
      obtain ⟨inRange, atPred⟩ := vidx_ok _ _ _ current
      have advance := add1_ok _ _ inc
      change RetargetedRows old fresh (outside.val.take next.val) before output
      rw [advance, List.take_succ_eq_append_getElem inRange, ← atPred]
      intro j
      by_cases here : j = predIdx.val
      · subst j
        rw [oldRow, selected_any, jValue, beq_self_eq_true, Bool.or_true]
        exact ⟨changed, jValue ▸ atChanged, exactChanged⟩
      · have different : (pred.val == j) = false := by
          exact beq_eq_false_iff_ne.mpr (fun h => here (h.symm.trans jValue.symm))
        have previous := inv j
        cases lookup : before.val[j]? with
        | none =>
          rw [stable j here]
          simpa only [lookup] using previous
        | some row =>
          simp only [selected_any, different, Bool.or_false]
          rw [stable j here]
          simpa only [lookup] using previous

end BeamcProofs.Opt.FullPassSound.Licm
