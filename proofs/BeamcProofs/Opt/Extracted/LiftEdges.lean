import BeamcProofs.Opt.EscapeCommon
import BeamcProofs.Opt.Extracted.RebaseLiterals

namespace BeamcProofs.Opt.Extracted.LiftEdges

open Aeneas Aeneas.Std BeamcCore.Opt Result ControlFlow
open BeamcProofs.Opt.Escape (loop_success vidx_mut_ok)
open BeamcProofs.Ssa (add1_ok bind_eq_ok cast_usize sidx_ok vidx_ok)
open RebaseLiterals (PrefixRel prefix_start prefix_set)

private theorem remapped_lookup {ids : Slice U32} {old new : U32}
    (read : Slice.index_usize ids (UScalar.cast .Usize old) = ok new) :
    ids.val[old.val]? = some new := by
  obtain ⟨inside, rfl⟩ := sidx_ok _ _ _ read
  simpa only [cast_usize] using List.getElem?_eq_getElem inside

/-- The production rewrite carries a jump's original arguments to its
renumbered destination. -/
theorem remap_jump {ids : Slice U32} {old : U32} {args : alloc.vec.Vec ssa.ValId}
    {out : ssa.SsaTerm} (run : ssa.verify.remap_term (.Jump old args) ids = ok out) :
    ∃ new, ids.val[old.val]? = some new ∧ out = .Jump new args := by
  simp only [ssa.verify.remap_term, lift, bind_ok] at run
  obtain ⟨new, read, result⟩ := (bind_eq_ok _ _ _).mp run
  exact ⟨new, remapped_lookup read, (Result.ok_injective result).symm⟩

/-- The condition, argument vectors, and arm order survive renumbering. -/
theorem remap_branch {ids : Slice U32} {cond : ssa.ValId} {oldYes oldNo : U32}
    {yesArgs noArgs : alloc.vec.Vec ssa.ValId} {out : ssa.SsaTerm}
    (run : ssa.verify.remap_term (.Branch cond oldYes yesArgs oldNo noArgs) ids = ok out) :
    ∃ newYes newNo, ids.val[oldYes.val]? = some newYes ∧ ids.val[oldNo.val]? = some newNo ∧
      out = .Branch cond newYes yesArgs newNo noArgs := by
  simp only [ssa.verify.remap_term, lift, bind_ok] at run
  obtain ⟨newYes, readYes, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨newNo, readNo, result⟩ := (bind_eq_ok _ _ _).mp run
  exact ⟨newYes, newNo, remapped_lookup readYes, remapped_lookup readNo,
    (Result.ok_injective result).symm⟩

private abbrev Cases := alloc.vec.Vec ssa.SwitchCase

def RemappedCase (ids : Slice U32) (source output : ssa.SwitchCase) : Prop :=
  output = { source with target := output.target } ∧
    ids.val[source.target.val]? = some output.target

private theorem remap_cases {ids : Slice U32} {source output : Cases}
    (run : ssa.verify.remap_term_loop ids source 0#usize = ok output) :
    output.val.length = source.val.length ∧
      ∀ (i : Nat) original, source.val[i]? = some original →
        ∃ updated, output.val[i]? = some updated ∧ RemappedCase ids original updated := by
  unfold ssa.verify.remap_term_loop at run
  suffices complete : PrefixRel (RemappedCase ids) source.val output.val source.val.length by
    exact ⟨complete.2.1, fun i original read =>
      complete.2.2.2 i (List.getElem?_eq_some_iff.mp read).1 original read⟩
  refine loop_success _
    (fun (items, i) => PrefixRel (RemappedCase ids) source.val items.val i.val)
    (fun result => PrefixRel (RemappedCase ids) source.val result.val source.val.length)
    ?_ ?_ _ _ (prefix_start _ _) run
  · rintro ⟨items, i⟩ result inv step
    simp only [ssa.verify.remap_term_loop.body, lift, bind_ok] at step
    split at step
    · obtain ⟨current, read, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨destination, mapped, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨current', put⟩, indexed, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨inside, readCurrent, rfl⟩ := vidx_mut_ok _ _ _ _ indexed
      obtain ⟨_, readFirst⟩ := vidx_ok _ _ _ read
      have identical : current' = current := readCurrent.trans readFirst.symm
      subst current'
      obtain ⟨i', advanced, step⟩ := (bind_eq_ok _ _ _).mp step
      let updated := { current with target := destination }
      have same : (items.set i updated, i') = result := by simpa [updated, readFirst] using step
      subst result
      have within : items.val[i.val]? = some current := by
        rw [List.getElem?_eq_getElem inside, readFirst]
      have relation : RemappedCase ids current updated :=
        ⟨rfl, remapped_lookup mapped⟩
      simpa only [alloc.vec.Vec.set_val_eq, add1_ok _ _ advanced] using
        prefix_set inv inside within relation
    · simp at step
  · rintro ⟨items, i⟩ result inv step
    simp only [ssa.verify.remap_term_loop.body, lift, bind_ok] at step
    split at step
    · simp [bind_eq_ok] at step
    · rename_i pastEnd
      have past : items.val.length ≤ i.val := by simpa using pastEnd
      have doneAt : i.val = source.val.length := by
        have := inv.1
        have := inv.2.1
        omega
      have same : items = result := by simpa using step
      subst result
      exact doneAt ▸ inv

/-- Each switch case retains its value and arguments at the original case
index, and the default edge is rewritten through the same map. -/
theorem remap_switch {ids : Slice U32} {value : ssa.ValId} {kind : ssa.SwitchKind}
    {cases : Cases} {oldDefault : U32} {args : alloc.vec.Vec ssa.ValId} {out : ssa.SsaTerm}
    (run : ssa.verify.remap_term (.Switch value kind cases oldDefault args) ids = ok out) :
    ∃ (updated : Cases) (newDefault : U32),
      out = .Switch value kind updated newDefault args ∧ ids.val[oldDefault.val]? = some newDefault ∧
      updated.val.length = cases.val.length ∧
      ∀ (i : Nat) original, cases.val[i]? = some original →
        ∃ rewritten, updated.val[i]? = some rewritten ∧ RemappedCase ids original rewritten := by
  simp only [ssa.verify.remap_term, lift, bind_ok] at run
  obtain ⟨updated, caseRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨newDefault, defaultAt, result⟩ := (bind_eq_ok _ _ _).mp run
  exact ⟨updated, newDefault, (Result.ok_injective result).symm, remapped_lookup defaultAt,
    remap_cases caseRun⟩

def RemappedInstruction (ids : Slice U32) (before after : ssa.SsaInstr) : Prop :=
  ((ssa.verify.instr_edge before = ok none ∧ after = before) ∨
    ∃ old new, ssa.verify.instr_edge before = ok (some old) ∧
      ssa.verify.instr_edge after = ok (some new) ∧ ids.val[old.val]? = some new) ∧
  (∀ regs, ssa.verify.instr_defs after regs = ssa.verify.instr_defs before regs) ∧
  (∀ regs, ssa.verify.instr_uses after regs = ssa.verify.instr_uses before regs)

/-- A mid-block successor is looked up in the same table as terminator
successors. Neither the registers used nor those defined change. -/
theorem remap_instruction {ids : Slice U32} {before after : ssa.SsaInstr}
    (run : ssa.verify.set_instr_edge before ids = ok after) :
    RemappedInstruction ids before after := by
  unfold RemappedInstruction
  cases before <;> simp only [ssa.verify.set_instr_edge, lift, bind_ok] at run
  all_goals try split at run
  all_goals first
    | have same := (Result.ok_injective run).symm
      subst after
      exact ⟨Or.inl ⟨by simp [ssa.verify.instr_edge, *], rfl⟩, fun _ => rfl, fun _ => rfl⟩
    | obtain ⟨new, indexed, result⟩ := (bind_eq_ok _ _ _).mp run
      have same := (Result.ok_injective result).symm
      subst after
      exact ⟨Or.inr ⟨_, new, by simp [ssa.verify.instr_edge, *], rfl, remapped_lookup indexed⟩,
        fun _ => rfl, fun _ => rfl⟩

private abbrev Instructions := alloc.vec.Vec ssa.SsaInstr

/-- The production block walk rewrites each instruction at its original index. -/
theorem remap_instruction_runs {ids : alloc.vec.Vec U32} {source output : Instructions}
    (run : ssa.verify.compact_and_mark_loops_core_loop1_loop0 ids source 0#usize = ok output) :
    output.val.length = source.val.length ∧
      ∀ (i : Nat) instr, source.val[i]? = some instr →
        ∃ updated, output.val[i]? = some updated ∧
          ssa.verify.set_instr_edge instr ids.deref = ok updated := by
  let rel := fun instr updated => ssa.verify.set_instr_edge instr ids.deref = ok updated
  unfold ssa.verify.compact_and_mark_loops_core_loop1_loop0 at run
  suffices complete : PrefixRel rel source.val output.val source.val.length by
    exact ⟨complete.2.1, fun i instr read =>
      complete.2.2.2 i (List.getElem?_eq_some_iff.mp read).1 instr read⟩
  refine loop_success _
    (fun (items, i) => PrefixRel rel source.val items.val i.val)
    (fun result => PrefixRel rel source.val result.val source.val.length)
    ?_ ?_ _ _ (prefix_start _ _) run
  · rintro ⟨items, i⟩ result inv step
    simp only [ssa.verify.compact_and_mark_loops_core_loop1_loop0.body] at step
    split at step
    · obtain ⟨⟨current, put⟩, read, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨inside, atCursor, rfl⟩ := vidx_mut_ok _ _ _ _ read
      obtain ⟨updated, mapping, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨i', advance, step⟩ := (bind_eq_ok _ _ _).mp step
      have same : (items.set i updated, i') = result := by simpa using step
      subst result
      have readSome : items.val[i.val]? = some current := by
        simp [List.getElem?_eq_getElem inside, atCursor]
      simpa only [alloc.vec.Vec.set_val_eq, add1_ok _ _ advance] using
        prefix_set inv inside readSome mapping
    · simp at step
  · rintro ⟨items, i⟩ result inv step
    simp only [ssa.verify.compact_and_mark_loops_core_loop1_loop0.body] at step
    split at step
    · simp [bind_eq_ok] at step
    · rename_i pastEnd
      have past : items.val.length ≤ i.val := by simpa using pastEnd
      have doneAt : i.val = source.val.length := by
        have := inv.1
        have := inv.2.1
        omega
      have same : items = result := by simpa using step
      subst result
      exact doneAt ▸ inv

theorem remap_instructions {ids : alloc.vec.Vec U32} {source output : Instructions}
    (run : ssa.verify.compact_and_mark_loops_core_loop1_loop0 ids source 0#usize = ok output) :
    output.val.length = source.val.length ∧
      ∀ (i : Nat) instr, source.val[i]? = some instr →
        ∃ updated, output.val[i]? = some updated ∧ RemappedInstruction ids.deref instr updated := by
  obtain ⟨width, rows⟩ := remap_instruction_runs run
  exact ⟨width, fun i instr atRow =>
    let ⟨updated, placed, step⟩ := rows i instr atRow
    ⟨updated, placed, remap_instruction step⟩⟩

/-- Preserving a destination block's parameters preserves every reference
edge binding, with only the function-relative program point recomputed. -/
theorem remapped_edge_projection (source target : ssa.SsaFunction) (base : Nat)
    (entry : List ssa.ValId) {old new : U32} {before after : ssa.SsaBlock}
    (args : List ssa.ValId)
    (sourceBlock : source.blocks.val[old.val]? = some before)
    (targetBlock : target.blocks.val[new.val]? = some after)
    (sameParameters : after.params = before.params)
    (arity : before.params.val.length = args.length) :
    ∃ first second, CoreToFullSsa.edge source base entry old args = some first ∧
      CoreToFullSsa.edge target base entry new args = some second ∧
      second.arguments = first.arguments ∧
      first.target = CoreToFullSsa.blockPc source base old.val ∧
      second.target = CoreToFullSsa.blockPc target base new.val := by
  let bindings := (before.params.val.zip args).map
    (fun (dst, arg) => (CoreToFullSsa.slot entry dst, CoreToFullSsa.operand entry arg))
  refine ⟨⟨CoreToFullSsa.blockPc source base old.val, bindings⟩,
    ⟨CoreToFullSsa.blockPc target base new.val, bindings⟩, ?_, ?_, rfl, rfl, rfl⟩
  · simp [CoreToFullSsa.edge, sourceBlock, arity, bindings]
  · simp [CoreToFullSsa.edge, targetBlock, sameParameters, arity, bindings]

open Spec FullMachine FullSsa

/-- A change of edge addresses preserves the step, including parameter writes
and scheduling events, when the edge keeps its direction. -/
theorem exec_remapped_edge (runtime : Runtime World) (source : State World)
    (newPc : Nat) (before after : Edge) (bindings : after.arguments = before.arguments)
    (direction : after.target ≤ newPc ↔ before.target ≤ source.frame.point.pc) :
    execEdge runtime (source.atPc newPc) after =
      match execEdge runtime source before with
      | .next trace state => .next trace (state.atPc after.target)
      | other => other := by
  unfold execEdge
  simp only [bindings, State.atPc]
  split
  · rfl
  · rename_i values _
    by_cases backward : before.target ≤ source.frame.point.pc
    · have alsoBackward := direction.mpr backward
      simp [jump, backward, alsoBackward, State.atPc, State.withRegs, State.charge]
    · have alsoForward : ¬ after.target ≤ newPc := fun h => backward (direction.mp h)
      simp [jump, backward, alsoForward, State.atPc, State.withRegs]

/-- The FullSsa steps of an original and remapped production jump agree up
to the new destination PC, as long as both edges charge the same reductions. -/
theorem remapped_jump_steps (runtime : Runtime World) (source target : ssa.SsaFunction)
    (before after : Program) (state : State World) (newPc base : Nat)
    (entry : List ssa.ValId) (localEntry : ssa.FuncId → Option Nat)
    {ids : Slice U32} {old new : U32} {args : alloc.vec.Vec ssa.ValId}
    {sourceBlock targetBlock : ssa.SsaBlock}
    (rename : ssa.verify.remap_term (.Jump old args) ids = ok (.Jump new args))
    (sourceAt : source.blocks.val[old.val]? = some sourceBlock)
    (targetAt : target.blocks.val[new.val]? = some targetBlock)
    (parameters : targetBlock.params = sourceBlock.params)
    (arity : sourceBlock.params.val.length = args.val.length)
    (direction : CoreToFullSsa.blockPc target base new.val ≤ newPc ↔
      CoreToFullSsa.blockPc source base old.val ≤ state.frame.point.pc)
    (oldCode : (before.blocks state.currentModule)[state.frame.point.pc]? =
      (CoreToFullSsa.term source base entry localEntry (.Jump old args)).map Block.control)
    (newCode : (after.blocks state.currentModule)[newPc]? =
      (CoreToFullSsa.term target base entry localEntry (.Jump new args)).map Block.control) :
    ids.val[old.val]? = some new ∧
      step runtime after (state.atPc newPc) =
        match step runtime before state with
        | .next trace next => .next trace (next.atPc (CoreToFullSsa.blockPc target base new.val))
        | other => other := by
  obtain ⟨destination, renamed, jumpEq⟩ := remap_jump rename
  cases jumpEq
  refine ⟨renamed, ?_⟩
  obtain ⟨first, second, oldEdge, newEdge, sameArgs, firstPc, secondPc⟩ :=
    remapped_edge_projection source target base entry args.val sourceAt targetAt parameters arity
  have translatedBefore : step runtime before state = execEdge runtime state first := by
    simp [step, oldCode, CoreToFullSsa.term, oldEdge, exec, execTerm, Operand.read]
  have translatedAfter : step runtime after (state.atPc newPc) =
      execEdge runtime (state.atPc newPc) second := by
    have placed : (after.blocks (state.atPc newPc).currentModule)[(state.atPc newPc).frame.point.pc]? =
        (CoreToFullSsa.term target base entry localEntry (.Jump new args)).map Block.control := newCode
    simp [step, placed, CoreToFullSsa.term, newEdge, exec, execTerm, Operand.read]
  rw [translatedBefore, translatedAfter, ← secondPc]
  exact exec_remapped_edge runtime state newPc first second sameArgs
    (by simpa only [firstPc, secondPc] using direction)

/-- Both sides of a branch retain the condition and parameter bindings.
A successful boolean read selects the same arm on the reference machine. -/
theorem remapped_branch_steps (runtime : Runtime World) (source target : ssa.SsaFunction)
    (before after : Program) (state : State World) (newPc base : Nat)
    (entry : List ssa.ValId) (localEntry : ssa.FuncId → Option Nat)
    {ids : Slice U32} {cond : ssa.ValId} {oldYes oldNo newYes newNo : U32}
    {yesArgs noArgs : alloc.vec.Vec ssa.ValId} {yes no yes' no' : Edge} {choose : Bool}
    (rename : ssa.verify.remap_term (.Branch cond oldYes yesArgs oldNo noArgs) ids =
      ok (.Branch cond newYes yesArgs newNo noArgs))
    (beforeYes : CoreToFullSsa.edge source base entry oldYes yesArgs.val = some yes)
    (beforeNo : CoreToFullSsa.edge source base entry oldNo noArgs.val = some no)
    (afterYes : CoreToFullSsa.edge target base entry newYes yesArgs.val = some yes')
    (afterNo : CoreToFullSsa.edge target base entry newNo noArgs.val = some no')
    (yesBindings : yes'.arguments = yes.arguments) (noBindings : no'.arguments = no.arguments)
    (yesDirection : yes'.target ≤ newPc ↔ yes.target ≤ state.frame.point.pc)
    (noDirection : no'.target ≤ newPc ↔ no.target ≤ state.frame.point.pc)
    (condition : (CoreToFullSsa.operand entry cond).read state.frame.regs = some (.bool choose))
    (oldCode : (before.blocks state.currentModule)[state.frame.point.pc]? =
      (CoreToFullSsa.term source base entry localEntry (.Branch cond oldYes yesArgs oldNo noArgs)).map
        Block.control)
    (newCode : (after.blocks state.currentModule)[newPc]? =
      (CoreToFullSsa.term target base entry localEntry (.Branch cond newYes yesArgs newNo noArgs)).map
        Block.control) :
    ids.val[oldYes.val]? = some newYes ∧ ids.val[oldNo.val]? = some newNo ∧
      step runtime after (state.atPc newPc) =
        match step runtime before state with
        | .next trace next => .next trace (next.atPc (if choose then yes'.target else no'.target))
        | other => other := by
  obtain ⟨renamedYes, renamedNo, yesAt, noAt, rewritten⟩ := remap_branch rename
  cases rewritten
  refine ⟨yesAt, noAt, ?_⟩
  have placed : (after.blocks (state.atPc newPc).currentModule)[(state.atPc newPc).frame.point.pc]? =
      (CoreToFullSsa.term target base entry localEntry (.Branch cond newYes yesArgs newNo noArgs)).map
        Block.control := newCode
  have sameRead : (CoreToFullSsa.operand entry cond).read (state.atPc newPc).frame.regs =
      some (.bool choose) := condition
  have first : step runtime before state = execEdge runtime state (if choose then yes else no) := by
    simp [step, oldCode, CoreToFullSsa.term, beforeYes, beforeNo, exec, execTerm, condition]
  have second : step runtime after (state.atPc newPc) =
      execEdge runtime (state.atPc newPc) (if choose then yes' else no') := by
    simp [step, placed, CoreToFullSsa.term, afterYes, afterNo, exec, execTerm, sameRead]
  rw [first, second]
  cases choose
  · exact exec_remapped_edge runtime state newPc no no' noBindings noDirection
  · exact exec_remapped_edge runtime state newPc yes yes' yesBindings yesDirection

end BeamcProofs.Opt.Extracted.LiftEdges
