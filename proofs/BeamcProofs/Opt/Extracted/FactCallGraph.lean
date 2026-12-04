import BeamcProofs.Opt.Extracted.Dce
import BeamcProofs.Opt.Extracted.FactDependencies

namespace BeamcProofs.Opt.Extracted.FactCallGraph

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Ssa (add1_ok bind_eq_ok push_ok vidx_ok)
open BeamcProofs.Opt.Escape (vidx_mut_ok)
open FactDependencies (DirectCallee)

private theorem instruction_calls {instr : ssa.SsaInstr} {block : U32}
    {before after : opt.facts.FunctionCalls}
    (scanned : opt.facts.collect_instruction_call instr block before = ok after) :
    after.fi = before.fi ∧ (∀ call ∈ before.calls.val, call ∈ after.calls.val) ∧
      ∀ dsts callee args exc, instr = .CallDirect dsts callee args exc →
        (block, callee) ∈ after.calls.val := by
  cases instr <;> simp only [opt.facts.collect_instruction_call] at scanned
  all_goals try solve
    | cases Result.ok_injective scanned
      exact ⟨rfl, fun _ present => present, by intro _ _ _ _ impossible; cases impossible⟩
  case CallDirect dsts callee args exc =>
    obtain ⟨_, pushed, scanned⟩ := (bind_eq_ok _ _ _).mp scanned
    cases Result.ok_injective scanned
    have appended := push_ok _ _ _ pushed
    refine ⟨rfl, fun _ present => by simp [appended, present], fun _ _ _ _ call => ?_⟩
    cases call
    simp [appended]
  case MakeFun =>
    obtain ⟨_, _, scanned⟩ := (bind_eq_ok _ _ _).mp scanned
    cases Result.ok_injective scanned
    exact ⟨rfl, fun _ present => present, by intro _ _ _ _ impossible; cases impossible⟩

private theorem tail_calls {term : ssa.SsaTerm} {block : U32}
    {before after : opt.facts.FunctionCalls}
    (scanned : opt.facts.collect_tail_call term block before = ok after) :
    after.fi = before.fi ∧ (∀ call ∈ before.calls.val, call ∈ after.calls.val) ∧
      ∀ callee args, term = .TailCallDirect callee args → (block, callee) ∈ after.calls.val := by
  cases term <;> simp only [opt.facts.collect_tail_call] at scanned
  all_goals try solve
    | cases Result.ok_injective scanned
      exact ⟨rfl, fun _ present => present, by intro _ _ impossible; cases impossible⟩
  case TailCallDirect callee args =>
    obtain ⟨_, pushed, scanned⟩ := (bind_eq_ok _ _ _).mp scanned
    cases Result.ok_injective scanned
    have appended := push_ok _ _ _ pushed
    refine ⟨rfl, fun _ present => by simp [appended, present], fun _ _ call => ?_⟩
    cases call
    simp [appended]

private theorem collect_instructions {block : ssa.SsaBlock} {index : U32}
    {before after : opt.facts.FunctionCalls} {term : ssa.SsaTerm}
    (ran : opt.facts.collect_block_calls_loop block index before 0#usize = ok (term, after)) :
    term = block.term ∧ after.fi = before.fi ∧ (∀ call ∈ before.calls.val, call ∈ after.calls.val) ∧
      ∀ i (inside : i < block.instrs.val.length) dsts callee args exc,
        block.instrs.val[i] = .CallDirect dsts callee args exc → (index, callee) ∈ after.calls.val := by
  unfold opt.facts.collect_block_calls_loop at ran
  refine loop_partial _
    (fun state : opt.facts.FunctionCalls × Usize =>
      state.1.fi = before.fi ∧ (∀ call ∈ before.calls.val, call ∈ state.1.calls.val) ∧
        ∀ i (inside : i < block.instrs.val.length) dsts callee args exc, i < state.2.val →
          block.instrs.val[i] = .CallDirect dsts callee args exc → (index, callee) ∈ state.1.calls.val)
    (fun result => result.1 = block.term ∧ result.2.fi = before.fi ∧
      (∀ call ∈ before.calls.val, call ∈ result.2.calls.val) ∧
      ∀ i (inside : i < block.instrs.val.length) dsts callee args exc,
        block.instrs.val[i] = .CallDirect dsts callee args exc → (index, callee) ∈ result.2.calls.val)
    ?_ _ ⟨rfl, fun _ present => present, by intro i _ _ _ _ _ scanned; simp at scanned⟩ _ ran
  rintro ⟨calls, cursor⟩ ⟨same, keep, earlier⟩
  constructor
  · intro result stopped
    simp only [opt.facts.collect_block_calls_loop.body] at stopped
    split at stopped
    · simp [bind_eq_ok] at stopped
    · rename_i complete
      cases Result.ok_injective stopped
      have bound : block.instrs.val.length ≤ cursor.val := by simpa using complete
      exact ⟨rfl, same, keep, fun i inside dsts callee args exc call =>
        earlier i inside dsts callee args exc (show i < cursor.val by omega) call⟩
  · rintro ⟨collected, next⟩ advanced
    simp only [opt.facts.collect_block_calls_loop.body] at advanced
    split at advanced
    · obtain ⟨instr, read, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      obtain ⟨_, seen, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      obtain ⟨_, moved, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      cases Result.ok_injective advanced
      obtain ⟨id, preserved, callsNow⟩ := instruction_calls seen
      have progress := add1_ok _ _ moved
      refine ⟨id.trans same, fun call before => preserved call (keep call before),
        fun i inside dsts callee args exc scanned call => ?_⟩
      change i < next.val at scanned
      by_cases current : i = cursor.val
      · subst i
        obtain ⟨_, atCursor⟩ := vidx_ok _ _ _ read
        exact callsNow dsts callee args exc (atCursor.trans call)
      · exact preserved _ (earlier i inside dsts callee args exc (show i < cursor.val by omega) call)
    · cases Result.ok_injective advanced

private theorem collect_block {block : ssa.SsaBlock} {index : U32}
    {before after : opt.facts.FunctionCalls}
    (ran : opt.facts.collect_block_calls block index before = ok after) :
    after.fi = before.fi ∧ (∀ call ∈ before.calls.val, call ∈ after.calls.val) ∧
      ∀ callee, DirectCallee block callee → (index, callee) ∈ after.calls.val := by
  simp only [opt.facts.collect_block_calls] at ran
  obtain ⟨⟨term, scanned⟩, instructions, ran⟩ := (bind_eq_ok _ _ _).mp ran
  obtain ⟨rfl, fi, prefixCalls, body⟩ := collect_instructions instructions
  obtain ⟨lastId, keep, tail⟩ := tail_calls ran
  refine ⟨lastId.trans fi, fun call found => keep call (prefixCalls call found), fun callee call => ?_⟩
  rcases call with ⟨i, inside, dsts, args, exc, direct⟩ | ⟨args, direct⟩
  · exact keep _ (body i inside dsts callee args exc direct)
  · exact tail callee args direct

private theorem collect_function {f : ssa.SsaFunction} {before after : opt.facts.FunctionCalls}
    (ran : opt.facts.function_calls_loop f before 0#usize = ok after) :
    after.fi = before.fi ∧
      ∀ (i : Usize) block, f.blocks.val[i.val]? = some block →
        ∀ callee, DirectCallee block callee → (UScalar.cast .U32 i, callee) ∈ after.calls.val := by
  unfold opt.facts.function_calls_loop at ran
  refine loop_partial _
    (fun state : opt.facts.FunctionCalls × Usize => state.1.fi = before.fi ∧
      ∀ (i : Usize) block, f.blocks.val[i.val]? = some block → i.val < state.2.val →
        ∀ callee, DirectCallee block callee → (UScalar.cast .U32 i, callee) ∈ state.1.calls.val)
    (fun result => result.fi = before.fi ∧
      ∀ (i : Usize) block, f.blocks.val[i.val]? = some block →
        ∀ callee, DirectCallee block callee → (UScalar.cast .U32 i, callee) ∈ result.calls.val)
    ?_ _ ⟨rfl, by intro i _ _ inside; simp at inside⟩ _ ran
  rintro ⟨calls, cursor⟩ ⟨same, earlier⟩
  constructor
  · intro result stopped
    simp only [opt.facts.function_calls_loop.body] at stopped
    split at stopped
    · simp [bind_eq_ok, lift, bind_ok] at stopped
    · rename_i complete
      cases Result.ok_injective stopped
      have bound : f.blocks.val.length ≤ cursor.val := by simpa using complete
      refine ⟨same, fun i block found => earlier i block found ?_⟩
      have inside := (List.getElem?_eq_some_iff.mp found).1
      show i.val < cursor.val
      omega
  · rintro ⟨result, next⟩ advanced
    simp only [opt.facts.function_calls_loop.body] at advanced
    split at advanced
    · obtain ⟨block, read, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      simp only [lift, bind_ok] at advanced
      obtain ⟨_, scanned, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      obtain ⟨_, moved, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      cases Result.ok_injective advanced
      obtain ⟨id, preserved, collected⟩ := collect_block scanned
      have progress := add1_ok _ _ moved
      refine ⟨id.trans same, fun i actual found visited callee direct => ?_⟩
      change i.val < next.val at visited
      by_cases current : i.val = cursor.val
      · have equal : i = cursor := UScalar.eq_of_val_eq current
        subst i
        obtain ⟨inRange, atCursor⟩ := vidx_ok _ _ _ read
        rw [List.getElem?_eq_getElem inRange, ← atCursor] at found
        cases Option.some.inj found
        exact collected callee direct
      · exact preserved _ (earlier i actual found (show i.val < cursor.val by omega) callee direct)
    · cases Result.ok_injective advanced

/-- Production collection visits every direct call and direct tail call of
the function and records its block index. -/
theorem function_calls_cover {p : ssa.SsaProgram} {fi : Usize} {f : ssa.SsaFunction}
    {result : opt.facts.FunctionCalls} (found : p.functions.val[fi.val]? = some f)
    (ran : opt.facts.function_calls p fi = ok result) :
    result.fi = UScalar.cast .U32 fi ∧
      ∀ (i : Usize) block, f.blocks.val[i.val]? = some block →
        ∀ callee, DirectCallee block callee → (UScalar.cast .U32 i, callee) ∈ result.calls.val := by
  simp only [opt.facts.function_calls] at ran
  obtain ⟨actual, read, ran⟩ := (bind_eq_ok _ _ _).mp ran
  obtain ⟨inside, atIndex⟩ := vidx_ok _ _ _ read
  rw [List.getElem?_eq_getElem inside, ← atIndex] at found
  cases Option.some.inj found
  simp only [lift, bind_ok] at ran
  exact collect_function ran

def ExactCallRow (p : ssa.SsaProgram)
    (rows : alloc.vec.Vec opt.facts.FunctionCalls) (i : Usize) : Prop :=
  ∃ scanned, rows.val[i.val]? = some scanned ∧ opt.facts.function_calls p i = ok scanned

private def ExactCallPrefix (p : ssa.SsaProgram)
    (rows : alloc.vec.Vec opt.facts.FunctionCalls) (cursor : Usize) : Prop :=
  rows.val.length = cursor.val ∧ ∀ (i : Usize), i.val < cursor.val → ExactCallRow p rows i

private theorem push_exact_call {p : ssa.SsaProgram} {rows after : alloc.vec.Vec opt.facts.FunctionCalls}
    {cursor next : Usize} {scanned : opt.facts.FunctionCalls}
    (prior : ExactCallPrefix p rows cursor) (made : opt.facts.function_calls p cursor = ok scanned)
    (pushed : alloc.vec.Vec.push rows scanned = ok after) (advanced : cursor + 1#usize = ok next) :
    ExactCallPrefix p after next := by
  have appended := push_ok _ _ _ pushed
  have progress := add1_ok _ _ advanced
  refine ⟨by rw [appended, List.length_append, prior.1, List.length_singleton, progress],
    fun i inside => ?_⟩
  by_cases current : i.val = cursor.val
  · have same : i = cursor := UScalar.eq_of_val_eq current
    subst i
    exact ⟨scanned, by simp [appended, ← prior.1], made⟩
  · obtain ⟨earlier, found, recorded⟩ := prior.2 i (by omega)
    refine ⟨earlier, ?_, recorded⟩
    rw [appended, List.getElem?_append_left (show i.val < rows.val.length by rw [prior.1]; omega)]
    exact found

theorem check_calls_exact {p : ssa.SsaProgram} {rows : alloc.vec.Vec opt.facts.FunctionCalls}
    (ran : opt.facts.check_loop0 p.atom_table p.functions p.exports p.literals p.on_load p.records
      (alloc.vec.Vec.len p.functions) (alloc.vec.Vec.with_capacity _ (alloc.vec.Vec.len p.functions))
      0#usize = ok rows) :
    ∀ (i : Usize), i.val < p.functions.val.length → ExactCallRow p rows i := by
  unfold opt.facts.check_loop0 at ran
  refine loop_partial _ (fun state : alloc.vec.Vec opt.facts.FunctionCalls × Usize =>
    ExactCallPrefix p state.1 state.2)
    (fun rows => ∀ (i : Usize), i.val < p.functions.val.length → ExactCallRow p rows i)
    ?_ _ ⟨by simp [alloc.vec.Vec.with_capacity], by intro i inside; simp at inside⟩ _ ran
  rintro ⟨current, cursor⟩ prior
  constructor
  · intro result stopped
    simp only [opt.facts.check_loop0.body] at stopped
    split at stopped
    · simp [bind_eq_ok] at stopped
    · rename_i outside
      cases Result.ok_injective stopped
      have completed : p.functions.val.length ≤ cursor.val := by simpa using outside
      exact fun i inside => prior.2 i (show i.val < cursor.val by omega)
  · intro next advanced
    simp only [opt.facts.check_loop0.body] at advanced
    split at advanced
    · obtain ⟨_, scanned, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      obtain ⟨_, pushed, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      obtain ⟨_, moved, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      cases Result.ok_injective advanced
      exact push_exact_call prior scanned pushed moved
    · cases Result.ok_injective advanced

private def RemainingExactCalls (p : ssa.SsaProgram)
    (rows : alloc.vec.Vec opt.facts.FunctionCalls) (cursor : Usize) : Prop :=
  ∀ (i : Usize), cursor.val ≤ i.val → i.val < p.functions.val.length → ExactCallRow p rows i

private theorem info_rows_exact {p : ssa.SsaProgram}
    {provided result : alloc.vec.Vec opt.facts.FunctionCalls}
    (exactRows : ∀ (i : Usize), i.val < p.functions.val.length → ExactCallRow p provided i)
    (ran : opt.facts.CallInfo.new_loop0 p.atom_table p.functions p.exports p.literals p.on_load p.records
      (alloc.vec.Vec.len p.functions) (alloc.vec.Vec.with_capacity _ (alloc.vec.Vec.len p.functions))
      provided 0#usize = ok result) :
    ∀ (i : Usize), i.val < p.functions.val.length → ExactCallRow p result i := by
  unfold opt.facts.CallInfo.new_loop0 at ran
  refine loop_partial _
    (fun state : alloc.vec.Vec opt.facts.FunctionCalls × alloc.vec.Vec opt.facts.FunctionCalls × Usize =>
      ExactCallPrefix p state.1 state.2.2 ∧ RemainingExactCalls p state.2.1 state.2.2)
    (fun rows => ∀ (i : Usize), i.val < p.functions.val.length → ExactCallRow p rows i)
    ?_ _ ⟨⟨by simp [alloc.vec.Vec.with_capacity], by intro i inside; simp at inside⟩,
      fun i _ inside => exactRows i inside⟩ _ ran
  rintro ⟨current, remaining, cursor⟩ ⟨prior, ahead⟩
  constructor
  · intro result stopped
    simp only [opt.facts.CallInfo.new_loop0.body] at stopped
    split at stopped
    · simp [bind_eq_ok] at stopped
    · rename_i outside
      cases Result.ok_injective stopped
      have completed : p.functions.val.length ≤ cursor.val := by simpa using outside
      exact fun i inside => prior.2 i (show i.val < cursor.val by omega)
  · rintro ⟨nextRows, remainingNext, next⟩ advanced
    simp only [opt.facts.CallInfo.new_loop0.body] at advanced
    split at advanced
    · rename_i inside
      obtain ⟨_, _, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      obtain ⟨⟨_, _⟩, added, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      obtain ⟨_, moved, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      cases Result.ok_injective advanced
      have progress := add1_ok _ _ moved
      split at added
      · obtain ⟨⟨row, edit⟩, read, added⟩ := (bind_eq_ok _ _ _).mp added
        simp only [core.mem.replace] at added
        obtain ⟨_, pushed, added⟩ := (bind_eq_ok _ _ _).mp added
        cases Result.ok_injective added
        obtain ⟨inRange, atCursor, rfl⟩ := vidx_mut_ok _ _ _ _ read
        obtain ⟨actual, found, exactCall⟩ := ahead cursor (Nat.le_refl _) (by simpa using inside)
        rw [List.getElem?_eq_getElem inRange, ← atCursor] at found
        cases Option.some.inj found
        refine ⟨push_exact_call prior exactCall pushed moved, fun i lower upper => ?_⟩
        change next.val ≤ i.val at lower
        obtain ⟨call, present, run⟩ := ahead i (show cursor.val ≤ i.val by omega) upper
        refine ⟨call, ?_, run⟩
        rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_ne (show cursor.val ≠ i.val by omega)]
        exact present
      · obtain ⟨_, computed, added⟩ := (bind_eq_ok _ _ _).mp added
        obtain ⟨_, pushed, added⟩ := (bind_eq_ok _ _ _).mp added
        cases Result.ok_injective added
        exact ⟨push_exact_call prior computed pushed moved,
          fun i lower upper => by
            change next.val ≤ i.val at lower
            exact ahead i (show cursor.val ≤ i.val by omega) upper⟩
    · cases Result.ok_injective advanced

theorem call_info_rows {p : ssa.SsaProgram} {provided : alloc.vec.Vec opt.facts.FunctionCalls}
    {info : opt.facts.CallInfo}
    (exactRows : ∀ (i : Usize), i.val < p.functions.val.length → ExactCallRow p provided i)
    (ran : opt.facts.CallInfo.new p provided = ok info) :
    (∀ (i : Usize), i.val < p.functions.val.length → ExactCallRow p info.calls i) ∧
      opt.facts.Callers.from_calls (alloc.vec.Vec.len p.functions) (alloc.vec.Vec.deref info.calls) =
        ok info.callers := by
  simp only [opt.facts.CallInfo.new] at ran
  obtain ⟨_, rows, ran⟩ := (bind_eq_ok _ _ _).mp ran
  obtain ⟨_, _, ran⟩ := (bind_eq_ok _ _ _).mp ran
  obtain ⟨_, _, ran⟩ := (bind_eq_ok _ _ _).mp ran
  obtain ⟨_, _, ran⟩ := (bind_eq_ok _ _ _).mp ran
  obtain ⟨_, _, ran⟩ := (bind_eq_ok _ _ _).mp ran
  obtain ⟨_, callers, ran⟩ := (bind_eq_ok _ _ _).mp ran
  cases Result.ok_injective ran
  exact ⟨info_rows_exact exactRows rows, callers⟩

end BeamcProofs.Opt.Extracted.FactCallGraph
