import BeamcProofs.Opt.Extracted.Dce
import BeamcProofs.Opt.Extracted.FactDependencies

namespace BeamcProofs.Opt.Extracted.FactCallGraph

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Ssa (add1_ok bind_eq_ok push_ok vidx_ok)
open BeamcProofs.Opt.Escape (vidx_mut_ok)
open FactDependencies (DirectCallee)

/-- A syntactic closure target, including closures made in unreachable blocks. -/
def ClosureTarget (block : ssa.SsaBlock) (callee : U32) : Prop :=
  ∃ dst captures, .MakeFun dst callee captures ∈ block.instrs.val

private def RecordedTargets (before after : opt.facts.FunctionCalls) : Prop :=
  after.fi = before.fi ∧ (∀ call ∈ before.calls.val, call ∈ after.calls.val) ∧
    ∀ callee ∈ before.made.val, callee ∈ after.made.val

private theorem RecordedTargets.trans {a b c : opt.facts.FunctionCalls}
    (ab : RecordedTargets a b) (bc : RecordedTargets b c) : RecordedTargets a c :=
  ⟨bc.1.trans ab.1, fun call found => bc.2.1 call (ab.2.1 call found),
    fun callee found => bc.2.2 callee (ab.2.2 callee found)⟩

private theorem instruction_calls {instr : ssa.SsaInstr} {block : U32}
    {before after : opt.facts.FunctionCalls}
    (scanned : opt.facts.collect_instruction_call instr block before = ok after) :
    RecordedTargets before after ∧
      (∀ dsts callee args exc, instr = .CallDirect dsts callee args exc →
        (block, callee) ∈ after.calls.val) ∧
      (∀ dst callee captures, instr = .MakeFun dst callee captures → callee ∈ after.made.val) := by
  cases instr <;> simp only [opt.facts.collect_instruction_call] at scanned
  all_goals try solve
    | cases Result.ok_injective scanned
      refine ⟨⟨rfl, fun _ present => present, fun _ present => present⟩, ?_, ?_⟩
      · intro _ _ _ _ impossible
        cases impossible
      · intro _ _ _ impossible
        cases impossible
  case CallDirect dsts callee args exc =>
    obtain ⟨_, pushed, scanned⟩ := (bind_eq_ok _ _ _).mp scanned
    cases Result.ok_injective scanned
    have appended := push_ok _ _ _ pushed
    refine ⟨⟨rfl, fun _ present => by simp [appended, present], fun _ present => present⟩, ?_, ?_⟩
    · intro _ _ _ _ call
      cases call
      simp [appended]
    · intro _ _ _ impossible
      cases impossible
  case MakeFun dst callee free =>
    obtain ⟨_, pushed, scanned⟩ := (bind_eq_ok _ _ _).mp scanned
    cases Result.ok_injective scanned
    have appended := push_ok _ _ _ pushed
    refine ⟨⟨rfl, fun _ present => present, fun _ present => by simp [appended, present]⟩, ?_, ?_⟩
    · intro _ _ _ _ impossible
      cases impossible
    · intro _ _ _ closure
      cases closure
      simp [appended]

private theorem tail_calls {term : ssa.SsaTerm} {block : U32}
    {before after : opt.facts.FunctionCalls}
    (scanned : opt.facts.collect_tail_call term block before = ok after) :
    RecordedTargets before after ∧
      ∀ callee args, term = .TailCallDirect callee args → (block, callee) ∈ after.calls.val := by
  cases term <;> simp only [opt.facts.collect_tail_call] at scanned
  all_goals try solve
    | cases Result.ok_injective scanned
      exact ⟨⟨rfl, fun _ present => present, fun _ present => present⟩, by intro _ _ impossible; cases impossible⟩
  case TailCallDirect callee args =>
    obtain ⟨_, pushed, scanned⟩ := (bind_eq_ok _ _ _).mp scanned
    cases Result.ok_injective scanned
    have appended := push_ok _ _ _ pushed
    refine ⟨⟨rfl, fun _ present => by simp [appended, present], fun _ present => present⟩, fun _ _ call => ?_⟩
    cases call
    simp [appended]

private def InstructionPrefix (block : ssa.SsaBlock) (index : U32)
    (after : opt.facts.FunctionCalls) (limit : Nat) : Prop :=
  (∀ i (inside : i < block.instrs.val.length) dsts callee args exc, i < limit →
    block.instrs.val[i] = .CallDirect dsts callee args exc → (index, callee) ∈ after.calls.val) ∧
  (∀ i (inside : i < block.instrs.val.length) dst callee captures, i < limit →
    block.instrs.val[i] = .MakeFun dst callee captures → callee ∈ after.made.val)

private theorem collect_instructions {block : ssa.SsaBlock} {index : U32}
    {before after : opt.facts.FunctionCalls} {term : ssa.SsaTerm}
    (ran : opt.facts.collect_block_calls_loop block index before 0#usize = ok (term, after)) :
    term = block.term ∧ RecordedTargets before after ∧
      InstructionPrefix block index after block.instrs.val.length := by
  unfold opt.facts.collect_block_calls_loop at ran
  refine loop_partial _
    (fun state : opt.facts.FunctionCalls × Usize =>
      RecordedTargets before state.1 ∧ InstructionPrefix block index state.1 state.2.val)
    (fun result => result.1 = block.term ∧ RecordedTargets before result.2 ∧
      InstructionPrefix block index result.2 block.instrs.val.length)
    ?_ _ ⟨⟨rfl, fun _ present => present, fun _ present => present⟩, ?_⟩ _ ran
  · rintro ⟨calls, cursor⟩ ⟨kept, earlier⟩
    constructor
    · intro result stopped
      simp only [opt.facts.collect_block_calls_loop.body] at stopped
      split at stopped
      · simp [bind_eq_ok] at stopped
      · rename_i complete
        cases Result.ok_injective stopped
        have bound : block.instrs.val.length ≤ cursor.val := by simpa using complete
        exact ⟨rfl, kept,
          fun i inside dsts callee args exc prior => earlier.1 i inside dsts callee args exc (prior.trans_le bound),
          fun i inside dst callee captures prior => earlier.2 i inside dst callee captures (prior.trans_le bound)⟩
    · rintro ⟨collected, next⟩ advanced
      simp only [opt.facts.collect_block_calls_loop.body] at advanced
      split at advanced
      · obtain ⟨instr, read, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
        obtain ⟨_, seen, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
        obtain ⟨_, moved, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
        cases Result.ok_injective advanced
        obtain ⟨preserved, direct, made⟩ := instruction_calls seen
        have progress := add1_ok _ _ moved
        obtain ⟨_, atCursor⟩ := vidx_ok _ _ _ read
        refine ⟨kept.trans preserved, ?_, ?_⟩
        · intro i inside dsts callee args exc scanned call
          change i < next.val at scanned
          by_cases current : i = cursor.val
          · subst i
            exact direct dsts callee args exc (atCursor.trans call)
          · exact preserved.2.1 _ (earlier.1 i inside dsts callee args exc (show i < cursor.val by omega) call)
        · intro i inside dst callee captures scanned closure
          change i < next.val at scanned
          by_cases current : i = cursor.val
          · subst i
            exact made dst callee captures (atCursor.trans closure)
          · exact preserved.2.2 _ (earlier.2 i inside dst callee captures (show i < cursor.val by omega) closure)
      · cases Result.ok_injective advanced
  · exact ⟨by intro i _ _ _ _ _ prior; simp at prior, by intro i _ _ _ _ prior; simp at prior⟩

private theorem collect_block {block : ssa.SsaBlock} {index : U32}
    {before after : opt.facts.FunctionCalls}
    (ran : opt.facts.collect_block_calls block index before = ok after) :
    RecordedTargets before after ∧
      (∀ callee, DirectCallee block callee → (index, callee) ∈ after.calls.val) ∧
      (∀ callee, ClosureTarget block callee → callee ∈ after.made.val) := by
  simp only [opt.facts.collect_block_calls] at ran
  obtain ⟨⟨term, scanned⟩, instructions, ran⟩ := (bind_eq_ok _ _ _).mp ran
  obtain ⟨rfl, prior, body⟩ := collect_instructions instructions
  obtain ⟨keep, tail⟩ := tail_calls ran
  refine ⟨prior.trans keep, fun callee call => ?_, fun callee ⟨dst, captures, closure⟩ => ?_⟩
  · rcases call with ⟨i, inside, dsts, args, exc, direct⟩ | ⟨args, direct⟩
    · exact keep.2.1 _ (body.1 i inside dsts callee args exc inside direct)
    · exact tail callee args direct
  · obtain ⟨column, found⟩ := List.mem_iff_getElem?.mp closure
    obtain ⟨inside, atColumn⟩ := List.getElem?_eq_some_iff.mp found
    exact keep.2.2 callee (body.2 column inside dst callee captures inside atColumn)

private def BlockTargets (after : opt.facts.FunctionCalls) (i : Usize) (block : ssa.SsaBlock) : Prop :=
  (∀ callee, DirectCallee block callee → (UScalar.cast .U32 i, callee) ∈ after.calls.val) ∧
  (∀ callee, ClosureTarget block callee → callee ∈ after.made.val)

private theorem collect_function {f : ssa.SsaFunction} {before after : opt.facts.FunctionCalls}
    (ran : opt.facts.function_calls_loop f before 0#usize = ok after) :
    after.fi = before.fi ∧
      ∀ (i : Usize) block, f.blocks.val[i.val]? = some block → BlockTargets after i block := by
  unfold opt.facts.function_calls_loop at ran
  refine loop_partial _
    (fun state : opt.facts.FunctionCalls × Usize => state.1.fi = before.fi ∧
      ∀ (i : Usize) block, f.blocks.val[i.val]? = some block → i.val < state.2.val →
        BlockTargets state.1 i block)
    (fun result => result.fi = before.fi ∧
      ∀ (i : Usize) block, f.blocks.val[i.val]? = some block → BlockTargets result i block)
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
      obtain ⟨preserved, collected⟩ := collect_block scanned
      have progress := add1_ok _ _ moved
      refine ⟨preserved.1.trans same, fun i actual found visited => ?_⟩
      change i.val < next.val at visited
      by_cases current : i.val = cursor.val
      · have equal : i = cursor := UScalar.eq_of_val_eq current
        subst i
        obtain ⟨inRange, atCursor⟩ := vidx_ok _ _ _ read
        rw [List.getElem?_eq_getElem inRange, ← atCursor] at found
        cases Option.some.inj found
        exact collected
      · have previous := earlier i actual found (show i.val < cursor.val by omega)
        exact ⟨fun callee direct => preserved.2.1 _ (previous.1 callee direct),
          fun callee made => preserved.2.2 _ (previous.2 callee made)⟩
    · cases Result.ok_injective advanced

private theorem function_targets {p : ssa.SsaProgram} {fi : Usize} {f : ssa.SsaFunction}
    {result : opt.facts.FunctionCalls} (found : p.functions.val[fi.val]? = some f)
    (ran : opt.facts.function_calls p fi = ok result) :
    result.fi = UScalar.cast .U32 fi ∧
      ∀ (i : Usize) block, f.blocks.val[i.val]? = some block → BlockTargets result i block := by
  simp only [opt.facts.function_calls] at ran
  obtain ⟨actual, read, ran⟩ := (bind_eq_ok _ _ _).mp ran
  obtain ⟨inside, atIndex⟩ := vidx_ok _ _ _ read
  rw [List.getElem?_eq_getElem inside, ← atIndex] at found
  cases Option.some.inj found
  simp only [lift, bind_ok] at ran
  exact collect_function ran

/-- Production collection visits every direct call and direct tail call of
the function and records its block index. -/
theorem function_calls_cover {p : ssa.SsaProgram} {fi : Usize} {f : ssa.SsaFunction}
    {result : opt.facts.FunctionCalls} (found : p.functions.val[fi.val]? = some f)
    (ran : opt.facts.function_calls p fi = ok result) :
    result.fi = UScalar.cast .U32 fi ∧
      ∀ (i : Usize) block, f.blocks.val[i.val]? = some block →
        ∀ callee, DirectCallee block callee → (UScalar.cast .U32 i, callee) ∈ result.calls.val := by
  obtain ⟨owner, foundTargets⟩ := function_targets found ran
  exact ⟨owner, fun i block atRow => (foundTargets i block atRow).1⟩

/-- All syntactically declared closure targets are collected, independently
of the executable-block bitmap. -/
theorem function_closures_cover {p : ssa.SsaProgram} {fi : Usize} {f : ssa.SsaFunction}
    {result : opt.facts.FunctionCalls} (found : p.functions.val[fi.val]? = some f)
    (ran : opt.facts.function_calls p fi = ok result)
    (i : Usize) {block : ssa.SsaBlock} (atRow : f.blocks.val[i.val]? = some block)
    {callee : U32} (made : ClosureTarget block callee) :
    callee ∈ result.made.val :=
  ((function_targets found ran).2 i block atRow).2 callee made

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
