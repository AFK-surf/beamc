import BeamcProofs.Opt.Extracted.DualAbiWorker

namespace BeamcProofs.Opt.Extracted.DualAbi

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok push_ok)
open Specret (Functions Values read_row written_row)
open MergeBlocks (clone_term)

/-- Each checked return conversion consumes the original result slot and
appends the exact instruction that produces its replacement slot. -/
structure ReturnUnbox (wid block index : Usize) (desired : ssa.ValType) (values before after : Values)
    (functions : Functions) where
  original : ssa.ValId
  originalAt : values.val[index.val]? = some original
  raw : ssa.ValId
  slots : after.val = before.val ++ [raw]
  fn : ssa.SsaFunction
  row : ssa.SsaBlock
  functionAt : functions.val[wid.val]? = some fn
  blockAt : fn.blocks.val[block.val]? = some row
  prefixCode : List ssa.SsaInstr
  conversion : ssa.SsaInstr
  suffix : row.instrs.val = prefixCode ++ [conversion]
  kind : (desired = .I64 ∧ ∃ fail, conversion = .UnboxI64 raw original fail) ∨
    (desired = .F64 ∧ FloatConversion .FloatUnbox raw original conversion)

set_option maxHeartbeats 1200000 in
theorem worker_return_unbox {sr : Slice ssa.ValType} {original : Types} {origFacts : ValFacts}
    {wid block i j : Usize} {values before after : Values} {fs fs' : Functions}
    {facts updated : opt.facts.Facts} {stop stop' : Option ssa.BlockId} {desired : ssa.ValType}
    (requested : Slice.index_usize sr i = ok desired)
    (boxed : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.ValType) original i = ok .Term)
    (numeric : desired = .I64 ∨ desired = .F64)
    (run : opt.dualabi.specialize_loop3_loop0.body sr original origFacts wid block values fs facts stop before i =
      ok (.cont (fs', updated, stop', after, j))) :
    Nonempty (ReturnUnbox wid block i desired values before after fs') := by
  rcases numeric with rfl | rfl
  all_goals simp only [opt.dualabi.specialize_loop3_loop0.body, requested, boxed, bind_ok, ↓reduceIte] at run
  all_goals split at run
  case inl.isTrue =>
    obtain ⟨⟨_, _, _, _⟩, edit, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    cases Result.ok_injective run
    obtain ⟨⟨_, _, failed⟩, _, run⟩ := (bind_eq_ok _ _ _).mp edit
    obtain ⟨source, originalRead, run⟩ := (bind_eq_ok _ _ _).mp run
    iterate 3
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨_, _⟩, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨raw, _, _⟩, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨fn, _⟩, opened, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨row, _⟩, atBlock, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨code, appended, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, saved, run⟩ := (bind_eq_ok _ _ _).mp run
    cases Result.ok_injective run
    exact ⟨{
      original := source, originalAt := read_row originalRead, raw, slots := push_ok _ _ _ saved
      fn := { fn with blocks := _ }, row := { row with instrs := code }
      functionAt := written_row opened, blockAt := written_row atBlock
      prefixCode := row.instrs.val, conversion := .UnboxI64 raw source failed, suffix := push_ok _ _ _ appended
      kind := .inl ⟨rfl, failed, rfl⟩ }⟩
  case inr.isTrue =>
    obtain ⟨⟨_, _, _, _⟩, edit, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    cases Result.ok_injective run
    obtain ⟨⟨_, _, _⟩, inner, edit⟩ := (bind_eq_ok _ _ _).mp edit
    cases Result.ok_injective edit
    obtain ⟨⟨_, _⟩, _, edit⟩ := (bind_eq_ok _ _ _).mp inner
    obtain ⟨⟨raw, _, _⟩, _, edit⟩ := (bind_eq_ok _ _ _).mp edit
    obtain ⟨⟨fn, _⟩, opened, edit⟩ := (bind_eq_ok _ _ _).mp edit
    obtain ⟨⟨row, _⟩, atBlock, edit⟩ := (bind_eq_ok _ _ _).mp edit
    obtain ⟨source, originalRead, edit⟩ := (bind_eq_ok _ _ _).mp edit
    obtain ⟨instr, conversion, edit⟩ := (bind_eq_ok _ _ _).mp edit
    obtain ⟨code, appended, edit⟩ := (bind_eq_ok _ _ _).mp edit
    obtain ⟨_, saved, edit⟩ := (bind_eq_ok _ _ _).mp edit
    cases Result.ok_injective edit
    exact ⟨{
      original := source, originalAt := read_row originalRead, raw, slots := push_ok _ _ _ saved
      fn := { fn with blocks := _ }, row := { row with instrs := code }
      functionAt := written_row opened, blockAt := written_row atBlock
      prefixCode := row.instrs.val, conversion := instr, suffix := push_ok _ _ _ appended
      kind := .inr ⟨rfl, float_unbox_shape conversion⟩ }⟩
  all_goals cases Result.ok_injective run

/-- The outer worker pass visits the original block count. Every ordinary
return installs the slots actually produced by its nested conversion pass. -/
structure WorkerReturn (wid b : Usize) (sr : Slice ssa.ValType) (original : Types) (origFacts : ValFacts)
    (before after : Functions) (facts updated : opt.facts.Facts) (stop stop' : Option ssa.BlockId) where
  sourceFunction : ssa.SsaFunction
  sourceBlock : ssa.SsaBlock
  sourceAt : before.val[wid.val]? = some sourceFunction
  sourceRow : sourceFunction.blocks.val[b.val]? = some sourceBlock
  originalValues : Values
  originalTerm : sourceBlock.term = .Return originalValues
  converted : Functions
  rawValues : Values
  conversion : opt.dualabi.specialize_loop3_loop0 before facts sr original origFacts wid stop b originalValues
    (alloc.vec.Vec.with_capacity ssa.ValId originalValues.len) 0#usize = ok (converted, updated, stop', rawValues)
  resultFunction : ssa.SsaFunction
  resultBlock : ssa.SsaBlock
  resultAt : after.val[wid.val]? = some resultFunction
  resultRow : resultFunction.blocks.val[b.val]? = some resultBlock
  resultTerm : resultBlock.term = .Return rawValues

private theorem returning_block {wid b next nb : Usize} {sr : Slice ssa.ValType} {original : Types}
    {origFacts : ValFacts} {before after : Functions} {facts updated : opt.facts.Facts}
    {stop stop' : Option ssa.BlockId}
    (run : opt.dualabi.specialize_loop3.body sr original origFacts wid nb before facts stop b =
      ok (.cont (after, updated, stop', next))) :
    before = after ∨ Nonempty (WorkerReturn wid b sr original origFacts before after facts updated stop stop') := by
  simp only [opt.dualabi.specialize_loop3.body, clone_term, bind_ok] at run
  split at run
  · obtain ⟨f, source, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨row, atBlock, run⟩ := (bind_eq_ok _ _ _).mp run
    split at run
    · rename_i args tail
      obtain ⟨⟨converted, _, _, rawValues⟩, conversion, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨⟨target, _⟩, opened, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨⟨targetRow, _⟩, openedRow, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      cases Result.ok_injective run
      exact .inr ⟨{
        sourceFunction := f, sourceBlock := row, sourceAt := read_row source, sourceRow := read_row atBlock
        originalValues := args, originalTerm := tail, converted, rawValues, conversion
        resultFunction := { target with blocks := _ }, resultBlock := { targetRow with term := .Return rawValues }
        resultAt := written_row opened, resultRow := written_row openedRow, resultTerm := rfl }⟩
    all_goals obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    all_goals cases Result.ok_injective run
    all_goals exact .inl rfl
  · cases Result.ok_injective run

inductive WorkerReturnSequence (wid : Usize) (sr : Slice ssa.ValType) (original : Types) (origFacts : ValFacts)
    (source : Functions) : Functions → Prop where
  | initial : WorkerReturnSequence wid sr original origFacts source source
  | advance {b : Usize} {before after : Functions} {facts updated : opt.facts.Facts} {stop stop' : Option ssa.BlockId} :
      WorkerReturnSequence wid sr original origFacts source before →
      WorkerReturn wid b sr original origFacts before after facts updated stop stop' →
      WorkerReturnSequence wid sr original origFacts source after

theorem worker_return_sequence {wid nb : Usize} {sr : Slice ssa.ValType} {original : Types} {origFacts : ValFacts}
    {before after : Functions} {facts updated : opt.facts.Facts}
    (run : opt.dualabi.specialize_loop3 before facts sr original origFacts wid none nb 0#usize = ok (after, updated)) :
    WorkerReturnSequence wid sr original origFacts before after := by
  unfold opt.dualabi.specialize_loop3 at run
  refine loop_partial _ (fun (cur, _, _, _) => WorkerReturnSequence wid sr original origFacts before cur)
    (fun (cur, _) => WorkerReturnSequence wid sr original origFacts before cur) ?_ _ .initial _ run
  rintro ⟨_, _, _, _⟩ prior
  constructor
  · intro out stop
    simp only [opt.dualabi.specialize_loop3.body, clone_term, bind_ok] at stop
    split at stop
    · obtain ⟨_, _, stop⟩ := (bind_eq_ok _ _ _).mp stop
      obtain ⟨_, _, stop⟩ := (bind_eq_ok _ _ _).mp stop
      split at stop <;> simp [bind_eq_ok] at stop
    · cases Result.ok_injective stop
      exact prior
  · rintro ⟨_, _, _, _⟩ step
    rcases returning_block step with rfl | converted
    · exact prior
    · obtain ⟨converted⟩ := converted
      exact .advance prior converted

end BeamcProofs.Opt.Extracted.DualAbi
