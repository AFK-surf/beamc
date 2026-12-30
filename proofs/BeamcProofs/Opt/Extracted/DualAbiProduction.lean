import BeamcProofs.Opt.Extracted.DualAbi
import BeamcProofs.Opt.Extracted.DualAbiLayout
import BeamcProofs.Opt.Extracted.DualAbiWorkerReturn

namespace BeamcProofs.Opt.Extracted.DualAbi

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok push_ok spec_iff_ok)
open Specret (Blocks Functions Instructions Values read_row written_row)
open MergeBlocks (clone_function clone_vals)

private theorem slice_signature {slice : Slice ssa.ValType} {types : Types}
    (run : alloc.slice.Slice.to_vec ssa.ValType.Insts.CoreCloneClone slice = ok types) :
    types.val = slice.val := by
  obtain ⟨same, read, shape⟩ := (spec_iff_ok _ _).mp
    (alloc.slice.Slice.to_vec_spec ssa.ValType.Insts.CoreCloneClone slice (fun _ _ => rfl))
  cases Result.ok_injective (read.symm.trans run)
  exact congrArg Slice.val shape.symm

/-- The optional failure target is a generic copy of the original body
with a fresh function index. The existing function vector is its prefix. -/
inductive GenericCopy (original : ssa.SsaFunction) (before : Functions) : Option Usize → Functions → Prop where
  | absent : GenericCopy original before none before
  | present {after : Functions} : after.val = before.val ++ [{ original with id := UScalar.cast .U32 before.len }] →
      GenericCopy original before (some before.len) after

theorem GenericCopy.keeps_existing {original : ssa.SsaFunction} {before after : Functions} {generic : Option Usize}
    (copy : GenericCopy original before generic after) {i : Nat} (inside : i < before.val.length) :
    after.val[i]? = before.val[i]? := by
  cases copy with
  | absent => rfl
  | present appended => rw [appended, List.getElem?_append_left inside]

/-- Exact production locations for the initial worker clone, its entry
trampoline, the worker return pass, and the installed boxed wrapper. -/
structure Specialized (p q : ssa.SsaProgram) (fi wid : Usize) (sp sr : Slice ssa.ValType) where
  original : ssa.SsaFunction
  originalAt : p.functions.val[fi.val]? = some original
  workerFresh : wid = p.functions.len
  typedWorker : ssa.SsaFunction
  typedTable : Functions
  workerClone : typedWorker = { original with
    id := UScalar.cast .U32 wid
    conv := .UnboxedWorker
    param_types := typedWorker.param_types
    ret_types := typedWorker.ret_types }
  typedParameters : typedWorker.param_types.val = sp.val
  typedReturns : typedWorker.ret_types.val = sr.val
  workerAppended : typedTable.val = p.functions.val ++ [typedWorker]
  rawParams : Values
  boxedArgs : Values
  prologue : Instructions
  workerArguments : WorkerArguments sp original.param_types sp.val.length rawParams.val prologue.val boxedArgs.val
  beforeEntry : ssa.SsaFunction
  entryBlock : ssa.BlockId
  withEntry : ssa.SsaFunction
  prepend : opt.rewrite.prepend_entry beforeEntry rawParams prologue boxedArgs = ok (entryBlock, withEntry)
  beforeReturns : Functions
  beforeReturnFacts : opt.facts.Facts
  returningWorker : ssa.SsaFunction
  returningAt : beforeReturns.val[wid.val]? = some returningWorker
  returnTable : Functions
  returnFacts : opt.facts.Facts
  originalReturnFacts : ValFacts
  rewriteReturns : opt.dualabi.specialize_loop3 beforeReturns beforeReturnFacts sr original.ret_types
    originalReturnFacts wid none returningWorker.blocks.len 0#usize = ok (returnTable, returnFacts)
  worker : ssa.SsaFunction
  workerAt : returnTable.val[wid.val]? = some worker
  genericTable : Functions
  generic : Option Usize
  genericCopy : GenericCopy original returnTable generic genericTable
  originalParams : Values
  wrapperParams : Values
  integerCode : Instructions
  integerArgs : Values
  integerArguments : IntArguments sp original.param_types wrapperParams originalParams.val.length
    integerCode.val integerArgs.val
  guards : Blocks
  pending : Instructions
  workerArgs : Values
  floatArguments : FloatArguments sp original.param_types wrapperParams integerCode integerArgs
    originalParams.len pending workerArgs guards
  fast : ssa.SsaBlock
  fastCode : FastExit wid sr original.ret_types workerArgs pending fast.instrs fast.term
  wrapperBefore : ssa.SsaFunction
  wrapperSource : genericTable.val[fi.val]? = some wrapperBefore
  wrapper : ssa.SsaFunction
  wrapperAt : q.functions.val[fi.val]? = some wrapper
  installedFunctions : q.functions = genericTable.set fi wrapper
  wrapperSignature : wrapper = { wrapperBefore with blocks := wrapper.blocks, val_types := wrapper.val_types }
  wrapperLayout : wrapper.blocks.val = wrapperRows guards.val fast (slowBlock (slowTail generic wrapperParams))
  /-- Specialization rewrites only the function vector. -/
  metadata : q = { p with functions := q.functions }

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
theorem specialize_production {p q : ssa.SsaProgram} {fx updated : opt.facts.Facts} {fi wid : Usize}
    {sp sr : Slice ssa.ValType} (run : opt.dualabi.specialize p fx fi sp sr = ok (wid, q, updated)) :
    Nonempty (Specialized p q fi wid sp sr) := by
  simp only [opt.dualabi.specialize, clone_function, clone_vals, lift, bind_ok] at run
  obtain ⟨original, source, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨originalReturnFacts, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨entry, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨needGeneric, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨paramTypes, paramTypesRead, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨retTypes, retTypesRead, run⟩ := (bind_eq_ok _ _ _).mp run
  let typedWorker := { original with
    id := UScalar.cast .U32 p.functions.len
    conv := .UnboxedWorker
    param_types := paramTypes
    ret_types := retTypes }
  obtain ⟨typedTable, appended, run⟩ := (bind_eq_ok _ _ _).mp run
  iterate 7
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨_, _, rawParams, prologue, boxedArgs⟩, workerArguments, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨beforeEntry, _⟩, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨entryBlock, withEntry⟩, prepend, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨returningWorker, returning, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨returnTable, returnFacts⟩, rewroteReturns, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨worker, workerRead, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨_, _⟩, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨genericTable, _, _, _, generic⟩, copied, run⟩ := (bind_eq_ok _ _ _).mp run
  have genericCopy : GenericCopy original returnTable generic genericTable := by
    split at copied
    · obtain ⟨_, pushed, copied⟩ := (bind_eq_ok _ _ _).mp copied
      iterate 7
        obtain ⟨_, _, copied⟩ := (bind_eq_ok _ _ _).mp copied
      cases Result.ok_injective copied
      exact .present (push_ok _ _ _ pushed)
    · cases Result.ok_injective copied
      exact .absent
  obtain ⟨⟨_, _, wrapperParams⟩, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨_, _, integerCode, integerArgs⟩, intArgs, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨_, _, pending, workerArgs, guards⟩, floatArgs, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨specializedReturn, _, run⟩ := (bind_eq_ok _ _ _).mp run
  have finish {result : ssa.SsaProgram} {code : Instructions} {terminator : ssa.SsaTerm}
      {fastId : ssa.BlockId} {fastParams : Values}
      {blocks : Blocks} {wrapperBefore : ssa.SsaFunction} {wrapperTypes : Types} {put : ssa.SsaFunction → Functions}
      (program : result = { p with functions := put { wrapperBefore with blocks := blocks, val_types := wrapperTypes } })
      (opened : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice ssa.SsaFunction) genericTable fi =
        ok (wrapperBefore, put))
      (layout : blocks.val = wrapperRows guards.val ⟨fastId, fastParams, code, terminator⟩
        (slowBlock (slowTail generic wrapperParams)))
      (exit : FastExit p.functions.len sr original.ret_types workerArgs pending code terminator) :
      Nonempty (Specialized p result fi p.functions.len sp sr) := by
    subst result
    obtain ⟨wrapperSource, _⟩ := Specret.open_row opened
    exact ⟨{
      original
      originalAt := read_row source
      workerFresh := rfl
      typedWorker
      typedTable
      workerClone := rfl
      typedParameters := slice_signature paramTypesRead
      typedReturns := slice_signature retTypesRead
      workerAppended := push_ok _ _ _ appended
      rawParams
      boxedArgs
      prologue
      workerArguments := worker_box_arguments workerArguments
      beforeEntry
      entryBlock
      withEntry
      prepend
      beforeReturns := _
      beforeReturnFacts := _
      returningWorker
      returningAt := read_row returning
      returnTable
      returnFacts
      originalReturnFacts
      rewriteReturns := rewroteReturns
      worker
      workerAt := read_row workerRead
      genericTable
      generic
      genericCopy
      originalParams := entry.params
      wrapperParams
      integerCode
      integerArgs
      integerArguments := wrapper_integer_arguments intArgs
      guards
      pending
      workerArgs
      floatArguments := wrapper_float_arguments floatArgs
      fast := ⟨fastId, fastParams, code, terminator⟩
      fastCode := exit
      wrapperBefore
      wrapperSource
      wrapper := { wrapperBefore with blocks := blocks, val_types := wrapperTypes }
      wrapperAt := written_row opened
      installedFunctions := by rw [(Specret.open_row opened).2]
      wrapperSignature := rfl
      wrapperLayout := layout
      metadata := rfl }⟩
  cases specializedReturn <;> simp only [Bool.false_eq_true, ↓reduceIte] at run
  case' true =>
    obtain ⟨⟨_, _, _, boxedReturns, _⟩, retCode, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, emitted, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨code, copiedBoxes, run⟩ := (bind_eq_ok _ _ _).mp run
    have exit : FastExit p.functions.len sr original.ret_types workerArgs pending code (.Return boxedReturns) :=
      .rebox (wrapper_box_results retCode)
        ((append_return_boxes copiedBoxes).trans (congrArg (· ++ _) (push_ok _ _ _ emitted)))
  case' false =>
    have exit : FastExit p.functions.len sr original.ret_types workerArgs pending pending
        (.TailCallDirect (UScalar.cast .U32 p.functions.len) workerArgs) := .tail
  all_goals obtain ⟨slow, slowRead, run⟩ := (bind_eq_ok _ _ _).mp run
  all_goals
    have slowShape : slow = slowTail generic wrapperParams := by
      cases generic <;> exact (Result.ok_injective slowRead).symm
  all_goals obtain ⟨empty, emptyRead, run⟩ := (bind_eq_ok _ _ _).mp run
  all_goals
    have isEmpty : empty = true ↔ guards.val = [] := by
      unfold alloc.vec.Vec.is_empty at emptyRead
      rw [← Result.ok_injective emptyRead]
      simp
  all_goals obtain ⟨fastId, _, run⟩ := (bind_eq_ok _ _ _).mp run
  all_goals obtain ⟨fastParams, _, run⟩ := (bind_eq_ok _ _ _).mp run
  all_goals obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  all_goals split at run
  all_goals rename_i selected
  all_goals obtain ⟨_, first, run⟩ := (bind_eq_ok _ _ _).mp run
  all_goals obtain ⟨_, second, run⟩ := (bind_eq_ok _ _ _).mp run
  all_goals obtain ⟨⟨_, _⟩, opened, run⟩ := (bind_eq_ok _ _ _).mp run
  all_goals obtain ⟨⟨_, _⟩, _, run⟩ := (bind_eq_ok _ _ _).mp run
  all_goals
    iterate 7
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  all_goals cases Result.ok_injective run
  all_goals refine finish (fastId := fastId) (fastParams := fastParams) rfl opened ?_ exit
  all_goals
    first
    | guard_hyp selected :~ empty = true
      have emptyGuards := isEmpty.mp selected
      rw [emptyGuards, wrapperRows, ← slowShape, push_ok _ _ _ second, push_ok _ _ _ first]
      rfl
    | have nonempty : guards.val ≠ [] := fun nil => selected (isEmpty.mpr nil)
      rw [← slowShape]
      exact append_fast_block rfl nonempty first second

theorem apply_witness_production {p q : ssa.SsaProgram} {fx updated : opt.facts.Facts} {fi : Usize}
    {w : witness.FuncTypeWitness} {spec : opt.dualabi.Spec}
    (run : opt.dualabi.apply_witness p fx fi w = ok (spec, q, updated)) :
    Nonempty (Specialized p q fi spec.worker w.param_types.deref w.ret_types.deref) := by
  simp only [opt.dualabi.apply_witness] at run
  iterate 3
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨_, _, _⟩, specialized, run⟩ := (bind_eq_ok _ _ _).mp run
  iterate 4
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  cases Result.ok_injective run
  exact specialize_production specialized

theorem Specialized.return_edits {p q : ssa.SsaProgram} {fi wid : Usize} {sp sr : Slice ssa.ValType}
    (edit : Specialized p q fi wid sp sr) :
    WorkerReturnSequence wid sr edit.original.ret_types edit.originalReturnFacts edit.beforeReturns edit.returnTable :=
  worker_return_sequence edit.rewriteReturns

theorem Specialized.installed_worker {p q : ssa.SsaProgram} {fi wid : Usize} {sp sr : Slice ssa.ValType}
    (edit : Specialized p q fi wid sp sr) : q.functions.val[wid.val]? = some edit.worker := by
  have distinct : wid.val ≠ fi.val := by
    have inside := (List.getElem?_eq_some_iff.mp edit.originalAt).1
    rw [edit.workerFresh]
    change p.functions.val.length ≠ fi.val
    omega
  have present : edit.genericTable.val[wid.val]? = some edit.worker := by
    have inside := (List.getElem?_eq_some_iff.mp edit.workerAt).1
    exact (edit.genericCopy.keeps_existing inside).trans edit.workerAt
  rw [edit.installedFunctions, alloc.vec.Vec.set_val_eq, List.getElem?_set_ne distinct.symm, present]

end BeamcProofs.Opt.Extracted.DualAbi
