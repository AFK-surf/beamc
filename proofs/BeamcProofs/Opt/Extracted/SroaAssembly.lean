import BeamcProofs.Opt.Extracted.SroaWorker
import BeamcProofs.Opt.Extracted.SroaRewrite

namespace BeamcProofs.Opt.Extracted.Sroa

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok push_ok)
open Specret (read_row open_row written_row Values Blocks Functions Instructions)
open MergeBlocks (clone_function clone_vals)

private theorem plus_one {x y : U32} (run : x + 1#u32 = ok y) : y.val = x.val + 1 := by
  have spec := UScalar.add_equiv x 1#u32
  rw [run] at spec
  simp at spec
  simpa using spec.2.1

/-- The worker's generated signature has exactly one Term result slot per
source tuple element. -/
theorem result_types {arity : U32} {types : alloc.vec.Vec ssa.ValType}
    (run : opt.sroa.apply_one_loop0 arity (alloc.vec.Vec.with_capacity _ (UScalar.cast .Usize arity)) 0#u32 = ok types) :
    types.val = List.replicate arity.val .Term := by
  unfold opt.sroa.apply_one_loop0 at run
  refine loop_partial _ (fun (current, i) => i ≤ arity ∧ current.val = List.replicate i.val .Term)
    (fun current => current.val = List.replicate arity.val .Term) ?_ _ ⟨by scalar_tac, rfl⟩ _ run
  rintro ⟨current, i⟩ ⟨bound, prior⟩
  constructor
  · intro result stop
    simp only [opt.sroa.apply_one_loop0.body] at stop
    split at stop
    · simp [bind_eq_ok] at stop
    · rename_i beyond
      have endPos : i = arity := le_antisymm bound (le_of_not_gt beyond)
      cases Result.ok_injective stop
      exact endPos ▸ prior
  · rintro ⟨current', i'⟩ advance
    simp only [opt.sroa.apply_one_loop0.body] at advance
    split at advance
    · obtain ⟨_, pushed, advance⟩ := (bind_eq_ok _ _ _).mp advance
      obtain ⟨_, inc, advance⟩ := (bind_eq_ok _ _ _).mp advance
      cases Result.ok_injective advance
      have count := plus_one inc
      exact ⟨by scalar_tac, by rw [push_ok _ _ _ pushed, prior, count, List.replicate_succ']⟩
    · cases Result.ok_injective advance

private theorem wrapper_result_count {arity : U32} {facts : alloc.vec.Vec witness.ValFact}
    {types typesOut : alloc.vec.Vec ssa.ValType} {known knownOut : alloc.vec.Vec witness.ValFact} {ids : Values}
    (run : opt.sroa.apply_one_loop4 arity 0#u32 facts types known
      (alloc.vec.Vec.with_capacity _ (UScalar.cast .Usize arity)) = ok (typesOut, knownOut, ids)) :
    ids.val.length = arity.val := by
  unfold opt.sroa.apply_one_loop4 at run
  refine loop_partial _ (fun (i, _, _, es) => i ≤ arity ∧ es.val.length = i.val)
    (fun (_, _, es) => es.val.length = arity.val) ?_ _ ⟨by scalar_tac, rfl⟩ _ run
  rintro ⟨i, current, currentFacts, es⟩ ⟨within, prior⟩
  constructor
  · intro out stop
    simp only [opt.sroa.apply_one_loop4.body] at stop
    split at stop
    · simp [bind_eq_ok] at stop
    · rename_i beyond
      have indexEq : i = arity := le_antisymm within (le_of_not_gt beyond)
      cases Result.ok_injective stop
      exact indexEq ▸ prior
  · rintro ⟨i', nextTypes, nextFacts, ids'⟩ advance
    simp only [opt.sroa.apply_one_loop4.body] at advance
    split at advance
    · obtain ⟨_, _, advance⟩ := (bind_eq_ok _ _ _).mp advance
      obtain ⟨_, pushed, advance⟩ := (bind_eq_ok _ _ _).mp advance
      obtain ⟨_, _, advance⟩ := (bind_eq_ok _ _ _).mp advance
      obtain ⟨_, _, advance⟩ := (bind_eq_ok _ _ _).mp advance
      obtain ⟨_, _, advance⟩ := (bind_eq_ok _ _ _).mp advance
      obtain ⟨_, _, advance⟩ := (bind_eq_ok _ _ _).mp advance
      obtain ⟨_, inc, advance⟩ := (bind_eq_ok _ _ _).mp advance
      cases Result.ok_injective advance
      have advance := plus_one inc
      exact ⟨by scalar_tac, by simp [push_ok _ _ _ pushed, prior, advance]⟩
    · cases Result.ok_injective advance

/-- Caller rewriting excludes the wrapper index by the production guard,
so the final wrapper is exactly the one installed before that loop. -/
theorem callers_keep_wrapper {p q : ssa.SsaProgram} {facts updated : opt.facts.Facts}
    {fi wid i : Usize} {arity count total : U32} {callers : Slice U32}
    (run : opt.sroa.apply_one_loop5 p facts fi arity wid count callers i = ok (q, updated, total)) :
    q.functions.val[fi.val]? = p.functions.val[fi.val]? := by
  unfold opt.sroa.apply_one_loop5 at run
  refine loop_partial _ (fun (cur, _, _, _) => cur.functions.val[fi.val]? = p.functions.val[fi.val]?)
    (fun (cur, _, _) => cur.functions.val[fi.val]? = p.functions.val[fi.val]?) ?_ _ rfl _ run
  rintro ⟨cur, fx, n, j⟩ prior
  constructor
  · intro out stop
    simp only [opt.sroa.apply_one_loop5.body] at stop
    split at stop
    · simp [bind_eq_ok] at stop
    · cases Result.ok_injective stop
      exact prior
  · rintro ⟨cur', fx', n', j'⟩ advance
    simp only [opt.sroa.apply_one_loop5.body] at advance
    split at advance
    · obtain ⟨_, _, advance⟩ := (bind_eq_ok _ _ _).mp advance
      obtain ⟨gi, _, advance⟩ := (bind_eq_ok _ _ _).mp advance
      obtain ⟨⟨next, _, _⟩, edited, advance⟩ := (bind_eq_ok _ _ _).mp advance
      obtain ⟨_, _, advance⟩ := (bind_eq_ok _ _ _).mp advance
      cases Result.ok_injective advance
      split at edited
      · rename_i nonWrapper
        obtain ⟨⟨_, changed, _⟩, sitePass, edited⟩ := (bind_eq_ok _ _ _).mp edited
        obtain ⟨_, _, edited⟩ := (bind_eq_ok _ _ _).mp edited
        cases Result.ok_injective edited
        have notEqual : gi.val ≠ fi.val := by simpa using nonWrapper
        exact (rewrite_calls_other notEqual.symm sitePass).trans prior
      · cases Result.ok_injective edited
        exact prior
    · cases Result.ok_injective advance

/-- The wrapper calls the worker, keeps its ordered results, allocates one
boxed tuple and returns it. Its signature is still the original one. -/
structure TupleWrapper (original wrapper : ssa.SsaFunction) (wid : Usize) (arity : U32) where
  boxedId : ssa.ValId
  params : Values
  results : Values
  resultsCount : results.val.length = arity.val
  words : U32
  allocation : arity + 1#u32 = ok words
  instructions : Instructions
  instructionsShape : instructions.val = [.CallDirect results (UScalar.cast .U32 wid) params none,
    .HeapCheck words, .MakeTuple boxedId results false]
  ret : Values
  retShape : ret.val = [boxedId]
  blockShape : wrapper.blocks.val = [⟨0#u32, params, instructions, .Return ret⟩]
  metadata : wrapper = { original with blocks := wrapper.blocks, val_types := wrapper.val_types }

/-- A successful production application exposes the exact fresh worker,
its return witness rows, and the wrapper that survives in the final table. -/
structure AppliedOne (p q : ssa.SsaProgram) (fi : Usize) (arity : U32) where
  original : ssa.SsaFunction
  originalAt : p.functions.val[fi.val]? = some original
  candidate : TupleCandidate original arity
  beforeCalls : Functions
  worker : ssa.SsaFunction
  appended : beforeCalls.val = p.functions.val ++ [worker]
  workerId : worker.id = UScalar.cast .U32 p.functions.len
  workerConv : worker.conv = .UnboxedWorker
  workerParameters : worker.param_types = original.param_types
  workerResults : worker.ret_types.val = List.replicate arity.val .Term
  returnRows : ∀ (j : Nat) row, original.blocks.val[j]? = some row →
      ∃ edited, worker.blocks.val[j]? = some edited ∧ WorkerReturn original candidate.definitions arity row edited
  wrapper : ssa.SsaFunction
  wrapperAt : q.functions.val[fi.val]? = some wrapper
  wrapperCode : TupleWrapper original wrapper p.functions.len arity

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 4000 in
theorem apply_one_production {p q : ssa.SsaProgram} {initial final : opt.facts.Facts} {fi : Usize}
    {arity count : U32} {callers : Slice (alloc.vec.Vec U32)} {source : ssa.SsaFunction}
    (sourceRead : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SsaFunction) p.functions fi = ok source)
    (candidate : TupleCandidate source arity)
    (run : opt.sroa.apply_one p initial fi arity callers = ok (count, q, final)) : Nonempty (AppliedOne p q fi arity) := by
  simp only [opt.sroa.apply_one, sourceRead, clone_function, bind_ok] at run
  obtain ⟨workerId, widCast, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨size, sizeCast, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨types, newSig, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨defs, defsRead, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨workerBlocks, _⟩, convertReturns, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨wrets, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨grown, appended, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨old, oldRead, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨paramTypes, paramFacts, params⟩, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨aritySize, arityCast, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨_, _, results⟩, generated, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨boxed, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨finalTypes, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  rw [clone_vals, bind_ok, clone_vals, bind_ok] at run
  obtain ⟨wid, anotherCast, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, first, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨words, wordsAdd, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, second, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨instructions, third, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨ret, retResized, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨opened, putWrapper⟩, openWrapper, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨blocks, singleton, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨_, _⟩, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨_, _⟩, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨_, _, _⟩, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨callerEdits, callerFacts, callerCount⟩, callerPass, run⟩ := (bind_eq_ok _ _ _).mp run
  let worker : ssa.SsaFunction := { source with id := workerId, conv := .UnboxedWorker, ret_types := types, blocks := workerBlocks }
  have extension : grown.val = p.functions.val ++ [worker] := push_ok _ _ _ appended
  have sourceAt := read_row sourceRead
  have index := (List.getElem?_eq_some_iff.mp sourceAt).1
  have openedAt := (open_row openWrapper).1
  rw [extension, List.getElem?_append_left index, sourceAt] at openedAt
  have isOriginal := Option.some.inj openedAt
  let wrapper : ssa.SsaFunction := { opened with blocks := blocks, val_types := finalTypes }
  have finalWrapper : q.functions.val[fi.val]? = some wrapper := by
    have kept := callers_keep_wrapper callerPass
    change callerEdits.functions.val[fi.val]? = (putWrapper wrapper).val[fi.val]? at kept
    have atWrapper := written_row (new := wrapper) openWrapper
    rw [atWrapper] at kept
    have fiBound : fi.val < p.functions.len.val := index
    have distinct : p.functions.len ≠ fi := by
      intro eq
      have values := congrArg UScalar.val eq
      omega
    have active : (p.functions.len != fi) = true := by simpa using distinct
    change (if p.functions.len != fi then
        (do
          let (changed, result, resultFacts) ← opt.sroa.rewrite_calls callerEdits callerFacts p.functions.len fi p.functions.len arity
          let total ← callerCount + changed
          ok (total, result, resultFacts))
      else ok (callerCount, callerEdits, callerFacts)) = ok (count, q, final) at run
    rw [ite_eq_left active] at run
    obtain ⟨⟨_, _, _⟩, sites, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    cases Result.ok_injective run
    exact (rewrite_calls_other (Nat.ne_of_lt fiBound) sites).trans kept
  have defEq := Result.ok_injective (candidate.definitionsAre.symm.trans defsRead)
  have arityEq : aritySize = UScalar.cast .Usize arity :=
    (Result.ok_injective (by simpa only [lift] using arityCast)).symm
  have sizeEq : size = UScalar.cast .Usize arity :=
    (Result.ok_injective (by simpa only [lift] using sizeCast)).symm
  have callWid : wid = UScalar.cast .U32 p.functions.len :=
    (Result.ok_injective (by simpa only [lift] using anotherCast)).symm
  refine ⟨{
    original := source
    originalAt := sourceAt
    candidate := candidate
    beforeCalls := grown
    worker := worker
    appended := extension
    workerId := (Result.ok_injective (by simpa only [lift] using widCast)).symm
    workerConv := rfl
    workerParameters := rfl
    workerResults := result_types (by simpa only [sizeEq] using newSig)
    returnRows := (worker_return_rows candidate sourceRead (by simpa only [defEq] using convertReturns)).2
    wrapper := wrapper
    wrapperAt := finalWrapper
    wrapperCode := {
      boxedId := boxed
      params := params
      results := results
      resultsCount := wrapper_result_count (by simpa only [arityEq] using generated)
      words := words
      allocation := wordsAdd
      instructions := instructions
      instructionsShape := by
        simp only [push_ok _ _ _ third, push_ok _ _ _ second, push_ok _ _ _ first, callWid, List.append_assoc]
        rfl
      ret := ret
      retShape := ?_
      blockShape := push_ok _ _ _ singleton
      metadata := by simp [wrapper, ← isOriginal]
    }
  }⟩
  have spec := alloc.vec.Vec.resize_spec ssa.ValId.Insts.CoreCloneClone
    (alloc.vec.Vec.with_capacity _ 1#usize) 1#usize boxed rfl
  rw [retResized] at spec
  simpa [List.resize, alloc.vec.Vec.with_capacity] using (WP.spec_ok ret).mp spec

end BeamcProofs.Opt.Extracted.Sroa
