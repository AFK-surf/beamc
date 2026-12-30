import BeamcProofs.Opt.Extracted.SpecretCandidate
import BeamcProofs.Opt.Extracted.SpecretLayout
import BeamcProofs.Opt.Extracted.ValidatedSteps

namespace BeamcProofs.Opt.Extracted.Specret

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok push_ok)
open MergeBlocks (clone_function clone_vals)

/-- The generated wrapper calls the speculative worker for two results.
The false comparison selects the boxed return, and the true comparison
jumps to the relocated original entry with the original arguments. -/
structure Wrapper (specId : ssa.FuncId) (before after : ssa.SsaFunction) where
  args : Values
  result : ssa.ValId
  status : ssa.ValId
  zero : ssa.ValId
  condition : ssa.ValId
  boxed : ssa.ValId
  resultIds : Values
  argsShape : resultIds.val = [result, status]
  entryCode : Instructions
  entryShape : entryCode.val = [.CallDirect resultIds specId args none,
    .ConstSmall zero 0#i64, .CmpEq condition status zero]
  relocated : ssa.SsaFunction
  oldEntry : ssa.BlockId
  prepend : opt.rewrite.prepend_entry before args entryCode args = ok (oldEntry, relocated)
  entry : ssa.SsaBlock
  entryAt : relocated.blocks.val[0]? = some entry
  fast : ssa.SsaBlock
  fastId : fast.id = UScalar.cast .U32 relocated.blocks.len
  fastShape : ∃ values, fast.params.val = [] ∧ fast.instrs.val = [.BoxI64 boxed result] ∧
    values.val = [boxed] ∧ fast.term = .Return values
  slow : ssa.SsaBlock
  slowId : slow.id.val = (relocated.blocks.val.length + 1) % 2 ^ 32
  slowShape : slow.params.val = [] ∧ slow.instrs.val = [] ∧ slow.term = .Jump oldEntry args
  finished : after.blocks.val =
    (relocated.blocks.val ++ [fast, slow]).set 0
      { entry with term := .Branch condition slow.id (alloc.vec.Vec.new _) fast.id (alloc.vec.Vec.new _) }

/-- The actual entry still contains the launch, zero test and selected
fallback after both continuations have been installed. -/
theorem Wrapper.entry_row {specId : ssa.FuncId} {before after : ssa.SsaFunction}
    (out : Wrapper specId before after) (indexFits : before.blocks.val.length ≤ U32.max) :
    after.blocks.val[0]? = some ⟨0#u32, out.args, out.entryCode,
      .Branch out.condition out.slow.id (alloc.vec.Vec.new _) out.fast.id (alloc.vec.Vec.new _)⟩ := by
  have shape := (prepend_entry_layout indexFits out.prepend).2.1
  have same := Option.some.inj (out.entryAt.symm.trans shape)
  have inside : 0 < (out.relocated.blocks.val ++ [out.fast, out.slow]).length := by simp
  rw [out.finished, List.getElem?_set_self inside]
  rw [same]

/-- The two actual appended rows and the moved entry survive the final
entry update. The lookup indices are stated before truncation to U32. -/
theorem Wrapper.appended_rows {specId : ssa.FuncId} {before after : ssa.SsaFunction}
    (out : Wrapper specId before after) :
    after.blocks.val[out.relocated.blocks.val.length]? = some out.fast ∧
    after.blocks.val[out.relocated.blocks.val.length + 1]? = some out.slow := by
  have original : 0 < out.relocated.blocks.val.length := (List.getElem?_eq_some_iff.mp out.entryAt).1
  constructor
  · rw [out.finished, List.getElem?_set_ne (by omega), List.getElem?_append_right (by omega)]
    simp
  · rw [out.finished, List.getElem?_set_ne (by omega), List.getElem?_append_right (by omega)]
    simp

/-- Evidence extracted from a successful production specialization. The
worker seed comes from the appended clone and checked allocations, and the
wrapper below is the row installed in the returned program. -/
structure Production (p q : ssa.SsaProgram) (wi si : Usize) where
  original : ssa.SsaFunction
  originalAt : p.functions.val[wi.val]? = some original
  accepted : opt.specret.candidate p wi = ok true
  workerIndex : si = p.functions.len
  resultTypes : alloc.vec.Vec ssa.ValType
  resultTypesShape : resultTypes.val = [.I64, .I64]
  cloned : Functions
  cloneShape : cloned.val = p.functions.val ++
    [{ original with id := UScalar.cast .U32 si, conv := .UnboxedWorker, ret_types := resultTypes }]
  cfg : opt.cfg.Cfg
  orderFrom : opt.cfg.build
    { original with id := UScalar.cast .U32 si, conv := .UnboxedWorker, ret_types := resultTypes } = ok cfg
  zero : ssa.ValId
  one : ssa.ValId
  seed : ssa.SsaProgram
  seedFacts : opt.facts.Facts
  seedFunction : ssa.SsaFunction
  seedAt : seed.functions.val[si.val]? = some seedFunction
  sentinel : ssa.BlockId
  sentinelIndex : Nat
  sentinelRow : ∃ ids, ids.val = [zero, zero] ∧
    seedFunction.blocks.val[sentinelIndex]? = some ⟨sentinel, alloc.vec.Vec.new _, alloc.vec.Vec.new _, .Return ids⟩
  rewritten : ssa.SsaProgram
  rewrittenFacts : opt.facts.Facts
  rewrite : ∃ shadows, Rewritten original si cfg.rpo zero one sentinel seed seedFacts cfg.rpo.len rewritten rewrittenFacts shadows
  beforeCleanup : ssa.SsaFunction
  cleaned : ssa.SsaFunction
  rewrittenAt : rewritten.functions.val[si.val]? = some beforeCleanup
  cleanup : ValidatedSteps.CleansTo beforeCleanup cleaned
  originalEntry : ssa.SsaBlock
  originalEntryAt : original.blocks.val[0]? = some originalEntry
  parameterStart : Functions
  parameterStartFacts : opt.facts.Facts
  parameterEnd : Functions
  parameterEndFacts : opt.facts.Facts
  wrapperBefore : ssa.SsaFunction
  wrapperAfter : ssa.SsaFunction
  wrapperAt : q.functions.val[wi.val]? = some wrapperAfter
  workerAt : q.functions.val[si.val]? = some cleaned
  wrapper : Wrapper (UScalar.cast .U32 si) wrapperBefore wrapperAfter
  parameterCopies : ParameterCopies wi original.val_types originalEntry.params parameterStart parameterStartFacts
    originalEntry.params.len parameterEnd parameterEndFacts wrapper.args

private theorem ParameterCopies.other_row {wi : Usize} {types : alloc.vec.Vec ssa.ValType} {params : Values}
    {start finish : Functions} {initial final : opt.facts.Facts} {i : Usize} {args : Values}
    (run : ParameterCopies wi types params start initial i finish final args)
    {j : Nat} (different : j ≠ wi.val) : finish.val[j]? = start.val[j]? := by
  induction run with
  | initial => rfl
  | next _ _ _ _ _ _ set _ _ ih => rw [set, alloc.vec.Vec.set_val_eq, List.getElem?_set_ne (Ne.symm different), ih]

private theorem allocation_other {before : Functions} {wi : Usize} {f updated : ssa.SsaFunction}
    {put : ssa.SsaFunction → Functions} {j : Nat}
    (opened : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice ssa.SsaFunction)
      before wi = ok (f, put)) (different : j ≠ wi.val) :
    (put updated).val[j]? = before.val[j]? := by
  obtain ⟨_, rfl⟩ := open_row opened
  rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_ne (Ne.symm different)]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
/-- The real successful `spec_return` provides the concrete two-function
layout, not a reconstructed Lean optimization. -/
theorem production {p q : ssa.SsaProgram} {wi si : Usize} {facts updated : opt.facts.Facts}
    {st st' : opt.OptStats} (run : opt.specret.spec_return p facts wi st = ok (some si, q, updated, st')) : Nonempty (Production p q wi si) := by
  simp only [opt.specret.spec_return, clone_function, bind_ok] at run
  obtain ⟨candidate, accepted, run⟩ := (bind_eq_ok _ _ _).mp run
  cases candidate
  case false => simp at run
  case true =>
    simp only [ite_true] at run
    obtain ⟨original, sourceRead, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, idCast, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨resultTypes, resultPair, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨cloned, clonePush, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨clonedFn, cloneRead, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨cfg, cfgRun, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨_, _⟩, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨zero, _, _⟩, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨_, _⟩, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨one, _, seedFacts⟩, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨_, _⟩, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨_, _⟩, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨_, _⟩, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨body, putSeed⟩, seedOpened, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨sentinel, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨sentinelIds, sentinelPair, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨seedBlocks, sentinelPush, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨rewritten, fx3, oldWorker⟩, rewrittenRun, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨beforeCleanup, putWorker⟩, workerOpened, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨cleaned, cleanStats⟩, cleanRun, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨parameterFacts, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨originalEntry, entryRead, run⟩ := (bind_eq_ok _ _ _).mp run
    rw [clone_vals, bind_ok] at run
    obtain ⟨⟨parameterEnd, paramEndFacts, args⟩, paramsRun, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨_, _⟩, firstWrapper, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨result, _, _⟩, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨_, _⟩, secondWrapper, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨status, _, _⟩, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨_, _⟩, thirdWrapper, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨wrapperZero, _, _⟩, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨_, _⟩, fourthWrapper, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨condition, _, _⟩, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨_, _⟩, fifthWrapper, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨boxed, _, _⟩, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨wrapperBefore, putWrapper⟩, wrapperOpened, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨resultIds, idPair, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, idCastAgain, run⟩ := (bind_eq_ok _ _ _).mp run
    rw [clone_vals, bind_ok] at run
    obtain ⟨_, launch, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, initZero, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨entryCode, compare, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨oldEntry, relocated⟩, prependRun, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨fastId, fastCast, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨fastInstrs, fastCode, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨fastRet, fastValue, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨withFast, fastPush, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨slowId, slowCast, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨withSlow, slowPush, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨entry, putEntry⟩, entryOpened, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    -- The tuple returned by the last bind installs the wrapper at the old function index.
    have returned := Result.ok_injective run
    have indexEq : si = p.functions.len := (Option.some.inj (congrArg Prod.fst returned)).symm
    subst si
    have sourceAt := read_row sourceRead
    have different : p.functions.len.val ≠ wi.val := by
      have length := (List.getElem?_eq_some_iff.mp sourceAt).1
      simpa using (Nat.ne_of_gt length)
    have cloneEq := push_ok _ _ _ clonePush
    have idEq := Result.ok_injective (by simpa only [lift] using idCast)
    have idAgainEq := Result.ok_injective (by simpa only [lift] using idCastAgain)
    have cloneAt := read_row cloneRead
    have cloneRow : clonedFn =
        { original with id := UScalar.cast .U32 p.functions.len, conv := .UnboxedWorker, ret_types := resultTypes } := by
      rw [cloneEq] at cloneAt
      simp only [alloc.vec.Vec.len_val, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
        List.getElem?_cons_zero, Option.some.injEq] at cloneAt
      simpa only [idEq] using cloneAt.symm
    have ordered := rewrite_in_order rewrittenRun
    obtain ⟨oldWorkerEq, rewrittenOrder⟩ := ordered
    subst oldWorker
    let fast : ssa.SsaBlock := ⟨fastId, alloc.vec.Vec.new _, fastInstrs, .Return fastRet⟩
    let slow : ssa.SsaBlock := ⟨slowId, alloc.vec.Vec.new _, alloc.vec.Vec.new _, .Jump oldEntry args⟩
    let entry' := { entry with term := .Branch condition slowId (alloc.vec.Vec.new _) fastId (alloc.vec.Vec.new _) }
    let wrapperAfter := { relocated with blocks := putEntry entry' }
    have targetEq : q = { rewritten with functions := putWrapper wrapperAfter } :=
      (congrArg (fun triple : Option Usize × ssa.SsaProgram × opt.facts.Facts × opt.OptStats => triple.2.1) returned).symm
    have fastApp : withFast.val = relocated.blocks.val ++ [fast] := push_ok _ _ _ fastPush
    have slowApp : withSlow.val = relocated.blocks.val ++ [fast, slow] := by
      simp only [push_ok _ _ _ slowPush, fastApp, List.append_assoc]
      rfl
    have oldHead : relocated.blocks.val[0]? = some entry := by
      have atEntry := (open_row entryOpened).1
      change withSlow.val[0]? = some entry at atEntry
      rw [slowApp] at atEntry
      have before : 0 < relocated.blocks.val.length := by
        unfold opt.rewrite.prepend_entry at prependRun
        simp only [lift, bind_ok] at prependRun
        obtain ⟨_, _, prependRun⟩ := (bind_eq_ok _ _ _).mp prependRun
        obtain ⟨_, _, prependRun⟩ := (bind_eq_ok _ _ _).mp prependRun
        obtain ⟨⟨_, _⟩, read, prependRun⟩ := (bind_eq_ok _ _ _).mp prependRun
        obtain ⟨_, push, prependRun⟩ := (bind_eq_ok _ _ _).mp prependRun
        cases Result.ok_injective prependRun
        simp [push_ok _ _ _ push]
      simpa only [List.getElem?_append_left before] using atEntry
    let wrapper : Wrapper (UScalar.cast .U32 p.functions.len) wrapperBefore wrapperAfter := {
      args := args
      result := result
      status := status
      zero := wrapperZero
      condition := condition
      boxed := boxed
      resultIds := resultIds
      argsShape := pair_values idPair
      entryCode := entryCode
      entryShape := by rw [push_ok _ _ _ compare, push_ok _ _ _ initZero, push_ok _ _ _ launch, ← idAgainEq]; rfl
      relocated := relocated
      oldEntry := oldEntry
      prepend := prependRun
      entry := entry
      entryAt := oldHead
      fast := fast
      fastId := (Result.ok_injective (by simpa only [lift] using fastCast)).symm
      fastShape := ⟨fastRet, rfl, singleton_values fastCode, singleton_values fastValue, rfl⟩
      slow := slow
      slowId := by
        have eq := (Result.ok_injective (by simpa only [lift] using slowCast)).symm
        simp [slow, eq, fastApp, UScalar.cast_val_eq]
      slowShape := ⟨rfl, rfl, rfl⟩
      finished := by
        obtain ⟨_, put⟩ := open_row entryOpened
        simp only [wrapperAfter, put, alloc.vec.Vec.set_val_eq, slowApp]
        rfl
    }
    refine ⟨{
      original := original
      originalAt := sourceAt
      accepted := accepted
      workerIndex := rfl
      resultTypes := resultTypes
      resultTypesShape := pair_values resultPair
      cloned := cloned
      cloneShape := by simpa only [idEq] using cloneEq
      cfg := cfg
      orderFrom := cloneRow ▸ cfgRun
      zero := zero
      one := one
      seed := { p with functions := putSeed { body with blocks := seedBlocks } }
      seedFacts := seedFacts
      seedFunction := { body with blocks := seedBlocks }
      seedAt := written_row seedOpened
      sentinel := sentinel
      sentinelIndex := body.blocks.val.length
      sentinelRow := ⟨sentinelIds, pair_values sentinelPair, ?_⟩
      rewritten := rewritten
      rewrittenFacts := fx3
      rewrite := rewrittenOrder
      beforeCleanup := beforeCleanup
      cleaned := cleaned
      rewrittenAt := (open_row workerOpened).1
      cleanup := ⟨_, _, cleanRun⟩
      originalEntry := originalEntry
      originalEntryAt := read_row entryRead
      parameterStart := putWorker cleaned
      parameterStartFacts := parameterFacts
      parameterEnd := parameterEnd
      parameterEndFacts := paramEndFacts
      wrapperBefore := wrapperBefore
      wrapperAfter := wrapperAfter
      wrapperAt := by rw [targetEq]; exact written_row wrapperOpened
      workerAt := ?_
      wrapper := wrapper
      parameterCopies := copy_parameters paramsRun
    }⟩
    · change seedBlocks.val[body.blocks.val.length]? = _
      rw [push_ok _ _ _ sentinelPush, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
      rfl
    · rw [targetEq]
      rw [allocation_other wrapperOpened different, allocation_other fifthWrapper different,
        allocation_other fourthWrapper different, allocation_other thirdWrapper different,
        allocation_other secondWrapper different, allocation_other firstWrapper different,
        (copy_parameters paramsRun).other_row different]
      exact written_row workerOpened

end BeamcProofs.Opt.Extracted.Specret
