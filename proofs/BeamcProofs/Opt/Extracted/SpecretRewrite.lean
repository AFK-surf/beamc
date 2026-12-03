import BeamcProofs.Opt.Extracted.SpecretLayout
import BeamcProofs.Spec.FullPrim

namespace BeamcProofs.Opt.Extracted.Specret

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok push_ok)
open BeamcProofs.Spec (I64Op)
open MergeBlocks (clone_instr clone_term clone_vals)

/-- The extracted instruction constructors for the three speculative
arithmetic operations and their optional overflow edges. -/
def arithmeticInstr (op : I64Op) (dst lhs rhs : ssa.ValId) (overflow : Option ssa.BlockId) : ssa.SsaInstr :=
  match op with
  | .add => .Add dst lhs rhs overflow
  | .sub => .Sub dst lhs rhs overflow
  | .mul => .Mul dst lhs rhs overflow

set_option maxHeartbeats 800000 in
/-- With both shadows present, the production scan emits a checked raw
operation targeting the sentinel, boxes its value, and records the shadow. -/
theorem arithmetic_row {si k next : Usize} {worker me : ssa.FuncId} {sentinel : ssa.BlockId}
    {old emitted emitted' : Instructions} {fs fs' : Functions} {fx fx' : opt.facts.Facts}
    {sh sh' : Values} {f : ssa.SsaFunction} {op : I64Op} {dst lhs rhs left right : ssa.ValId}
    (bound : k < old.len)
    (read : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SsaInstr) old k =
      ok (arithmeticInstr op dst lhs rhs none))
    (functionRead : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SsaFunction) fs si = ok f)
    (arithmetic : opt.specret.is_term_arith f (arithmeticInstr op dst lhs rhs none) = ok true)
    (leftRead : opt.specret.shadow_of sh.deref lhs = ok left)
    (rightRead : opt.specret.shadow_of sh.deref rhs = ok right)
    (leftPresent : left ≠ opt.specret.NONE) (rightPresent : right ≠ opt.specret.NONE)
    (run : opt.specret.rewrite_chain_loop0_loop0.body si worker sentinel me old fs fx sh emitted k none =
      ok (.cont (fs', fx', sh', emitted', next, none))) :
    ∃ raw, emitted'.val = emitted.val ++ [arithmeticInstr op raw left right (some sentinel), .BoxI64 dst raw] ∧
      opt.specret.set_shadow sh dst raw = ok sh' := by
  have leftDifferent : (left != opt.specret.NONE) = true := by simpa using leftPresent
  have rightDifferent : (right != opt.specret.NONE) = true := by simpa using rightPresent
  have plusTag : 0#u8 < 3#u8 := by decide
  have minusTag : 1#u8 < 3#u8 := by decide
  have timesTag : 2#u8 < 3#u8 := by decide
  have minusNotPlus : 1#u8 ≠ 0#u8 := by decide
  have timesNotPlus : 2#u8 ≠ 0#u8 := by decide
  have timesNotMinus : 2#u8 ≠ 1#u8 := by decide
  cases op <;> (
    simp only [arithmeticInstr] at read arithmetic ⊢
    simp only [opt.specret.rewrite_chain_loop0_loop0.body, bound, ite_true, core.option.Option.is_none,
      read, clone_instr, bind_ok, functionRead, arithmetic, leftRead, rightRead, leftDifferent, rightDifferent,
      plusTag, minusTag, timesTag, minusNotPlus, timesNotPlus, timesNotMinus, ite_false] at run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨_, _, _, _, _⟩, body, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, body⟩ := (bind_eq_ok _ _ _).mp body
    obtain ⟨_, _, body⟩ := (bind_eq_ok _ _ _).mp body
    obtain ⟨⟨_, _⟩, _, body⟩ := (bind_eq_ok _ _ _).mp body
    obtain ⟨⟨raw, _, _⟩, _, body⟩ := (bind_eq_ok _ _ _).mp body
    obtain ⟨_, checked, body⟩ := (bind_eq_ok _ _ _).mp body
    obtain ⟨_, boxed, body⟩ := (bind_eq_ok _ _ _).mp body
    obtain ⟨_, shadows, body⟩ := (bind_eq_ok _ _ _).mp body
    cases Result.ok_injective body
    cases Result.ok_injective run
    exact ⟨raw, by simp only [push_ok _ _ _ boxed, push_ok _ _ _ checked, List.append_assoc]; rfl, shadows⟩)

/-- The matching production self call is replaced by the two-result
worker call with the same arguments. Its split record retains the old
single destination for boxing on the success continuation. -/
theorem recursive_row {si k next : Usize} {worker me : ssa.FuncId} {sentinel : ssa.BlockId}
    {old emitted emitted' : Instructions} {fs fs' : Functions} {fx fx' : opt.facts.Facts}
    {sh sh' : Values} {args dsts : Values} {boxed raw status : ssa.ValId}
    (bound : k < old.len)
    (read : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SsaInstr) old k =
      ok (.CallDirect dsts worker args none))
    (single : dsts.len = 1#usize)
    (run : opt.specret.rewrite_chain_loop0_loop0.body si worker sentinel me old fs fx sh emitted k none =
      ok (.cont (fs', fx', sh', emitted', next, some (boxed, raw, status)))) :
    dsts.val = [boxed] ∧ sh' = sh ∧ ∃ results : Values, results.val = [raw, status] ∧
      emitted'.val = emitted.val ++ [.CallDirect results me args none] := by
  simp only [opt.specret.rewrite_chain_loop0_loop0.body, bound, ite_true, core.option.Option.is_none,
    read, clone_instr, bind_ok, ssa.FuncId.Insts.CoreCmpPartialEqFuncId.eq, decide_true,
    single, clone_vals] at run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨_, _⟩, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨_, _, _⟩, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨_, _⟩, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨_, _, _⟩, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨ids, paired, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, push, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨actual, destination, run⟩ := (bind_eq_ok _ _ _).mp run
  cases Result.ok_injective run
  have length : dsts.val.length = 1 := congrArg UScalar.val single
  obtain ⟨id, oneDest⟩ := List.length_eq_one_iff.mp length
  have actualAt := read_row destination
  rw [oneDest] at actualAt
  have value : id = boxed := by simpa using actualAt
  exact ⟨oneDest.trans (congrArg List.singleton value), rfl, ids, pair_values paired, push_ok _ _ _ push⟩

/-- The rewritten return either uses the recorded raw shadow or appends
an unbox whose failure transfers to the production zero sentinel. -/
inductive Returned (before : Instructions) (shadows : Values) (sentinel : ssa.BlockId)
    (boxed raw : ssa.ValId) : Instructions → Prop where
  | shadow : opt.specret.shadow_of shadows.deref boxed = ok raw → raw ≠ opt.specret.NONE →
      Returned before shadows sentinel boxed raw before
  | unbox {emitted : Instructions} : opt.specret.shadow_of shadows.deref boxed = ok opt.specret.NONE →
      emitted.val = before.val ++ [.UnboxI64 raw boxed sentinel] →
      Returned before shadows sentinel boxed raw emitted

set_option maxHeartbeats 2500000 in
/-- Once the instruction scan reaches a return, the actual chain step
writes the `(raw, 1)` row. The unbox fallback uses the same sentinel as
checked arithmetic and failed recursive calls. -/
theorem return_row {si cur capacity : Usize} {worker me : ssa.FuncId} {sentinel : ssa.BlockId}
    {zero one : ssa.ValId} {fs scanned final : Functions} {fx scannedFacts endFacts : opt.facts.Facts}
    {sh shadows finalShadows : Values} {f : ssa.SsaFunction} {old : ssa.SsaBlock}
    {putFn : ssa.SsaFunction → Functions} {putOld : ssa.SsaBlock → Blocks}
    {emitted : Instructions} {cursor : Usize} {scannedFn : ssa.SsaFunction}
    {terminal : ssa.SsaBlock} {returns : Values}
    (opened : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice ssa.SsaFunction) fs si = ok (f, putFn))
    (block : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice ssa.SsaBlock) f.blocks cur = ok (old, putOld))
    (room : old.instrs.len + 4#usize = ok capacity)
    (scan : opt.specret.rewrite_chain_loop0_loop0
      (putFn { f with blocks := putOld { old with instrs := alloc.vec.Vec.new _ } }) fx si worker sentinel sh me
      old.instrs (alloc.vec.Vec.with_capacity _ capacity) 0#usize none = ok (scanned, scannedFacts, shadows, emitted, cursor, none))
    (fn : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SsaFunction) scanned si = ok scannedFn)
    (ending : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SsaBlock) scannedFn.blocks cur = ok terminal)
    (returnsOne : terminal.term = .Return returns)
    (run : opt.specret.rewrite_chain_loop0.body si worker sentinel zero one me fs fx sh cur true =
      ok (.cont (final, endFacts, finalShadows, cur, false))) :
    ∃ finalFn finalBlock boxed raw ids,
      final.val[si.val]? = some finalFn ∧ finalFn.blocks.val[cur.val]? = some finalBlock ∧
      returns.val[0]? = some boxed ∧ ids.val = [raw, one] ∧ finalBlock.term = .Return ids ∧
      Returned emitted shadows sentinel boxed raw finalBlock.instrs := by
  simp only [opt.specret.rewrite_chain_loop0.body, ite_true, opened, bind_ok] at run
  change Std.bind (alloc.vec.Vec.index_mut _ f.blocks cur) _ = _ at run
  rw [block, bind_ok] at run
  change Std.bind (old.instrs.len + 4#usize) _ = _ at run
  rw [room, bind_ok] at run
  change Std.bind (opt.specret.rewrite_chain_loop0_loop0
    (putFn { f with blocks := putOld { old with instrs := alloc.vec.Vec.new _ } }) fx si worker sentinel sh me
    old.instrs (alloc.vec.Vec.with_capacity _ capacity) 0#usize none) _ = _ at run
  rw [scan, bind_ok] at run
  change Std.bind (alloc.vec.Vec.index _ scanned si) _ = _ at run
  rw [fn, bind_ok] at run
  change Std.bind (alloc.vec.Vec.index _ scannedFn.blocks cur) _ = _ at run
  rw [ending, bind_ok] at run
  change Std.bind (ssa.SsaTerm.Insts.CoreCloneClone.clone terminal.term) _ = _ at run
  rw [returnsOne, clone_term, bind_ok] at run
  obtain ⟨⟨_, _, _⟩, installed, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨boxed, original, installed⟩ := (bind_eq_ok _ _ _).mp installed
  obtain ⟨shadow, rawAt, installed⟩ := (bind_eq_ok _ _ _).mp installed
  obtain ⟨⟨_, _, emitted', raw⟩, choose, installed⟩ := (bind_eq_ok _ _ _).mp installed
  have emission : Returned emitted shadows sentinel boxed raw emitted' := by
    split at choose
    · rename_i present
      cases Result.ok_injective choose
      exact .shadow rawAt (by simpa using present)
    · rename_i absent
      obtain ⟨_, _, choose⟩ := (bind_eq_ok _ _ _).mp choose
      obtain ⟨_, _, choose⟩ := (bind_eq_ok _ _ _).mp choose
      obtain ⟨_, _, choose⟩ := (bind_eq_ok _ _ _).mp choose
      obtain ⟨⟨_, _⟩, _, choose⟩ := (bind_eq_ok _ _ _).mp choose
      obtain ⟨_, _, choose⟩ := (bind_eq_ok _ _ _).mp choose
      obtain ⟨⟨_, _, _⟩, _, choose⟩ := (bind_eq_ok _ _ _).mp choose
      obtain ⟨_, unbox, choose⟩ := (bind_eq_ok _ _ _).mp choose
      cases Result.ok_injective choose
      have same : shadow = opt.specret.NONE := UScalar.eq_of_val_eq (by simpa using absent)
      exact .unbox (same ▸ rawAt) (push_ok _ _ _ unbox)
  obtain ⟨ids, paired, installed⟩ := (bind_eq_ok _ _ _).mp installed
  obtain ⟨⟨fnBefore, putTermFn⟩, openedTermFn, installed⟩ := (bind_eq_ok _ _ _).mp installed
  obtain ⟨⟨termBefore, putTermBlock⟩, openedTermBlock, installed⟩ := (bind_eq_ok _ _ _).mp installed
  cases Result.ok_injective installed
  obtain ⟨⟨afterTerm, putCodeFn⟩, openedCodeFn, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨beforeCode, putCodeBlock⟩, openedCodeBlock, run⟩ := (bind_eq_ok _ _ _).mp run
  cases Result.ok_injective run
  have a := (open_row openedCodeFn).1
  have b := written_row (new := { fnBefore with blocks := putTermBlock { termBefore with term := .Return ids } }) openedTermFn
  have fnEq := Option.some.inj (a.symm.trans b)
  have blockRead := (open_row openedCodeBlock).1
  rw [fnEq] at blockRead
  have blockEq := Option.some.inj (blockRead.symm.trans
    (written_row (new := { termBefore with term := .Return ids }) openedTermBlock))
  refine ⟨_, _, boxed, raw, ids, written_row openedCodeFn, written_row openedCodeBlock, ?_, ?_, ?_, emission⟩
  · change returns.val[(0#usize).val]? = _
    exact read_row original
  · exact pair_values paired
  · simp [blockEq]

/-- Splitting after a self call copies the remaining instructions in their
original order, including the first row after that call. -/
theorem copy_suffix {old initial result : Instructions} {start : Usize}
    (within : start.val ≤ old.val.length)
    (run : opt.specret.rewrite_chain_loop0_loop1 old start initial = ok result) :
    result.val = initial.val ++ old.val.drop start.val := by
  unfold opt.specret.rewrite_chain_loop0_loop1 at run
  refine loop_partial _ (fun (i, copied) => i.val ≤ old.val.length ∧
    copied.val ++ old.val.drop i.val = initial.val ++ old.val.drop start.val)
    (fun copied => copied.val = initial.val ++ old.val.drop start.val) ?_ _ ⟨within, rfl⟩ _ run
  rintro ⟨i, copied⟩ ⟨inside, rows⟩
  constructor
  · intro result stop
    simp only [opt.specret.rewrite_chain_loop0_loop1.body] at stop
    split at stop
    · simp [bind_eq_ok] at stop
    · rename_i past
      cases Result.ok_injective stop
      have finished : i.val = old.val.length := by
        have notInside : ¬ i.val < old.val.length := past
        omega
      simpa [finished] using rows
  · rintro ⟨j, more⟩ advance
    simp only [opt.specret.rewrite_chain_loop0_loop1.body] at advance
    split at advance
    · obtain ⟨instr, read, advance⟩ := (bind_eq_ok _ _ _).mp advance
      rw [clone_instr, bind_ok] at advance
      obtain ⟨_, pushed, advance⟩ := (bind_eq_ok _ _ _).mp advance
      obtain ⟨_, added, advance⟩ := (bind_eq_ok _ _ _).mp advance
      cases Result.ok_injective advance
      obtain ⟨bound, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ read
      have inc := BeamcProofs.Ssa.add1_ok _ _ added
      refine ⟨by omega, ?_⟩
      rw [push_ok _ _ _ pushed, List.append_assoc, inc, List.singleton_append]
      rwa [← List.drop_eq_getElem_cons bound]
    · cases Result.ok_injective advance

/-- The actual recursive split emits the zero comparison, jumps to the
sentinel or the new continuation, and starts that continuation by boxing
the raw recursive result into the original destination. -/
structure RecursiveSplit (final : Functions) (si cur next : Usize)
    (old : ssa.SsaBlock) (cursor : Usize) (emitted : Instructions)
    (boxed raw status zero : ssa.ValId) (sentinel : ssa.BlockId) where
  fn : ssa.SsaFunction
  fnAt : final.val[si.val]? = some fn
  head : ssa.SsaBlock
  headAt : fn.blocks.val[cur.val]? = some head
  condition : ssa.ValId
  statusTest : head.instrs.val = emitted.val ++ [.CmpEq condition status zero]
  continuation : ssa.SsaBlock
  appendedAt : fn.blocks.val[fn.blocks.val.length - 1]? = some continuation
  nextCursor : next = UScalar.cast .Usize continuation.id
  branch : head.term = .Branch condition sentinel (alloc.vec.Vec.new _) continuation.id (alloc.vec.Vec.new _)
  rest : continuation.instrs.val = .BoxI64 boxed raw :: old.instrs.val.drop cursor.val
  term : ssa.SsaTerm
  continuationTerm : continuation.term = term

set_option maxHeartbeats 2500000 in
/-- The split shape is taken from a successful step of production
`rewrite_chain`, using the split record emitted by its real instruction loop. -/
theorem recursive_split {si cur next capacity : Usize} {worker me : ssa.FuncId} {sentinel : ssa.BlockId}
    {zero one : ssa.ValId} {fs scanned final : Functions} {fx scannedFacts endFacts : opt.facts.Facts}
    {sh shadows finalShadows : Values} {f : ssa.SsaFunction} {old : ssa.SsaBlock}
    {putFn : ssa.SsaFunction → Functions} {putOld : ssa.SsaBlock → Blocks}
    {emitted : Instructions} {cursor : Usize} {boxed raw status : ssa.ValId}
    (opened : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice ssa.SsaFunction) fs si = ok (f, putFn))
    (block : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice ssa.SsaBlock) f.blocks cur = ok (old, putOld))
    (room : old.instrs.len + 4#usize = ok capacity)
    (scan : opt.specret.rewrite_chain_loop0_loop0
      (putFn { f with blocks := putOld { old with instrs := alloc.vec.Vec.new _ } }) fx si worker sentinel sh me
      old.instrs (alloc.vec.Vec.with_capacity _ capacity) 0#usize none =
        ok (scanned, scannedFacts, shadows, emitted, cursor, some (boxed, raw, status)))
    (inside : cursor.val ≤ old.instrs.val.length)
    (run : opt.specret.rewrite_chain_loop0.body si worker sentinel zero one me fs fx sh cur true =
      ok (.cont (final, endFacts, finalShadows, next, true))) :
    Nonempty (RecursiveSplit final si cur next old cursor emitted boxed raw status zero sentinel) := by
  simp only [opt.specret.rewrite_chain_loop0.body, ite_true, opened, bind_ok] at run
  change Std.bind (alloc.vec.Vec.index_mut _ f.blocks cur) _ = _ at run
  rw [block, bind_ok] at run
  change Std.bind (old.instrs.len + 4#usize) _ = _ at run
  rw [room, bind_ok] at run
  change Std.bind (opt.specret.rewrite_chain_loop0_loop0
    (putFn { f with blocks := putOld { old with instrs := alloc.vec.Vec.new _ } }) fx si worker sentinel sh me
    old.instrs (alloc.vec.Vec.with_capacity _ capacity) 0#usize none) _ = _ at run
  rw [scan, bind_ok] at run
  obtain ⟨⟨_, _⟩, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨cond, _, _⟩, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨headCode, test, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨workerFn, putWorker⟩, work, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨contId, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, boxedFirst, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨rest, copied, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨headBefore, putTerm⟩, openedHead, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨headWithTerm, putHead⟩, openedCode, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨withContinuation, appended, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨next', cast, run⟩ := (bind_eq_ok _ _ _).mp run
  cases Result.ok_injective run
  let branch := ssa.SsaTerm.Branch cond sentinel (alloc.vec.Vec.new _) contId (alloc.vec.Vec.new _)
  let headFinal := { headWithTerm with instrs := headCode }
  let continuation : ssa.SsaBlock := ⟨contId, alloc.vec.Vec.new _, rest, headBefore.term⟩
  have headTerm : headWithTerm = { headBefore with term := branch } :=
    Option.some.inj ((open_row openedCode).1.symm.trans (written_row openedHead))
  have appendedEq : withContinuation.val = (putHead headFinal).val ++ [continuation] := push_ok _ _ _ appended
  have headSome := written_row (new := headFinal) openedCode
  have headWithin := (List.getElem?_eq_some_iff.mp headSome).1
  refine ⟨{
    fn := { workerFn with blocks := withContinuation }
    fnAt := written_row work
    head := headFinal
    headAt := by rw [appendedEq, List.getElem?_append_left headWithin]; exact headSome
    condition := cond
    statusTest := push_ok _ _ _ test
    continuation := continuation
    appendedAt := by simp [appendedEq]
    nextCursor := (Result.ok_injective (by simpa only [lift] using cast)).symm
    branch := congrArg ssa.SsaBlock.term headTerm
    rest := by rw [copy_suffix inside copied, push_ok _ _ _ boxedFirst]; rfl
    term := headBefore.term
    continuationTerm := rfl
  }⟩

end BeamcProofs.Opt.Extracted.Specret
