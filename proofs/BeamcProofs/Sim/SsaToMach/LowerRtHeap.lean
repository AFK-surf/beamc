import BeamcProofs.Sim.SsaToMach.LowerRtPreemption

namespace BeamcProofs.Sim.SsaToMach.LowerRtPlacement

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt BeamcCore.LowerRt
open BeamcProofs.Spec
open BeamcProofs.Ssa (add1_ok bind_eq_ok ppEdge ppReds vidx_ok)
open BeamcProofs.Opt.Escape (vidx_mut_ok)
open BeamcProofs.Opt.Extracted (loop_partial)
open BeamcProofs.Opt.Extracted.MergeBlocks (clone_function clone_instr)
open CycleReductions (checked_reduction_certificate functionRankBound)

/-- Production heap rebuilding computes the constant table and match-context
webs before invoking its extracted block writeback. Both analyses are the
existing Opt extractions of the same Rust functions. -/
noncomputable def rebuildHeapChecks (f : ssa.SsaFunction) :
    Aeneas.Std.Result (core.result.Result ssa.SsaFunction CompileError) := do
  let consts ← BeamcCore.Opt.lower_rt.const_table f
  let webs ← BeamcCore.Opt.lower_rt.bs_webs f
  lower_rt.rebuild_heap_checks_w f consts.deref webs

/-- The real post-placement heap verifier. The match-context analysis
reuses the extracted implementation shared by the cached production call. -/
noncomputable def verifyHeapChecks (f : ssa.SsaFunction) :
    Aeneas.Std.Result (core.result.Result Unit CompileError) := do
  let webs ← BeamcCore.Opt.lower_rt.bs_webs f
  lower_rt.verify_heap_checks_w f webs

/-- The production driver supplies the liveness it has just computed. -/
theorem verify_heap_checks_cached {f : ssa.SsaFunction} {lv : BeamcCore.Opt.lower_rt.Liveness}
    (live : BeamcCore.Opt.lower_rt.compute_liveness f = ok lv) :
    (do
      let webs ← BeamcCore.Opt.lower_rt.bs_webs_impl f (some lv)
      lower_rt.verify_heap_checks_w f webs) = verifyHeapChecks f := by
  unfold verifyHeapChecks BeamcCore.Opt.lower_rt.bs_webs BeamcCore.Opt.lower_rt.bs_webs_impl
  simp only [live, bind_ok]

/-- Every allocation in a successful block scan fits the reservation live
at that instruction, including resets at heap checks and safepoints. -/
inductive HeapBudgetRun (f : ssa.SsaFunction) (consts : Slice (Option U64))
    (webs : lower_rt.BsWebs) : U64 → List ssa.SsaInstr → U64 → Prop where
  | nil (budget : U64) : HeapBudgetRun f consts webs budget [] budget
  | snoc {start budget next : U64} {rows : List ssa.SsaInstr} {instruction : ssa.SsaInstr}
      (earlier : HeapBudgetRun f consts webs start rows budget)
      (step : lower_rt.heap_budget_step f consts webs instruction budget = ok (next, true)) :
      HeapBudgetRun f consts webs start (rows ++ [instruction]) next

private theorem heap_block_budget {f : ssa.SsaFunction} {consts : Slice (Option U64)}
    {webs : lower_rt.BsWebs} {block : ssa.SsaBlock}
    (run : lower_rt.heap_block_covered f consts webs block = ok true) :
    ∃ final, HeapBudgetRun f consts webs 0#u64 block.instrs.val final := by
  unfold lower_rt.heap_block_covered lower_rt.heap_block_covered_loop at run
  let valid := fun (budget : U64) (covered : Bool) (i : Usize) =>
    i.val ≤ block.instrs.val.length ∧
      (covered = true → HeapBudgetRun f consts webs 0#u64 (block.instrs.val.take i.val) budget)
  refine loop_partial _ (fun (budget, covered, i) => valid budget covered i)
    (fun covered => covered = true → ∃ final, HeapBudgetRun f consts webs 0#u64 block.instrs.val final)
    ?_ _ ⟨Nat.zero_le _, fun _ => HeapBudgetRun.nil _⟩ _ run rfl
  rintro ⟨budget, covered, i⟩ ⟨bounded, earlier⟩
  constructor
  · intro out stopped
    simp only [lower_rt.heap_block_covered_loop.body] at stopped
    split at stopped
    · obtain ⟨_, _, rest⟩ := (bind_eq_ok _ _ _).mp stopped
      obtain ⟨⟨_, _⟩, _, rest⟩ := (bind_eq_ok _ _ _).mp rest
      obtain ⟨_, _, eq⟩ := (bind_eq_ok _ _ _).mp rest
      cases Result.ok_injective eq
    · rename_i outside
      change ¬i.val < block.instrs.val.length at outside
      intro accepted
      have finish : i.val = block.instrs.val.length := by omega
      cases Result.ok_injective stopped
      exact ⟨budget, by simpa only [finish, List.take_length] using earlier accepted⟩
  · rintro ⟨next, kept, j⟩ advanced
    simp only [lower_rt.heap_block_covered_loop.body] at advanced
    split at advanced
    · obtain ⟨instr, read, rest⟩ := (bind_eq_ok _ _ _).mp advanced
      obtain ⟨⟨amount, fits⟩, step, rest⟩ := (bind_eq_ok _ _ _).mp rest
      obtain ⟨nextIndex, inc, eq⟩ := (bind_eq_ok _ _ _).mp rest
      obtain ⟨eqBudget, eqRest⟩ := Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective eq))
      obtain ⟨eqFits, eqIndex⟩ := Prod.mk.inj eqRest
      subst next kept j
      obtain ⟨inside, rfl⟩ := vidx_ok _ _ _ read
      have succ := add1_ok _ _ inc
      refine ⟨by omega, fun success => ?_⟩
      obtain ⟨keptBefore, fitted⟩ := Bool.and_eq_true_iff.mp success
      subst fits
      simpa only [succ, List.take_succ_eq_append_getElem inside] using
        (earlier keptBefore).snoc step
    · cases Result.ok_injective advanced

private theorem heap_scan_budget {f : ssa.SsaFunction} {webs : lower_rt.BsWebs}
    {consts : alloc.vec.Vec (Option U64)}
    (run : lower_rt.verify_heap_checks_w_loop f webs consts 0#usize true = ok true) :
    ∀ block ∈ f.blocks.val, ∃ final, HeapBudgetRun f consts.deref webs 0#u64 block.instrs.val final := by
  unfold lower_rt.verify_heap_checks_w_loop at run
  let supported := fun (rows : List ssa.SsaBlock) => ∀ block ∈ rows,
    ∃ final, HeapBudgetRun f consts.deref webs 0#u64 block.instrs.val final
  refine loop_partial _
    (fun (i, covered) => i.val ≤ f.blocks.val.length ∧
      (covered = true → supported (f.blocks.val.take i.val)))
    (fun covered => covered = true → supported f.blocks.val)
    ?_ _ ⟨Nat.zero_le _, by simp [supported]⟩ _ run rfl
  rintro ⟨i, covered⟩ ⟨bounded, earlier⟩
  constructor
  · intro out stopped
    simp only [lower_rt.verify_heap_checks_w_loop.body] at stopped
    split at stopped
    · simp only [bind_eq_ok] at stopped
      obtain ⟨_, _, _, _, _, _, eq⟩ := stopped
      cases Result.ok_injective eq
    · rename_i outside
      change ¬i.val < f.blocks.val.length at outside
      intro accepted
      have finish : i.val = f.blocks.val.length := by omega
      cases Result.ok_injective stopped
      simpa only [finish, List.take_length] using earlier accepted
  · rintro ⟨j, kept⟩ advanced
    simp only [lower_rt.verify_heap_checks_w_loop.body] at advanced
    split at advanced
    · simp only [bind_eq_ok] at advanced
      obtain ⟨block, read, fits, step, nextIndex, inc, eq⟩ := advanced
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective eq))
      obtain ⟨inside, rfl⟩ := vidx_ok _ _ _ read
      have succ := add1_ok _ _ inc
      refine ⟨by omega, fun success row inRows => ?_⟩
      obtain ⟨keptBefore, fitted⟩ := Bool.and_eq_true_iff.mp success
      rw [succ, List.take_succ_eq_append_getElem inside, List.mem_append] at inRows
      rcases inRows with before | current
      · exact earlier keptBefore row before
      · obtain rfl := List.mem_singleton.mp current
        exact heap_block_budget (fitted ▸ step)
    · cases Result.ok_injective advanced

/-- Successful production verification supplies a budget trace for each block. -/
theorem verify_heap_checks_budget {f : ssa.SsaFunction}
    (verified : verifyHeapChecks f = ok (.Ok ())) :
    ∃ webs consts, BeamcCore.Opt.lower_rt.bs_webs f = ok webs ∧
      lower_rt.const_table f = ok consts ∧
      ∀ block ∈ f.blocks.val, ∃ final, HeapBudgetRun f consts.deref webs 0#u64 block.instrs.val final := by
  unfold verifyHeapChecks at verified
  obtain ⟨webs, analyzed, verified⟩ := (bind_eq_ok _ _ _).mp verified
  unfold lower_rt.verify_heap_checks_w at verified
  obtain ⟨consts, computed, verified⟩ := (bind_eq_ok _ _ _).mp verified
  obtain ⟨passed, scanned, verified⟩ := (bind_eq_ok _ _ _).mp verified
  cases passed
  · simp only [Bool.false_eq_true, ite_false, bind_eq_ok] at verified
    obtain ⟨_, _, failed⟩ := verified
    cases Result.ok_injective failed
  · exact ⟨webs, consts, analyzed, computed, heap_scan_budget scanned⟩

private abbrev HeapRows := alloc.vec.Vec ssa.SsaInstr
private abbrev keepHeap := RuntimeCheck.heap.keepInstruction

/-- The active allocation run owns a previously appended HeapCheck row. -/
private def HeapCursor (rows : HeapRows) (index : Usize) : Prop :=
  index ≠ core.num.Usize.MAX → ∃ words, rows.val[index.val]? = some (.HeapCheck words)

private theorem heap_cursor_push {rows : HeapRows} {index : Usize}
    (cursor : HeapCursor rows index) (instruction : ssa.SsaInstr) :
    index ≠ core.num.Usize.MAX → ∃ words,
      (rows.val ++ [instruction])[index.val]? = some (.HeapCheck words) := by
  intro active
  obtain ⟨words, found⟩ := cursor active
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp found).1]
  exact ⟨words, found⟩

private theorem filter_heap_set (rows : List ssa.SsaInstr) (index : Nat) (old new : U32)
    (read : rows[index]? = some (.HeapCheck old)) :
    (rows.set index (.HeapCheck new)).filter keepHeap = rows.filter keepHeap := by
  induction rows generalizing index with
  | nil => simp at read
  | cons head tail ih =>
    cases index with
    | zero =>
      have same : head = .HeapCheck old := Option.some.inj read
      subst head
      rfl
    | succ index =>
      change (head :: tail.set index (.HeapCheck new)).filter keepHeap = _
      simp only [List.filter_cons]
      rw [ih index read]

private theorem flush_heap_filter {rows out : HeapRows} {index : Usize} {total : U64}
    (cursor : HeapCursor rows index)
    (run : (if index != core.num.Usize.MAX then
      do
        let words ← lift (UScalar.cast .U32 total)
        let (_, write) ← alloc.vec.Vec.index_mut
          (core.slice.index.SliceIndexUsizeSlice ssa.SsaInstr) rows index
        ok (write (.HeapCheck words))
      else ok rows) = ok out) :
    out.val.filter keepHeap = rows.val.filter keepHeap := by
  by_cases active : index = core.num.Usize.MAX
  · simp [active] at run
    subst out
    rfl
  · simp only [bne_iff_ne, ite_eq_left active] at run
    obtain ⟨words, _, rest⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨instruction, write⟩, opened, done⟩ := (bind_eq_ok _ _ _).mp rest
    obtain ⟨_, _, rfl⟩ := vidx_mut_ok _ _ _ _ opened
    obtain ⟨old, read⟩ := cursor active
    cases Result.ok_injective done
    rw [alloc.vec.Vec.set_val_eq]
    exact filter_heap_set rows.val index.val old words read

private theorem rebuild_heap_block_loop_layout {f : ssa.SsaFunction} {consts webs}
    {old rows : HeapRows} {index : Usize} {total : U64} {fits : Bool}
    (run : lower_rt.rebuild_heap_block_loop f consts webs old (alloc.vec.Vec.new _)
      core.num.Usize.MAX 0#u64 true 0#usize = ok (rows, index, total, fits)) :
    rows.val.filter keepHeap = old.val.filter keepHeap ∧ HeapCursor rows index := by
  unfold lower_rt.rebuild_heap_block_loop at run
  refine loop_partial _
    (fun (acc, location, _, _, k) => k.val ≤ old.val.length ∧
      acc.val.filter keepHeap = (old.val.take k.val).filter keepHeap ∧ HeapCursor acc location)
    (fun (acc, location, _, _) => acc.val.filter keepHeap = old.val.filter keepHeap ∧ HeapCursor acc location)
    ?_ _ ⟨by simp, rfl, fun h => (h rfl).elim⟩ _ run
  rintro ⟨acc, location, words, fits, k⟩ ⟨bounded, copied, cursor⟩
  constructor
  · intro result finished
    simp only [lower_rt.rebuild_heap_block_loop.body] at finished
    split at finished
    · iterate 4
        obtain ⟨_, _, finished⟩ := (bind_eq_ok _ _ _).mp finished
      cases Result.ok_injective finished
    · rename_i endOfBlock
      change ¬ k.val < old.val.length at endOfBlock
      have atEnd : k.val = old.val.length := by omega
      cases Result.ok_injective finished
      exact ⟨by simpa only [atEnd, List.take_length] using copied, cursor⟩
  · intro next continued
    simp only [lower_rt.rebuild_heap_block_loop.body] at continued
    split at continued
    · obtain ⟨instruction, read, rest⟩ := (bind_eq_ok _ _ _).mp continued
      obtain ⟨inRange, found⟩ := vidx_ok _ _ _ read
      obtain ⟨test, tested, rest⟩ := (bind_eq_ok _ _ _).mp rest
      have sameTest : test = !keepHeap instruction := by
        cases instruction <;> exact (Result.ok_injective tested).symm
      subst test
      obtain ⟨⟨updated, active, newWords, newFits⟩, changed, rest⟩ := (bind_eq_ok _ _ _).mp rest
      obtain ⟨following, increment, done⟩ := (bind_eq_ok _ _ _).mp rest
      cases Result.ok_injective done
      have nextIndex := add1_ok _ _ increment
      suffices step : updated.val.filter keepHeap = (old.val.take following.val).filter keepHeap ∧
          HeapCursor updated active from ⟨by omega, step⟩
      by_cases drop : keepHeap instruction = false
      · simp only [drop, Bool.not_false, ite_true] at changed
        cases Result.ok_injective changed
        refine ⟨?_, cursor⟩
        rw [nextIndex, List.take_succ_eq_append_getElem inRange, List.filter_append, ← found]
        simp [copied, drop]
      · have keep : keepHeap instruction = true := Bool.eq_true_of_not_eq_false drop
        simp only [keep, Bool.not_true, clone_instr, bind_ok] at changed
        obtain ⟨safepoint, _, rest⟩ := (bind_eq_ok _ _ _).mp changed
        obtain ⟨⟨flushed, openIndex, openWords⟩, flush, rest⟩ := (bind_eq_ok _ _ _).mp rest
        have afterFlush : flushed.val.filter keepHeap = acc.val.filter keepHeap ∧
            HeapCursor flushed openIndex := by
          split at flush
          · obtain ⟨patched, patchedRun, result⟩ := (bind_eq_ok _ _ _).mp flush
            cases Result.ok_injective result
            exact ⟨flush_heap_filter cursor patchedRun, fun h => (h rfl).elim⟩
          · cases Result.ok_injective flush
            exact ⟨rfl, cursor⟩
        obtain ⟨allocation, _, rest⟩ := (bind_eq_ok _ _ _).mp rest
        obtain ⟨⟨prepared, reserveIndex, reserveWords, reserveFits⟩, reserve, rest⟩ :=
          (bind_eq_ok _ _ _).mp rest
        have afterReserve : prepared.val.filter keepHeap = flushed.val.filter keepHeap ∧
            HeapCursor prepared reserveIndex := by
          split at reserve
          · obtain ⟨⟨reserved, reservedAt⟩, allocated, rest⟩ := (bind_eq_ok _ _ _).mp reserve
            iterate 5
              obtain ⟨_, _, rest⟩ := (bind_eq_ok _ _ _).mp rest
            cases Result.ok_injective rest
            split at allocated
            · obtain ⟨pushed, push, done⟩ := (bind_eq_ok _ _ _).mp allocated
              cases Result.ok_injective done
              have appended := BeamcProofs.Ssa.push_ok _ _ _ push
              refine ⟨by simp [appended, List.filter_append, RuntimeCheck.keepInstruction], ?_⟩
              intro _
              refine ⟨0#u32, ?_⟩
              change (_ : List ssa.SsaInstr)[flushed.val.length]? = _
              rw [appended, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
              rfl
            · cases Result.ok_injective allocated
              exact ⟨rfl, afterFlush.2⟩
          · cases Result.ok_injective reserve
            exact ⟨rfl, afterFlush.2⟩
        obtain ⟨pushed, push, result⟩ := (bind_eq_ok _ _ _).mp rest
        cases Result.ok_injective result
        have appended := BeamcProofs.Ssa.push_ok _ _ _ push
        unfold HeapCursor
        rw [appended]
        refine ⟨?_, heap_cursor_push afterReserve.2 instruction⟩
        rw [nextIndex, List.take_succ_eq_append_getElem inRange, List.filter_append, ← found,
          List.filter_append, afterReserve.1, afterFlush.1, copied]
    · cases Result.ok_injective continued

private theorem rebuild_heap_block_layout {f : ssa.SsaFunction} {b : ssa.SsaBlock}
    {consts webs rows} (run : lower_rt.rebuild_heap_block f b consts webs = ok (.Ok rows)) :
    rows.val.filter keepHeap = b.instrs.val.filter keepHeap := by
  unfold lower_rt.rebuild_heap_block at run
  obtain ⟨_, _, rest⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨pending, index, total, fits⟩, loop, rest⟩ := (bind_eq_ok _ _ _).mp rest
  obtain ⟨written, flush, rest⟩ := (bind_eq_ok _ _ _).mp rest
  have ⟨filtered, cursor⟩ := rebuild_heap_block_loop_layout loop
  split at rest
  · cases Result.ok_injective rest
    exact (flush_heap_filter cursor flush).trans filtered
  · obtain ⟨_, _, stop⟩ := (bind_eq_ok _ _ _).mp rest
    cases Result.ok_injective stop

/-- Production heap rebuilding only changes HeapCheck rows. -/
theorem rebuild_heap_checks_w_layout {input output : ssa.SsaFunction} {consts webs}
    (run : lower_rt.rebuild_heap_checks_w input consts webs = ok (.Ok output)) :
    functionHeader output = functionHeader input ∧
      output.blocks.val.map (blockWithoutChecks .heap) = input.blocks.val.map (blockWithoutChecks .heap) := by
  simp only [lower_rt.rebuild_heap_checks_w, clone_function, bind_ok] at run
  unfold lower_rt.rebuild_heap_checks_w_loop at run
  let preserved (f : ssa.SsaFunction) := functionHeader f = functionHeader input ∧
    f.blocks.val.map (blockWithoutChecks .heap) = input.blocks.val.map (blockWithoutChecks .heap)
  refine loop_partial _ (fun (f, _) => preserved f)
    (fun result => ∀ f, result = .Ok f → preserved f)
    ?_ _ ⟨rfl, rfl⟩ _ run output rfl
  rintro ⟨f, cursor⟩ ⟨header, same⟩
  constructor
  · intro result stopped output rfl
    simp only [lower_rt.rebuild_heap_checks_w_loop.body] at stopped
    split at stopped
    · obtain ⟨_, _, rest⟩ := (bind_eq_ok _ _ _).mp stopped
      obtain ⟨built, _, rest⟩ := (bind_eq_ok _ _ _).mp rest
      cases built with
      | Ok => simp [core.result.Result.Insts.CoreOpsTry.branch, bind_eq_ok] at rest
      | Err =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at rest
    · cases Result.ok_injective stopped
      exact ⟨header, same⟩
  · rintro ⟨next, index⟩ advanced
    simp only [lower_rt.rebuild_heap_checks_w_loop.body] at advanced
    split at advanced
    · obtain ⟨original, read, rest⟩ := (bind_eq_ok _ _ _).mp advanced
      obtain ⟨built, run, rest⟩ := (bind_eq_ok _ _ _).mp rest
      cases built with
      | Err =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at rest
      | Ok rows =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at rest
        obtain ⟨⟨block, write⟩, opened, rest⟩ := (bind_eq_ok _ _ _).mp rest
        obtain ⟨_, _, stored⟩ := (bind_eq_ok _ _ _).mp rest
        obtain ⟨rfl, _⟩ := Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective stored))
        obtain ⟨sourceBound, rfl⟩ := vidx_ok _ _ _ read
        obtain ⟨currentBound, rfl, rfl⟩ := vidx_mut_ok _ _ _ _ opened
        exact ⟨header, replace_check_row .heap sourceBound currentBound same
          (rebuild_heap_block_layout run)⟩
    · cases Result.ok_injective advanced

theorem rebuild_heap_checks_layout {input output : ssa.SsaFunction}
    (run : rebuildHeapChecks input = ok (.Ok output)) :
    functionHeader output = functionHeader input ∧
      output.blocks.val.map (blockWithoutChecks .heap) = input.blocks.val.map (blockWithoutChecks .heap) := by
  unfold rebuildHeapChecks at run
  obtain ⟨_, _, rest⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, rebuilt⟩ := (bind_eq_ok _ _ _).mp rest
  exact rebuild_heap_checks_w_layout rebuilt

theorem rebuild_heap_checks_block_count {input output : ssa.SsaFunction}
    (run : rebuildHeapChecks input = ok (.Ok output)) :
    output.blocks.val.length = input.blocks.val.length := by
  simpa only [List.length_map] using congrArg List.length (rebuild_heap_checks_layout run).2

/-- Applying the sorted literal moves changes only the instruction vectors
at existing block indices. The result holds for every successful plan. -/
theorem literal_placement_sink_layout {input output : ssa.SsaFunction} {moves moved}
    (run : lower_rt.literal_placement.apply_moves input moves moved = ok output) :
    functionHeader output = functionHeader input ∧
      output.blocks.val.map (fun b => (b.id, b.params, b.term)) =
        input.blocks.val.map (fun b => (b.id, b.params, b.term)) := by
  let preserved (f : ssa.SsaFunction) := functionHeader f = functionHeader input ∧
    f.blocks.val.map (fun b => (b.id, b.params, b.term)) = input.blocks.val.map (fun b => (b.id, b.params, b.term))
  change preserved output
  unfold lower_rt.literal_placement.apply_moves at run
  obtain ⟨_, _, rest⟩ := (bind_eq_ok _ _ _).mp run
  split at rest
  · cases Result.ok_injective rest
    exact ⟨rfl, rfl⟩
  · obtain ⟨⟨id, modAtom, funAtom, arity, conv, params, returns, blocks, values⟩, swept, result⟩ :=
      (bind_eq_ok _ _ _).mp rest
    cases Result.ok_injective result
    unfold lower_rt.literal_placement.apply_moves_loop at swept
    refine loop_partial _ (fun (f, _, _) => preserved f)
      (fun (id, m, n, a, cc, ps, rs, rows, vs) => preserved ⟨id, m, n, a, cc, ps, rs, rows, vs⟩)
      ?_ _ ⟨rfl, rfl⟩ _ swept
    rintro ⟨f, cursor, index⟩ ⟨header, rows⟩
    constructor
    · intro completed stopped
      simp only [lower_rt.literal_placement.apply_moves_loop.body] at stopped
      split at stopped
      · simp [bind_eq_ok] at stopped
      · cases Result.ok_injective stopped
        exact ⟨header, rows⟩
    · rintro ⟨next, following, slot⟩ advanced
      simp only [lower_rt.literal_placement.apply_moves_loop.body] at advanced
      split at advanced
      · obtain ⟨⟨old, write⟩, opened, rest⟩ := (bind_eq_ok _ _ _).mp advanced
        obtain ⟨⟨newRows, _⟩, _, rest⟩ := (bind_eq_ok _ _ _).mp rest
        obtain ⟨⟨saved, write'⟩, reopened, rest⟩ := (bind_eq_ok _ _ _).mp rest
        obtain ⟨_, _, stored⟩ := (bind_eq_ok _ _ _).mp rest
        obtain ⟨rfl, _⟩ := Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective stored))
        obtain ⟨_, savedAt, rfl⟩ := vidx_mut_ok _ _ _ _ reopened
        obtain ⟨inside, oldAt, rfl⟩ := vidx_mut_ok _ _ _ _ opened
        refine ⟨header, ?_⟩
        have savedHeader : (saved.id, saved.params, saved.term) = (old.id, old.params, old.term) := by
          simpa only [alloc.vec.Vec.set_val_eq, List.getElem_set_self] using
            congrArg (fun b : ssa.SsaBlock => (b.id, b.params, b.term)) savedAt
        simp only [alloc.vec.Vec.set_val_eq, List.set_set, List.map_set]
        change ((f.blocks.val.map fun b => (b.id, b.params, b.term)).set index.val
          (saved.id, saved.params, saved.term)) = _
        have within : index.val < (f.blocks.val.map (fun b => (b.id, b.params, b.term))).length := by
          simpa only [List.length_map] using inside
        rw [savedHeader, oldAt, ← List.getElem_map (f := fun (b : ssa.SsaBlock) => (b.id, b.params, b.term)),
          List.set_getElem_self within]
        all_goals assumption
      · cases Result.ok_injective advanced

theorem literal_placement_sink_block_count {input output : ssa.SsaFunction} {moves moved}
    (run : lower_rt.literal_placement.apply_moves input moves moved = ok output) :
    output.blocks.val.length = input.blocks.val.length := by
  simpa only [List.length_map] using congrArg List.length (literal_placement_sink_layout run).2

/-- Every update in the extracted float-check pass writes an existing
block slot. The returned block vector therefore has its original length. -/
theorem elide_float_checks_block_count {input output : ssa.SsaFunction}
    (run : lower_rt.elide_float_checks input = ok output) :
    output.blocks.val.length = input.blocks.val.length := by
  simp only [lower_rt.elide_float_checks, clone_function, bind_ok] at run
  obtain ⟨⟨id, modAtom, funAtom, arity, conv, params, returns, blocks, values⟩, swept, result⟩ :=
    (bind_eq_ok _ _ _).mp run
  cases Result.ok_injective result
  unfold lower_rt.elide_float_checks_loop at swept
  refine loop_partial _ (fun (f, _) => f.blocks.val.length = input.blocks.val.length)
    (fun (_, _, _, _, _, _, _, rows, _) => rows.val.length = input.blocks.val.length) ?_ _ rfl _ swept
  rintro ⟨f, index⟩ same
  constructor
  · intro completed stopped
    simp only [lower_rt.elide_float_checks_loop.body] at stopped
    split at stopped
    · simp [bind_eq_ok] at stopped
    · cases Result.ok_injective stopped
      exact same
  · rintro ⟨next, cursor⟩ advanced
    simp only [lower_rt.elide_float_checks_loop.body] at advanced
    split at advanced
    · obtain ⟨⟨_, write⟩, opened, rest⟩ := (bind_eq_ok _ _ _).mp advanced
      obtain ⟨_, _, rest⟩ := (bind_eq_ok _ _ _).mp rest
      obtain ⟨_, _, stored⟩ := (bind_eq_ok _ _ _).mp rest
      obtain ⟨rfl, _⟩ := Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective stored))
      obtain ⟨_, _, rfl⟩ := vidx_mut_ok _ _ _ _ opened
      simpa only [alloc.vec.Vec.set_val_eq, List.length_set] using same
    · cases Result.ok_injective advanced

/-- Only checked float arithmetic can be rewritten by the backward scan. -/
def NoCheckedFloatArith (f : ssa.SsaFunction) : Prop :=
  ∀ block ∈ f.blocks.val, ∀ dsts op args fail,
    ssa.SsaInstr.Prim dsts (.FloatArith op) args fail ∉ block.instrs.val

set_option maxHeartbeats 650000 in
private theorem elide_float_block_unchanged {input output : ssa.SsaBlock}
    (supported : ∀ dsts op args fail,
      ssa.SsaInstr.Prim dsts (.FloatArith op) args fail ∉ input.instrs.val)
    (run : lower_rt.elide_float_checks_block input = ok output) : output = input := by
  unfold lower_rt.elide_float_checks_block at run
  obtain ⟨rows, computed, result⟩ := (bind_eq_ok _ _ _).mp run
  cases Result.ok_injective result
  unfold lower_rt.elide_float_checks_block_loop0 at computed
  have rowsEq : rows = input.instrs := by
    refine loop_partial _ (fun (v, _, _, _) => v = input.instrs) (· = input.instrs)
      ?_ _ rfl _ computed
    rintro ⟨v, caught, fail, index⟩ rfl
    have unchanged (result) (step : lower_rt.elide_float_checks_block_loop0.body input.instrs
        caught fail index = ok result) :
        (match result with | .cont (v, _, _, _) => v | .done v => v) = input.instrs := by
      unfold lower_rt.elide_float_checks_block_loop0.body at step
      split at step
      · obtain ⟨next, _, rest⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨instruction, read, rest⟩ := (bind_eq_ok _ _ _).mp rest
        have member : instruction ∈ input.instrs.val := by
          obtain ⟨inside, same⟩ := vidx_ok _ _ _ read
          rw [same]
          exact List.getElem_mem inside
        rw [clone_instr, bind_ok] at rest
        cases instruction
        case' Prim dsts op args failure =>
          cases op
          case FloatArith operation => exact (supported dsts operation args failure member).elim
        all_goals
          simp only [bind_eq_ok] at rest
          repeat' rcases rest with ⟨_, _, rest⟩
          cases Result.ok_injective rest
          rfl
      · cases Result.ok_injective step
        rfl
    exact ⟨fun result step => unchanged (.done result) step,
      fun next step => by rcases next with ⟨_, _, _, _⟩; exact unchanged (.cont _) step⟩
  cases input
  simp_all

/-- On the fragment without checked float arithmetic, the actual extracted
pass returns the original function. -/
theorem elide_float_checks_of_no_arith {input output : ssa.SsaFunction}
    (supported : NoCheckedFloatArith input)
    (run : lower_rt.elide_float_checks input = ok output) : output = input := by
  simp only [lower_rt.elide_float_checks, clone_function, bind_ok] at run
  obtain ⟨⟨_, _, _, _, _, _, _, _, _⟩, swept, result⟩ := (bind_eq_ok _ _ _).mp run
  cases Result.ok_injective result
  unfold lower_rt.elide_float_checks_loop at swept
  refine loop_partial _ (fun (f, _) => f = input)
    (fun (i, m, n, a, c, p, r, b, v) => (⟨i, m, n, a, c, p, r, b, v⟩ : ssa.SsaFunction) = input)
    ?_ _ rfl _ swept
  rintro ⟨f, index⟩ same
  subst f
  constructor
  · intro result stopped
    simp only [lower_rt.elide_float_checks_loop.body] at stopped
    split at stopped
    · simp [bind_eq_ok] at stopped
    · cases Result.ok_injective stopped
      cases input
      rfl
  · rintro ⟨next, cursor⟩ advanced
    simp only [lower_rt.elide_float_checks_loop.body] at advanced
    split at advanced
    · obtain ⟨⟨row, write⟩, opened, rest⟩ := (bind_eq_ok _ _ _).mp advanced
      obtain ⟨updated, built, rest⟩ := (bind_eq_ok _ _ _).mp rest
      obtain ⟨_, _, stored⟩ := (bind_eq_ok _ _ _).mp rest
      obtain ⟨rfl, _⟩ := Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective stored))
      obtain ⟨inside, rfl, rfl⟩ := vidx_mut_ok _ _ _ _ opened
      have same := elide_float_block_unchanged (supported _ (List.getElem_mem inside)) built
      subst updated
      have unchanged : input.blocks.set index input.blocks.val[index.val] = input.blocks := by
        apply alloc.vec.Vec.ext
        rw [alloc.vec.Vec.set_val_eq, List.set_getElem_self inside]
      rw [unchanged]
    · cases Result.ok_injective advanced

/-- Both branches record literal placement by the extracted production
planner and writeback. The small-pool guard selects an empty plan. -/
inductive LiteralPlacement : ssa.SsaFunction → ssa.SsaFunction → Prop where
  | small {f} : lower_rt.literal_placement.has_large_pool f = ok false → LiteralPlacement f f
  /-- A certified build does not run literal placement (`build_mode::LOWER_LARGE_POOL`). -/
  | skipped {f} : LiteralPlacement f f
  | large {input output} :
      lower_rt.literal_placement.has_large_pool input = ok true →
      (∃ moves moved, lower_rt.literal_placement.plan input = ok (moves, moved) ∧
        lower_rt.literal_placement.apply_moves input moves.deref moved.deref = ok output) →
      LiteralPlacement input output

theorem LiteralPlacement.applied (placement : LiteralPlacement input output) :
    ∃ moves moved, lower_rt.literal_placement.apply_moves input moves moved = ok output := by
  cases placement with
  | large _ planned =>
    obtain ⟨moves, moved, _, written⟩ := planned
    exact ⟨moves.deref, moved.deref, written⟩
  | small _ | skipped =>
    refine ⟨(alloc.vec.Vec.new _).deref, (alloc.vec.Vec.new _).deref, ?_⟩
    simp only [lower_rt.literal_placement.apply_moves,
      show core.slice.Slice.is_empty (alloc.vec.Vec.new (Usize × Usize × U32 × U32)).deref =
        ok true by rfl, bind_ok, ite_true]

/-- Checks in `lower_split_function`, starting after wide operations have
already been split or ruled out. Literal placement applies the planner's
moves with the extracted writeback. -/
structure CheckedLowering (split withReds rebuilt floated withHeap : ssa.SsaFunction) : Prop where
  shaped : lower_rt.verify_function_shape split = ok (.Ok ())
  inserted : lower_rt.insert_cycle_reductions split = ok withReds
  checkedReds : lower_rt.verify_cycle_reductions withReds = ok (.Ok ())
  rebuiltChecks : rebuildHeapChecks withReds = ok (.Ok rebuilt)
  /-- Float-check elision ran, or (a certified build, `build_mode::LOWER_ELIDE_FLOAT_CHECKS`) it
  did not and the function is unchanged. -/
  elided : floated = rebuilt ∨ lower_rt.elide_float_checks rebuilt = ok floated
  sunk : LiteralPlacement floated withHeap
  checkedHeap : lower_rt.verify_cycle_reductions withHeap = ok (.Ok ())
  heapBudget : verifyHeapChecks withHeap = ok (.Ok ())

theorem CheckedLowering.heap_block_count
    (checks : CheckedLowering split withReds rebuilt floated withHeap) :
    withHeap.blocks.val.length = withReds.blocks.val.length := by
  obtain ⟨_, _, sunk⟩ := checks.sunk.applied
  exact (literal_placement_sink_block_count sunk).trans
    ((match checks.elided with
      | .inl same => by rw [same]
      | .inr ran => elide_float_checks_block_count ran).trans
      (rebuild_heap_checks_block_count checks.rebuiltChecks))

theorem CheckedLowering.certificate (checks : CheckedLowering split withReds rebuilt floated withHeap)
    (machine : Mach.RedsMachine)
    (projects : ∀ u v, machine.edge u v → ppEdge withHeap u v)
    (charges : ∀ u, ppReds withHeap u → machine.isRedsNode u) :
    Nonempty (Mach.ReductionCertificate machine (functionRankBound withHeap)) := by
  apply checked_reduction_certificate _ checks.checkedHeap machine projects charges
  rw [checks.heap_block_count, insert_cycle_reductions_block_count checks.inserted]
  exact LowerRtShape.function_vertex_bound checks.shaped

end BeamcProofs.Sim.SsaToMach.LowerRtPlacement
