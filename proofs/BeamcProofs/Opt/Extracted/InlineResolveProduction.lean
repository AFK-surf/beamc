import BeamcProofs.Opt.Extracted.InlineResolveSizes

namespace BeamcProofs.Opt.Extracted.InlineResolve

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok cast_usize push_ok sidx_ok)
open Specret (Functions Values read_row)

abbrev Keys := alloc.vec.Vec opt.inline.InlineKey
abbrev Buckets := alloc.vec.Vec (alloc.vec.Vec (ssa.ValId × ssa.FuncId))

/-- A resolver key remembers a checked coordinate in the original caller.
The recursive mask is the actual mask supplied to the resolver. -/
structure Resolved (functions : Functions) (plans : Slice witness.InlineSitePlan)
    (recursive : opt.util.BitSet) (key : opt.inline.InlineKey) where
  plan : witness.InlineSitePlan
  supplied : plan ∈ plans.val
  caller : ssa.SsaFunction
  callee : ssa.SsaFunction
  callerAt : functions.val[key.caller.val]? = some caller
  calleeAt : functions.val[key.callee.val]? = some callee
  callerId : key.caller = plan.caller
  calleeId : key.callee = plan.callee
  distinct : key.caller.val ≠ key.callee.val
  notMarkedRecursive : opt.util.BitSet.contains recursive (UScalar.cast .Usize key.callee) = ok false
  ordinary : opt.callgraph.is_nif_stub callee = ok false
  size : Usize
  measured : opt.ir.instr_count callee = ok size
  sizeLimit : size ≤ opt.inline.INLINE_MAX_CALLEE_INSTRS
  block : ssa.SsaBlock
  blockAt : caller.blocks.val[plan.block.val]? = some block
  destinations : Values
  arguments : Values
  callAt : block.instrs.val[plan.instr_idx.val]? = some (.CallDirect destinations key.callee arguments none)
  first : destinations.val.head? = some key.dst0

private def ValidKeys (functions : Functions) (plans : Slice witness.InlineSitePlan)
    (recursive : opt.util.BitSet) (keys : Keys) : Prop :=
  ∀ key ∈ keys.val, Nonempty (Resolved functions plans recursive key)

set_option maxHeartbeats 1400000 in
private theorem resolve_step {functions : Functions} {plans : Slice witness.InlineSitePlan}
    {recursive : opt.util.BitSet} {sizes : alloc.vec.Vec Usize} {previous : Buckets}
    {out : Keys} {k : Usize} {result : ControlFlow (Buckets × Keys × Usize) Keys}
    (measured : Sizes functions sizes functions.val.length)
    (run : opt.inline.resolve_loop1.body functions plans recursive functions.len sizes previous out k = ok result)
    (valid : ValidKeys functions plans recursive out) :
    match result with
    | .cont (_, keys, _) | .done keys => ValidKeys functions plans recursive keys := by
  unfold opt.inline.resolve_loop1.body at run
  change (if k < plans.len then _ else (ok (.done out) : Result (ControlFlow (Buckets × Keys × Usize) Keys))) = _ at run
  by_cases inPlans : k < plans.len
  · rw [ite_eq_left_of_eq_true _ _ (eq_true inPlans)] at run
    obtain ⟨plan, atPlan, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨inPlans, found⟩ := sidx_ok _ _ _ atPlan
    have supplied : plan ∈ plans.val := found ▸ List.getElem_mem inPlans
    obtain ⟨ci, castCaller, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨ce, castCallee, run⟩ := (bind_eq_ok _ _ _).mp run
    change ok (UScalar.cast .Usize plan.caller) = ok ci at castCaller
    change ok (UScalar.cast .Usize plan.callee) = ok ce at castCallee
    cases Result.ok_injective castCaller
    cases Result.ok_injective castCallee
    by_cases callerBound : UScalar.cast .Usize plan.caller < functions.len
    · rw [ite_eq_left_of_eq_true _ _ (eq_true callerBound)] at run
      by_cases calleeBound : UScalar.cast .Usize plan.callee < functions.len
      · rw [ite_eq_left_of_eq_true _ _ (eq_true calleeBound)] at run
        by_cases distinct : (UScalar.cast .Usize plan.caller != UScalar.cast .Usize plan.callee) = true
        · rw [ite_eq_left_of_eq_true _ _ (eq_true distinct)] at run
          obtain ⟨recurs, unchecked, run⟩ := (bind_eq_ok _ _ _).mp run
          cases recurs with
          | true =>
            obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
            cases Result.ok_injective run; exact valid
          | false =>
            obtain ⟨callee, atCallee, run⟩ := (bind_eq_ok _ _ _).mp run
            obtain ⟨stub, ordinary, run⟩ := (bind_eq_ok _ _ _).mp run
            cases stub with
            | true =>
              obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
              cases Result.ok_injective run; exact valid
            | false =>
              obtain ⟨caller, atCaller, run⟩ := (bind_eq_ok _ _ _).mp run
              obtain ⟨bi, castBlock, run⟩ := (bind_eq_ok _ _ _).mp run
              change ok (UScalar.cast .Usize plan.block) = ok bi at castBlock
              cases Result.ok_injective castBlock
              by_cases blockBound : UScalar.cast .Usize plan.block < caller.blocks.len
              · rw [ite_eq_left_of_eq_true _ _ (eq_true blockBound)] at run
                obtain ⟨idx, castIndex, run⟩ := (bind_eq_ok _ _ _).mp run
                change ok (UScalar.cast .Usize plan.instr_idx) = ok idx at castIndex
                cases Result.ok_injective castIndex
                obtain ⟨block, atBlock, run⟩ := (bind_eq_ok _ _ _).mp run
                by_cases instrBound : UScalar.cast .Usize plan.instr_idx < block.instrs.len
                · rw [ite_eq_left_of_eq_true _ _ (eq_true instrBound)] at run
                  obtain ⟨idx, castIndex, run⟩ := (bind_eq_ok _ _ _).mp run
                  change ok (UScalar.cast .Usize plan.instr_idx) = ok idx at castIndex
                  cases Result.ok_injective castIndex
                  obtain ⟨instr, atInstr, run⟩ := (bind_eq_ok _ _ _).mp run
                  cases instr
                  all_goals try solve |
                    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
                    cases Result.ok_injective run; exact valid
                  case CallDirect dsts target args exit =>
                    cases exit
                    all_goals try solve |
                      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
                      cases Result.ok_injective run; exact valid
                    change Std.bind (ssa.FuncId.Insts.CoreCmpPartialEqFuncId.eq target plan.callee) _ = _ at run
                    obtain ⟨sameCallee, calleeEq, run⟩ := (bind_eq_ok _ _ _).mp run
                    change (if sameCallee = true then _ else _) = _ at run
                    cases sameCallee
                    all_goals simp only [Bool.false_eq_true, ↓reduceIte] at run
                    all_goals try solve |
                      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
                      cases Result.ok_injective run; exact valid
                    have targetEq : target = plan.callee := by
                      simpa [ssa.FuncId.Insts.CoreCmpPartialEqFuncId.eq] using calleeEq
                    change Std.bind (alloc.vec.Vec.is_empty dsts) _ = _ at run
                    obtain ⟨empty, _, run⟩ := (bind_eq_ok _ _ _).mp run
                    cases empty
                    all_goals simp only [Bool.false_eq_true, ↓reduceIte] at run
                    all_goals try solve |
                      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
                      cases Result.ok_injective run; exact valid
                    change Std.bind (alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Usize)
                      sizes (UScalar.cast .Usize plan.callee)) _ = _ at run
                    obtain ⟨size, atSize, run⟩ := (bind_eq_ok _ _ _).mp run
                    by_cases limit : size ≤ opt.inline.INLINE_MAX_CALLEE_INSTRS
                    · rw [ite_eq_left_of_eq_true _ _ (eq_true limit)] at run
                      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
                      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
                      obtain ⟨duplicate, _, run⟩ := (bind_eq_ok _ _ _).mp run
                      obtain ⟨⟨_, keys⟩, insert, run⟩ := (bind_eq_ok _ _ _).mp run
                      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
                      cases Result.ok_injective run
                      cases duplicate with
                      | true => cases Result.ok_injective insert; exact valid
                      | false =>
                        obtain ⟨⟨_, _⟩, _, insert⟩ := (bind_eq_ok _ _ _).mp insert
                        obtain ⟨_, _, insert⟩ := (bind_eq_ok _ _ _).mp insert
                        obtain ⟨first, readFirst, insert⟩ := (bind_eq_ok _ _ _).mp insert
                        obtain ⟨_, pushed, insert⟩ := (bind_eq_ok _ _ _).mp insert
                        cases Result.ok_injective insert
                        have castBound : (UScalar.cast .Usize plan.callee).val < functions.val.length := calleeBound
                        have ce : plan.callee.val < functions.val.length := by simpa only [cast_usize] using castBound
                        have calleeAt : functions.val[plan.callee.val]? = some callee := by
                          simpa only [cast_usize] using read_row atCallee
                        obtain ⟨expected, hasSize, counted⟩ := measured _ callee ce calleeAt
                        have cachedSize : sizes.val[plan.callee.val]? = some size := by
                          simpa only [cast_usize] using read_row atSize
                        have sizeEq := Option.some.inj (cachedSize.symm.trans hasSize)
                        subst expected
                        intro key present
                        rw [push_ok _ _ _ pushed, List.mem_append, List.mem_singleton] at present
                        rcases present with prior | eq
                        · exact valid key prior
                        · subst key
                          refine ⟨⟨plan, supplied, caller, callee, ?_, ?_, rfl, rfl, ?_, unchecked, ordinary,
                            size, counted, limit, block, ?_, dsts, args, ?_, ?_⟩⟩
                          · simpa only [cast_usize] using read_row atCaller
                          · exact calleeAt
                          · intro eq
                            have casts : UScalar.cast .Usize plan.caller = UScalar.cast .Usize plan.callee :=
                              UScalar.eq_of_val_eq (by simpa only [cast_usize] using eq)
                            simp [casts] at distinct
                          · simpa only [cast_usize] using read_row atBlock
                          · simpa only [cast_usize, targetEq] using read_row atInstr
                          · rw [List.head?_eq_getElem?]; exact read_row readFirst
                    · rw [ite_eq_right_of_eq_false _ _ (eq_false limit)] at run
                      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
                      cases Result.ok_injective run; exact valid
                · rw [ite_eq_right_of_eq_false _ _ (eq_false instrBound)] at run
                  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
                  cases Result.ok_injective run; exact valid
              · rw [ite_eq_right_of_eq_false _ _ (eq_false blockBound)] at run
                obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
                cases Result.ok_injective run; exact valid
        · rw [ite_eq_right_of_eq_false _ _ (eq_false distinct)] at run
          obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
          cases Result.ok_injective run; exact valid
      · rw [ite_eq_right_of_eq_false _ _ (eq_false calleeBound)] at run
        obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
        cases Result.ok_injective run; exact valid
    · rw [ite_eq_right_of_eq_false _ _ (eq_false callerBound)] at run
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      cases Result.ok_injective run; exact valid
  · rw [ite_eq_right_of_eq_false _ _ (eq_false inPlans)] at run
    cases Result.ok_injective run; exact valid

private theorem resolve_scan {functions : Functions} {plans : Slice witness.InlineSitePlan}
    {recursive : opt.util.BitSet} {sizes : alloc.vec.Vec Usize} {buckets : Buckets}
    {result : Keys} (measured : Sizes functions sizes functions.val.length)
    (run : opt.inline.resolve_loop1 functions plans recursive functions.len sizes buckets
      (alloc.vec.Vec.new opt.inline.InlineKey) 0#usize = ok result) :
    ValidKeys functions plans recursive result := by
  unfold opt.inline.resolve_loop1 at run
  refine loop_partial _ (fun (_, out, _) => ValidKeys functions plans recursive out)
    (ValidKeys functions plans recursive) ?_ _ ?_ _ run
  · rintro ⟨previous, out, k⟩ prior
    constructor
    · intro result stop
      exact resolve_step measured stop prior
    · rintro ⟨next, result, j⟩ step
      exact resolve_step measured step prior
  · intro key present
    simp [alloc.vec.Vec.new] at present

theorem production {p : ssa.SsaProgram} {plans : Slice witness.InlineSitePlan}
    {recursive : opt.util.BitSet} {keys : Keys} (run : opt.inline.resolve p plans recursive = ok keys)
    {key : opt.inline.InlineKey} (member : key ∈ keys.val) : Nonempty (Resolved p.functions plans recursive key) := by
  unfold opt.inline.resolve at run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, measured, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  exact resolve_scan (build_sizes measured) run key member

end BeamcProofs.Opt.Extracted.InlineResolve
