import BeamcProofs.Opt.Extracted.DualAbiWrapper

namespace BeamcProofs.Opt.Extracted.DualAbi

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Ssa (add1_ok bind_eq_ok push_ok sidx_ok)
open Specret (Blocks Instructions Values open_row read_row)
open MergeBlocks (clone_vals)

/-- The fresh guard consumes the pending instruction suffix. Its true
edge reaches the new unbox, and its false edge goes to the generic path. -/
structure FloatGuard (wp : Values) (pending nextCode : Instructions) (before after : Values)
    (i : Usize) (rows : Blocks) (row : ssa.SsaBlock) where
  argument : ssa.ValId
  argumentAt : wp.val[i.val]? = some argument
  condition : ssa.ValId
  raw : ssa.ValId
  success : ssa.BlockId
  successId : UScalar.cast .U32 rows.len + 2#u32 = ok success
  params : row.params = if row.id = 0#u32 then wp else alloc.vec.Vec.new ssa.ValId
  branch : row.term = .Branch condition success (alloc.vec.Vec.new ssa.ValId)
    1#u32 (alloc.vec.Vec.new ssa.ValId)
  test : ssa.SsaInstr
  testShape : FloatConversion (.TypeTest .Float) condition argument test
  guardCode : row.instrs.val = pending.val ++ [test]
  unbox : ssa.SsaInstr
  unboxShape : FloatConversion .FloatUnbox raw argument unbox
  unboxCode : nextCode.val = [unbox]
  workerArg : after.val = before.val.set i.val raw

/-- A float wrapper iteration preserves the current chain and pending
suffix, or it installs the actual guard and opens a new suffix. -/
inductive FloatArgument (sp : Slice ssa.ValType) (original : Types) (wp : Values) (i : Usize)
    (pending : Instructions) (args : Values) (rows : Blocks) : Instructions → Values → Blocks → Prop where
  | unchanged (requested : ssa.ValType) : sp.val[i.val]? = some requested →
      requested ≠ .F64 ∨ original.val[i.val]? ≠ some .Term →
      FloatArgument sp original wp i pending args rows pending args rows
  | specialized {code : Instructions} {next : Values} {chain : Blocks} {row : ssa.SsaBlock} :
      sp.val[i.val]? = some .F64 → original.val[i.val]? = some .Term →
      FloatGuard wp pending code args next i rows row → chain.val = rows.val ++ [row] →
      FloatArgument sp original wp i pending args rows code next chain

private theorem float_argument_step {sp : Slice ssa.ValType} {original types nextTypes : Types}
    {known nextKnown : ValFacts} {params wp args nextArgs : Values} {code nextCode : Instructions}
    {rows nextRows : Blocks} {i j : Usize}
    (run : opt.dualabi.specialize_loop6.body sp original params wp i types known code args rows =
      ok (.cont (j, nextTypes, nextKnown, nextCode, nextArgs, nextRows))) :
    i + 1#usize = ok j ∧ FloatArgument sp original wp i code args rows nextCode nextArgs nextRows := by
  simp only [opt.dualabi.specialize_loop6.body] at run
  split at run
  · obtain ⟨requested, read, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨inside, exactType⟩ := sidx_ok _ _ _ read
    have selected := (List.getElem?_eq_getElem inside).trans (congrArg some exactType.symm)
    cases requested <;> simp only [bind_ok, Bool.false_eq_true, ↓reduceIte] at run
    all_goals try
      fail_if_success guard_hyp selected :~ sp.val[i.val]? = some ssa.ValType.F64
      obtain ⟨_, inc, result⟩ := (bind_eq_ok _ _ _).mp run
      cases Result.ok_injective result
      exact ⟨inc, .unchanged _ selected (.inl (by intro impossible; cases impossible))⟩
    obtain ⟨⟨_, _, _, _, _⟩, edit, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, inc, run⟩ := (bind_eq_ok _ _ _).mp run
    cases Result.ok_injective run
    obtain ⟨old, read, edit⟩ := (bind_eq_ok _ _ _).mp edit
    have oldAt := read_row read
    cases old <;> simp only [bind_ok, Bool.false_eq_true, ↓reduceIte] at edit
    all_goals try
      fail_if_success guard_hyp oldAt :~ original.val[i.val]? = some ssa.ValType.Term
      cases Result.ok_injective edit
      exact ⟨inc, .unchanged _ selected (.inr (by rw [oldAt]; intro impossible; cases impossible))⟩
    simp only [lift, bind_ok] at edit
    obtain ⟨_, _, edit⟩ := (bind_eq_ok _ _ _).mp edit
    obtain ⟨_, _, edit⟩ := (bind_eq_ok _ _ _).mp edit
    obtain ⟨testDsts, testDstsRead, edit⟩ := (bind_eq_ok _ _ _).mp edit
    obtain ⟨boxed, argRead, edit⟩ := (bind_eq_ok _ _ _).mp edit
    obtain ⟨testArgs, testArgsRead, edit⟩ := (bind_eq_ok _ _ _).mp edit
    obtain ⟨prior, testPush, edit⟩ := (bind_eq_ok _ _ _).mp edit
    obtain ⟨_, _, edit⟩ := (bind_eq_ok _ _ _).mp edit
    obtain ⟨current, _, edit⟩ := (bind_eq_ok _ _ _).mp edit
    obtain ⟨next, nextRead, edit⟩ := (bind_eq_ok _ _ _).mp edit
    have testShape := And.intro (singleton_values testDstsRead) (singleton_values testArgsRead)
    split at edit
    all_goals rename_i atEntry
    all_goals simp only [clone_vals, bind_ok, core.mem.replace] at edit
    all_goals obtain ⟨chain, guard, edit⟩ := (bind_eq_ok _ _ _).mp edit
    all_goals obtain ⟨_, _, edit⟩ := (bind_eq_ok _ _ _).mp edit
    all_goals obtain ⟨_, _, edit⟩ := (bind_eq_ok _ _ _).mp edit
    all_goals obtain ⟨dsts, dstsRead, edit⟩ := (bind_eq_ok _ _ _).mp edit
    all_goals obtain ⟨sources, sourcesRead, edit⟩ := (bind_eq_ok _ _ _).mp edit
    all_goals obtain ⟨_, unboxed, edit⟩ := (bind_eq_ok _ _ _).mp edit
    all_goals obtain ⟨⟨_, _⟩, opened, edit⟩ := (bind_eq_ok _ _ _).mp edit
    all_goals obtain ⟨_, rfl⟩ := open_row opened
    all_goals cases Result.ok_injective edit
    all_goals refine ⟨inc, .specialized selected oldAt ?_ (push_ok _ _ _ guard)⟩
    all_goals exact
      { argument := boxed
        argumentAt := read_row argRead
        condition := _
        raw := _
        success := next
        successId := nextRead
        params := by simp [atEntry]
        branch := rfl
        test := .Prim testDsts (.TypeTest .Float) testArgs none
        testShape := ⟨rfl, testShape.1, testShape.2, rfl⟩
        guardCode := push_ok _ _ _ testPush
        unbox := .Prim dsts .FloatUnbox sources none
        unboxShape := ⟨rfl, singleton_values dstsRead, singleton_values sourcesRead, rfl⟩
        unboxCode := push_ok _ _ _ unboxed
        workerArg := alloc.vec.Vec.set_val_eq .. }
  · cases Result.ok_injective run

/-- The float guard chain is emitted in parameter order. Pending
instructions are consumed by the next guard or the final call block. -/
inductive FloatArguments (sp : Slice ssa.ValType) (original : Types) (wp : Values)
    (initialCode : Instructions) (initialArgs : Values) :
    Usize → Instructions → Values → Blocks → Prop where
  | initial : FloatArguments sp original wp initialCode initialArgs 0#usize initialCode initialArgs
      (alloc.vec.Vec.new ssa.SsaBlock)
  | advance {i j code code' args args' rows rows'} :
      FloatArguments sp original wp initialCode initialArgs i code args rows →
      FloatArgument sp original wp i code args rows code' args' rows' → i + 1#usize = ok j →
      FloatArguments sp original wp initialCode initialArgs j code' args' rows'

theorem wrapper_float_arguments {sp : Slice ssa.ValType} {original types types' : Types}
    {known known' : ValFacts} {params wp args args' : Values} {code code' : Instructions} {rows : Blocks}
    (run : opt.dualabi.specialize_loop6 sp original params 0#usize types known wp code args
      (alloc.vec.Vec.new ssa.SsaBlock) = ok (types', known', code', args', rows)) :
    FloatArguments sp original wp code args params.len code' args' rows := by
  unfold opt.dualabi.specialize_loop6 at run
  refine loop_partial _
    (fun (i, _, _, pending, toWorker, chain) => i ≤ params.len ∧
      FloatArguments sp original wp code args i pending toWorker chain)
    (fun (_, _, pending, toWorker, chain) => FloatArguments sp original wp code args params.len pending toWorker chain)
    ?_ _ ⟨by scalar_tac, .initial⟩ _ run
  rintro ⟨i, _, _, pending, toWorker, chain⟩ ⟨within, prior⟩
  constructor
  · intro output stop
    simp only [opt.dualabi.specialize_loop6.body] at stop
    split at stop
    · simp [bind_eq_ok] at stop
    · rename_i beyond
      cases Result.ok_injective stop
      exact le_antisymm within (le_of_not_gt beyond) ▸ prior
  · rintro ⟨j, _, _, pending', toWorker', chain'⟩ step
    obtain ⟨inc, action⟩ := float_argument_step step
    have moved := add1_ok _ _ inc
    have inside : i < params.len := by
      by_contra outside
      simp [opt.dualabi.specialize_loop6.body, outside] at step
    exact ⟨by scalar_tac, .advance prior action inc⟩

end BeamcProofs.Opt.Extracted.DualAbi
