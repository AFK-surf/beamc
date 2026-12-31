import BeamcCore.Opt.Stages
import BeamcProofs.Opt.Extracted.Dce
import BeamcProofs.Opt.Extracted.LocalInductiveChecks

namespace BeamcProofs.Opt.Extracted.WellFormed

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Ssa (add1_ok bind_eq_ok sidx_ok vidx_ok)
open LocalInductive (accepted_scan slice_read)

private theorem successful_scan
    (body : Usize → Result (ControlFlow Usize (core.result.Result Unit CompileError)))
    (size : Nat) (checked : Usize → Prop) (finished : Prop)
    (stop : ∀ i, body i = ok (done (.Ok ())) → size ≤ i.val ∧ finished)
    (step : ∀ i next, body i = ok (cont next) → checked i ∧ next.val = i.val + 1)
    (ran : loop body 0#usize = ok (.Ok ())) :
    (∀ i : Usize, i.val < size → checked i) ∧ finished := by
  have covered := loop_partial body
    (fun cursor => ∀ i : Usize, i.val < cursor.val → checked i)
    (fun result => result = .Ok () → (∀ i : Usize, i.val < size → checked i) ∧ finished)
    ?_ 0#usize (by intro i before; simp at before) _ ran
  · exact covered rfl
  · intro cursor prior
    constructor
    · intro result returned success
      subst result
      obtain ⟨bound, complete⟩ := stop cursor returned
      exact ⟨fun i inside => prior i (by omega), complete⟩
    · intro next advanced i before
      obtain ⟨current, nextIndex⟩ := step cursor next advanced
      by_cases same : i.val = cursor.val
      · have equal : i = cursor := UScalar.eq_of_val_eq same
        subst i
        exact current
      · exact prior i (by omega)

/-- Acceptance of the production program validator includes every function and the global checks. -/
theorem program_checks {p : ssa.SsaProgram}
    (accepted : opt.wf.check_program p = ok (.Ok ())) :
    (∀ i : Usize, i.val < p.functions.val.length → opt.wf.check_function p i = ok (.Ok ())) ∧
      opt.wf.check_program_globals p = ok (.Ok ()) := by
  unfold opt.wf.check_program opt.wf.check_program_loop at accepted
  refine successful_scan _ _ _ _ ?_ ?_ accepted
  · intro i stop
    simp only [opt.wf.check_program_loop.body] at stop
    split at stop
    · obtain ⟨result, _, stop⟩ := (bind_eq_ok _ _ _).mp stop
      cases result <;> simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        bind_eq_ok, bind_ok] at stop
    · rename_i outside
      obtain ⟨result, checked, stop⟩ := (bind_eq_ok _ _ _).mp stop
      cases Result.ok_injective stop
      exact ⟨by simpa using outside, checked⟩
  · intro i next step
    simp only [opt.wf.check_program_loop.body] at step
    split at step
    · obtain ⟨result, checked, step⟩ := (bind_eq_ok _ _ _).mp step
      cases result with
      | Ok accepted =>
        cases accepted
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at step
        obtain ⟨index, advanced, step⟩ := (bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
        exact ⟨checked, add1_ok _ _ advanced⟩
      | Err error =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          bind_ok] at step
    · simp [bind_eq_ok] at step

theorem blocks_checked {p : ssa.SsaProgram} {f : ssa.SsaFunction} {fid : U32}
    (accepted : opt.wf.check_blocks p f fid = ok (.Ok ())) :
    ∀ (i : Usize) block, f.blocks.val[i.val]? = some block →
      opt.wf.check_block p f fid block i = ok (.Ok ()) := by
  unfold opt.wf.check_blocks opt.wf.check_blocks_loop at accepted
  have covered := successful_scan _ f.blocks.val.length
    (fun i => ∀ block, f.blocks.val[i.val]? = some block →
      opt.wf.check_block p f fid block i = ok (.Ok ())) True ?_ ?_ accepted
  · intro i block found
    exact covered.1 i (List.getElem?_eq_some_iff.mp found).1 block found
  · intro i stop
    simp only [opt.wf.check_blocks_loop.body] at stop
    split at stop
    · obtain ⟨_, _, stop⟩ := (bind_eq_ok _ _ _).mp stop
      obtain ⟨result, _, stop⟩ := (bind_eq_ok _ _ _).mp stop
      cases result <;> simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        bind_eq_ok, bind_ok] at stop
    · rename_i outside
      exact ⟨by simpa using outside, trivial⟩
  · intro i next step
    simp only [opt.wf.check_blocks_loop.body] at step
    split at step
    · obtain ⟨block, read, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨result, checked, step⟩ := (bind_eq_ok _ _ _).mp step
      cases result with
      | Ok accepted =>
        cases accepted
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at step
        obtain ⟨_, advanced, step⟩ := (bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
        refine ⟨fun actual found => ?_, add1_ok _ _ advanced⟩
        obtain ⟨inside, value⟩ := vidx_ok _ _ _ read
        have equal : block = actual := by
          rw [List.getElem?_eq_getElem inside, ← value] at found
          exact Option.some.inj found
        subst actual
        exact checked
      | Err error =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok] at step
    · cases Result.ok_injective step

theorem instructions_checked {p : ssa.SsaProgram} {f : ssa.SsaFunction} {fid : U32}
    {instrs : Slice ssa.SsaInstr}
    (accepted : opt.wf.check_instructions p f fid instrs = ok (.Ok ())) :
    ∀ (i : Usize) instr, instrs.val[i.val]? = some instr →
      opt.wf.Ctx.instr { p, f, fid } instr = ok (.Ok ()) := by
  unfold opt.wf.check_instructions opt.wf.check_instructions_loop at accepted
  have covered := successful_scan _ instrs.val.length
    (fun i => ∀ instr, instrs.val[i.val]? = some instr →
      opt.wf.Ctx.instr { p, f, fid } instr = ok (.Ok ())) True ?_ ?_ accepted
  · intro i instr found
    exact covered.1 i (List.getElem?_eq_some_iff.mp found).1 instr found
  · intro i stop
    simp only [opt.wf.check_instructions_loop.body] at stop
    split at stop
    · obtain ⟨_, _, stop⟩ := (bind_eq_ok _ _ _).mp stop
      obtain ⟨result, _, stop⟩ := (bind_eq_ok _ _ _).mp stop
      cases result <;> simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        bind_eq_ok, bind_ok] at stop
    · rename_i outside
      exact ⟨by simpa using outside, trivial⟩
  · intro i next step
    simp only [opt.wf.check_instructions_loop.body] at step
    split at step
    · obtain ⟨instr, read, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨result, checked, step⟩ := (bind_eq_ok _ _ _).mp step
      cases result with
      | Ok accepted =>
        cases accepted
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at step
        obtain ⟨_, advanced, step⟩ := (bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
        refine ⟨fun actual found => ?_, add1_ok _ _ advanced⟩
        obtain ⟨inside, value⟩ := sidx_ok _ _ _ read
        have equal : instr = actual := by
          rw [List.getElem?_eq_getElem inside, ← value] at found
          exact Option.some.inj found
        subst actual
        exact checked
      | Err error =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok] at step
    · cases Result.ok_injective step

structure BlockTyping (p : ssa.SsaProgram) (f : ssa.SsaFunction) (fid : U32)
    (block : ssa.SsaBlock) (index : Usize) : Prop where
  id : block.id.val = index.val
  instructions : ∀ (i : Usize) instr, block.instrs.val[i.val]? = some instr →
    opt.wf.Ctx.instr { p, f, fid } instr = ok (.Ok ())
  terminator : opt.wf.Ctx.term { p, f, fid } block.term = ok (.Ok ())

theorem block_typing {p : ssa.SsaProgram} {f : ssa.SsaFunction} {fid : U32}
    {block : ssa.SsaBlock} {index : Usize}
    (accepted : opt.wf.check_block p f fid block index = ok (.Ok ())) :
    BlockTyping p f fid block index := by
  simp only [opt.wf.check_block, ssa.block_id_matches_index, lift, bind_ok] at accepted
  split at accepted
  · rename_i id
    obtain ⟨result, checked, accepted⟩ := (bind_eq_ok _ _ _).mp accepted
    cases result with
    | Ok acceptedInstructions =>
      cases acceptedInstructions
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at accepted
      refine ⟨by
          have eq : UScalar.cast .Usize block.id = index := by simpa using id
          simpa using congrArg UScalar.val eq,
        fun i instr found => instructions_checked checked i instr ?_, accepted⟩
      simpa using found
    | Err error =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok] at accepted
  · simp [bind_eq_ok] at accepted

/-- The arenas and the actual dominance scan used on acceptance of a function. -/
structure FunctionChecks (p : ssa.SsaProgram) (index : Usize) (f : ssa.SsaFunction) : Prop where
  id : f.id = UScalar.cast .U32 index
  entry : ∃ entry, f.blocks.val[0]? = some entry ∧
    entry.params.val.length = f.param_types.val.length ∧
    ssa.check_entry_param_types f = ok 0#u8
  blocks : ∀ (i : Usize) block, f.blocks.val[i.val]? = some block →
    BlockTyping p f f.id block i
  definitions : ∃ defs cfg endIndex,
    opt.cfg.def_sites f = ok defs ∧ defs.val.length = f.val_types.val.length ∧
    opt.wf.check_function_loop0 defs 0#usize = ok endIndex ∧
    defs.val.length ≤ endIndex.val ∧ opt.cfg.build_seg f = ok cfg ∧
    opt.wf.check_function_loop1 f.id f.mod_atom f.fun_atom f.arity f.conv
      f.param_types f.ret_types f.blocks f.val_types defs cfg (alloc.vec.Vec.new ssa.ValId)
      .None 0#usize = ok .None
  bsCtxNoEscape : ∃ cfg, opt.cfg.build_seg f = ok cfg ∧
    opt.wf.check_bs_ctx_no_escape p f cfg f.id = ok (.Ok ())

theorem function_checks {p : ssa.SsaProgram} {index : Usize}
    (accepted : opt.wf.check_function p index = ok (.Ok ())) :
    ∃ f, p.functions.val[index.val]? = some f ∧ FunctionChecks p index f := by
  simp only [opt.wf.check_function] at accepted
  obtain ⟨f, read, accepted⟩ := (bind_eq_ok _ _ _).mp accepted
  have ⟨inRange, fetched⟩ := vidx_ok _ _ _ read
  refine ⟨f, ?_, ?_⟩
  · rw [List.getElem?_eq_getElem inRange, ← fetched]
  simp only [lift, bind_ok] at accepted
  split at accepted
  · simp [bind_eq_ok] at accepted
  rename_i different
  have id : f.id = UScalar.cast .U32 index := UScalar.eq_of_val_eq (by simpa using different)
  obtain ⟨entryCode, entryOk, accepted⟩ := (bind_eq_ok _ _ _).mp accepted
  split at accepted
  · unfold ssa.check_entry_structure at entryOk
    simp only [alloc.vec.Vec.is_empty, bind_ok] at entryOk
    split at entryOk
    · rw [bind_eq_ok] at entryOk
      obtain ⟨hdr, hhdr, entryOk⟩ := entryOk
      simp at hhdr; subst hhdr
      simp [ssa.ENTRY_NO_BLOCKS, ssa.ENTRY_OK] at entryOk
      exact absurd entryOk (by decide)
    · rename_i notEmpty
      have hasEntry : 0 < f.blocks.val.length := by
        have : f.blocks.val.length ≠ 0 := by simpa using notEmpty
        omega
      rw [bind_eq_ok] at entryOk
      obtain ⟨hdr, hhdr, entryOk⟩ := entryOk
      rw [bind_eq_ok] at hhdr
      obtain ⟨entry, readEntry, hhdr⟩ := hhdr
      obtain ⟨_, entryValue⟩ := vidx_ok _ _ _ readEntry
      have hhdr0 : hdr = ssa.ENTRY_OK := by
        split at hhdr
        · simp at hhdr; subst hhdr
          simp [ssa.ENTRY_PARAM_ARITY, ssa.ENTRY_OK] at entryOk
          exact absurd entryOk (by decide)
        · simp at hhdr; exact hhdr.symm
      have count : entry.params.val.length = f.param_types.val.length := by
        split at hhdr
        · simp at hhdr; subst hhdr; simp [ssa.ENTRY_PARAM_ARITY, ssa.ENTRY_OK] at hhdr0
        · rename_i arity
          simp only [bne_iff_ne, ne_eq, not_not] at arity
          simpa [alloc.vec.Vec.len_val] using congrArg UScalar.val arity
      simp only [hhdr0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at entryOk
      obtain ⟨blocks, checked, accepted⟩ := (bind_eq_ok _ _ _).mp accepted
      cases blocks with
      | Err error =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at accepted
      | Ok checkedBlocks =>
        cases checkedBlocks
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at accepted
        obtain ⟨defs, definitionSites, accepted⟩ := (bind_eq_ok _ _ _).mp accepted
        split at accepted
        · simp [bind_eq_ok] at accepted
        rename_i defsCount
        obtain ⟨endIndex, scanned, accepted⟩ := (bind_eq_ok _ _ _).mp accepted
        split at accepted
        · simp [bind_eq_ok] at accepted
        rename_i allScanned
        obtain ⟨cfg, built, accepted⟩ := (bind_eq_ok _ _ _).mp accepted
        obtain ⟨issue, dominated, accepted⟩ := (bind_eq_ok _ _ _).mp accepted
        cases issue with
        | Instruction => simp [bind_eq_ok] at accepted
        | Terminator => simp [bind_eq_ok] at accepted
        | None =>
          refine ⟨id, ⟨entry, ?_, count, entryOk⟩, ?_, ⟨defs, cfg, endIndex, definitionSites,
            by simpa using defsCount, scanned, by simpa using allScanned, built, dominated⟩,
            ⟨cfg, built, ?_⟩⟩
          · simpa using (List.getElem?_eq_some_iff.mpr ⟨hasEntry, entryValue.symm⟩)
          · intro i block found
            rw [id]
            exact block_typing (blocks_checked checked i block found)
          · rwa [id]
  all_goals simp [bind_eq_ok] at accepted

theorem program_function_checks {p : ssa.SsaProgram} {index : Usize} {f : ssa.SsaFunction}
    (accepted : opt.wf.check_program p = ok (.Ok ()))
    (found : p.functions.val[index.val]? = some f) : FunctionChecks p index f := by
  obtain ⟨actual, fetched, checks⟩ := function_checks
    ((program_checks accepted).1 index (List.getElem?_eq_some_iff.mp found).1)
  exact Option.some.inj (fetched.symm.trans found) ▸ checks

/-- If the definition-site scan reaches the end then every slot has at most
one definition. The slot can still be undefined if it is unused. -/
theorem no_duplicate_defs {defs : alloc.vec.Vec opt.cfg.DefSite} {last : Usize}
    (scanned : opt.wf.check_function_loop0 defs 0#usize = ok last)
    (complete : defs.val.length ≤ last.val) :
    ∀ (i : Usize), defs.val[i.val]? ≠ some .Multi := by
  unfold opt.wf.check_function_loop0 at scanned
  have covered := loop_partial _
    (fun cursor : Usize => ∀ (i : Usize), i.val < cursor.val → defs.val[i.val]? ≠ some .Multi)
    (fun endIndex : Usize => ∀ (i : Usize), i.val < endIndex.val → defs.val[i.val]? ≠ some .Multi)
    ?_ 0#usize (by intro i inside; simp at inside) _ scanned
  · intro i duplicate
    have inside := (List.getElem?_eq_some_iff.mp duplicate).1
    exact covered i (by omega) duplicate
  · intro cursor checked
    constructor
    · intro endIndex stopped
      simp only [opt.wf.check_function_loop0.body] at stopped
      have same : cursor = endIndex := by
        split at stopped
        · obtain ⟨_, _, stopped⟩ := (bind_eq_ok _ _ _).mp stopped
          obtain ⟨_, _, stopped⟩ := (bind_eq_ok _ _ _).mp stopped
          split at stopped
          · simp [bind_eq_ok] at stopped
          · cases Result.ok_injective stopped
            rfl
        · cases Result.ok_injective stopped
          rfl
      exact same ▸ checked
    · intro next advanced i inside
      simp only [opt.wf.check_function_loop0.body] at advanced
      split at advanced
      · obtain ⟨site, read, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
        obtain ⟨different, compared, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
        split at advanced
        · rename_i notMulti
          obtain ⟨newIndex, moved, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
          cases Result.ok_injective advanced
          have nextIndex := add1_ok _ _ moved
          by_cases equal : i.val = cursor.val
          · intro found
            have same : i = cursor := UScalar.eq_of_val_eq equal
            subst i
            obtain ⟨inRange, atIndex⟩ := vidx_ok _ _ _ read
            rw [List.getElem?_eq_getElem inRange, ← atIndex] at found
            cases Option.some.inj found
            simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
              opt.cfg.DefSite.Insts.CoreCmpPartialEqDefSite.eq] at compared
            rw [notMulti] at compared
            cases compared
          · exact checked i (by omega)
        · cases Result.ok_injective advanced
      · cases Result.ok_injective advanced

/-- Every value consumed at a successful use site has an in-range definition
that the production segmented CFG regards as available at that position. -/
theorem uses_available {f : ssa.SsaFunction} {defs : Slice opt.cfg.DefSite}
    {cfg : opt.cfg.SegCfg} {uses : Slice ssa.ValId} {block pos : U32}
    (checked : opt.wf.all_dominated f defs cfg uses block pos = ok true) :
    ∀ (i : Nat) value, uses.val[i]? = some value →
      ∃ site, defs.val[(UScalar.cast .Usize value).val]? = some site ∧
        opt.cfg.SegCfg.available cfg f site block pos = ok true := by
  unfold opt.wf.all_dominated opt.wf.all_dominated_loop at checked
  have covered := accepted_scan _ (fun state : Bool × Usize => state.2.val) Prod.fst id
    uses.val.length
    (fun i => ∀ value, uses.val[i]? = some value →
      ∃ site, defs.val[(UScalar.cast .Usize value).val]? = some site ∧
        opt.cfg.SegCfg.available cfg f site block pos = ok true) ?_ ?_ checked rfl
  · intro i value found
    exact covered.2 i (Nat.zero_le _) (List.getElem?_eq_some_iff.mp found).1 value found
  · rintro ⟨valid, i⟩ result stopped
    simp only [opt.wf.all_dominated_loop.body] at stopped
    split at stopped
    · simp [bind_eq_ok, lift, bind_ok] at stopped
    · rename_i outside
      cases Result.ok_injective stopped
      exact ⟨rfl, by simpa using outside⟩
  · rintro ⟨valid, i⟩ ⟨nextValid, nextIndex⟩ advanced
    simp only [opt.wf.all_dominated_loop.body] at advanced
    split at advanced
    · rename_i inside
      obtain ⟨value, read, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      simp only [lift, bind_ok] at advanced
      obtain ⟨validAtUse, available, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      obtain ⟨newIndex, moved, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      cases Result.ok_injective advanced
      refine ⟨add1_ok _ _ moved, by simpa using inside, fun good => ?_⟩
      change nextValid = true at good
      subst nextValid
      split at available
      · cases Result.ok_injective available
      · obtain ⟨site, readSite, available⟩ := (bind_eq_ok _ _ _).mp available
        obtain ⟨dominates, checkedSite, available⟩ := (bind_eq_ok _ _ _).mp available
        cases dominates
        · simp at available
        · have priorValid : valid = true := by simpa using Result.ok_injective available
          refine ⟨priorValid, fun actual found => ?_⟩
          have same := Option.some.inj ((slice_read read).symm.trans found)
          subst actual
          exact ⟨site, slice_read readSite, checkedSite⟩
    · cases Result.ok_injective advanced

def BlockDominanceScan (f : ssa.SsaFunction) (defs : Slice opt.cfg.DefSite)
    (cfg : opt.cfg.SegCfg) (i : Usize) : Prop :=
  ∃ before after, opt.wf.block_dominance f defs cfg before i = ok (.None, after)

private theorem checked_block_dominance {f : ssa.SsaFunction}
    {defs : alloc.vec.Vec opt.cfg.DefSite} {cfg : opt.cfg.SegCfg}
    (scanned : opt.wf.check_function_loop1 f.id f.mod_atom f.fun_atom f.arity f.conv
      f.param_types f.ret_types f.blocks f.val_types defs cfg (alloc.vec.Vec.new ssa.ValId)
      .None 0#usize = ok .None) :
    ∀ (i : Usize), i.val < f.blocks.val.length → BlockDominanceScan f (alloc.vec.Vec.deref defs) cfg i := by
  unfold opt.wf.check_function_loop1 at scanned
  refine loop_partial _
    (fun state : alloc.vec.Vec ssa.ValId × opt.wf.DominanceIssue × Usize =>
      state.2.1 = .None → ∀ (i : Usize), i.val < state.2.2.val →
        BlockDominanceScan f (alloc.vec.Vec.deref defs) cfg i)
    (fun issue => issue = .None → ∀ (i : Usize), i.val < f.blocks.val.length →
      BlockDominanceScan f (alloc.vec.Vec.deref defs) cfg i) ?_ _
    (by intro _ i inside; simp at inside) _ scanned rfl
  rintro ⟨uses, issue, cursor⟩ prior
  constructor
  · intro result stopped success
    simp only [opt.wf.check_function_loop1.body] at stopped
    split at stopped
    · subst result
      cases issue <;> simp [opt.wf.DominanceIssue.Insts.CoreCmpPartialEqDominanceIssue.eq,
        opt.wf.DominanceIssue.read_discriminant, bind_eq_ok] at stopped
    · rename_i complete
      cases Result.ok_injective stopped
      have enough : f.blocks.val.length ≤ cursor.val := by simpa using complete
      exact fun i inside => prior success i (show i.val < cursor.val by omega)
  · rintro ⟨after, nextIssue, nextIndex⟩ advanced success i inPrior
    change nextIssue = .None at success
    change i.val < nextIndex.val at inPrior
    simp only [opt.wf.check_function_loop1.body] at advanced
    split at advanced
    · cases issue with
      | Instruction =>
        simp [opt.wf.DominanceIssue.Insts.CoreCmpPartialEqDominanceIssue.eq,
          opt.wf.DominanceIssue.read_discriminant] at advanced
      | Terminator =>
        simp [opt.wf.DominanceIssue.Insts.CoreCmpPartialEqDominanceIssue.eq,
          opt.wf.DominanceIssue.read_discriminant] at advanced
      | None =>
        simp only [opt.wf.DominanceIssue.Insts.CoreCmpPartialEqDominanceIssue.eq,
          bind_ok, decide_true, ite_true] at advanced
        obtain ⟨⟨_, _⟩, checked, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
        obtain ⟨_, moved, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
        cases Result.ok_injective advanced
        have nextVal := add1_ok _ _ moved
        by_cases equal : i.val = cursor.val
        · have same : i = cursor := UScalar.eq_of_val_eq equal
          subst i
          exact ⟨uses, after, success ▸ checked⟩
        · exact prior rfl i (show i.val < cursor.val by omega)
    · cases Result.ok_injective advanced

/-- A successful program check visits every block in the CFG dominance scan
using the same definition table it checked for duplicates. -/
theorem program_dominance_scan {p : ssa.SsaProgram} {index : Usize} {f : ssa.SsaFunction}
    (accepted : opt.wf.check_program p = ok (.Ok ()))
    (found : p.functions.val[index.val]? = some f) :
    ∃ defs cfg,
      opt.cfg.def_sites f = ok defs ∧ defs.val.length = f.val_types.val.length ∧
      (∀ i : Usize, defs.val[i.val]? ≠ some .Multi) ∧ opt.cfg.build_seg f = ok cfg ∧
      ∀ (i : Usize), i.val < f.blocks.val.length →
        BlockDominanceScan f (alloc.vec.Vec.deref defs) cfg i := by
  obtain ⟨defs, cfg, _, sites, count, scanned, complete, built, dominated⟩ :=
    (program_function_checks accepted found).definitions
  exact ⟨defs, cfg, sites, count, no_duplicate_defs scanned complete, built,
    checked_block_dominance dominated⟩

def AvailableUses (f : ssa.SsaFunction) (defs : Slice opt.cfg.DefSite) (cfg : opt.cfg.SegCfg)
    (block pos : U32) (uses : alloc.vec.Vec ssa.ValId) : Prop :=
  ∀ (i : Nat) value, uses.val[i]? = some value →
    ∃ site, defs.val[(UScalar.cast .Usize value).val]? = some site ∧
      opt.cfg.SegCfg.available cfg f site block pos = ok true

/-- An available definition is a parameter or an instruction result. -/
theorem available_definition {f : ssa.SsaFunction} {cfg : opt.cfg.SegCfg}
    {site : opt.cfg.DefSite} {block pos : U32}
    (available : opt.cfg.SegCfg.available cfg f site block pos = ok true) :
    ∃ block slot, site = .Param block slot ∨ site = .Instr block slot := by
  cases site with
  | Undef => simp [opt.cfg.SegCfg.available, bind_eq_ok] at available
  | Multi => simp [opt.cfg.SegCfg.available, bind_eq_ok] at available
  | Param block slot => exact ⟨block, slot, .inl rfl⟩
  | Instr block slot => exact ⟨block, slot, .inr rfl⟩

def InstructionUses (f : ssa.SsaFunction) (defs : Slice opt.cfg.DefSite)
    (cfg : opt.cfg.SegCfg) (index : Usize) (block : ssa.SsaBlock) (pos : Usize) : Prop :=
  ∀ instr, block.instrs.val[pos.val]? = some instr →
    ∃ uses, opt.ir.instr_uses instr (alloc.vec.Vec.new ssa.ValId) = ok uses ∧
      AvailableUses f defs cfg (UScalar.cast .U32 index) (UScalar.cast .U32 pos) uses

private theorem instruction_dominance {f : ssa.SsaFunction} {defs : Slice opt.cfg.DefSite}
    {cfg : opt.cfg.SegCfg} {index : Usize} {block : ssa.SsaBlock}
    {before after : alloc.vec.Vec ssa.ValId} {instrs : alloc.vec.Vec ssa.SsaInstr} {term : ssa.SsaTerm}
    (scanned : opt.wf.block_dominance_loop f.id f.mod_atom f.fun_atom f.arity f.conv f.param_types
      f.ret_types f.blocks f.val_types defs cfg before index block 0#usize true =
      ok (after, instrs, term, true)) :
    instrs = block.instrs ∧ term = block.term ∧
      ∀ (i : Usize), i.val < block.instrs.val.length → InstructionUses f defs cfg index block i := by
  unfold opt.wf.block_dominance_loop at scanned
  have covered := loop_partial _
    (fun state : alloc.vec.Vec ssa.ValId × Usize × Bool =>
      state.2.2 = true → ∀ (i : Usize), i.val < state.2.1.val →
        InstructionUses f defs cfg index block i)
    (fun result : alloc.vec.Vec ssa.ValId × alloc.vec.Vec ssa.SsaInstr × ssa.SsaTerm × Bool =>
      result.2.1 = block.instrs ∧ result.2.2.1 = block.term ∧
        (result.2.2.2 = true → ∀ (i : Usize), i.val < block.instrs.val.length →
          InstructionUses f defs cfg index block i)) ?_ _
    (by intro _ i inside; simp at inside) _ scanned
  · exact ⟨covered.1, covered.2.1, covered.2.2 rfl⟩
  · rintro ⟨uses, cursor, valid⟩ prior
    constructor
    · intro result stopped
      simp only [opt.wf.block_dominance_loop.body] at stopped
      split at stopped
      · split at stopped
        · simp [bind_eq_ok, lift, bind_ok] at stopped
        · rename_i invalid
          cases Result.ok_injective stopped
          exact ⟨rfl, rfl, fun success => False.elim (invalid success)⟩
      · rename_i complete
        cases Result.ok_injective stopped
        have enough : block.instrs.val.length ≤ cursor.val := by simpa using complete
        exact ⟨rfl, rfl, fun success i inside => prior success i (show i.val < cursor.val by omega)⟩
    · rintro ⟨nextUses, nextIndex, nextValid⟩ advanced success i inside
      change nextValid = true at success
      change i.val < nextIndex.val at inside
      simp only [opt.wf.block_dominance_loop.body] at advanced
      split at advanced
      · split at advanced
        · rename_i passed
          simp only [alloc.vec.Vec.clear, lift, bind_ok] at advanced
          obtain ⟨instr, read, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
          obtain ⟨used, collected, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
          obtain ⟨validAtUse, dominates, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
          obtain ⟨_, moved, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
          cases Result.ok_injective advanced
          have nextVal := add1_ok _ _ moved
          by_cases equal : i.val = cursor.val
          · have same : i = cursor := UScalar.eq_of_val_eq equal
            subst i
            intro actual found
            obtain ⟨inRange, atIndex⟩ := vidx_ok _ _ _ read
            rw [List.getElem?_eq_getElem inRange, ← atIndex] at found
            cases Option.some.inj found
            refine ⟨nextUses, collected, fun j value usedAt => ?_⟩
            exact uses_available (success ▸ dominates) j value (by simpa using usedAt)
          · exact prior passed i (show i.val < cursor.val by omega)
        · cases Result.ok_injective advanced
      · cases Result.ok_injective advanced

/-- For a reachable block, a successful dominance scan covers the uses
collected from each instruction and from the terminator. -/
theorem reachable_block_uses {f : ssa.SsaFunction} {defs : Slice opt.cfg.DefSite}
    {cfg : opt.cfg.SegCfg} {index : Usize} {block : ssa.SsaBlock}
    (scan : BlockDominanceScan f defs cfg index)
    (reachable : opt.cfg.SegCfg.block_reachable cfg index = ok true)
    (found : f.blocks.val[index.val]? = some block) :
    (∀ (i : Usize), i.val < block.instrs.val.length → InstructionUses f defs cfg index block i) ∧
      ∃ uses, opt.ir.term_uses block.term (alloc.vec.Vec.new ssa.ValId) = ok uses ∧
        AvailableUses f defs cfg (UScalar.cast .U32 index)
          (UScalar.cast .U32 (alloc.vec.Vec.len block.instrs)) uses := by
  obtain ⟨before, after, checked⟩ := scan
  simp only [opt.wf.block_dominance, reachable, bind_ok, ite_true] at checked
  obtain ⟨actual, read, checked⟩ := (bind_eq_ok _ _ _).mp checked
  obtain ⟨inRange, atIndex⟩ := vidx_ok _ _ _ read
  rw [List.getElem?_eq_getElem inRange, ← atIndex] at found
  cases Option.some.inj found
  obtain ⟨⟨_, instrs, term, valid⟩, scanned, checked⟩ := (bind_eq_ok _ _ _).mp checked
  simp only [alloc.vec.Vec.clear, bind_ok] at checked
  obtain ⟨uses, collected, checked⟩ := (bind_eq_ok _ _ _).mp checked
  split at checked
  · rename_i passed
    simp only [lift, bind_ok] at checked
    obtain ⟨_, dominated, checked⟩ := (bind_eq_ok _ _ _).mp checked
    split at checked
    · rename_i termPassed
      obtain ⟨rfl, rfl, instructions⟩ := instruction_dominance (passed ▸ scanned)
      refine ⟨instructions, uses, collected, fun i value usedAt => ?_⟩
      exact uses_available (termPassed ▸ dominated) i value (by simpa using usedAt)
    · cases Result.ok_injective checked
  · cases Result.ok_injective checked

/-- Program acceptance establishes dominance for each use in each reachable
block of a stored function, relative to its extracted segmented CFG. -/
theorem program_reachable_uses {p : ssa.SsaProgram} {index : Usize} {f : ssa.SsaFunction}
    (accepted : opt.wf.check_program p = ok (.Ok ()))
    (found : p.functions.val[index.val]? = some f) :
    ∃ defs cfg, opt.cfg.def_sites f = ok defs ∧ opt.cfg.build_seg f = ok cfg ∧
      defs.val.length = f.val_types.val.length ∧
      ∀ (i : Usize) block, f.blocks.val[i.val]? = some block →
        opt.cfg.SegCfg.block_reachable cfg i = ok true →
        (∀ (j : Usize), j.val < block.instrs.val.length →
          InstructionUses f (alloc.vec.Vec.deref defs) cfg i block j) ∧
        ∃ uses, opt.ir.term_uses block.term (alloc.vec.Vec.new ssa.ValId) = ok uses ∧
          AvailableUses f (alloc.vec.Vec.deref defs) cfg (UScalar.cast .U32 i)
            (UScalar.cast .U32 (alloc.vec.Vec.len block.instrs)) uses := by
  obtain ⟨defs, cfg, sites, count, _, built, scanned⟩ := program_dominance_scan accepted found
  refine ⟨defs, cfg, sites, built, count, fun i _ atIndex reachable => ?_⟩
  exact reachable_block_uses (scanned i (List.getElem?_eq_some_iff.mp atIndex).1) reachable atIndex

end BeamcProofs.Opt.Extracted.WellFormed
