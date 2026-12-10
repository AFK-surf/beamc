import BeamcProofs.Opt.FullPassSound.Fold.NumericEdges
import BeamcProofs.Opt.FullPassSound.Fold.ReplayFacts

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa Extracted Gvn
open CoreToFullSsa (blockPc operand)
open BeamcProofs.Ssa (bind_eq_ok)

/-- Every reachable value read in scope satisfies `NumericFactRepresentation`
for the fact stored in `vals` at function `fi`. -/
def NumericFactsTable {program : Program} {f : ssa.SsaFunction} {base : Nat}
    (code : ReferenceFunctionCode program f base) (runtime : Runtime World)
    (fi : Usize) (vals : FactRows) : Prop :=
  ∀ {row : alloc.vec.Vec witness.ValFact} {id : ssa.ValId} {value : FullVal},
    vals.val[fi.val]? = some row →
    ReferenceSlotValues code runtime fi fi.val id.val value →
    NumericFactRepresentation f.val_types.val[id.val]? (FactsCheckProofs.getP row.val id) value

/-- Value `id` has a non-`Any` fact in `facts` at function `fi`. -/
def HasKnownFact (facts : opt.facts.Facts) (fi : Usize) (id : ssa.ValId) : Prop :=
  ∃ row, facts.vals.val[fi.val]? = some row ∧ FactsCheckProofs.getP row.val id ≠ .Any

/-- When a destination of `BoxI64`, `CmpEq`/`CmpLt`, or unchecked arithmetic
carries a non-`Any` fact, its operands also carry non-`Any` facts in `facts`. -/
structure MaterializedOperandsKnown (f : ssa.SsaFunction) (fi : Usize) (facts : opt.facts.Facts) : Prop where
  box : ∀ {block : ssa.SsaBlock} {dst src : ssa.ValId},
    block ∈ f.blocks.val → .BoxI64 dst src ∈ block.instrs.val →
    HasKnownFact facts fi dst → HasKnownFact facts fi src
  compare : ∀ {block : ssa.SsaBlock} {dst lhs rhs : ssa.ValId} {eq : Bool},
    block ∈ f.blocks.val → (if eq then .CmpEq dst lhs rhs else .CmpLt dst lhs rhs) ∈ block.instrs.val →
    HasKnownFact facts fi dst →
    HasKnownFact facts fi lhs ∧ HasKnownFact facts fi rhs
  rawArithmetic : ∀ {block : ssa.SsaBlock} {op : I64Op} {dst lhs rhs : ssa.ValId},
    block ∈ f.blocks.val → arithmeticInstruction op dst lhs rhs none ∈ block.instrs.val →
    HasKnownFact facts fi dst →
    HasKnownFact facts fi lhs ∧ HasKnownFact facts fi rhs

private theorem stored_fact_of_val {facts : opt.facts.Facts} {fi : Usize} {id : ssa.ValId}
    {fact : witness.ValFact} (read : opt.facts.Facts.val facts fi id = ok fact) :
    ∃ row, facts.vals.val[fi.val]? = some row ∧
      FactsCheckProofs.getP row.val id = fact := by
  unfold opt.facts.Facts.val at read
  rw [bind_eq_ok] at read
  obtain ⟨row, atRow, atVal⟩ := read
  rw [FactsCheckProofs.get_eq, FactsCheckProofs.deref_val] at atVal
  exact ⟨row, vector_index.mp atRow, Result.ok_injective atVal⟩

private theorem has_known_fact_of_val {facts : opt.facts.Facts} {fi : Usize} {id : ssa.ValId}
    {fact : witness.ValFact} (read : opt.facts.Facts.val facts fi id = ok fact)
    (neAny : fact ≠ .Any) : HasKnownFact facts fi id := by
  obtain ⟨row, atRow, getEq⟩ := stored_fact_of_val read
  exact ⟨row, atRow, by rwa [getEq]⟩

private theorem arith_proven_small_operands {op : U8} {left right res : witness.ValFact}
    (proven : opt.facts.arith_proven_small op left right = ok (some res)) :
    (∃ al ah, left = .SmallInt al ah) ∧ (∃ bl bh, right = .SmallInt bl bh) := by
  unfold opt.facts.arith_proven_small at proven
  cases left <;> simp only [FactsProofs.int_range_eq, bind_ok] at proven
  all_goals try solve | cases Result.ok_injective proven
  case SmallInt al ah =>
    cases right
    case SmallInt bl bh => exact ⟨⟨al, ah, rfl⟩, ⟨bl, bh, rfl⟩⟩
    all_goals
      simp only [FactsProofs.int_range_eq, bind_ok] at proven
      cases Result.ok_injective proven

private theorem cleared_overflow_operands {fi : Usize} {facts : opt.facts.Facts}
    {op : I64Op} {dst lhs rhs : ssa.ValId} {failure : ssa.BlockId} {new : ssa.SsaInstr}
    (cleared : ClearedOverflow fi facts (arithmeticInstruction op dst lhs rhs (some failure)) new) :
    (∃ al ah, opt.facts.Facts.val facts fi lhs = ok (.SmallInt al ah)) ∧
    (∃ bl bh, opt.facts.Facts.val facts fi rhs = ok (.SmallInt bl bh)) := by
  cases op <;> cases cleared
  all_goals
    rename_i checked
    obtain ⟨left, right, result, leftAt, rightAt, proven⟩ := checked
    obtain ⟨⟨al, ah, rfl⟩, ⟨bl, bh, rfl⟩⟩ := arith_proven_small_operands proven
    exact ⟨⟨al, ah, leftAt⟩, ⟨bl, bh, rightAt⟩⟩

private theorem constant_from_fact_ne_any {dst : ssa.ValId} {fact : witness.ValFact} {new : ssa.SsaInstr}
    (constant : ConstantFromFact dst fact new) : fact ≠ .Any := by
  intro eq
  subst fact
  cases new <;> simp [ConstantFromFact] at constant

private theorem folded_instruction_materialized {atoms : Slice String} {facts : opt.facts.Facts}
    {fi : Usize} {f : ssa.SsaFunction} {old new : ssa.SsaInstr} {dst : ssa.ValId} {fact : witness.ValFact}
    (folded : FoldedInstruction atoms facts fi f old new)
    (defined : foldDestination old = some dst)
    (constant : ConstantFromFact dst fact new) :
    opt.fold.fold_instr f fi facts old = ok (some new) := by
  obtain ⟨intrinsic, result, inlined, ran, rfl⟩ := folded
  have noInline : intrinsic = none := by
    cases old <;> simp [foldDestination] at defined
    all_goals exact (Result.ok_injective inlined).symm
  subst noInline
  cases result with
  | some produced => exact ran
  | none =>
    cases old <;> simp [foldDestination] at defined <;> simp [ConstantFromFact] at constant

/-- Discharge `boxedArithmeticOperands`, `rawMaterialization`, and
`otherMaterialization` in `FoldReplayLocalChecks` from static integer typing,
the proved value facts, and `NumericFactsTable` + `MaterializedOperandsKnown`. -/
theorem FoldReplayLocalChecks.of_numeric_reps
    {input output : ssa.SsaProgram} {fi : Usize} {initial final : opt.facts.Facts} {useExec : Bool}
    {run : FoldExecution input output fi initial final useExec} {source target : Program}
    {lowered : LinkedFold run source target} {runtime : Runtime World}
    (types : FoldIntegerWf lowered.edit.original)
    (verified : ssa.verify.verify_code lowered.edit.original = ok 0#u8)
    (rowFit : lowered.edit.original.blocks.val.length ≤ 2 ^ 32)
    (codeFit : instructionCount lowered.edit.original.blocks.val < 2 ^ 32)
    (edgesFit : ∀ g, ssa.verify.build_segments lowered.edit.original = ok g → g.slist.val.length < 2 ^ 32)
    (rawConditions : PrunedConditionsAreRaw lowered runtime)
    (readsDefined : ReferenceReadsDefined lowered.code.original runtime)
    (values : ValueFacts (ReferenceSlotValues lowered.code.original runtime fi) final.vals)
    (numeric : NumericFactsTable lowered.code.original runtime fi final.vals)
    (operandsKnown : MaterializedOperandsKnown lowered.edit.original fi final) :
    FoldReplayLocalChecks lowered runtime := by
  have boxedArith :
      ∀ {state : State World} {initialProcess : Process World} {args : List FullVal}
        {row : Usize} {column : Nat} {block : ssa.SsaBlock} {old new : ssa.SsaInstr}
        {dst lhs rhs : ssa.ValId} {op : I64Op} {failure : ssa.BlockId} {left right : FullVal},
        ProgramReachable runtime source state →
        ReachableReferenceRun lowered.code.original.cfg runtime source initialProcess args state.stack state →
        state.frame.point.pc = blockPc lowered.edit.original lowered.edit.referenceBase row.val + column →
        lowered.edit.original.blocks.val[row.val]? = some block →
        block.instrs.val[column]? = some old →
        ClearedOverflow fi final old new →
        old = arithmeticInstruction op dst lhs rhs (some failure) →
        lowered.edit.original.val_types.val[dst.val]? ≠ some .I64 →
        (operand lowered.code.original.entry.params.val lhs).read state.frame.regs = some left →
        (operand lowered.code.original.entry.params.val rhs).read state.frame.regs = some right →
        ∃ a b : Int, left = .int a ∧ right = .int b := by
    intro state initialProcess args row column block old new dst lhs rhs op failure left right
      reached walk pc rowAt oldAt cleared shape notRaw readLeft readRight
    subst old
    obtain ⟨slotTy, lhsTy, rhsTy⟩ := types.arithmetic (List.mem_of_getElem? rowAt) (List.mem_of_getElem? oldAt)
    have dstTerm : lowered.edit.original.val_types.val[dst.val]? = some .Term :=
      slotTy.resolve_right notRaw
    rw [dstTerm] at lhsTy rhsTy
    obtain ⟨actual, _, compiled⟩ := lowered.code.original.instruction_at rowAt oldAt
    obtain ⟨exit, bodyEq⟩ := reference_arithmetic_body compiled
    have leftScope : ReferenceValueInScope lowered.code.original lhs state.frame.point.pc := by
      rw [pc]
      apply lowered.code.original.instruction_reads_scope (BeamcProofs.Opt.Preserve.VerifiedFacts.of_verify verified) codeFit edgesFit rowAt oldAt compiled
      rw [bodyEq]; exact List.mem_cons_self
    have rightScope : ReferenceValueInScope lowered.code.original rhs state.frame.point.pc := by
      rw [pc]
      apply lowered.code.original.instruction_reads_scope (BeamcProofs.Opt.Preserve.VerifiedFacts.of_verify verified) codeFit edgesFit rowAt oldAt compiled
      rw [bodyEq]; exact List.mem_cons_of_mem _ List.mem_cons_self
    obtain ⟨⟨al, ah, leftFact⟩, ⟨bl, bh, rightFact⟩⟩ := cleared_overflow_operands cleared
    obtain ⟨lRow, lRowAt, lGet⟩ := stored_fact_of_val leftFact
    obtain ⟨rRow, rRowAt, rGet⟩ := stored_fact_of_val rightFact
    have lObs : ReferenceSlotValues lowered.code.original runtime fi fi.val lhs.val left :=
      ⟨rfl, lhs, initialProcess, args, state.stack, state, rfl, reached, walk, leftScope, readLeft⟩
    have rObs : ReferenceSlotValues lowered.code.original runtime fi fi.val rhs.val right :=
      ⟨rfl, rhs, initialProcess, args, state.stack, state, rfl, reached, walk, rightScope, readRight⟩
    have lGamma := values.function_fact leftFact lObs
    have rGamma := values.function_fact rightFact rObs
    have lRep := numeric lRowAt lObs
    rw [lGet] at lRep
    have rRep := numeric rRowAt rObs
    rw [rGet] at rRep
    obtain ⟨a, rfl⟩ := lRep.boxed lhsTy lGamma
    obtain ⟨b, rfl⟩ := rRep.boxed rhsTy rGamma
    exact ⟨a, b, rfl, rfl⟩
  refine ⟨boxedArith, ?_, ?_, verified, rowFit, codeFit, edgesFit, rawConditions⟩
  · -- rawMaterialization
    intro state initialProcess args row column block new op dst lhs rhs fact left right
      reached walk pc rowAt oldAt rawDst _ dstVal constant readLeft readRight
    obtain ⟨_, lhsTy, rhsTy⟩ := types.arithmetic (List.mem_of_getElem? rowAt) (List.mem_of_getElem? oldAt)
    rw [rawDst] at lhsTy rhsTy
    obtain ⟨actual, _, compiled⟩ := lowered.code.original.instruction_at rowAt oldAt
    obtain ⟨exit, bodyEq⟩ := reference_arithmetic_body compiled
    have leftScope : ReferenceValueInScope lowered.code.original lhs state.frame.point.pc := by
      rw [pc]
      apply lowered.code.original.instruction_reads_scope (BeamcProofs.Opt.Preserve.VerifiedFacts.of_verify verified) codeFit edgesFit rowAt oldAt compiled
      rw [bodyEq]; exact List.mem_cons_self
    have rightScope : ReferenceValueInScope lowered.code.original rhs state.frame.point.pc := by
      rw [pc]
      apply lowered.code.original.instruction_reads_scope (BeamcProofs.Opt.Preserve.VerifiedFacts.of_verify verified) codeFit edgesFit rowAt oldAt compiled
      rw [bodyEq]; exact List.mem_cons_of_mem _ List.mem_cons_self
    have dstNe : HasKnownFact final fi dst :=
      has_known_fact_of_val dstVal (constant_from_fact_ne_any constant)
    obtain ⟨⟨lRow, lRowAt, lNe⟩, ⟨rRow, rRowAt, rNe⟩⟩ := operandsKnown.rawArithmetic
      (List.mem_of_getElem? rowAt) (List.mem_of_getElem? oldAt) dstNe
    have lObs : ReferenceSlotValues lowered.code.original runtime fi fi.val lhs.val left :=
      ⟨rfl, lhs, initialProcess, args, state.stack, state, rfl, reached, walk, leftScope, readLeft⟩
    have rObs : ReferenceSlotValues lowered.code.original runtime fi fi.val rhs.val right :=
      ⟨rfl, rhs, initialProcess, args, state.stack, state, rfl, reached, walk, rightScope, readRight⟩
    obtain ⟨a, rfl⟩ := (numeric lRowAt lObs).raw lhsTy lNe
    obtain ⟨b, rfl⟩ := (numeric rRowAt rObs).raw rhsTy rNe
    exact ⟨a, b, rfl, rfl⟩
  · -- otherMaterialization
    intro state initialProcess args row column block old new dst fact
      reached walk pc rowAt oldAt changed defined dstVal constant notUncheckedRaw
    have foldRun : opt.fold.fold_instr lowered.edit.original fi final old = ok (some new) := by
      rw [lowered.original]
      exact folded_instruction_materialized changed defined constant
    obtain ⟨checked, fromOld, guard⟩ := fold_materialization_guard foldRun constant
    have dstNe : HasKnownFact final fi dst :=
      has_known_fact_of_val dstVal (constant_from_fact_ne_any constant)
    cases guard with
    | @box bdst bsrc =>
      have oldEq : old = .BoxI64 bdst bsrc := by
        rcases fromOld with rfl | cleared
        · rfl
        · cases cleared
      subst old
      cases Option.some.inj defined
      obtain ⟨dstTy, srcTy⟩ := types.box (List.mem_of_getElem? rowAt) (List.mem_of_getElem? oldAt)
      obtain ⟨actual, _, compiled⟩ := lowered.code.original.instruction_at rowAt oldAt
      have srcScope : ReferenceValueInScope lowered.code.original bsrc state.frame.point.pc := by
        rw [pc]
        apply lowered.code.original.instruction_reads_scope (BeamcProofs.Opt.Preserve.VerifiedFacts.of_verify verified) codeFit edgesFit rowAt oldAt compiled
        cases Option.some.inj compiled; exact List.mem_cons_self
      obtain ⟨v, readV⟩ := readsDefined reached walk srcScope
      obtain ⟨sRow, sRowAt, sNe⟩ := operandsKnown.box (List.mem_of_getElem? rowAt) (List.mem_of_getElem? oldAt) dstNe
      have obs : ReferenceSlotValues lowered.code.original runtime fi fi.val bsrc.val v :=
        ⟨rfl, bsrc, initialProcess, args, state.stack, state, rfl, reached, walk, srcScope, readV⟩
      obtain ⟨rawV, rfl⟩ := (numeric sRowAt obs).raw srcTy sNe
      exact .box dstTy readV
    | @unbox udst usrc ufail isInt =>
      have oldEq : old = .UnboxI64 udst usrc ufail := by
        rcases fromOld with rfl | cleared
        · rfl
        · cases cleared
      subst old
      cases Option.some.inj defined
      obtain ⟨dstTy, srcTy⟩ := types.unbox (List.mem_of_getElem? rowAt) (List.mem_of_getElem? oldAt)
      obtain ⟨actual, _, compiled⟩ := lowered.code.original.instruction_at rowAt oldAt
      have srcScope : ReferenceValueInScope lowered.code.original usrc state.frame.point.pc := by
        rw [pc]
        apply lowered.code.original.instruction_reads_scope (BeamcProofs.Opt.Preserve.VerifiedFacts.of_verify verified) codeFit edgesFit rowAt oldAt compiled
        obtain ⟨_, _, shape⟩ := Option.bind_eq_some_iff.mp compiled
        cases Option.some.inj shape; exact List.mem_cons_self
      obtain ⟨v, readV⟩ := readsDefined reached walk srcScope
      obtain ⟨lo, hi, srcFact⟩ := small_fact_of_integer_test isInt
      obtain ⟨sRow, sRowAt, sGet⟩ := stored_fact_of_val srcFact
      have obs : ReferenceSlotValues lowered.code.original runtime fi fi.val usrc.val v :=
        ⟨rfl, usrc, initialProcess, args, state.stack, state, rfl, reached, walk, srcScope, readV⟩
      have sGamma := values.function_fact srcFact obs
      have sRep := numeric sRowAt obs
      rw [sGet] at sRep
      obtain ⟨z, rfl⟩ := sRep.boxed srcTy sGamma
      exact .unbox dstTy readV
    | @comparison cdst clhs crhs eq =>
      have oldEq : old = (if eq then .CmpEq cdst clhs crhs else .CmpLt cdst clhs crhs) := by
        rcases fromOld with rfl | cleared
        · rfl
        · cases eq <;> cases cleared
      subst old
      have dstEq : cdst = dst := by
        cases eq <;> exact Option.some.inj defined
      subst dstEq
      have intSlot := folded_destination_is_integer foldRun defined constant
      obtain ⟨actual, _, compiled⟩ := lowered.code.original.instruction_at rowAt oldAt
      have isPrim : ∃ body, actual = .prim body := by
        cases eq <;> simp only [Bool.false_eq_true, ↓reduceIte, CoreToFullSsa.instr] at compiled
        all_goals
          split at compiled
          · obtain ⟨_, _, shape⟩ := Option.map_eq_some_iff.mp compiled
            exact ⟨_, shape.symm⟩
          · cases compiled
      obtain ⟨body, rfl⟩ := isPrim
      obtain ⟨dstTy, lhsTy, rhsTy, bodyArgs⟩ := lowered_materialized_comparison_types eq compiled intSlot
      have leftScope : ReferenceValueInScope lowered.code.original clhs state.frame.point.pc := by
        rw [pc]
        apply lowered.code.original.instruction_reads_scope (BeamcProofs.Opt.Preserve.VerifiedFacts.of_verify verified) codeFit edgesFit rowAt oldAt compiled
        change operand lowered.code.original.entry.params.val clhs ∈ body.args
        rw [bodyArgs]; exact List.mem_cons_self
      have rightScope : ReferenceValueInScope lowered.code.original crhs state.frame.point.pc := by
        rw [pc]
        apply lowered.code.original.instruction_reads_scope (BeamcProofs.Opt.Preserve.VerifiedFacts.of_verify verified) codeFit edgesFit rowAt oldAt compiled
        change operand lowered.code.original.entry.params.val crhs ∈ body.args
        rw [bodyArgs]; exact List.mem_cons_of_mem _ List.mem_cons_self
      obtain ⟨lv, readL⟩ := readsDefined reached walk leftScope
      obtain ⟨rv, readR⟩ := readsDefined reached walk rightScope
      obtain ⟨⟨lRow, lRowAt, lNe⟩, ⟨rRow, rRowAt, rNe⟩⟩ := operandsKnown.compare (eq := eq)
        (List.mem_of_getElem? rowAt) (List.mem_of_getElem? oldAt) dstNe
      have lObs : ReferenceSlotValues lowered.code.original runtime fi fi.val clhs.val lv :=
        ⟨rfl, clhs, initialProcess, args, state.stack, state, rfl, reached, walk, leftScope, readL⟩
      have rObs : ReferenceSlotValues lowered.code.original runtime fi fi.val crhs.val rv :=
        ⟨rfl, crhs, initialProcess, args, state.stack, state, rfl, reached, walk, rightScope, readR⟩
      obtain ⟨a, rfl⟩ := (numeric lRowAt lObs).raw lhsTy lNe
      obtain ⟨b, rfl⟩ := (numeric rRowAt rObs).raw rhsTy rNe
      exact .comparison eq dstTy readL readR
    | @arithmetic adst alhs arhs op guardCase =>
      rcases fromOld with rfl | cleared
      · have dstEq : adst = dst := by cases op <;> exact Option.some.inj defined
        subst dstEq
        have notRaw : lowered.edit.original.val_types.val[adst.val]? ≠ some .I64 :=
          fun h => notUncheckedRaw ⟨op, alhs, arhs, rfl, h⟩
        obtain ⟨isIntL, isIntR⟩ := guardCase.resolve_left notRaw
        obtain ⟨slotTy, lhsTy, rhsTy⟩ := types.arithmetic (List.mem_of_getElem? rowAt) (List.mem_of_getElem? oldAt)
        have dstTerm := slotTy.resolve_right notRaw
        rw [dstTerm] at lhsTy rhsTy
        obtain ⟨actual, _, compiled⟩ := lowered.code.original.instruction_at rowAt oldAt
        obtain ⟨exit, bodyEq⟩ := reference_arithmetic_body compiled
        have leftScope : ReferenceValueInScope lowered.code.original alhs state.frame.point.pc := by
          rw [pc]
          apply lowered.code.original.instruction_reads_scope (BeamcProofs.Opt.Preserve.VerifiedFacts.of_verify verified) codeFit edgesFit rowAt oldAt compiled
          rw [bodyEq]; exact List.mem_cons_self
        have rightScope : ReferenceValueInScope lowered.code.original arhs state.frame.point.pc := by
          rw [pc]
          apply lowered.code.original.instruction_reads_scope (BeamcProofs.Opt.Preserve.VerifiedFacts.of_verify verified) codeFit edgesFit rowAt oldAt compiled
          rw [bodyEq]; exact List.mem_cons_of_mem _ List.mem_cons_self
        obtain ⟨lv, readL⟩ := readsDefined reached walk leftScope
        obtain ⟨rv, readR⟩ := readsDefined reached walk rightScope
        obtain ⟨al, ah, leftFact⟩ := small_fact_of_integer_test isIntL
        obtain ⟨bl, bh, rightFact⟩ := small_fact_of_integer_test isIntR
        obtain ⟨lRow, lRowAt, lGet⟩ := stored_fact_of_val leftFact
        obtain ⟨rRow, rRowAt, rGet⟩ := stored_fact_of_val rightFact
        have lObs : ReferenceSlotValues lowered.code.original runtime fi fi.val alhs.val lv :=
          ⟨rfl, alhs, initialProcess, args, state.stack, state, rfl, reached, walk, leftScope, readL⟩
        have rObs : ReferenceSlotValues lowered.code.original runtime fi fi.val arhs.val rv :=
          ⟨rfl, arhs, initialProcess, args, state.stack, state, rfl, reached, walk, rightScope, readR⟩
        have lRep := numeric lRowAt lObs; rw [lGet] at lRep
        have rRep := numeric rRowAt rObs; rw [rGet] at rRep
        obtain ⟨a, rfl⟩ := lRep.boxed lhsTy (values.function_fact leftFact lObs)
        obtain ⟨b, rfl⟩ := rRep.boxed rhsTy (values.function_fact rightFact rObs)
        exact .boxedArithmetic dstTerm readL readR
      · have oldShape : ∃ fail, old = arithmeticInstruction op adst alhs arhs (some fail) := by
          cases op <;> cases cleared <;> exact ⟨_, rfl⟩
        obtain ⟨fail, rfl⟩ := oldShape
        have dstEq : adst = dst := by cases op <;> exact Option.some.inj defined
        subst dstEq
        obtain ⟨slotTy, lhsTy, rhsTy⟩ := types.arithmetic (List.mem_of_getElem? rowAt) (List.mem_of_getElem? oldAt)
        obtain ⟨actual, _, compiled⟩ := lowered.code.original.instruction_at rowAt oldAt
        obtain ⟨exit, bodyEq⟩ := reference_arithmetic_body compiled
        have leftScope : ReferenceValueInScope lowered.code.original alhs state.frame.point.pc := by
          rw [pc]
          apply lowered.code.original.instruction_reads_scope (BeamcProofs.Opt.Preserve.VerifiedFacts.of_verify verified) codeFit edgesFit rowAt oldAt compiled
          rw [bodyEq]; exact List.mem_cons_self
        have rightScope : ReferenceValueInScope lowered.code.original arhs state.frame.point.pc := by
          rw [pc]
          apply lowered.code.original.instruction_reads_scope (BeamcProofs.Opt.Preserve.VerifiedFacts.of_verify verified) codeFit edgesFit rowAt oldAt compiled
          rw [bodyEq]; exact List.mem_cons_of_mem _ List.mem_cons_self
        obtain ⟨lv, readL⟩ := readsDefined reached walk leftScope
        obtain ⟨rv, readR⟩ := readsDefined reached walk rightScope
        rcases slotTy with dstTerm | dstRaw
        · obtain ⟨a, b, rfl, rfl⟩ := boxedArith reached walk pc rowAt oldAt cleared rfl
            (by rw [dstTerm]; intro h; cases h) readL readR
          exact .boxedArithmetic dstTerm readL readR
        · rw [dstRaw] at lhsTy rhsTy
          obtain ⟨⟨al, ah, leftFact⟩, ⟨bl, bh, rightFact⟩⟩ := cleared_overflow_operands cleared
          obtain ⟨lRow, lRowAt, lGet⟩ := stored_fact_of_val leftFact
          obtain ⟨rRow, rRowAt, rGet⟩ := stored_fact_of_val rightFact
          have lObs : ReferenceSlotValues lowered.code.original runtime fi fi.val alhs.val lv :=
            ⟨rfl, alhs, initialProcess, args, state.stack, state, rfl, reached, walk, leftScope, readL⟩
          have rObs : ReferenceSlotValues lowered.code.original runtime fi fi.val arhs.val rv :=
            ⟨rfl, arhs, initialProcess, args, state.stack, state, rfl, reached, walk, rightScope, readR⟩
          have lRep := numeric lRowAt lObs; rw [lGet] at lRep
          have rRep := numeric rRowAt rObs; rw [rGet] at rRep
          obtain ⟨a, rfl⟩ := lRep.raw lhsTy (by intro h; cases h)
          obtain ⟨b, rfl⟩ := rRep.raw rhsTy (by intro h; cases h)
          exact .clearedRaw dstRaw readL readR

end BeamcProofs.Opt.FullPassSound.Fold
