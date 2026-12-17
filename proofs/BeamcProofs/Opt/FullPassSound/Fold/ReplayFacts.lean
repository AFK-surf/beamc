import BeamcProofs.Opt.FullPassSound.Fold.Replay
import BeamcProofs.Opt.FullPassSound.Fold.InstructionExecution
import BeamcProofs.Opt.FullPassSound.Fold.MaterializationReads
import BeamcProofs.Opt.FullPassSound.Fold.TerminatorExecution
import BeamcProofs.Opt.FullPassSound.Fold.ReachableBranch
import BeamcProofs.Opt.FullPassSound.Fold.ResultFacts
import BeamcProofs.Opt.FullPassSound.Fold.ClearedOverflow
import BeamcProofs.Opt.FullPassSound.Fold.RederiveUnknown
import BeamcProofs.Opt.FullPassSound.Fold.RawOverflowFacts
import BeamcProofs.Opt.FullPassSound.Fold.InstalledSourceReads

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa Extracted
open Extracted.CoreToFullSsa (blockPc operand singletonValue)
open Gvn (RelatedExecution ReachableReferenceRun instructionCount)

variable {input output : ssa.SsaProgram} {fi : Usize}
  {initial final : opt.facts.Facts} {useExec : Bool}
  {run : FoldExecution input output fi initial final useExec} {source target : Program}

/-- Production Fold may prune a Branch only when its reachable condition
reads a raw Bool. The reference machine rejects a boxed float even if it
sits in a slot marked Bool. The generic Prim case in opt/wf.rs:320 allows
FloatBox to write such a slot. Retained branches use their original step. -/
def PrunedConditionsAreRaw (lowered : LinkedFold run source target) (runtime : Runtime World) : Prop :=
  ∀ {state : State World} {initialProcess : Process World} {args : List FullVal}
    {row : Usize} {old : ssa.SsaBlock} {staged : ssa.SsaFunction} {values : alloc.vec.Vec witness.ValFact}
    {replacement : ssa.SsaTerm} {cond yes no : U32} {ys ns : alloc.vec.Vec ssa.ValId},
    ProgramReachable runtime source state →
    ReachableReferenceRun lowered.code.original.cfg runtime source initialProcess args state.stack state →
    lowered.edit.original.blocks.val[row.val]? = some old →
    state.frame.point.pc = blockPc lowered.edit.original lowered.edit.referenceBase row.val + old.instrs.val.length →
    final.vals.val[fi.val]? = some values →
    opt.fold.prune_term staged run.definitions.deref values.deref old.term = .ok (some replacement) →
    old.term = .Branch cond yes ys no ns →
    ∃ value : Bool, (operand lowered.code.original.entry.params.val cond).read state.frame.regs =
      some (.bool value)

def UncheckedRawArithmetic (f : ssa.SsaFunction) (dst : ssa.ValId) (instruction : ssa.SsaInstr) : Prop :=
  ∃ (op : I64Op) (lhs rhs : ssa.ValId),
    instruction = arithmeticInstruction op dst lhs rhs ∧ f.val_types.val[dst.val]? = some .I64

/-- Concrete facts needed at source locations visited by the paired machines.
The raw and boxed evaluation proofs are discharged at the instruction and edge
rules, before constructing the whole-program replay. -/
structure FoldReplayLocalChecks (lowered : LinkedFold run source target) (runtime : Runtime World) : Prop where
  boxedArithmeticOperands : ∀ {state : State World} {initialProcess : Process World} {args : List FullVal}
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
    ∃ a b : Int, left = .int a ∧ right = .int b
  rawMaterialization : ∀ {state : State World} {initialProcess : Process World} {args : List FullVal}
    {row : Usize} {column : Nat} {block : ssa.SsaBlock} {new : ssa.SsaInstr}
    {op : I64Op} {dst lhs rhs : ssa.ValId} {fact : witness.ValFact} {left right : FullVal},
    ProgramReachable runtime source state →
    ReachableReferenceRun lowered.code.original.cfg runtime source initialProcess args state.stack state →
    state.frame.point.pc = blockPc lowered.edit.original lowered.edit.referenceBase row.val + column →
    lowered.edit.original.blocks.val[row.val]? = some block →
    block.instrs.val[column]? = some (arithmeticInstruction op dst lhs rhs) →
    lowered.edit.original.val_types.val[dst.val]? = some .I64 →
    FoldedInstruction input.atom_table.deref final fi run.original (arithmeticInstruction op dst lhs rhs) new →
    opt.facts.Facts.val final fi dst = ok fact →
    ConstantFromFact dst fact new →
    (operand lowered.code.original.entry.params.val lhs).read state.frame.regs = some left →
    (operand lowered.code.original.entry.params.val rhs).read state.frame.regs = some right →
    ∃ a b : Int64, left = .i64 a ∧ right = .i64 b
  otherMaterialization : ∀ {state : State World} {initialProcess : Process World} {args : List FullVal}
    {row : Usize} {column : Nat} {block : ssa.SsaBlock} {old new : ssa.SsaInstr}
    {dst : ssa.ValId} {fact : witness.ValFact},
    ProgramReachable runtime source state →
    ReachableReferenceRun lowered.code.original.cfg runtime source initialProcess args state.stack state →
    state.frame.point.pc = blockPc lowered.edit.original lowered.edit.referenceBase row.val + column →
    lowered.edit.original.blocks.val[row.val]? = some block →
    block.instrs.val[column]? = some old →
    FoldedInstruction input.atom_table.deref final fi run.original old new →
    foldDestination old = some dst →
    opt.facts.Facts.val final fi dst = ok fact →
    ConstantFromFact dst fact new →
    ¬ UncheckedRawArithmetic lowered.edit.original dst old →
    MaterializationReads lowered.edit.original lowered.code.original.entry.params.val state.frame.regs dst old
  verified : ssa.verify.verify_code lowered.edit.original = .ok 0#u8
  rowFit : lowered.edit.original.blocks.val.length ≤ 2 ^ 32
  codeFit : instructionCount lowered.edit.original.blocks.val < 2 ^ 32
  edgesFit : ∀ g, ssa.verify.build_segments lowered.edit.original = .ok g →
    g.slist.val.length < 2 ^ 32
  rawConditions : PrunedConditionsAreRaw lowered runtime

structure FoldReplayChecks (lowered : LinkedFold run source target) (runtime : Runtime World) : Prop
    extends FoldReplayLocalChecks lowered runtime where
  live : FoldLiveRows lowered runtime

structure FoldReplayFacts (lowered : LinkedFold run source target) (runtime : Runtime World) : Prop
    extends FoldReplayChecks lowered runtime where
  readsDefined : ReferenceReadsDefined lowered.code.original runtime
  initialValues : ValueFacts (ReferenceSlotValues lowered.code.original runtime fi) initial.vals
  transfers : RederiveTransfers (ReferenceSlotValues lowered.code.original runtime fi) input fi initial
  values : ValueFacts (ReferenceSlotValues lowered.code.original runtime fi) final.vals
  wellFormedFacts : FactRowsWellFormed final.vals
  unknownOnOverflow : RawOverflowHasUnknownFact lowered.code.original runtime fi initial

private theorem FoldReplayFacts.materialization {runtime : Runtime World} {lowered : LinkedFold run source target}
    (facts : FoldReplayFacts lowered runtime)
    {state : State World} {initialProcess : Process World} {args : List FullVal}
    {row : Usize} {column : Nat} {block : ssa.SsaBlock} {old new : ssa.SsaInstr} {body : PrimBlock}
    {dst : ssa.ValId} {fact : witness.ValFact}
    (reachable : ProgramReachable runtime source state)
    (walk : ReachableReferenceRun lowered.code.original.cfg runtime source initialProcess args state.stack state)
    (pc : state.frame.point.pc = blockPc lowered.edit.original lowered.edit.referenceBase row.val + column)
    (rowAt : lowered.edit.original.blocks.val[row.val]? = some block)
    (oldAt : block.instrs.val[column]? = some old)
    (compiled : CoreToFullSsa.instr lowered.edit.original lowered.edit.referenceBase
      lowered.code.original.entry.params.val old (CoreToFullSsa.programLink (funIndex := none) input) = some (.prim body))
    (changed : FoldedInstruction input.atom_table.deref final fi run.original old new)
    (defined : foldDestination old = some dst)
    (stored : opt.facts.Facts.val final fi dst = ok fact)
    (constant : ConstantFromFact dst fact new)
    (guard : ∃ checked, (checked = old ∨ ClearedOverflow fi final old checked) ∧
      MaterializationGuard lowered.edit.updated fi final checked) :
    ∃ operands value, body.args.mapM (Operand.read state.frame.regs) = some operands ∧
      body.op.eval runtime state.currentModule state.process operands = .values [value] state.process [] ∧
      MaterializationRep lowered.edit.updated dst value := by
  classical
  have actualCode : CoreToFullSsa.instr lowered.edit.original lowered.edit.referenceBase
      lowered.code.original.entry.params.val old lowered.code.original.link = some (.prim body) := by
    simpa only [lowered.code.originalLink] using compiled
  have evaluated : ∃ operands value, body.args.mapM (Operand.read state.frame.regs) = some operands ∧
      body.op.eval runtime state.currentModule state.process operands = .values [value] state.process [] ∧
      MaterializationRep lowered.edit.original dst value := by
    by_cases raw : UncheckedRawArithmetic lowered.edit.original dst old
    · obtain ⟨op, lhs, rhs, rfl, typed⟩ := raw
      have useful : fact ≠ .Any := by
        intro same
        subst fact
        cases new <;> simp [ConstantFromFact] at constant
      have atRow := (List.getElem?_eq_some_iff.mp rowAt).1
      have fits := atRow.trans_le facts.rowFit
      let number : U32 := UScalar.ofNatCore row.val (by simpa only [UScalarTy.U32_numBits_eq] using fits)
      have numberVal : number.val = row.val := UScalar.ofNatCore_val_eq ..
      let site : Licm.SourcePoint lowered.edit.original :=
        ⟨number, block, by rwa [numberVal], column, (List.getElem?_eq_some_iff.mp oldAt).1.le⟩
      have sitePc : site.pc lowered.edit.referenceBase = state.frame.point.pc := by
        simpa only [Licm.SourcePoint.pc, site, numberVal] using pc.symm
      have operands := reference_unchecked_raw_body typed actualCode
      have leftScope : Gvn.ReferenceValueInScope lowered.code.original lhs state.frame.point.pc := by
        rw [pc]
        apply lowered.code.original.instruction_reads_scope (BeamcProofs.Opt.Preserve.VerifiedFacts.of_verify facts.verified) facts.codeFit facts.edgesFit
          rowAt oldAt actualCode
        rw [operands]
        exact List.mem_cons_self
      have rightScope : Gvn.ReferenceValueInScope lowered.code.original rhs state.frame.point.pc := by
        rw [pc]
        apply lowered.code.original.instruction_reads_scope (BeamcProofs.Opt.Preserve.VerifiedFacts.of_verify facts.verified) facts.codeFit facts.edgesFit
          rowAt oldAt actualCode
        rw [operands]
        exact List.mem_cons_of_mem _ List.mem_cons_self
      obtain ⟨left, readLeft⟩ := facts.readsDefined reachable walk leftScope
      obtain ⟨right, readRight⟩ := facts.readsDefined reachable walk rightScope
      obtain ⟨a, b, rfl, rfl⟩ := facts.rawMaterialization reachable walk pc rowAt oldAt typed changed
        stored constant readLeft readRight
      exact rederived_raw_arithmetic_evaluates
        (lowered.original.symm ▸ run.sourceAt) rowAt oldAt facts.verified facts.codeFit facts.edgesFit
        typed actualCode reachable walk pc readLeft readRight
        (facts.unknownOnOverflow reachable walk sitePc oldAt leftScope rightScope readLeft readRight)
        facts.transfers facts.initialValues run.refined stored useful
    · have reads := facts.otherMaterialization reachable walk pc rowAt oldAt changed defined stored constant raw
      exact materialization_evaluates_from_reads actualCode reads guard
        (congrArg ssa.SsaFunction.val_types lowered.shape.codeOnly :) facts.wellFormedFacts
        (fun used lookup read => reference_fold_operand_fact facts.verified facts.codeFit facts.edgesFit
          rowAt oldAt pc actualCode reachable walk facts.values used lookup read)
  obtain ⟨operands, value, reads, eval, representation⟩ := evaluated
  have types := congrArg ssa.SsaFunction.val_types lowered.shape.codeOnly
  change lowered.edit.updated.val_types = lowered.edit.original.val_types at types
  refine ⟨operands, value, reads, eval, ?_⟩
  cases value <;> simp only [MaterializationRep, types] at representation ⊢
  all_goals exact representation

private theorem FoldReplayFacts.branch {runtime : Runtime World} {lowered : LinkedFold run source target}
    (facts : FoldReplayFacts lowered runtime)
    {state compared : State World} {initialProcess : Process World} {args : List FullVal} {row : Usize}
    {old : ssa.SsaBlock} {staged : ssa.SsaFunction} {values : alloc.vec.Vec witness.ValFact}
    {replacement : ssa.SsaTerm}
    (related : RelatedExecution lowered.linked runtime state compared)
    (walk : ReachableReferenceRun lowered.code.original.cfg runtime source initialProcess args state.stack state)
    (pc : state.frame.point.pc = blockPc lowered.edit.original lowered.edit.referenceBase row.val + old.instrs.val.length)
    (rowAt : lowered.edit.original.blocks.val[row.val]? = some old)
    (origins : ComparisonOrigins run.original staged)
    (stored : final.vals.val[fi.val]? = some values)
    (prune : opt.fold.prune_term staged run.definitions.deref values.deref old.term = .ok (some replacement)) :
    BranchFeasible staged run.definitions.deref values.deref lowered.code.original.entry.params.val
      compared.frame.regs old.term := by
  obtain ⟨reachable, activation, masks, saved, agreement⟩ := related
  have definitions := run.defSites
  rw [← lowered.original] at definitions origins
  have known : BranchFeasible staged run.definitions.deref values.deref lowered.code.original.entry.params.val
      state.frame.regs old.term :=
    reference_branch_facts lowered.code.original facts.verified facts.rowFit facts.codeFit facts.edgesFit definitions origins rowAt pc walk.run
    (fun shape => facts.rawConditions reachable walk rowAt pc stored prune shape)
    (fun scope read gets => reference_slot_fact (initial := initialProcess) (args := args)
      facts.values stored reachable walk scope read gets)
  have keep : activation.mask = fun _ => false := by
    change lowered.linked.maskAt activation.start = _
    rw [lowered.keepsAllSlots]
  intro cond yes no ys ns shape
  obtain ⟨value, read, feasible⟩ := known shape
  have same := agreement.frame.registers.read (operand := operand lowered.code.original.entry.params.val cond)
    (fun _ _ => by rw [keep])
  exact ⟨value, same.symm.trans read, feasible⟩

private theorem same_mask_bit {facts : opt.facts.Facts} {fi row : Usize} {left right : Bool}
    (a : execContains facts fi row left) (b : execContains facts fi row right) : left = right := by
  obtain ⟨first, atFirst, foundFirst⟩ := a
  obtain ⟨second, atSecond, foundSecond⟩ := b
  cases Option.some.inj (atFirst.symm.trans atSecond)
  exact Result.ok_injective (foundFirst.symm.trans foundSecond)

private theorem definition_not_constant {instruction : ssa.SsaInstr} {dst : ssa.ValId}
    {fact : witness.ValFact} (defines : foldDestination instruction = some dst) :
    ¬ ConstantFromFact dst fact instruction := by
  cases instruction <;> simp_all [foldDestination, ConstantFromFact]

/-- Assemble local evaluation results at the recorded source coordinates.
Every term comes from the actual active-row pruner and its linked code. -/
theorem FoldReplayFacts.rules {runtime : Runtime World} {lowered : LinkedFold run source target}
    (facts : FoldReplayFacts lowered runtime) : FoldStepRules lowered runtime := by
  refine ⟨facts.live, ?_, ?_⟩
  · intro state compared initialProcess args row column block old new before after related walk
      moduleAt pc rowAt oldAt rewrite sourceCode targetCode
    obtain ⟨reachable, activation, masks, saved, agreement⟩ := related
    have moduleEq : lowered.edit.pcLayout state.currentModule =
        lowered.edit.pcLayout lowered.edit.original.mod_atom.val := by rw [moduleAt]
    have allRegisters : compared.frame.regs = state.frame.regs := by
      funext slot
      apply (agreement.frame.registers slot ?_).symm
      change lowered.linked.maskAt activation.start slot = false
      rw [lowered.keepsAllSlots]
    have empty := Gvn.empty_reference_handlers lowered.linked.sourceTranslation reachable
    rw [moduleEq]
    refine lowered.fold_instruction_step rewrite sourceCode targetCode ?_ ?_
    · intro body moved cleared
      cases before with
      | ext _ => first | cases moved | exact False.elim moved
      | control term => cases moved
      | prim original =>
        have actualCode : CoreToFullSsa.instr lowered.edit.original lowered.edit.referenceBase
            lowered.code.original.entry.params.val old lowered.code.original.link = some (.prim original) := by
          simpa only [lowered.code.originalLink] using sourceCode
        have noFailure := cleared_overflow_cannot_fail
          (runtime := runtime) (state := state) cleared facts.wellFormedFacts actualCode
          (fun shape typed readLeft readRight =>
            facts.boxedArithmeticOperands reachable walk pc rowAt oldAt cleared shape typed readLeft readRight)
          (fun used stored reads => reference_fold_operand_fact facts.verified facts.codeFit facts.edgesFit
            rowAt oldAt pc actualCode reachable walk facts.values used stored reads)
        cases Block.prim.inj moved
        simpa only [PrimitiveCannotFail, rewriteBlock, List.map_id, allRegisters,
          agreement.moduleAtom, agreement.process] using noFailure
    · intro body dst fact expected moved definition stored materialized constant
      obtain ⟨original, beforeEq, writes⟩ := fold_destination_lowering definition sourceCode
      cases beforeEq
      have actualCode : CoreToFullSsa.instr lowered.edit.original lowered.edit.referenceBase
          lowered.code.original.entry.params.val old lowered.code.original.link = some (.prim original) := by
        simpa only [lowered.code.originalLink] using sourceCode
      have guard : ∃ checked, (checked = old ∨ ClearedOverflow fi final old checked) ∧
          MaterializationGuard lowered.edit.updated fi final checked := by
        rcases lowered.linked_rule rewrite with ⟨replacement, evaluated, produced⟩ | inlined
        swap
        · obtain ⟨_, _, _, _, _, _, _, rfl, _, _, _⟩ := inline_bif_shape inlined
          cases definition
        cases replacement with
        | none =>
          change new = old at produced
          exact False.elim (definition_not_constant definition (produced ▸ materialized))
        | some constant =>
          change new = constant at produced
          exact fold_materialization_guard evaluated (produced ▸ materialized)
      obtain ⟨operands, value, read, eval, representation⟩ :=
        facts.materialization reachable walk pc rowAt oldAt sourceCode rewrite definition stored materialized guard
      have sourceDefines : dst ∈ Gvn.verifierDestinations old := by
        cases old <;> simp only [foldDestination, Option.some.injEq, reduceCtorEq] at definition
        all_goals subst dst; exact List.mem_cons_self
      unfold opt.facts.Facts.val at stored
      rw [BeamcProofs.Ssa.bind_eq_ok] at stored
      obtain ⟨table, atValues, found⟩ := stored
      have valid := reference_fold_result_fact rowAt oldAt pc actualCode sourceDefines writes
        reachable walk empty.1 read eval facts.values (vector_index.mp atValues) found
      have same := singleton_from_fact constant representation valid
      rw [same] at eval
      exact ⟨operands, reference_fold_primitive_reads allRegisters agreement.moduleAtom agreement.process moved read eval⟩
  · intro state compared initialProcess args row old new before after related walk
      moduleAt pc rowAt newAt rewritten live beforeCode afterCode
    rw [moduleAt]
    cases rewritten with
    | inactive enabled missing =>
      rcases live with inactive | present
      · rw [enabled] at inactive
        cases inactive
      · cases same_mask_bit missing present
    | @active staged values instructions pruned _ same atValues prune _ _ origins =>
      refine lowered.pruned_step prune ?_ beforeCode afterCode
      intro changed
      cases pruned with
      | none => exact False.elim (changed rfl)
      | some replacement => exact facts.branch related walk pc rowAt origins atValues prune

/-- Exercise the shared linked certificate on the real production Fold
output once its reachable local facts have been proved. -/
noncomputable def LinkedFold.programPassOfFacts (lowered : LinkedFold run source target)
    (facts : ∀ {W : Type} (runtime : Runtime W), FoldReplayFacts lowered runtime) : ProgramPass :=
  lowered.linked.programPass (fun runtime => lowered.replay_of_rules (facts runtime).rules)

theorem LinkedFold.programPassOfFacts_apply (lowered : LinkedFold run source target)
    (facts : ∀ {W : Type} (runtime : Runtime W), FoldReplayFacts lowered runtime) :
    (lowered.programPassOfFacts facts).apply source = target :=
  lowered.linked.programPass_apply (fun runtime => lowered.replay_of_rules (facts runtime).rules)

end BeamcProofs.Opt.FullPassSound.Fold
