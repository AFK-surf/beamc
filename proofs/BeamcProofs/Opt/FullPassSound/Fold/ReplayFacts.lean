import BeamcProofs.Opt.FullPassSound.Fold.Replay
import BeamcProofs.Opt.FullPassSound.Fold.DomBranchSound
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

local elab "coreLowering%" helper:ident : term => do
  let namespaceName := `BeamcProofs.Opt.Extracted.CoreToFullSsa
  Lean.mkConstWithLevelParams (Lean.mkPrivateNameCore namespaceName (namespaceName.append helper.getId))

private theorem unwind_caller_stack {World : Type} (process : Process World) (exc : Exception)
    (discarded : List Continuation) (saved : Continuation) (callers : List Continuation)
    (handler : Handler) (remaining : List Handler) (current : Frame)
    (currentEmpty : current.handlers = [])
    (empty : ∀ frame ∈ discarded, frame.frame.handlers = [])
    (plain : ∀ frame ∈ discarded, frame.callHandler = none) (plainSaved : saved.callHandler = none)
    (installed : saved.frame.handlers = handler :: remaining) :
    unwind process exc current (discarded ++ saved :: callers) =
      .next [] ⟨{ saved.frame with
        point := { saved.frame.point with pc := handler.target }
        handlers := remaining
        caught := some (handler, exc) }, callers, process⟩ := by
  induction discarded generalizing current with
  | nil =>
    simp only [List.nil_append, unwind, currentEmpty, plainSaved]
    rw [unwind.eq_def]
    simp only [installed]
  | cons frame discarded ih =>
    simp only [List.cons_append, unwind, currentEmpty, plain frame (by simp)]
    exact ih frame.frame (empty frame (by simp)) (fun inner found => empty inner (by simp [found]))
      (fun inner found => plain inner (by simp [found]))

private theorem fold_reference_code_at {program : Program} {f : ssa.SsaFunction} {base pc next : Nat}
    {writes : List Nat} (code : Gvn.ReferenceFunctionCode program f base)
    (inside : code.cfg.contains pc) (edge : code.cfg.edge pc next writes) :
    ∃ actual : Block, code.compiled[pc - base]? = some actual ∧
      (next, writes) ∈ Gvn.referenceSuccessors pc actual := by
  change base ≤ pc ∧ pc < base + code.compiled.size at inside
  have offset : pc - base < code.compiled.size := by omega
  have index : base + (pc - base) = pc := by omega
  have lookup := code.codeRead (pc - base) offset
  rw [index, Array.getElem?_eq_getElem offset] at lookup
  refine ⟨code.compiled[pc - base], Array.getElem?_eq_getElem offset, ?_⟩
  change (next, writes) ∈ (match (program.blocks f.mod_atom.val)[pc]? with
    | none => []
    | some (.prim body) => primitiveSuccessors pc [] body
    | some (.control term) => controlSuccessors pc [] term
    | some (.ext body) => extSuccessors pc [] body) at edge
  rw [lookup] at edge
  cases hblk : code.compiled[pc - base] <;> simp only [hblk, Gvn.referenceSuccessors] at edge ⊢ <;> exact edge

private theorem edgeOf_eq_sideExit (i : ssa.SsaInstr) :
    BeamcProofs.Ssa.edgeOf i = Extracted.MergeBlocksPreds.sideExit i := by
  cases i <;> rfl

private theorem fold_result_destination_local {fn : ssa.SsaFunction} {fi : Usize}
    {facts : opt.facts.Facts} {old new : ssa.SsaInstr}
    (run : opt.fold.fold_instr fn fi facts old = ok (some new)) :
    ∃ dst, foldDestination old = some dst ∧
      (foldDestination new = some dst ∨ ∃ fact, ConstantFromFact dst fact new) := by
  unfold opt.fold.fold_instr at run
  rw [BeamcProofs.Ssa.bind_eq_ok] at run
  obtain ⟨check, tested, run⟩ := run
  cases check with
  | none =>
    obtain ⟨dst, fact, writes, _, constant⟩ := materialize_constant_sound run
    exact ⟨dst, writes, .inr ⟨fact, constant⟩⟩
  | some changed =>
    have proof := without_overflow_sound tested
    change Std.bind (opt.fold.materialize_constant fn fi facts changed) _ = _ at run
    rw [BeamcProofs.Ssa.bind_eq_ok] at run
    obtain ⟨constant, didMaterialize, ended⟩ := run
    cases constant with
    | none =>
      have same : changed = new := Option.some.inj (Result.ok_injective ended)
      subst new
      cases proof <;> exact ⟨_, rfl, .inl rfl⟩
    | some literal =>
      have same : literal = new := Option.some.inj (Result.ok_injective ended)
      subst literal
      obtain ⟨dst, fact, changedWrites, _, defined⟩ := materialize_constant_sound didMaterialize
      have sourceWrites : foldDestination old = foldDestination changed := by cases proof <;> rfl
      exact ⟨dst, sourceWrites.trans changedWrites, .inr ⟨fact, defined⟩⟩

private theorem functionRun_stack {World : Type} {cfg : FunctionCfg} {runtime : Runtime World}
    {program : Program} {process : Process World} {args : List FullVal} {callers : List Continuation}
    {st : State World} (hrun : FunctionRun cfg runtime program process args callers st) :
    st.stack = callers := by
  induction hrun with
  | entry => rfl
  | take _ tr _ ih =>
    rw [← ih]
    cases tr with
    | step takes _ => exact (scopedStep_next.mp takes).2.2.1.symm
    | resumed stack _ returned => exact (returnValues_register_effect _ _ stack returned).2.1
    | exception stack _ curEmp emp pl plS inst raised =>
      rw [State.raise, stack, unwind_caller_stack _ _ _ _ _ _ _ _ curEmp emp pl plS inst] at raised
      obtain ⟨_, rfl⟩ := TracedStep.next.inj raised
      rfl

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
  rowsStrictFit : lowered.edit.original.blocks.val.length < 2 ^ 32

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
  · intro state compared initialProcess args row old midBlk new before after related walk
      moduleAt pc rowAt midAt newAt rewritten domChange live beforeCode afterCode
    rw [moduleAt]
    generalize hmt : midBlk.term = mTerm at domChange
    generalize hnt : new.term = nTerm at domChange
    cases domChange with
    | unchanged =>
      have htermEq : new.term = midBlk.term := hnt.trans hmt.symm
      rw [htermEq] at afterCode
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
    | @folded g preds cond thenBb elseBb thenArgs elseArgs kp karm truth
        builtG countedPreds knownProp kpNe domOk midTermEq =>
      rw [← hmt] at midTermEq
      cases rewritten with
      | inactive enabled missing =>
        rcases live with inactive | present
        · rw [enabled] at inactive
          cases inactive
        · cases same_mask_bit missing present
      | @active staged values instructions pruned _ same atValues prune _ _ origins =>
        obtain ⟨rfl, oldTermEq⟩ := prune_term_branch_unchanged prune midTermEq
        have condTrue : (operand lowered.code.original.entry.params.val cond).read state.frame.regs =
            some (.bool truth) := by
          refine dom_branch_condition_holds lowered runtime facts.verified facts.codeFit
            facts.rowsStrictFit facts.edgesFit walk rowAt pc builtG countedPreds knownProp domOk ?_
          intro sBefore sAfter writes r1 r2 rB prB trB edgeB atR1 atR2
          obtain ⟨blk1, r1At, lo1, hi1⟩ := atR1
          obtain ⟨blk2, r2At, lo2, hi2⟩ := atR2
          by_cases hstep : sBefore.frame.point.pc <
              blockPc lowered.edit.original lowered.edit.referenceBase r1 + blk1.instrs.val.length ∧
              sAfter.frame.point.pc = sBefore.frame.point.pc + 1
          · have inSame : PcInRow lowered.edit.original lowered.edit.referenceBase sAfter.frame.point.pc r1 :=
              ⟨blk1, r1At, by omega, by omega⟩
            exact .inl ⟨pc_in_row_unique inSame ⟨blk2, r2At, lo2, hi2⟩, hstep.2⟩
          · -- Step crosses a block boundary (either side-exit or terminator)
            have r1Lt : r1 < lowered.edit.original.blocks.val.length := (List.getElem?_eq_some_iff.mp r1At).1
            have r2Lt : r2 < lowered.edit.original.blocks.val.length := (List.getElem?_eq_some_iff.mp r2At).1
            let r1U : Usize := UScalar.ofNatCore r1 (Gvn.vector_index_fits r1Lt)
            have r1UVal : r1U.val = r1 := UScalar.ofNatCore_val_eq ..
            have r1AtU : lowered.edit.original.blocks.val[r1U.val]? = some blk1 := by rwa [r1UVal]
            have colLe : sBefore.frame.point.pc - blockPc lowered.edit.original lowered.edit.referenceBase r1 ≤
                blk1.instrs.val.length := by omega
            have pcBeforeEq : sBefore.frame.point.pc =
                blockPc lowered.edit.original lowered.edit.referenceBase r1U.val +
                  (sBefore.frame.point.pc - blockPc lowered.edit.original lowered.edit.referenceBase r1) := by
              rw [r1UVal]; omega
            have hstack : sBefore.stack = state.stack := functionRun_stack rB.run.functionRun
            have live1 := facts.live sBefore r1U blk1 _ prB (hstack.symm ▸ rB) r1AtU pcBeforeEq colLe
            have r1RunAt : run.original.blocks.val[r1U.val]? = some blk1 := by
              simpa [lowered.original] using r1AtU
            obtain ⟨mBlk1, mAt1Arena, folded1⟩ := run.rows.row_at run.sourceAt r1RunAt
            have r1InsideRun : r1U.val < run.original.blocks.len.val := by
              simpa [lowered.original] using (List.getElem?_eq_some_iff.mp r1AtU).1
            rw [ite_eq_left r1InsideRun] at folded1
            unfold arenaRow at mAt1Arena
            rw [run.midAt] at mAt1Arena
            have mAt1 : run.mid.blocks.val[r1]? = some mBlk1 := by
              simpa [r1UVal] using mAt1Arena
            -- `mBlk1` must be `.active` since `r1` is live
            cases folded1 with
            | inactive enabled1 missing1 =>
              rcases live1 with dis | pres
              · rw [enabled1] at dis; cases dis
              · cases same_mask_bit missing1 pres
            | @active st1 vals1 instrs1 pruned1 _ _ vals1At prune1 instrs1Len visit1 origins1 =>
              -- Compute `g.succs` membership from `mBlk1`
              have midLen : run.mid.blocks.val.length = lowered.edit.original.blocks.val.length := by
                obtain ⟨midFn, arena, midShape⟩ := run.rows.function_frame run.sourceAt
                have midAt' : run.swept.val[fi.val]? = some midFn := by
                  rw [arena]
                  exact vector_get_set (List.getElem?_eq_some_iff.mp run.sourceAt).1
                have midEq : run.mid = midFn := Option.some.inj (run.midAt.symm.trans midAt')
                rw [midEq, midShape.width, lowered.original]
              let u1 : U32 := UScalar.ofNatCore r1 (by simpa only [UScalarTy.U32_numBits_eq] using r1Lt.trans facts.rowsStrictFit)
              let u2 : U32 := UScalar.ofNatCore r2 (by simpa only [UScalarTy.U32_numBits_eq] using r2Lt.trans facts.rowsStrictFit)
              have u1Val : u1.val = r1 := UScalar.ofNatCore_val_eq ..
              have u2Val : u2.val = r2 := UScalar.ofNatCore_val_eq ..
              have succsSpec := Gvn.production_block_successors (Gvn.production_cfg_arrays builtG).1
              have u1LtSuccs : u1.val < g.succs.val.length := by rw [succsSpec.1, midLen, u1Val]; exact r1Lt
              obtain ⟨mBlk1', mAt1', succIff⟩ := succsSpec.2 u1.val _ (List.getElem?_eq_getElem u1LtSuccs)
              have mSame : mBlk1' = { blk1 with instrs := instrs1, term := pruned1.getD blk1.term } := by
                rw [u1Val] at mAt1'
                exact Option.some.inj (mAt1'.symm.trans mAt1)
              subst mSame
              have u2LtMid : u2 < UScalar.cast .U32 run.mid.blocks.len := by
                change u2.val < (UScalar.cast .U32 run.mid.blocks.len).val
                rw [u2Val]
                have hcast : (UScalar.cast .U32 run.mid.blocks.len).val = run.mid.blocks.val.length := by
                  have hlt : run.mid.blocks.val.length < 2 ^ 32 := midLen ▸ facts.rowsStrictFit
                  rw [UScalar.cast_val_eq, alloc.vec.Vec.len_val]
                  exact Nat.mod_eq_of_lt (by simpa only [UScalarTy.U32_numBits_eq] using hlt)
                rw [hcast, midLen]; exact r2Lt
              -- Analyze `sBefore.pc` via `instruction_location`
              obtain ⟨codeBlk, readCode, coord⟩ := lowered.code.original.instruction_location
                (rB.run.functionRun.inFunction lowered.code.original.closed)
              have readCode' : lowered.code.original.compiled[sBefore.frame.point.pc - lowered.edit.referenceBase]? = some codeBlk := by
                have hin := rB.run.functionRun.inFunction lowered.code.original.closed
                change lowered.edit.referenceBase ≤ sBefore.frame.point.pc ∧
                  sBefore.frame.point.pc < lowered.edit.referenceBase + lowered.code.original.compiled.size at hin
                have hle : lowered.edit.referenceBase ≤ sBefore.frame.point.pc := hin.1
                have hlt : sBefore.frame.point.pc - lowered.edit.referenceBase < lowered.code.original.compiled.size := by omega
                have hcr := lowered.code.original.codeRead (sBefore.frame.point.pc - lowered.edit.referenceBase) hlt
                rw [Nat.add_sub_cancel' hle, readCode] at hcr
                exact hcr.symm
              cases coord with
              | instruction rowI colI blkI oldIns bodyI atRowI atInsI pcIEq compI =>
                have colILt : colI < blkI.instrs.val.length := (List.getElem?_eq_some_iff.mp atInsI).1
                have r1EqI : r1 = rowI := pc_in_row_unique ⟨blk1, r1At, lo1, hi1⟩
                  ⟨blkI, atRowI, by omega, by omega⟩
                subst r1EqI
                have blkEqI : blk1 = blkI := Option.some.inj (r1At.symm.trans atRowI)
                subst blkEqI
                have neSucc : sAfter.frame.point.pc ≠ sBefore.frame.point.pc + 1 := by
                  intro eq
                  apply hstep
                  exact ⟨by omega, eq⟩
                -- `sBefore -> sAfter` took a side-exit of `oldIns` to `blockPc f base r2`!
                have sideExitStep : sAfter.frame.point.pc = blockPc lowered.edit.original lowered.edit.referenceBase r2 ∧
                    (Extracted.MergeBlocksPreds.sideExit oldIns).map (·.val) = some r2 := by
                  obtain ⟨act, readAct, takes⟩ :=
                    fold_reference_code_at lowered.code.original
                      (rB.run.functionRun.inFunction lowered.code.original.closed) edgeB
                  rw [readCode'] at readAct
                  cases Option.some.inj readAct
                  have hsucc := Gvn.lowered_instruction_successor compI takes
                  rcases hsucc with hnext | ⟨exitBb, hExit, exitLt, hTarget⟩
                  · exact absurd hnext neSucc
                  · have inExit : PcInRow lowered.edit.original lowered.edit.referenceBase
                        sAfter.frame.point.pc exitBb.val :=
                      ⟨lowered.edit.original.blocks.val[exitBb.val]'exitLt,
                        List.getElem?_eq_getElem exitLt,
                        by rw [hTarget], by rw [hTarget]; exact Nat.le_add_right _ _⟩
                    have r2Eq : exitBb.val = r2 := pc_in_row_unique inExit ⟨blk2, r2At, lo2, hi2⟩
                    refine ⟨by rw [hTarget, r2Eq], ?_⟩
                    rw [← r2Eq, ← edgeOf_eq_sideExit, hExit]; rfl
                obtain ⟨atR2Entry, oldSideExit⟩ := sideExitStep
                obtain ⟨newIns, atNewIns, rewrite1⟩ := visit1 atInsI
                -- Show `newIns` STILL has the same side-exit `r2` (otherwise `oldIns` couldn't fail!)
                have newSideExit : (Extracted.MergeBlocksPreds.sideExit newIns).map (·.val) = some r2 := by
                  rcases lowered.linked_rule rewrite1 with ⟨repl, evaled, produced⟩ | inlined
                  · cases repl with
                    | none =>
                      change newIns = oldIns at produced
                      rw [produced]; exact oldSideExit
                    | some replacement =>
                      exfalso
                      change newIns = replacement at produced
                      subst produced
                      obtain ⟨dst, writes, _⟩ := fold_result_destination_local evaled
                      obtain ⟨primBody, bodyEq, _⟩ := fold_destination_lowering writes compI
                      cases bodyEq
                      obtain ⟨_, _, hloc⟩ := trB.primitive (by rw [rB.run.functionRun.inModule]; exact readCode)
                      have hstep' := (scopedStep_next.mp hloc).1
                      have hread : (source.blocks sBefore.currentModule)[sBefore.frame.point.pc]? = some (.prim primBody) := by
                        rw [rB.run.functionRun.inModule]; exact readCode
                      simp only [FullSsa.step, hread, exec, execPrim] at hstep'
                      cases (coreLowering% fold_rewrite) evaled with
                      | edge cleared =>
                        have noFail := cleared_overflow_cannot_fail (runtime := runtime) (state := sBefore)
                          cleared facts.wellFormedFacts compI
                          (fun shape typed readL readR =>
                            facts.boxedArithmeticOperands prB (hstack.symm ▸ rB) (by rwa [r1UVal]) r1AtU atInsI cleared shape typed readL readR)
                          (fun used stored reads => reference_fold_operand_fact facts.verified facts.codeFit
                            facts.edgesFit atRowI atInsI pcIEq compI prB (hstack.symm ▸ rB) facts.values used stored reads)
                        cases hargs : primBody.args.mapM (Operand.read sBefore.frame.regs) with
                        | none => simp only [hargs] at hstep'; cases hstep'
                        | some vs =>
                          simp only [hargs] at hstep'
                          cases heval : primBody.op.eval runtime sBefore.currentModule sBefore.process vs with
                          | values res proc' tr' =>
                            simp only [heval] at hstep'
                            cases hbind : bindResults sBefore.frame.regs primBody.replacements res with
                            | none => simp only [hbind] at hstep'; cases hstep'
                            | some params =>
                              simp only [hbind] at hstep'
                              cases hstep'
                              exact neSucc rfl
                          | failed err proc' tr' => exact noFail vs err proc' tr' hargs heval
                          | malformed => simp only [heval] at hstep'; cases hstep'
                      | constant dstC factC defnC storedC matC =>
                        have guard : ∃ checked, (checked = oldIns ∨ ClearedOverflow fi final oldIns checked) ∧
                            MaterializationGuard lowered.edit.updated fi final checked :=
                          fold_materialization_guard evaled matC
                        obtain ⟨vs, val, hargs, heval, _⟩ :=
                          facts.materialization prB (hstack.symm ▸ rB) (by rwa [r1UVal]) r1AtU atInsI
                            (by simpa only [lowered.code.originalLink] using compI)
                            rewrite1 defnC storedC matC guard
                        simp only [hargs, heval] at hstep'
                        cases hbind : bindResults sBefore.frame.regs primBody.replacements [val] with
                        | none => simp only [hbind] at hstep'; cases hstep'
                        | some params =>
                          simp only [hbind] at hstep'
                          cases hstep'
                          exact neSucc rfl
                  · obtain ⟨_, _, _, _, _, _, _, hOldEq, _, _, hNewEq⟩ := inline_bif_shape inlined
                    rw [hOldEq] at oldSideExit
                    rw [hNewEq]
                    exact oldSideExit
                refine .inr ⟨atR2Entry, ⟨u1, u2, u1Val, u2Val, ?_⟩,
                  { blk1 with instrs := instrs1, term := pruned1.getD blk1.term }, mAt1, ?_, ?_⟩
                · refine ⟨g.succs.val[u1.val]'u1LtSuccs, by
                    rw [BeamcProofs.Ssa.deref_val]; exact List.getElem?_eq_getElem u1LtSuccs, ?_⟩
                  rw [succIff]
                  refine ⟨u2LtMid, .inl ?_⟩
                  refine ⟨newIns, List.mem_of_getElem? atNewIns, ?_⟩
                  rw [edgeOf_eq_sideExit]
                  cases hse : Extracted.MergeBlocksPreds.sideExit newIns with
                  | none => simp [hse] at newSideExit
                  | some bb =>
                    simp [hse] at newSideExit
                    exact congrArg some (UScalar.eq_of_val_eq (newSideExit.trans u2Val.symm))
                · apply List.mem_append_left
                  exact List.mem_filterMap.mpr ⟨newIns, List.mem_of_getElem? atNewIns, newSideExit⟩
                · intro col ins hpc hAt
                  have colEq : col = colI := by omega
                  subst colEq
                  cases Option.some.inj (hAt.symm.trans atNewIns)
                  exact newSideExit
              | terminator rowT blkT bodyT atRowT pcTEq compT =>
                have r1EqT : r1 = rowT := pc_in_row_unique ⟨blk1, r1At, lo1, hi1⟩
                  ⟨blkT, atRowT, by omega, by omega⟩
                subst r1EqT
                have blkEqT : blk1 = blkT := Option.some.inj (r1At.symm.trans atRowT)
                subst blkEqT
                -- Terminator edge: `sAfter.pc = blockPc f base r2` and `r2 ∈ armTargets blk1.term`
                have termEdge : sAfter.frame.point.pc = blockPc lowered.edit.original lowered.edit.referenceBase r2 ∧
                    u2 ∈ BeamcProofs.Ssa.termTargets (pruned1.getD blk1.term) ∧
                    r2 ∈ Extracted.MergeBlocksPreds.armTargets (pruned1.getD blk1.term) := by
                  obtain ⟨act, readAct, takes⟩ :=
                    fold_reference_code_at lowered.code.original
                      (rB.run.functionRun.inFunction lowered.code.original.closed) edgeB
                  rw [readCode'] at readAct
                  cases Option.some.inj readAct
                  have hterm := Gvn.lowered_terminator_successor compT takes
                  obtain ⟨dstBb, hDstMem, dstLt, hDstPc⟩ := hterm
                  have dstEqR2 : dstBb.val = r2 := by
                    have inDst : PcInRow lowered.edit.original lowered.edit.referenceBase
                        sAfter.frame.point.pc dstBb.val :=
                      ⟨lowered.edit.original.blocks.val[dstBb.val]'dstLt,
                        List.getElem?_eq_getElem dstLt,
                        by rw [hDstPc], by rw [hDstPc]; exact Nat.le_add_right _ _⟩
                    exact pc_in_row_unique inDst ⟨blk2, r2At, lo2, hi2⟩
                  have dstEqU2 : dstBb = u2 := UScalar.eq_of_val_eq (by omega)
                  subst dstEqU2
                  cases pruned1 with
                  | none =>
                    refine ⟨by rw [hDstPc, u2Val], hDstMem, ?_⟩
                    cases htermB : blk1.term with
                    | Jump d _ =>
                      simp [BeamcProofs.Ssa.termTargets, htermB] at hDstMem
                      subst hDstMem
                      rw [Option.getD_none, Extracted.MergeBlocksPreds.armTargets_jump, u2Val]
                      exact List.mem_singleton_self _
                    | Branch _ y _ n _ =>
                      simp [BeamcProofs.Ssa.termTargets, htermB] at hDstMem
                      rw [Option.getD_none, Extracted.MergeBlocksPreds.armTargets_branch]
                      rcases hDstMem with rfl | rfl <;> simp [u2Val]
                    | Switch _ _ _ _ _ => simp [CoreToFullSsa.term, htermB] at compT
                    | _ => simp [BeamcProofs.Ssa.termTargets, htermB] at hDstMem
                  | some repl =>
                    -- `prune_term` only prunes `.Branch` to `.Jump` on the feasible arm!
                    cases htermB : blk1.term with
                    | Branch c y ya n na =>
                      rw [htermB] at prune1 compT
                      obtain ⟨taken, readTaken, feasTaken⟩ := reference_branch_facts lowered.code.original
                        facts.verified facts.rowFit facts.codeFit facts.edgesFit
                        (lowered.original.symm ▸ run.defSites) (lowered.original.symm ▸ origins1)
                        atRowT pcTEq rB.run
                        (fun shape => facts.rawConditions prB (hstack.symm ▸ rB) r1AtU (by rwa [r1UVal]) vals1At
                          (by rw [htermB]; exact prune1) shape)
                        (fun scope read gets => reference_slot_fact (initial := initialProcess) (args := args)
                          facts.values vals1At prB (hstack.symm ▸ rB) scope read gets)
                        htermB
                      -- `sBefore -> sAfter` took the `taken` arm of `.condBr`!
                      obtain ⟨yesE, noE, yesC, noC, bodyShape⟩ := lower_reference_branch compT
                      rw [bodyShape] at readCode
                      obtain ⟨_, _, hloc⟩ := trB.localStepAt
                        (by rw [rB.run.functionRun.inModule]; exact readCode) rfl
                      have hstep' := (scopedStep_next.mp hloc).1
                      have hmod : lowered.code.original.cfg.modAtom = ↑lowered.edit.original.mod_atom := rfl
                      simp only [FullSsa.step, rB.run.functionRun.inModule, hmod, readCode, exec, execTerm, readTaken] at hstep'
                      have armMatch : u2 = (if taken then y else n) := by
                        cases taken
                        · simp only [Bool.false_eq_true, ite_false] at hstep' ⊢
                          have hpc : sAfter.frame.point.pc = noE.target := by
                            unfold execEdge at hstep'
                            cases hmap : noE.arguments.mapM (fun (dst, operand) =>
                                (operand.read sBefore.frame.regs).map (dst, ·)) with
                            | none => simp only [hmap] at hstep'; cases hstep'
                            | some mapped =>
                              simp only [hmap, jump] at hstep'
                              split at hstep' <;> (cases hstep'; rfl)
                          obtain ⟨b, hb, hrest⟩ := Option.bind_eq_some_iff.mp noC
                          have noT : noE.target = blockPc lowered.edit.original lowered.edit.referenceBase n.val := by
                            split at hrest
                            · cases Option.some.inj hrest; rfl
                            · cases hrest
                          have nLt : n.val < lowered.edit.original.blocks.val.length :=
                            (List.getElem?_eq_some_iff.mp hb).1
                          rw [hDstPc, noT] at hpc
                          exact UScalar.eq_of_val_eq (block_pc_inj (by omega) nLt hpc)
                        · simp only [ite_true] at hstep' ⊢
                          have hpc : sAfter.frame.point.pc = yesE.target := by
                            unfold execEdge at hstep'
                            cases hmap : yesE.arguments.mapM (fun (dst, operand) =>
                                (operand.read sBefore.frame.regs).map (dst, ·)) with
                            | none => simp only [hmap] at hstep'; cases hstep'
                            | some mapped =>
                              simp only [hmap, jump] at hstep'
                              split at hstep' <;> (cases hstep'; rfl)
                          obtain ⟨b, hb, hrest⟩ := Option.bind_eq_some_iff.mp yesC
                          have yesT : yesE.target = blockPc lowered.edit.original lowered.edit.referenceBase y.val := by
                            split at hrest
                            · cases Option.some.inj hrest; rfl
                            · cases hrest
                          have yLt : y.val < lowered.edit.original.blocks.val.length :=
                            (List.getElem?_eq_some_iff.mp hb).1
                          rw [hDstPc, yesT] at hpc
                          exact UScalar.eq_of_val_eq (block_pc_inj (by omega) yLt hpc)
                      rw [htermB] at feasTaken
                      cases prune_branch prune1 with
                      | zero pos neg impY impN =>
                        cases taken
                        · have h := feasTaken _ neg; rw [impN] at h; cases h
                        · have h := feasTaken _ pos; rw [impY] at h; cases h
                      | one sel pos neg canY canN =>
                        have eqSel : taken = sel := by
                          cases taken <;> cases sel <;> try rfl
                          · have h := feasTaken _ neg; rw [canN] at h; cases h
                          · have h := feasTaken _ pos; rw [canY] at h; cases h
                        subst eqSel
                        refine ⟨by rw [hDstPc, u2Val], ?_, ?_⟩
                        · cases taken <;> simp [Option.getD_some, BeamcProofs.Ssa.termTargets] at armMatch ⊢ <;>
                            rw [armMatch] <;> exact List.mem_singleton_self _
                        · cases taken <;> simp [Option.getD_some, Extracted.MergeBlocksPreds.armTargets_jump] at armMatch ⊢ <;>
                            rw [← armMatch, u2Val] <;> exact List.mem_singleton_self _
                    | Jump _ _ =>
                      rw [htermB] at prune1
                      simp only [opt.fold.prune_term, opt.ir.term_arms] at prune1
                      rw [BeamcProofs.Ssa.bind_eq_ok] at prune1
                      obtain ⟨arms, push, prune1⟩ := prune1
                      have size : arms.len = 1#usize := by
                        apply UScalar.eq_of_val_eq
                        change arms.val.length = 1
                        rw [BeamcProofs.Ssa.push_ok _ _ _ push]
                        rfl
                      simp only [size, ite_eq_left (show (1#usize : Usize) < 2#usize by decide)] at prune1
                      cases Result.ok_injective prune1
                    | Switch _ _ _ _ _ => simp [CoreToFullSsa.term, htermB] at compT
                    | _ =>
                      rw [htermB] at prune1
                      simp [opt.fold.prune_term, opt.ir.term_arms] at prune1
                obtain ⟨atR2Entry, hTermMem, hArmMem⟩ := termEdge
                refine .inr ⟨atR2Entry, ⟨u1, u2, u1Val, u2Val, ?_⟩,
                  { blk1 with instrs := instrs1, term := pruned1.getD blk1.term }, mAt1, ?_, ?_⟩
                · refine ⟨g.succs.val[u1.val]'u1LtSuccs, by
                    rw [BeamcProofs.Ssa.deref_val]; exact List.getElem?_eq_getElem u1LtSuccs, ?_⟩
                  rw [succIff]
                  exact ⟨u2LtMid, .inr hTermMem⟩
                · exact List.mem_append_right _ hArmMem
                · intro col ins hpc hAt
                  have hlt := (List.getElem?_eq_some_iff.mp hAt).1
                  rw [instrs1Len] at hlt
                  omega
        -- Transfer `condTrue` from `state.frame.regs` to `compared.frame.regs` and apply `collapse_reference_branch`!
        obtain ⟨_, activation, _, _, agreement⟩ := related
        have allRegisters : compared.frame.regs = state.frame.regs := by
          funext s
          apply (agreement.frame.registers s ?_).symm
          change lowered.linked.maskAt activation.start s = false
          rw [lowered.keepsAllSlots]
        have condCompared : (operand lowered.code.original.entry.params.val cond).read compared.frame.regs =
            some (.bool truth) := by
          rw [allRegisters]; exact condTrue
        rw [oldTermEq] at beforeCode
        have moved := lowered.relocation.terminator lowered.code.original.entry.params.val
          (.Branch cond thenBb thenArgs elseBb elseArgs)
        rw [beforeCode, Option.map_some, Option.map_some] at moved
        cases translated : CoreToFullSsa.term lowered.edit.updated lowered.edit.referenceBase
          lowered.code.original.entry.params.val (fun _ => none) (.Branch cond thenBb thenArgs elseBb elseArgs)
          (CoreToFullSsa.programLink (funIndex := none) output) with
        | none =>
          rw [translated] at moved
          cases moved
        | some candidate =>
          rw [translated, Option.map_some] at moved
          have equation := Option.some.inj moved
          obtain ⟨yesEdge, noEdge, yesCode, noCode, rfl⟩ := lower_reference_branch translated
          rw [← equation]
          have collapsed := collapse_reference_branch (runtime := runtime) (p := target)
            (yes := yesEdge) (no := noEdge) condCompared
          rw [hnt] at afterCode
          cases truth
          · simp only [Bool.false_eq_true, ↓reduceIte, CoreToFullSsa.term, noCode] at afterCode
            obtain rfl := (Option.some.inj afterCode).symm
            exact collapsed
          · simp only [ite_true, CoreToFullSsa.term, yesCode] at afterCode
            obtain rfl := (Option.some.inj afterCode).symm
            exact collapsed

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
