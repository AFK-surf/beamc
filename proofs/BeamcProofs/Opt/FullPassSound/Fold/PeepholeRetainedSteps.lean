import BeamcProofs.Opt.FullPassSound.Fold.PeepholeRetained
import BeamcProofs.Opt.FullPassSound.Fold.PeepholeActivation
import BeamcProofs.Opt.FullPassSound.Fold.PeepholeDirection
import BeamcProofs.Opt.FullPassSound.Fold.PeepholeRegisterScope
import BeamcProofs.Opt.FullPassSound.Gvn.WholeExecution

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok push_ok vidx_ok)
open Spec FullMachine FullSsa Extracted Gvn
open CoreToFullSsa (blockPc instr term)

theorem reference_type_reads_bounded {f : ssa.SsaFunction} {row : U32} {column : Nat}
    {block : ssa.SsaBlock} {instruction : ssa.SsaInstr}
    (rowAt : f.blocks.val[row.val]? = some block)
    (instructionAt : block.instrs.val[column]? = some instruction)
    (verified : ssa.verify.verify_code f = ok 0#u8)
    (codeFit : instructionCount f.blocks.val < 2 ^ 32) :
    ∀ id ∈ referenceTypeReads instruction, id.val < f.val_types.val.length := by
  have destination := Licm.verified_destination_bounds verified codeFit
    (List.mem_of_getElem? rowAt) (List.mem_of_getElem? instructionAt)
  obtain ⟨graph, definitions, built, checks⟩ := BeamcProofs.Ssa.verify_code_def_before_use f verified
  obtain ⟨_, _, _, _, _, _, numbered, collected, _, _, _, verifierChecks⟩ :=
    BeamcProofs.Ssa.verify_dom_checks f verified
  have bounded := (collect_defs_layout (verifier_definition_nodes_fit numbered codeFit) collected).2
  have atRow := (List.getElem?_eq_some_iff.mp rowAt).1
  let rowIndex : Usize := UScalar.cast .Usize row
  have rowIndexAt : rowIndex.val = row.val := BeamcProofs.Ssa.cast_usize row
  have rowIndexIn : rowIndex.val < f.blocks.val.length := rowIndexAt.symm ▸ atRow
  have blockAt : f.blocks.val[rowIndex.val] = block :=
    (List.getElem?_eq_some_iff.mp (rowIndexAt.symm ▸ rowAt : f.blocks.val[rowIndex.val]? = some block)).2
  have capacity := block.instrs.slice.property
  have inside := (List.getElem?_eq_some_iff.mp instructionAt).1
  let index : Usize := UScalar.ofNatCore column (by scalar_tac)
  have indexAt : index.val = column := UScalar.ofNatCore_val_eq ..
  have storedInside : index.val < f.blocks.val[rowIndex.val].instrs.val.length := by
    rwa [blockAt, indexAt]
  obtain ⟨operands, _, _, _, read, _, _, _, _⟩ := (verifierChecks rowIndex rowIndexIn).2 index storedInside
  have loaded : f.blocks.val[rowIndex.val].instrs.val[index.val] = instruction := by
    apply Option.some.inj
    simpa only [blockAt, indexAt, List.getElem?_eq_getElem inside] using instructionAt
  have computed : ssa.verify.instr_uses instruction (alloc.vec.Vec.new ssa.ValId) = ok operands :=
    loaded ▸ read
  have values := verifierInstructionUses_eq computed
  have operand (id : ssa.ValId) (readId : id ∈ verifierInstructionUses instruction) :
      id.val < f.val_types.val.length := by
    obtain ⟨_, _, _, _, _, _, comesBefore⟩ :=
      (checks rowIndex rowIndexIn).2 index storedInside id operands read (values.symm ▸ readId)
    obtain ⟨_, _, site, _⟩ := comesBefore
    apply bounded
    cases site with
    | parameter row block found _ atParam _ =>
      obtain ⟨value, present, equal⟩ := atParam
      have same : value = id := UScalar.eq_of_val_eq equal
      change alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SsaBlock)
        f.blocks row = ok block at found
      obtain ⟨inside, actual⟩ := vidx_ok _ _ _ found
      have inFunction : block ∈ f.blocks.val := actual ▸ List.getElem_mem inside
      exact List.mem_flatMap.mpr ⟨block, inFunction, List.mem_append_left _ (same ▸ present)⟩
    | destination row index block opcode _ _ destinations found instruction _ _ result atDest _ =>
      obtain ⟨value, present, equal⟩ := atDest
      have same : value = id := UScalar.eq_of_val_eq equal
      change alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SsaBlock)
        f.blocks row = ok block at found
      change alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SsaInstr)
        block.instrs index = ok opcode at instruction
      obtain ⟨inside, actual⟩ := vidx_ok _ _ _ found
      obtain ⟨codeInside, codeActual⟩ := vidx_ok _ _ _ instruction
      have inFunction : block ∈ f.blocks.val := actual ▸ List.getElem_mem inside
      have inBlock : opcode ∈ block.instrs.val := codeActual ▸ List.getElem_mem codeInside
      rw [← verifierDestinations_eq result, same] at present
      exact List.mem_flatMap.mpr ⟨block, inFunction, List.mem_append_right _
        (List.mem_flatMap.mpr ⟨opcode, inBlock, present⟩)⟩
  intro id reads
  suffices id ∈ verifierDestinations instruction ∨ id ∈ verifierInstructionUses instruction from
    this.elim (destination id) (operand id)
  cases instruction <;>
    simp only [referenceTypeReads, verifierInstructionUses, verifierDestinations, List.mem_cons,
      List.not_mem_nil, or_false] at reads ⊢
  all_goals first
    | exact .inl reads
    | exact reads
    | (split at reads
       · exact .inl reads
       · exact absurd reads List.not_mem_nil)

variable {input output : ssa.SsaProgram} {fi : Usize} {initial final : opt.facts.Facts}
  {run : PeepholeExecution input output fi initial final}
  {source target : Program} {external : Exports} {coordinates : PeepholeCoordinates run}
  {runtime : Runtime World} {s t : State World} {process : Process World} {args : List FullVal}
  {omitted : Nat → Bool} {masks : List (Nat → Bool)}

private theorem reduction_chunk (coordinates : PeepholeCoordinates run)
    {row column : Nat} {block : ssa.SsaBlock} {cost : U32}
    (rowAt : run.original.blocks.val[row]? = some block)
    (instructionAt : block.instrs.val[column]? = some (.RedsCheck cost)) :
    (coordinates.chunks row)[column]? = some [.RedsCheck cost] := by
  have geometry := coordinates.row rowAt
  by_cases visited : ∃ id : U32, id.val = row ∧ id ∈ run.cfg.rpo.val
  · obtain ⟨id, value, inRpo⟩ := visited
    obtain ⟨_, _, sites⟩ := geometry.visited id value inRpo
    have index : column < (coordinates.chunks row).length := by
      rw [geometry.sourceWidth]
      exact (List.getElem?_eq_some_iff.mp instructionAt).1
    have piece : (coordinates.chunks row)[column]? = some (coordinates.chunks row)[column] :=
      List.getElem?_eq_getElem index
    obtain ⟨_, before, after, savedAt, _, ran, prefixEq, extendedEq⟩ := (sites piece).origin
    cases Option.some.inj (savedAt.symm.trans instructionAt)
    simp only [opt.fold.peephole_instr, opt.ir.instr_subst_uses, bind_ok] at ran
    change Std.bind (alloc.vec.Vec.push before.output (.RedsCheck cost))
      (fun code => ok (before.fn, before.facts, before.origins, code)) = _ at ran
    rw [bind_eq_ok] at ran
    obtain ⟨code, pushed, done⟩ := ran
    have written := congrArg (fun result : _ × _ × _ × alloc.vec.Vec ssa.SsaInstr => result.2.2.2.val)
      (Result.ok_injective done)
    rw [push_ok _ _ _ pushed, prefixEq, extendedEq] at written
    exact (List.append_cancel_left written).symm ▸ piece
  · rw [geometry.unvisited (fun id equal inRpo => visited ⟨id, equal, inRpo⟩),
      List.getElem?_map, instructionAt]
    rfl

private theorem paired_exit_direction (coordinates : PeepholeCoordinates run)
    {row column : Nat} {block : ssa.SsaBlock}
    (rowAt : run.original.blocks.val[row]? = some block)
    (inside : column ≤ block.instrs.val.length)
    (same : StateAgreement coordinates.layout omitted masks s t)
    (moduleAt : s.currentModule = run.original.mod_atom.val)
    (position : s.frame.point.pc = blockPc run.original run.replacement.referenceBase row + column)
    {dest : Nat}
    (address : ∃ targetRow : ssa.BlockId, ∃ targetBlock,
      run.original.blocks.val[targetRow.val]? = some targetBlock ∧
      dest = blockPc run.original run.replacement.referenceBase targetRow.val) :
    coordinates.layout s.currentModule dest ≤ t.frame.point.pc ↔ dest ≤ s.frame.point.pc := by
  obtain ⟨targetRow, targetBlock, targetAt, destAt⟩ := address
  have targetPc := congrArg Point.pc same.point
  change t.frame.point.pc = coordinates.layout s.currentModule s.frame.point.pc at targetPc
  rw [targetPc, moduleAt, position, destAt]
  exact coordinates.jump_direction rowAt targetAt inside

private theorem paired_prim_effects {layout : PcLayout} {s t after next : State World} {trace : Trace}
    (moduleAt : t.currentModule = s.currentModule) (processAt : t.process = s.process)
    (runtime : Runtime World) (body : PrimBlock)
    (rewrite : Operand → Operand)
    (sourceHandlers : NoReferenceHandlers s) (targetHandlers : NoReferenceHandlers t)
    (reads : ∀ arg ∈ body.args, (rewrite arg).read t.frame.regs = arg.read s.frame.regs)
    (ran : execPrim runtime s body = .next trace after)
    (ranTarget : execPrim runtime t
      { body with args := body.args.map rewrite, failBlock := body.failBlock.map (layout s.currentModule) } =
        .next trace next) :
    ∃ writes, (after.frame.point.pc, writes) ∈ primitiveSuccessors s.frame.point.pc [] body ∧
      RegisterEffect s.frame.regs after.frame.regs writes ∧ RegisterEffect t.frame.regs next.frame.regs writes ∧
      s.stack = after.stack ∧ s.currentModule = after.currentModule ∧ next.stack = t.stack ∧
      (next.frame.point.pc, writes) ∈ primitiveSuccessors t.frame.point.pc []
        { body with args := body.args.map rewrite, failBlock := body.failBlock.map (layout s.currentModule) } := by
  let rewritten := { body with args := body.args.map rewrite, failBlock := body.failBlock.map (layout s.currentModule) }
  have first := local_primitive runtime s sourceHandlers body
  have second := local_primitive runtime t targetHandlers rewritten
  rw [ran] at first
  have ranTarget' : execPrim runtime t rewritten = .next trace next := ranTarget
  rw [ranTarget'] at second
  cases read : body.args.mapM (Operand.read s.frame.regs) with
  | none => simp [execPrim, read] at ran
  | some values =>
    have rewrittenReads : rewritten.args.mapM (Operand.read t.frame.regs) = some values :=
      (mapM_read_agreement body.args reads).trans read
    have evaluate (arguments : List FullVal) :
        rewritten.op.eval runtime t.currentModule t.process arguments =
          body.op.eval runtime s.currentModule s.process arguments := by
      change body.op.eval runtime _ _ _ = _
      rw [moduleAt, processAt]
    cases evaluated : body.op.eval runtime s.currentModule s.process values with
    | malformed => simp [execPrim, read, evaluated] at ran
    | values results process events =>
      obtain ⟨pc, written⟩ := execPrim_success_effect runtime s body read evaluated ran
      obtain ⟨targetPc, targetWrites⟩ := execPrim_success_effect runtime t rewritten rewrittenReads
        ((evaluate values).trans evaluated) ranTarget'
      exact ⟨body.replacements, by simp [primitiveSuccessors, pc], written, targetWrites,
        first.1, first.2, second.1.symm, by simp [primitiveSuccessors, targetPc]⟩
    | failed exception process events =>
      cases failure : body.failBlock with
      | none =>
        have raises : ({s with process} : State World).raise exception = .done [.evExit exception] (.exited exception) :=
          unwind_empty_handlers process exception sourceHandlers.1 sourceHandlers.2
        simp [execPrim, read, evaluated, failure, raises, TracedStep.prepend] at ran
      | some failedAt =>
        obtain ⟨pc, written⟩ := execPrim_sideExit_effect runtime s body read evaluated failure ran
        have targetFailure : rewritten.failBlock = some (layout s.currentModule failedAt) := by
          simp [rewritten, failure]
        obtain ⟨targetPc, targetWrites⟩ := execPrim_sideExit_effect runtime t rewritten rewrittenReads
          ((evaluate values).trans evaluated) targetFailure ranTarget'
        exact ⟨[], by simp [primitiveSuccessors, pc, failure], written, targetWrites,
          first.1, first.2, second.1.symm, by simp [primitiveSuccessors, targetPc]⟩

/-- A retained instruction uses the same operation and reads after the
production prefix has executed. A nonempty prefix is emitted only for
operations without a failure continuation. -/
theorem LinkedPeephole.retained_primitive_at_end
    (linked : LinkedPeephole run coordinates source target external)
    {row column offset : Nat} {block : ssa.SsaBlock} {instruction staged : ssa.SsaInstr}
    {snapshot : Slice ssa.ValId} {original : PrimBlock} {chunk : List ssa.SsaInstr}
    (rowAt : run.original.blocks.val[row]? = some block)
    (instructionAt : block.instrs.val[column]? = some instruction)
    (piece : (coordinates.chunks row)[column]? = some chunk)
    (atEnd : chunk[offset]? = some staged) (width : chunk.length = offset + 1)
    (failure : offset = 0 ∨ original.failBlock = none)
    (scan : opt.ir.instr_subst_uses instruction snapshot = ok staged)
    (types : ∀ id ∈ referenceTypeReads instruction, id.val < run.original.val_types.val.length)
    (typedAliases : ∀ id : ssa.ValId, run.updated.val_types.val[id.val]? =
      run.updated.val_types.val[(replacementId run.resolved id).val]?)
    (lowered : instr run.original run.replacement.referenceBase linked.original.entry.params.val
      instruction linked.original.link = some (.prim original))
    (verified : ssa.verify.verify_code run.original = ok 0#u8)
    (fits : instructionCount run.original.blocks.val < 2 ^ 32)
    (edgesFit : ∀ g, ssa.verify.build_segments run.original = ok g → g.slist.val.length < 2 ^ 32)
    (reachable : ProgramReachable runtime source s)
    (history : ReferenceRun linked.original.cfg runtime source process args s.stack s)
    (atPc : s.frame.point.pc = blockPc run.original run.replacement.referenceBase row + column)
    (same : StateAgreement coordinates.layout omitted masks s t)
    (scope : ScopedRegisterAgreement linked.original (replacementId run.resolved) s.frame.point.pc s.frame.regs t.frame.regs)
    (aliases : SnapshotResolves run.resolved (some snapshot)) :
    let finishing := t.atPc (t.frame.point.pc + offset)
    StepAgreement coordinates.layout omitted masks (step runtime source s) (step runtime target finishing) ∧
    ∀ {trace : Trace} {after next : State World},
      step runtime source s = .next trace after → step runtime target finishing = .next trace next →
      ∃ writes, (after.frame.point.pc, writes) ∈ primitiveSuccessors s.frame.point.pc [] original ∧
        RegisterEffect s.frame.regs after.frame.regs writes ∧ RegisterEffect t.frame.regs next.frame.regs writes ∧
        s.stack = after.stack ∧ s.currentModule = after.currentModule ∧ next.stack = t.stack ∧
        linked.updated.cfg.edge finishing.frame.point.pc next.frame.point.pc writes := by
  intro finishing
  obtain ⟨actual, loaded, moved⟩ :=
    linked.retained_instruction_at rowAt instructionAt piece atEnd scan types typedAliases aliases
  obtain ⟨old, atOld, compiled⟩ := linked.original.instruction_at rowAt instructionAt
  have exactOld := Option.some.inj (compiled.symm.trans lowered)
  have actualEq : actual = .prim original :=
    (Option.some.inj (loaded.symm.trans atOld)).trans exactOld
  subst actual
  have inside := (List.getElem?_eq_some_iff.mp instructionAt).1
  have current : s.currentModule = run.original.mod_atom.val := history.functionRun.inModule
  have targetPc := congrArg Point.pc same.point
  change t.frame.point.pc = coordinates.layout s.currentModule s.frame.point.pc at targetPc
  have finalPc : finishing.frame.point.pc =
      coordinates.layout run.original.mod_atom.val (blockPc run.original run.replacement.referenceBase row + column) + offset := by
    change t.frame.point.pc + offset = _
    rw [targetPc, current, atPc]
  have next : coordinates.layout s.currentModule (s.frame.point.pc + 1) = finishing.frame.point.pc + 1 := by
    rw [current, atPc, Nat.add_assoc, coordinates.address rowAt inside,
      finalPc, coordinates.address rowAt inside.le, coordinates.column_next piece, width]
    omega
  have absent := empty_reference_handlers linked.sourceTranslation reachable
  have targetAbsent := same.empty_handlers absent
  have finishMod : finishing.currentModule = run.original.mod_atom.val := same.moduleAtom.trans current
  rw [step, step, current, atPc, loaded, finishMod, finalPc, moved]
  rw [← current]
  simp only [exec, rewriteBlock]
  let rewrite := selectedOperandRewrite linked.original.entry.params.val run.resolved (some snapshot)
  have reads (arg : Operand) (belongs : arg ∈ original.args) :
      (rewrite arg).read finishing.frame.regs = arg.read s.frame.regs :=
    scope.instruction_reads aliases verified fits edgesFit rowAt instructionAt atPc lowered belongs
  refine ⟨?_, ?_⟩
  · rcases failure with noPrefix | noFailure
    · have sameState : finishing = t := by
        dsimp only [finishing]
        rw [noPrefix, Nat.add_zero]
        cases t
        rfl
      rw [sameState] at next reads ⊢
      refine same.prim runtime original rewrite absent.1 targetAbsent.1 absent.2 targetAbsent.2 next ?_ reads
      intro pc exit
      obtain ⟨destination, bound, address⟩ := reference_failure_is_entry lowered exit
      exact paired_exit_direction coordinates rowAt inside.le same current atPc
        ⟨destination, _, List.getElem?_eq_getElem bound, address⟩
    · have anchored : StateAgreement coordinates.layout omitted masks s
          (finishing.atPc (coordinates.layout s.currentModule s.frame.point.pc)) := by
        rw [← targetPc]
        exact same
      rw [noFailure]
      exact anchored.prim_without_failure_at_end runtime original rewrite absent.1 targetAbsent.1
        absent.2 targetAbsent.2 next noFailure reads
  · rw [← atPc, ← congrArg (· + offset) targetPc]
    intro trace after next sourceStep targetStep
    obtain ⟨writes, arm, sourceWrites, targetWrites, sourceStack, sourceModule, targetStack, targetArm⟩ :=
      paired_prim_effects (t := finishing) (layout := coordinates.layout) same.moduleAtom same.process
        runtime original rewrite absent targetAbsent reads sourceStep targetStep
    have exactCode : (target.blocks run.updated.mod_atom.val)[finishing.frame.point.pc]? = some (.prim
        { original with args := original.args.map rewrite, failBlock := original.failBlock.map (coordinates.layout s.currentModule) }) := by
      rw [linked.linked.moduleAtom, finalPc, moved, current]
      rfl
    have atFinish : finishing.frame.point.pc = t.frame.point.pc + offset := rfl
    rw [atFinish] at exactCode targetArm
    exact ⟨writes, arm, sourceWrites, targetWrites, sourceStack, sourceModule, targetStack,
      by simpa only [FunctionCfg.edge, ReferenceFunctionCode.cfg, FunctionCfg.ofProgram, exactCode] using targetArm⟩

/-- A one-instruction retained chunk performs the original primitive,
with relocated failure entry and the reads selected by the actual
scan and final substitution. -/
theorem LinkedPeephole.retained_primitive_steps
    (linked : LinkedPeephole run coordinates source target external)
    {row column : Nat} {block : ssa.SsaBlock} {instruction staged : ssa.SsaInstr}
    {snapshot : Slice ssa.ValId} {original : PrimBlock}
    (rowAt : run.original.blocks.val[row]? = some block)
    (instructionAt : block.instrs.val[column]? = some instruction)
    (piece : (coordinates.chunks row)[column]? = some [staged])
    (scan : opt.ir.instr_subst_uses instruction snapshot = ok staged)
    (types : ∀ id ∈ referenceTypeReads instruction, id.val < run.original.val_types.val.length)
    (typedAliases : ∀ id : ssa.ValId, run.updated.val_types.val[id.val]? =
      run.updated.val_types.val[(replacementId run.resolved id).val]?)
    (lowered : instr run.original run.replacement.referenceBase linked.original.entry.params.val
      instruction linked.original.link = some (.prim original))
    (verified : ssa.verify.verify_code run.original = ok 0#u8)
    (fits : instructionCount run.original.blocks.val < 2 ^ 32)
    (edgesFit : ∀ g, ssa.verify.build_segments run.original = ok g → g.slist.val.length < 2 ^ 32)
    (reachable : ProgramReachable runtime source s)
    (history : ReferenceRun linked.original.cfg runtime source process args s.stack s)
    (atPc : s.frame.point.pc = blockPc run.original run.replacement.referenceBase row + column)
    (same : StateAgreement coordinates.layout omitted masks s t)
    (scope : ScopedRegisterAgreement linked.original (replacementId run.resolved) s.frame.point.pc s.frame.regs t.frame.regs)
    (aliases : SnapshotResolves run.resolved (some snapshot)) :
    StepAgreement coordinates.layout omitted masks (step runtime source s) (step runtime target t) ∧
    ∀ {trace : Trace} {after next : State World},
      step runtime source s = .next trace after → step runtime target t = .next trace next →
      ∃ writes, (after.frame.point.pc, writes) ∈ primitiveSuccessors s.frame.point.pc [] original ∧
        RegisterEffect s.frame.regs after.frame.regs writes ∧ RegisterEffect t.frame.regs next.frame.regs writes ∧
        s.stack = after.stack ∧ s.currentModule = after.currentModule ∧ next.stack = t.stack ∧
        linked.updated.cfg.edge t.frame.point.pc next.frame.point.pc writes := by
  have geometry : (t.atPc (t.frame.point.pc + 0)) = t := by
    cases t
    rfl
  simpa only [geometry] using
    linked.retained_primitive_at_end rowAt instructionAt piece (offset := 0) rfl rfl (.inl rfl)
      scan types typedAliases lowered verified fits edgesFit reachable history atPc same scope aliases

/-- Both PCs load the same reduction check and the scan emits one instruction. -/
theorem LinkedPeephole.retained_reductions_code
    (linked : LinkedPeephole run coordinates source target external)
    {row column : Nat} {block : ssa.SsaBlock} {cost : U32}
    (rowAt : run.original.blocks.val[row]? = some block)
    (instructionAt : block.instrs.val[column]? = some (.RedsCheck cost)) :
    (coordinates.chunks row)[column]? = some [.RedsCheck cost] ∧
    (source.blocks run.original.mod_atom.val)[blockPc run.original run.replacement.referenceBase row + column]? =
      some (.control (.checkReductions cost.val)) ∧
    (target.blocks run.original.mod_atom.val)[coordinates.layout run.original.mod_atom.val
      (blockPc run.original run.replacement.referenceBase row + column)]? =
      some (.control (.checkReductions cost.val)) := by
  have piece := reduction_chunk coordinates rowAt instructionAt
  obtain ⟨old, sourceCode, sourceLowering⟩ := linked.original.instruction_at rowAt instructionAt
  obtain ⟨rewritten, new, rewrite, targetCode, targetLowering⟩ :=
    linked.emitted_reference_code rowAt piece (offset := 0) rfl
  have instruction : rewritten = .RedsCheck cost := by
    change ok (.RedsCheck cost) = ok rewritten at rewrite
    exact (Result.ok_injective rewrite).symm
  subst rewritten
  change some (.control (.checkReductions cost.val)) = some old at sourceLowering
  change some (.control (.checkReductions cost.val)) = some new at targetLowering
  obtain rfl := (Option.some.inj sourceLowering).symm
  obtain rfl := (Option.some.inj targetLowering).symm
  rw [linked.linked.moduleAtom, Nat.add_zero, ← coordinates.address rowAt
    (List.getElem?_eq_some_iff.mp instructionAt).1.le] at targetCode
  exact ⟨piece, sourceCode, targetCode⟩

/-- A retained reduction check charges the same cost and moves to the
relocated next instruction, even when the following chunk is empty. -/
theorem LinkedPeephole.retained_reductions_steps
    (linked : LinkedPeephole run coordinates source target external)
    {row column : Nat} {block : ssa.SsaBlock} {cost : U32}
    (rowAt : run.original.blocks.val[row]? = some block)
    (instructionAt : block.instrs.val[column]? = some (.RedsCheck cost))
    (moduleAt : s.currentModule = run.original.mod_atom.val)
    (atPc : s.frame.point.pc = blockPc run.original run.replacement.referenceBase row + column)
    (same : StateAgreement coordinates.layout omitted masks s t) :
    StepAgreement coordinates.layout omitted masks (step runtime source s) (step runtime target t) := by
  obtain ⟨piece, sourceCode, targetCode⟩ := linked.retained_reductions_code rowAt instructionAt
  have targetPc := congrArg Point.pc same.point
  change t.frame.point.pc = coordinates.layout s.currentModule s.frame.point.pc at targetPc
  have next : coordinates.layout s.currentModule (s.frame.point.pc + 1) = t.frame.point.pc + 1 := by
    rw [targetPc, moduleAt, atPc, coordinates.next_address rowAt piece]
    rfl
  rw [step, step, moduleAt, atPc, sourceCode, same.moduleAtom, targetPc, moduleAt, atPc, targetCode]
  exact same.checkReductions (a := source) (b := target) runtime cost.val next

/-- The original branch reads the same operands, copies them to the same
parameter slots and charges the same reduction after row relocation. -/
theorem LinkedPeephole.retained_branch_steps
    (linked : LinkedPeephole run coordinates source target external)
    {row : U32} {block : ssa.SsaBlock} {condition : Operand} {yes no : Edge}
    (rowAt : run.original.blocks.val[row.val]? = some block)
    (lowered : term run.original run.replacement.referenceBase linked.original.entry.params.val
      linked.original.resolve block.term linked.original.link = some (.condBr condition yes no))
    (verified : ssa.verify.verify_code run.original = ok 0#u8)
    (fits : instructionCount run.original.blocks.val < 2 ^ 32)
    (edgesFit : ∀ g, ssa.verify.build_segments run.original = ok g → g.slist.val.length < 2 ^ 32)
    (history : ReferenceRun linked.original.cfg runtime source process args s.stack s)
    (atPc : s.frame.point.pc = blockPc run.original run.replacement.referenceBase row.val + block.instrs.val.length)
    (same : StateAgreement coordinates.layout omitted masks s t)
    (scope : ScopedRegisterAgreement linked.original (replacementId run.resolved) s.frame.point.pc s.frame.regs t.frame.regs)
    (tableFit : run.scanned.val_types.val.length ≤ 2 ^ 32)
    (within : run.rawSubstitution.val.length ≤ run.scanned.val_types.val.length)
    (fixed : ∀ (index : Nat) (representative : ssa.ValId), run.rawSubstitution.val[index]? = some representative →
      replacementId run.rawSubstitution.slice representative = representative) :
    StepAgreement coordinates.layout omitted masks (step runtime source s) (step runtime target t) ∧
    ∀ {trace : Trace} {after next : State World},
      step runtime source s = .next trace after → step runtime target t = .next trace next →
      ∃ writes, (after.frame.point.pc, writes) ∈ controlSuccessors s.frame.point.pc [] (.condBr condition yes no) ∧
        RegisterEffect s.frame.regs after.frame.regs writes ∧ RegisterEffect t.frame.regs next.frame.regs writes ∧
        s.stack = after.stack ∧ s.currentModule = after.currentModule ∧ next.stack = t.stack ∧
        linked.updated.cfg.edge t.frame.point.pc next.frame.point.pc writes := by
  obtain ⟨original, snapshot, scanned, loaded, moved⟩ := linked.terminator rowAt
  obtain ⟨actual, sourceAt, translated⟩ := linked.original.terminator_at rowAt
  have exactActual := Option.some.inj (translated.symm.trans lowered)
  have originalEq : original = .condBr condition yes no := by
    have same := Block.control.inj (Option.some.inj (loaded.symm.trans sourceAt))
    exact same.trans exactActual
  subst original
  have current : s.currentModule = run.original.mod_atom.val := history.functionRun.inModule
  have targetPc := congrArg Point.pc same.point
  change t.frame.point.pc = coordinates.layout s.currentModule s.frame.point.pc at targetPc
  let rewrite := selectedOperandRewrite linked.original.entry.params.val run.resolved snapshot
  let relocate (edge : Edge) : Edge := ⟨coordinates.layout s.currentModule edge.target,
    edge.arguments.map (fun pair => (pair.1, rewrite pair.2))⟩
  have scannedSound : SnapshotResolves run.resolved snapshot := by
    intro table found
    obtain ⟨after, stage, rfl⟩ := scanned table found
    exact stage.snapshot_resolves verified fits tableFit within fixed _ rfl
  have reads (arg : Operand) (belongs : arg ∈ controlOperands (.condBr condition yes no)) :
      (rewrite arg).read t.frame.regs = arg.read s.frame.regs :=
    scope.terminator_reads scannedSound verified fits edgesFit rowAt atPc lowered belongs
  have takes : step runtime source s = execTerm runtime source s (.condBr condition yes no) := by
    rw [step, current, atPc, loaded]
    rfl
  have movedStep : step runtime target t = execTerm runtime target t
      (.condBr (rewrite condition) (relocate yes) (relocate no)) := by
    rw [step, same.moduleAtom, targetPc, current, atPc, moved, ← current]
    rfl
  constructor
  · rw [takes, movedStep]
    refine same.conditional (a := source) (b := target) runtime condition yes no rewrite ?_ reads
    intro pc arm
    have jumps : ∃ writes, (pc, writes) ∈ controlSuccessors s.frame.point.pc [] (.condBr condition yes no) := by
      rcases arm with rfl | rfl
      · exact ⟨_, List.mem_cons_self⟩
      · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self⟩
    obtain ⟨writes, placed⟩ := jumps
    obtain ⟨targetId, _, next, got, address, _⟩ := lowered_terminator_transfer lowered placed
    exact paired_exit_direction coordinates rowAt (Nat.le_refl _) same current atPc ⟨targetId, next, got, address⟩
  · intro trace after next ran movedRan
    rw [takes] at ran
    rw [movedStep] at movedRan
    have first := local_conditional runtime source s condition yes no
    rw [ran] at first
    have second := local_conditional runtime target t (rewrite condition) (relocate yes) (relocate no)
    rw [movedRan] at second
    have conditionAt := reads condition (by simp [controlOperands])
    simp only [execTerm] at ran
    simp only [execTerm, conditionAt] at movedRan
    split at ran <;> try cases ran
    rename_i test read
    rw [read] at movedRan
    let selected := if test then yes else no
    have ranEdge : execEdge runtime s selected = .next trace after := ran
    have ranTarget : execEdge runtime t (relocate selected) = .next trace next := by
      cases test <;> exact movedRan
    obtain ⟨pc, written⟩ := execEdge_effect runtime s selected ranEdge
    have targetWrites := (execEdge_effect runtime t (relocate selected) ranTarget).2
    have sameSlots : (relocate selected).arguments.map Prod.fst = selected.arguments.map Prod.fst := by
      simp [relocate, List.map_map, Function.comp_def]
    rw [sameSlots] at targetWrites
    refine ⟨selected.arguments.map Prod.fst, ?_, written, targetWrites, first.1, first.2, second.1.symm, ?_⟩
    · cases test <;> simp [selected, controlSuccessors, pc]
    · have targetFound : (target.blocks run.updated.mod_atom.val)[t.frame.point.pc]? =
          some (.control (.condBr (rewrite condition) (relocate yes) (relocate no))) := by
        rw [linked.linked.moduleAtom, targetPc, current, atPc, moved]
        simp only [relocate, current, rewrite]
        rfl
      have targetAddr := (execEdge_effect runtime t (relocate selected) ranTarget).1
      simp only [FunctionCfg.edge, ReferenceFunctionCode.cfg, FunctionCfg.ofProgram, targetFound]
      rw [← sameSlots]
      cases test <;> simp [selected, controlSuccessors, targetAddr]

/-- A matched production return reads the same ordered value list in
both activations. -/
theorem LinkedPeephole.retained_return_execution
    (linked : LinkedPeephole run coordinates source target external)
    {row : U32} {block : ssa.SsaBlock} {values : List Operand}
    (rowAt : run.original.blocks.val[row.val]? = some block)
    (lowered : term run.original run.replacement.referenceBase linked.original.entry.params.val
      linked.original.resolve block.term linked.original.link = some (.retMany values))
    (verified : ssa.verify.verify_code run.original = ok 0#u8)
    (fits : instructionCount run.original.blocks.val < 2 ^ 32)
    (edgesFit : ∀ g, ssa.verify.build_segments run.original = ok g → g.slist.val.length < 2 ^ 32)
    (history : ReferenceRun linked.original.cfg runtime source process args s.stack s)
    (atPc : s.frame.point.pc = blockPc run.original run.replacement.referenceBase row.val + block.instrs.val.length)
    (same : StateAgreement coordinates.layout omitted masks s t)
    (scope : ScopedRegisterAgreement linked.original (replacementId run.resolved) s.frame.point.pc s.frame.regs t.frame.regs)
    (tableFit : run.scanned.val_types.val.length ≤ 2 ^ 32)
    (within : run.rawSubstitution.val.length ≤ run.scanned.val_types.val.length)
    (fixed : ∀ (index : Nat) (representative : ssa.ValId), run.rawSubstitution.val[index]? = some representative →
      replacementId run.rawSubstitution.slice representative = representative) :
    ∃ args : Option (List FullVal),
      step runtime source s = (match args with | some results => returnValues s results | none => .stuck) ∧
      step runtime target t = (match args with | some results => returnValues t results | none => .stuck) := by
  obtain ⟨original, snapshot, scanned, loaded, moved⟩ := linked.terminator rowAt
  obtain ⟨actual, sourceAt, translated⟩ := linked.original.terminator_at rowAt
  have originalEq : original = .retMany values :=
    (Block.control.inj (Option.some.inj (loaded.symm.trans sourceAt))).trans
      (Option.some.inj (translated.symm.trans lowered))
  subst original
  have current : s.currentModule = run.original.mod_atom.val := history.functionRun.inModule
  have targetPc := congrArg Point.pc same.point
  change t.frame.point.pc = coordinates.layout s.currentModule s.frame.point.pc at targetPc
  rw [step, step, current, atPc, loaded, same.moduleAtom, targetPc, current, atPc, moved]
  have scannedSound : SnapshotResolves run.resolved snapshot := by
    intro table found
    obtain ⟨after, stage, rfl⟩ := scanned table found
    exact stage.snapshot_resolves verified fits tableFit within fixed _ rfl
  let rewrite := selectedOperandRewrite linked.original.entry.params.val run.resolved snapshot
  have reads : (values.map rewrite).mapM (Operand.read t.frame.regs) =
      values.mapM (Operand.read s.frame.regs) :=
    mapM_read_agreement values (fun arg member =>
      scope.terminator_reads scannedSound verified fits edgesFit rowAt atPc lowered
        (by simpa only [controlOperands] using member))
  refine ⟨values.mapM (Operand.read s.frame.regs), ?_, ?_⟩
  · change execTerm runtime source s (.retMany values) = _
    rfl
  · change execTerm runtime target t (.retMany (values.map rewrite)) = _
    simp only [execTerm, reads]
    cases values.mapM (Operand.read s.frame.regs) <;> rfl

end BeamcProofs.Opt.FullPassSound.Fold
