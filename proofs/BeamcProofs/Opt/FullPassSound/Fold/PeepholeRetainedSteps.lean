import BeamcProofs.Opt.FullPassSound.Fold.PeepholeRetained
import BeamcProofs.Opt.FullPassSound.Fold.PeepholeActivation
import BeamcProofs.Opt.FullPassSound.Fold.PeepholeDirection
import BeamcProofs.Opt.FullPassSound.Fold.PeepholeRegisterScope
import BeamcProofs.Opt.FullPassSound.Gvn.WholeExecution

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok push_ok)
open Spec FullMachine FullSsa Extracted Gvn
open CoreToFullSsa (blockPc instr term)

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
    StepAgreement coordinates.layout omitted masks (step runtime source s) (step runtime target t) := by
  obtain ⟨actual, loaded, moved⟩ := linked.retained_instruction rowAt instructionAt piece scan types typedAliases aliases
  obtain ⟨old, atOld, compiled⟩ := linked.original.instruction_at rowAt instructionAt
  have exactOld := Option.some.inj (compiled.symm.trans lowered)
  have actualEq : actual = .prim original :=
    (Option.some.inj (loaded.symm.trans atOld)).trans exactOld
  subst actual
  have current : s.currentModule = run.original.mod_atom.val := history.functionRun.inModule
  have targetPc := congrArg Point.pc same.point
  change t.frame.point.pc = coordinates.layout s.currentModule s.frame.point.pc at targetPc
  have next : coordinates.layout s.currentModule (s.frame.point.pc + 1) = t.frame.point.pc + 1 := by
    rw [targetPc, current, atPc, coordinates.next_address rowAt piece]
    rfl
  have absent := empty_reference_handlers linked.sourceTranslation reachable
  have targetAbsent := same.empty_handlers absent
  rw [step, step, current, atPc, loaded, same.moduleAtom, targetPc, current, atPc, moved]
  rw [← current]
  simp only [exec, rewriteBlock]
  refine same.prim runtime original _ absent.1 targetAbsent.1 absent.2 targetAbsent.2 next ?_ ?_
  · intro pc exit
    obtain ⟨destination, bound, address⟩ := reference_failure_is_entry lowered exit
    exact paired_exit_direction coordinates rowAt (List.getElem?_eq_some_iff.mp instructionAt).1.le
      same current atPc ⟨destination, _, List.getElem?_eq_getElem bound, address⟩
  · intro arg belongs
    exact scope.instruction_reads aliases
      verified fits edgesFit rowAt instructionAt atPc lowered belongs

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
        s.stack = after.stack ∧ s.currentModule = after.currentModule ∧ next.stack = t.stack := by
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
    refine ⟨selected.arguments.map Prod.fst, ?_, written, targetWrites, first.1, first.2, second.1.symm⟩
    cases test <;> simp [selected, controlSuccessors, pc]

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
