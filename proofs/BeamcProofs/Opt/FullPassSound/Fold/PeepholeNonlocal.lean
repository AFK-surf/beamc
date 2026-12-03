import BeamcProofs.Opt.FullPassSound.Fold.PeepholeCallSlots
import BeamcProofs.Opt.FullPassSound.Fold.PeepholeRetainedSteps

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa Extracted Gvn
open CoreToFullSsa (blockPc instr term)

variable {input output : ssa.SsaProgram} {fi : Usize} {initial final : opt.facts.Facts}
  {run : PeepholeExecution input output fi initial final}
  {source target : Program} {external : Exports} {coordinates : PeepholeCoordinates run}
  {runtime : Runtime World} {s t : State World} {process : Process World} {args : List FullVal}
  {omitted : Nat → Bool} {masks : List (Nat → Bool)}
  {maskAt : Point → Nat → Bool} {post : State World → State World → Prop}

/-- Saving calls use a singleton production chunk, so the saved PC points
to the same relocated continuation even after a preceding expansion. -/
theorem LinkedPeephole.retained_call_steps
    (linked : LinkedPeephole run coordinates source target external)
    {row column : Nat} {block : ssa.SsaBlock} {instruction staged : ssa.SsaInstr}
    {snapshot : Slice ssa.ValId} {term : Term} {mode : CallMode}
    (rowAt : run.original.blocks.val[row]? = some block)
    (instructionAt : block.instrs.val[column]? = some instruction)
    (piece : (coordinates.chunks row)[column]? = some [staged])
    (scan : opt.ir.instr_subst_uses instruction snapshot = ok staged)
    (types : ∀ id ∈ referenceTypeReads instruction, id.val < run.original.val_types.val.length)
    (scanTypes : ∀ {a b}, opt.ir.r a snapshot = ok b →
      run.updated.val_types.val[a.val]? = run.updated.val_types.val[b.val]?)
    (finalTypes : ∀ {a b}, opt.ir.r a run.resolved = ok b →
      run.updated.val_types.val[a.val]? = run.updated.val_types.val[b.val]?)
    (lowered : instr run.original run.replacement.referenceBase linked.original.entry.params.val
      instruction linked.original.link = some (.control term))
    (call : controlCallMode term = some mode)
    (nonlocal : ssaLocalBlock (.control term) = false)
    (verified : ssa.verify.verify_code run.original = ok 0#u8)
    (fits : instructionCount run.original.blocks.val < 2 ^ 32)
    (edgesFit : ∀ g, ssa.verify.build_segments run.original = ok g → g.slist.val.length < 2 ^ 32)
    (reachable : ProgramReachable runtime source s)
    (history : ReferenceRun linked.original.cfg runtime source process args s.stack s)
    (atPc : s.frame.point.pc = blockPc run.original run.replacement.referenceBase row + column)
    (same : StateAgreement coordinates.layout omitted masks s t)
    (scope : ScopedRegisterAgreement linked.original (replacementId run.resolved) s.frame.point.pc s.frame.regs t.frame.regs)
    (aliases : SnapshotResolves run.resolved (some snapshot))
    (afterCall : CallPost coordinates.layout omitted masks maskAt (ReferenceEntry input) mode s t post)
    (afterReturn : ∀ values, MatchedMachineResult post (returnValues s values) (returnValues t values)) :
    MatchedMachineResult post (step runtime source s) (step runtime target t) := by
  obtain ⟨actual, loaded, moved⟩ := linked.retained_instruction rowAt instructionAt piece scan types scanTypes finalTypes
  obtain ⟨old, oldAt, compiled⟩ := linked.original.instruction_at rowAt instructionAt
  have exactOld := Option.some.inj (compiled.symm.trans lowered)
  have exactActual := (Option.some.inj (loaded.symm.trans oldAt)).trans exactOld
  subst actual
  have current : s.currentModule = run.original.mod_atom.val := history.functionRun.inModule
  have targetPc := congrArg Point.pc same.point
  change t.frame.point.pc = coordinates.layout s.currentModule s.frame.point.pc at targetPc
  have sourceAt : (source.blocks s.currentModule)[s.frame.point.pc]? = some (.control term) := by
    rw [current, atPc, loaded]
  have direct : DirectEntry input s.currentModule (.control term) := by
    have position : ReferenceInstructionAt linked.original s.frame.point.pc (.control term) :=
      .instruction row column block instruction _ rowAt instructionAt atPc lowered
    rw [current]
    exact position.direct_entry linked.originalLink linked.originalResolve
  have sourceShape := reference_code_shape linked.sourceTranslation sourceAt
  obtain ⟨exports, closures, _⟩ := linked.reference_tables
  have first := empty_reference_handlers linked.sourceTranslation reachable
  have second := same.empty_handlers first
  have next : coordinates.layout s.currentModule (s.frame.point.pc + 1) = t.frame.point.pc + 1 := by
    rw [targetPc, current, atPc, coordinates.saving_call_address rowAt instructionAt
      (Licm.lowered_saving_call_opcode lowered call)]
  have context (kind : CallMode) (atMode : controlCallMode term = some kind) :
      MatchedCallContext coordinates.layout omitted masks maskAt (ReferenceEntry input) kind s t post := by
    cases Option.some.inj (atMode.symm.trans call)
    exact ⟨same, fun _ => next, first.1, second.1, first.2, second.2, afterCall⟩
  rw [step, step, sourceAt, same.moduleAtom, targetPc, current, atPc, moved, ← current]
  exact reference_nonlocal_matches runtime sourceShape nonlocal direct context exports closures
    (fun _ _ _ _ => linked_reference_function_entry linked.sourceTranslation linked.externalEntries)
    (fun _ _ _ => linked_reference_closure_entry linked.sourceTranslation) afterReturn _
    (fun _ belongs => scope.instruction_reads aliases verified fits edgesFit rowAt instructionAt atPc lowered belongs)

/-- A tail call reads the original arguments through the completed operands
and transfers to the same callee without saving a new continuation. -/
theorem LinkedPeephole.retained_tail_steps
    (linked : LinkedPeephole run coordinates source target external)
    {row : U32} {block : ssa.SsaBlock} {callTerm : Term}
    (rowAt : run.original.blocks.val[row.val]? = some block)
    (lowered : term run.original run.replacement.referenceBase linked.original.entry.params.val
      linked.original.resolve block.term linked.original.link = some callTerm)
    (call : controlCallMode callTerm = some .tail)
    (verified : ssa.verify.verify_code run.original = ok 0#u8)
    (fits : instructionCount run.original.blocks.val < 2 ^ 32)
    (edgesFit : ∀ g, ssa.verify.build_segments run.original = ok g → g.slist.val.length < 2 ^ 32)
    (reachable : ProgramReachable runtime source s)
    (history : ReferenceRun linked.original.cfg runtime source process args s.stack s)
    (atPc : s.frame.point.pc = blockPc run.original run.replacement.referenceBase row.val + block.instrs.val.length)
    (same : StateAgreement coordinates.layout omitted masks s t)
    (scope : ScopedRegisterAgreement linked.original (replacementId run.resolved) s.frame.point.pc s.frame.regs t.frame.regs)
    (tableFit : run.scanned.val_types.val.length ≤ 2 ^ 32)
    (within : run.rawSubstitution.val.length ≤ run.scanned.val_types.val.length)
    (fixed : ∀ (index : Nat) (representative : ssa.ValId), run.rawSubstitution.val[index]? = some representative →
      replacementId run.rawSubstitution.slice representative = representative)
    (afterCall : CallPost coordinates.layout omitted masks maskAt (ReferenceEntry input) .tail s t post)
    (afterReturn : ∀ values, MatchedMachineResult post (returnValues s values) (returnValues t values)) :
    MatchedMachineResult post (step runtime source s) (step runtime target t) := by
  obtain ⟨original, snapshot, scanned, loaded, moved⟩ := linked.terminator rowAt
  obtain ⟨actual, atSource, compiled⟩ := linked.original.terminator_at rowAt
  have actualEq := Option.some.inj (compiled.symm.trans lowered)
  have originalEq : original = callTerm :=
    (Block.control.inj (Option.some.inj (loaded.symm.trans atSource))).trans actualEq
  subst original
  have current : s.currentModule = run.original.mod_atom.val := history.functionRun.inModule
  have targetPc := congrArg Point.pc same.point
  change t.frame.point.pc = coordinates.layout s.currentModule s.frame.point.pc at targetPc
  have read : (source.blocks s.currentModule)[s.frame.point.pc]? = some (.control callTerm) := by
    rw [current, atPc, loaded]
  have direct : DirectEntry input s.currentModule (.control callTerm) := by
    have atTerm : ReferenceInstructionAt linked.original s.frame.point.pc (.control callTerm) :=
      .terminator row.val block callTerm rowAt atPc lowered
    rw [current]
    exact atTerm.direct_entry linked.originalLink linked.originalResolve
  have shape := reference_code_shape linked.sourceTranslation read
  obtain ⟨exports, closures, _⟩ := linked.reference_tables
  have first := empty_reference_handlers linked.sourceTranslation reachable
  have second := same.empty_handlers first
  have context (mode : CallMode) (called : controlCallMode callTerm = some mode) :
      MatchedCallContext coordinates.layout omitted masks maskAt (ReferenceEntry input) mode s t post := by
    cases Option.some.inj (called.symm.trans call)
    exact ⟨same, fun impossible => False.elim (impossible rfl), first.1, second.1, first.2, second.2, afterCall⟩
  have scannedSound : SnapshotResolves run.resolved snapshot := by
    intro table found
    obtain ⟨after, stage, rfl⟩ := scanned table found
    exact stage.snapshot_resolves verified fits tableFit within fixed _ rfl
  rw [step, step, read, same.moduleAtom, targetPc, current, atPc, moved, ← current]
  exact reference_nonlocal_matches runtime shape (call_mode_nonlocal call) direct context exports closures
    (fun _ _ _ _ => linked_reference_function_entry linked.sourceTranslation linked.externalEntries)
    (fun _ _ _ => linked_reference_closure_entry linked.sourceTranslation) afterReturn _
    (fun _ belongs => scope.terminator_reads scannedSound verified fits edgesFit rowAt atPc lowered belongs)

end BeamcProofs.Opt.FullPassSound.Fold
