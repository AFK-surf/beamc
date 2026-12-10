import BeamcProofs.Opt.FullPassSound.Fold.PeepholeCanonical

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa Extracted Gvn
open CoreToFullSsa (blockPc slot slot_injective)

variable {input output : ssa.SsaProgram} {fi : Usize} {initial final : opt.facts.Facts}
  {run : PeepholeExecution input output fi initial final}
  {source target : Program} {external : Exports} {coordinates : PeepholeCoordinates run}
  {runtime : Runtime World}

/-- A target chunk can finish with the source's write after a prefix
that preserves the original frame and every live source representative. -/
theorem PairedPeephole.replay_chunk_write
    {linked : LinkedPeephole run coordinates source target external} {before compared atLast : State World}
    (paired : PairedPeephole linked runtime before compared)
    {row : U32} {column : Nat} {block : ssa.SsaBlock} {instruction first : ssa.SsaInstr} {rest : List ssa.SsaInstr}
    {primitive : PrimBlock} {dst : ssa.ValId} {value : FullVal}
    (moduleAt : before.currentModule = run.original.mod_atom.val)
    (rowAt : run.original.blocks.val[row.val]? = some block)
    (instructionAt : block.instrs.val[column]? = some instruction)
    (pc : before.frame.point.pc = blockPc run.original run.replacement.referenceBase row.val + column)
    (lowered : CoreToFullSsa.instr run.original run.replacement.referenceBase linked.original.entry.params.val
      instruction linked.original.link = some (.prim primitive))
    (defines : dst ∈ verifierDestinations instruction)
    (slots : primitive.replacements = [slot linked.original.entry.params.val dst])
    (piece : (coordinates.chunks row.val)[column]? = some (first :: rest))
    (verified : ssa.verify.verify_code run.original = ok 0#u8)
    (codeFit : instructionCount run.original.blocks.val < 2 ^ 32)
    (rowsFit : run.original.blocks.val.length < 2 ^ 32)
    (tableFit : run.scanned.val_types.val.length ≤ 2 ^ 32)
    (dominates : AliasDefinitionsDominate linked.original (replacementId run.resolved))
    {prefixWrites : List Nat}
    (prefixEffect : RegisterEffect compared.frame.regs atLast.frame.regs prefixWrites)
    (prefixFrame : atLast = (compared.atPc atLast.frame.point.pc).withRegs atLast.frame.regs)
    (lastPosition : atLast.frame.point.pc + 1 = compared.frame.point.pc + (first :: rest).length)
    (hiddenWrites : ∀ slot, slot ∈ prefixWrites → linked.omittedRegister slot = true)
    (keptReads : ∀ id, ReferenceValueInScope linked.original id before.frame.point.pc →
      slot linked.original.entry.params.val (replacementId run.resolved id) ∉ prefixWrites)
    (sourceStep : step runtime source before = .next []
      (before.advance.withRegs (before.frame.regs.write (slot linked.original.entry.params.val dst) value)))
    (targetStep : step runtime target atLast = .next []
      (atLast.advance.withRegs (atLast.frame.regs.write (slot linked.original.entry.params.val dst) value)))
    (targetFresh : PeepholeFreshAt linked
      (atLast.advance.withRegs (atLast.frame.regs.write (slot linked.original.entry.params.val dst) value))) :
    MatchedMachineResult (fun s t => ProgramReachable runtime source s → PairedPeephole linked runtime s t)
      (step runtime source before) (step runtime target atLast) := by
  rw [sourceStep, targetStep]
  constructor
  intro _
  obtain ⟨active, masks, reachable, callers, same, registers⟩ := paired
  have inside := (List.getElem?_eq_some_iff.mp instructionAt).1
  have selected := selected_at_coordinate active moduleAt rowAt inside.le pc
  obtain ⟨_, _, _, history, _, _⟩ := linked.selected_activation active selected
  obtain ⟨_, entry, site⟩ := linked.visited_chunk history rowsFit rowAt inside.le piece pc
  obtain ⟨opcode, cursor, after, found, visited, ran, initialAt, finalAt⟩ := site.origin
  cases Option.some.inj (found.symm.trans instructionAt)
  have sent : cursor.output ≠ after.output := by
    intro equal
    have length := congrArg List.length (initialAt.symm.trans (congrArg alloc.vec.Vec.val equal |>.trans finalAt))
    simp only [List.length_append, List.length_cons] at length
    omega
  have capacity := block.instrs.slice.property
  let index : Usize := UScalar.ofNatCore column (Nat.lt_of_lt_of_le inside (Nat.le_trans capacity (by simp only [Usize.max, Usize.numBits]; exact Nat.sub_le ..)))
  have indexAt : index.val = column := UScalar.ofNatCore_val_eq ..
  have fixed := entry.retained_destination_fixed rowAt (indexAt.symm ▸ instructionAt) (indexAt.symm ▸ visited)
    ran sent verified codeFit tableFit defines
  obtain ⟨actual, loaded, compiled⟩ := linked.original.instruction_at rowAt instructionAt
  have primitiveAt : actual = .prim primitive := Option.some.inj (compiled.symm.trans lowered)
  have read : (source.blocks before.currentModule)[before.frame.point.pc]? = some (.prim primitive) := by
    rwa [moduleAt, pc, ← primitiveAt]
  have localPoint : ssaLocalPoint source before = true := by simp [ssaLocalPoint, read, ssaLocalBlock, Spec.FullSsa.Block.isLocal]
  let point : Licm.SourcePoint run.original := ⟨row, block, rowAt, column, inside.le⟩
  have pointAt : point.pc run.replacement.referenceBase = before.frame.point.pc := pc.symm
  let physical := slot linked.original.entry.params.val dst
  have normalEdge : linked.original.cfg.edge (point.pc run.replacement.referenceBase)
      (before.frame.point.pc + 1) [physical] := by
    rw [pointAt]
    have load := moduleAt ▸ read
    simp only [FunctionCfg.edge, ReferenceFunctionCode.cfg, FunctionCfg.ofProgram, load,
      primitiveSuccessors, slots]
    exact List.mem_cons_self
  have path := reference_history_path history
  rw [← pointAt] at path
  have prefixScope : ScopedRegisterAgreement linked.original (replacementId run.resolved)
      (point.pc run.replacement.referenceBase) before.frame.regs atLast.frame.regs := by
    intro id available
    have originalScope : ReferenceValueInScope linked.original id before.frame.point.pc := pointAt ▸ available
    exact (prefixEffect.unchanged _ (keptReads id originalScope)).trans (registers.1 selected id originalScope)
  have scope := ScopedRegisterAgreement.matched_writes rowsFit normalEdge prefixScope
    (RegisterEffect.write before.frame.regs physical value) (RegisterEffect.write atLast.frame.regs physical value)
    (fun r written => by rw [List.mem_singleton.mp written]; simp [RegFile.write])
    (fun id written => slot_injective _ (List.mem_singleton.mp written) ▸ fixed)
    (fun _ _ available overwritten =>
      reference_edge_separates_alias linked.original verified codeFit rowsFit point normalEdge path available overwritten dominates)
  have atTarget := congrArg Point.pc same.point
  change compared.frame.point.pc = coordinates.layout before.currentModule before.frame.point.pc at atTarget
  have adjacent : coordinates.layout before.currentModule (before.frame.point.pc + 1) =
      atLast.frame.point.pc + 1 := by
    rw [lastPosition, atTarget, moduleAt, pc, Nat.add_assoc, coordinates.address rowAt inside,
      coordinates.address rowAt inside.le, coordinates.column_next piece]
    omega
  have preRegs : RegistersAgree (linked.maskAt active.start) before.frame.regs atLast.frame.regs := by
    intro reg visible
    have kept : reg ∉ prefixWrites := by
      intro changed
      have hidden := hiddenWrites reg changed
      simp only [LinkedPeephole.maskAt, ite_eq_left selected, hidden] at visible
      exact Bool.noConfusion visible
    exact (same.frame.registers reg visible).trans (prefixEffect.unchanged reg kept).symm
  have anchored := (same.atPc (before.frame.point.pc + 1)).withRegs (preRegs.write physical value)
  have targetFrame : atLast.advance.withRegs (atLast.frame.regs.write physical value) =
      (compared.atPc (coordinates.layout before.currentModule (before.frame.point.pc + 1))).withRegs
        (atLast.frame.regs.write physical value) := by
    rw [adjacent]
    exact congrArg (fun s => (s.atPc (atLast.frame.point.pc + 1)).withRegs (atLast.frame.regs.write physical value)) prefixFrame
  have related : StateAgreement coordinates.layout (linked.maskAt active.start) masks
      (before.advance.withRegs (before.frame.regs.write physical value))
      (atLast.advance.withRegs (atLast.frame.regs.write physical value)) := targetFrame.symm ▸ anchored
  have stackAt : (atLast.advance.withRegs (atLast.frame.regs.write physical value)).stack = compared.stack := by
    have stackShape := congrArg (fun state : State World => state.stack) prefixFrame
    exact stackShape
  exact PairedPeephole.take_local active reachable callers
    (scopedStep_next.mpr ⟨sourceStep, localPoint, rfl, rfl⟩) stackAt related (fun _ => scope) (fun _ => targetFresh)

/-- When a singleton replacement computes the same value into the source
destination, its real scan visit fixes that destination and its actual
successor preserves every live representative. -/
theorem PairedPeephole.replay_singleton_write
    {linked : LinkedPeephole run coordinates source target external} {before compared : State World}
    (paired : PairedPeephole linked runtime before compared)
    {row : U32} {column : Nat} {block : ssa.SsaBlock} {instruction staged : ssa.SsaInstr}
    {primitive : PrimBlock} {dst : ssa.ValId} {value : FullVal}
    (moduleAt : before.currentModule = run.original.mod_atom.val)
    (rowAt : run.original.blocks.val[row.val]? = some block)
    (instructionAt : block.instrs.val[column]? = some instruction)
    (pc : before.frame.point.pc = blockPc run.original run.replacement.referenceBase row.val + column)
    (lowered : CoreToFullSsa.instr run.original run.replacement.referenceBase linked.original.entry.params.val
      instruction linked.original.link = some (.prim primitive))
    (defines : dst ∈ verifierDestinations instruction)
    (slots : primitive.replacements = [slot linked.original.entry.params.val dst])
    (piece : (coordinates.chunks row.val)[column]? = some [staged])
    (verified : ssa.verify.verify_code run.original = ok 0#u8)
    (codeFit : instructionCount run.original.blocks.val < 2 ^ 32)
    (rowsFit : run.original.blocks.val.length < 2 ^ 32)
    (tableFit : run.scanned.val_types.val.length ≤ 2 ^ 32)
    (dominates : AliasDefinitionsDominate linked.original (replacementId run.resolved))
    (sourceStep : step runtime source before = .next []
      (before.advance.withRegs (before.frame.regs.write (slot linked.original.entry.params.val dst) value)))
    (targetStep : step runtime target compared = .next []
      (compared.advance.withRegs (compared.frame.regs.write (slot linked.original.entry.params.val dst) value)))
    (targetFresh : PeepholeFreshAt linked
      (compared.advance.withRegs (compared.frame.regs.write (slot linked.original.entry.params.val dst) value))) :
    MatchedMachineResult (fun s t => ProgramReachable runtime source s → PairedPeephole linked runtime s t)
      (step runtime source before) (step runtime target compared) := by
  apply paired.replay_chunk_write moduleAt rowAt instructionAt pc lowered defines slots piece
    verified codeFit rowsFit tableFit dominates (RegisterEffect.nil compared.frame.regs) ?_ rfl
    (by simp) (by simp) sourceStep targetStep targetFresh
  cases compared
  rfl

end BeamcProofs.Opt.FullPassSound.Fold
