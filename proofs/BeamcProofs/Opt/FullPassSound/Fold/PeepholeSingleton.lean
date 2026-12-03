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
      (compared.advance.withRegs (compared.frame.regs.write (slot linked.original.entry.params.val dst) value))) :
    MatchedMachineResult (fun s t => ProgramReachable runtime source s → PairedPeephole linked runtime s t)
      (step runtime source before) (step runtime target compared) := by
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
    simp at length
  have capacity := block.instrs.slice.property
  let index : Usize := UScalar.ofNatCore column (by scalar_tac)
  have indexAt : index.val = column := UScalar.ofNatCore_val_eq ..
  have fixed := entry.retained_destination_fixed rowAt (indexAt.symm ▸ instructionAt) (indexAt.symm ▸ visited)
    ran sent verified codeFit tableFit defines
  obtain ⟨actual, loaded, compiled⟩ := linked.original.instruction_at rowAt instructionAt
  have primitiveAt : actual = .prim primitive := Option.some.inj (compiled.symm.trans lowered)
  have read : (source.blocks before.currentModule)[before.frame.point.pc]? = some (.prim primitive) := by
    rwa [moduleAt, pc, ← primitiveAt]
  have localPoint : ssaLocalPoint source before = true := by simp [ssaLocalPoint, read, ssaLocalBlock]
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
  have scope := ScopedRegisterAgreement.matched_writes rowsFit normalEdge
    (pointAt.symm ▸ registers selected)
    (RegisterEffect.write before.frame.regs physical value) (RegisterEffect.write compared.frame.regs physical value)
    (fun r written => by rw [List.mem_singleton.mp written]; simp [RegFile.write])
    (fun id written => slot_injective _ (List.mem_singleton.mp written) ▸ fixed)
    (fun _ _ available overwritten =>
      reference_edge_separates_alias linked.original verified codeFit rowsFit point normalEdge path available overwritten dominates)
  have atTarget := congrArg Point.pc same.point
  change compared.frame.point.pc = coordinates.layout before.currentModule before.frame.point.pc at atTarget
  have adjacent : coordinates.layout before.currentModule (before.frame.point.pc + 1) =
      compared.frame.point.pc + 1 := by
    rw [atTarget, moduleAt, pc, Nat.add_assoc, coordinates.address rowAt inside,
      coordinates.address rowAt inside.le, coordinates.column_next piece]
    rfl
  have related := (same.advance adjacent).withRegs (same.frame.registers.write physical value)
  exact PairedPeephole.take_local active reachable callers
    (scopedStep_next.mpr ⟨sourceStep, localPoint, rfl, rfl⟩) rfl related (fun _ => scope)

end BeamcProofs.Opt.FullPassSound.Fold
