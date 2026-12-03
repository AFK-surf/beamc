import BeamcProofs.Opt.FullPassSound.Fold.PeepholeSourceFacts
import BeamcProofs.Opt.FullPassSound.Fold.PeepholeIntegerReplay
import BeamcProofs.Opt.FullPassSound.Fold.MaterializationGuard

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa Extracted Gvn
open CoreToFullSsa (blockPc operand slot)

variable {input output : ssa.SsaProgram} {fi : Usize} {initial final : opt.facts.Facts}
  {run : PeepholeExecution input output fi initial final}
  {source target : Program} {external : Exports} {coordinates : PeepholeCoordinates run}
  {runtime : Runtime World}

/-- For an original raw slot, the source value realizes its initial range
claim, which the scan preserved. Only an allocated raw slot needs a range
proof from specialized arithmetic. -/
theorem PairedPeephole.integer_unbox_range
    {linked : LinkedPeephole run coordinates source target external}
    {s t : State World} (paired : PairedPeephole linked runtime s t)
    (known : PeepholeSourceFacts linked runtime)
    {row : U32} {column : Nat} {block : ssa.SsaBlock} {dst src : ssa.ValId} {fail : ssa.BlockId}
    (moduleAt : s.currentModule = run.original.mod_atom.val)
    (rowAt : run.original.blocks.val[row.val]? = some block)
    (instructionAt : block.instrs.val[column]? = some (.UnboxI64 dst src fail))
    (pc : s.frame.point.pc = blockPc run.original run.replacement.referenceBase row.val + column)
    (verified : ssa.verify.verify_code run.original = ok 0#u8)
    (codeFit : instructionCount run.original.blocks.val < 2 ^ 32)
    (rowsFit : run.original.blocks.val.length < 2 ^ 32)
    (edgesFit : ∀ graph, ssa.verify.build_segments run.original = ok graph → graph.slist.val.length < 2 ^ 32)
    (tableFit : run.scanned.val_types.val.length ≤ 2 ^ 32)
    (reached : ProgramReachable runtime target t)
    (allocated : IntegerUnboxOriginRange linked t row block column src
      (fun raw => run.original.val_types.val.length ≤ raw.val)) :
    IntegerUnboxOriginRange linked t row block column src := by
  intro start current used raw value entry visited remap recorded tested rawRead _
  obtain ⟨_, fields, _⟩ := Gvn.production_substitution_frame run.applied
  have typesFit : run.updated.val_types.val.length ≤ 2 ^ 32 := by
    rw [congrArg ssa.SsaFunction.val_types fields]
    exact tableFit
  have reads : OriginReadsRegister (.Boxed raw) raw := rfl
  obtain ⟨_, available, _, _, _, _⟩ := paired.register_origin_use moduleAt rowAt instructionAt pc entry visited
    List.mem_cons_self (production_operand_replacement remap).symm recorded reads
    verified codeFit rowsFit edgesFit typesFit tableFit reached
  have inside := (List.getElem?_eq_some_iff.mp instructionAt).1
  let use : Licm.SourcePoint run.original := ⟨row, block, rowAt, column, inside.le⟩
  have scope : ReferenceValueInScope linked.original used (use.pc run.replacement.referenceBase) := by
    change ReferenceValueInScope linked.original used
      (blockPc run.original run.replacement.referenceBase row.val + column)
    rwa [← pc]
  have rankWitness := entry
  obtain ⟨_, _, _, _, _, _, atRank, _⟩ := rankWitness
  obtain ⟨_, fixed, original | fresh⟩ := recorded.payload_at_use (use := use) reads
    (List.mem_of_getElem? atRank) scope verified codeFit rowsFit edgesFit typesFit tableFit
  · have rawScope : ReferenceValueInScope linked.original raw s.frame.point.pc := pc ▸ original
    have scopeWitness := rawScope
    obtain ⟨_, writer, _⟩ := scopeWitness
    have bound := ReferenceWriteSite.slot_bounded writer verified codeFit
    obtain ⟨process, args, history⟩ := paired.reachable_history_at moduleAt rowAt inside.le pc
    obtain ⟨active, _, sourceReached, _, _, registers⟩ := paired
    have sameRead := registers (selected_at_coordinate active moduleAt rowAt inside.le pc) raw rawScope
    rw [fixed, rawRead] at sameRead
    have observed : ReferenceSlotValues linked.original runtime fi fi.val raw.val (.i64 value) :=
      ⟨rfl, raw, process, args, s.stack, s, rfl, sourceReached, history, rawScope, sameRead.symm⟩
    obtain ⟨table, atTable, width⟩ := known.table
    obtain ⟨lo, hi, store⟩ := small_fact_of_integer_test tested
    have atFact := PeepholeFactRowsExtend.original_read (entry.value_facts_extend visited)
      atTable (bound.trans_le width) store
    have range := known.ranges atTable atFact
    have contains := known.values atTable atFact observed
    exact ⟨range.1.trans contains.1, contains.2.trans range.2.2⟩
  · exact allocated entry visited remap recorded tested rawRead fresh

end BeamcProofs.Opt.FullPassSound.Fold
