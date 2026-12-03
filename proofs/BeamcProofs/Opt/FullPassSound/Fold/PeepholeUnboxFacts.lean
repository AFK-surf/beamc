import BeamcProofs.Opt.FullPassSound.Fold.PeepholeSourceFacts
import BeamcProofs.Opt.FullPassSound.Fold.PeepholeIntegerReplay
import BeamcProofs.Opt.FullPassSound.Fold.MaterializationGuard
import BeamcProofs.Opt.FullPassSound.Fold.PeepholeFreshRegisters

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa Extracted Gvn
open CoreToFullSsa (blockPc operand slot)

variable {input output : ssa.SsaProgram} {fi : Usize} {initial final : opt.facts.Facts}
  {run : PeepholeExecution input output fi initial final}
  {source target : Program} {external : Exports} {coordinates : PeepholeCoordinates run}
  {runtime : Runtime World}

/-- An erased unbox consults a SmallInt fact at the source cursor. The
append-only scan preserves that claim for the fresh target register. -/
theorem fresh_integer_unbox_range
    {linked : LinkedPeephole run coordinates source target external}
    {t : State World} {row : U32} {column : Nat} {block : ssa.SsaBlock} {src : ssa.ValId}
    (known : ScopedFreshIntegerRegisters linked.updated run.original.val_types.val.length
      (fun id => ∃ lo hi, opt.facts.Facts.val final fi id = ok (.SmallInt lo hi))
      t.frame.point.pc t.frame.regs)
    (rowAt : run.original.blocks.val[row.val]? = some block)
    (inside : column ≤ block.instrs.val.length) :
    IntegerUnboxOriginRange linked t row block column src
      (fun raw => run.original.val_types.val.length ≤ raw.val) := by
  intro start cursor used raw value entry visited _ _ checked read scope fresh
  obtain ⟨lo, hi, fact⟩ := small_fact_of_integer_test checked
  have extension : PeepholeFactRowsExtend cursor.facts final := entry.value_facts_to_final rowAt visited inside
  exact known fresh ⟨lo, hi, PeepholeFactRowsExtend.keeps_non_any extension fact
    (by intro impossible; cases impossible)⟩ scope (by simpa only [linked.entryParams] using read)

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
  intro start current used raw value entry visited remap recorded tested rawRead targetScope _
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
    have sameRead := registers.1 (selected_at_coordinate active moduleAt rowAt inside.le pc) raw rawScope
    rw [fixed, rawRead] at sameRead
    have observed : ReferenceSlotValues linked.original runtime fi fi.val raw.val (.i64 value) :=
      ⟨rfl, raw, process, args, s.stack, s, rfl, sourceReached, history, rawScope, sameRead.symm⟩
    obtain ⟨table, atTable, width⟩ := known.table
    obtain ⟨lo, hi, store⟩ := small_fact_of_integer_test tested
    have atFact := PeepholeFactRowsExtend.original_read (entry.value_facts_extend visited)
      atTable (width.symm ▸ bound) store
    have range := known.ranges atTable atFact
    have contains := known.values atTable atFact observed
    exact ⟨range.1.trans contains.1, contains.2.trans range.2.2⟩
  · exact allocated entry visited remap recorded tested rawRead targetScope fresh

end BeamcProofs.Opt.FullPassSound.Fold
