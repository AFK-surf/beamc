import BeamcProofs.Opt.Extracted.FactSoundness
import BeamcProofs.Opt.Extracted.FactSegments

namespace BeamcProofs.Opt.Extracted.FactReadScope

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcCore.Opt.InterfProofs (bmem)
open BeamcCore.Opt.FactsCheckProofs (Exec getP valsOf)
open BeamcProofs.Ssa (cast_usize)
open BeamcProofs.Opt.FullPassSound.Fold (ExecutableRun)
open BeamcProofs.Opt.FullPassSound.Gvn (SegmentEdgesFit instructionCount production_block_count_fits)
open FactValidation (ExecutableDefinition WeakenedValues valueClaim)
open WellFormed (AvailableUses)

/-- The narrow indices used by the production worklist and segmented CFG
represent the complete function, instruction and edge tables. -/
structure IndexBounds (p : ssa.SsaProgram) : Prop where
  functions : p.functions.val.length ≤ UScalar.max .U32
  instructions : ∀ f ∈ p.functions.val, instructionCount f.blocks.val < 2 ^ 32
  edges : ∀ f ∈ p.functions.val, ∀ cfg, opt.cfg.build_seg f = ok cfg → SegmentEdgesFit f cfg

theorem read_claim (facts : opt.facts.Facts) (fi : Nat) (v : ssa.ValId) :
    getP (valsOf facts fi) v = (valueClaim facts.vals fi v.val).getD .Any := by
  cases row : facts.vals.val[fi]? <;> simp [getP, valsOf, valueClaim, row, List.getD_eq_getElem?_getD]

theorem weaker_read {before after : opt.facts.Facts} (weak : WeakenedValues before after)
    (fi : Nat) (v : ssa.ValId) :
    getP (valsOf after fi) v = getP (valsOf before fi) v ∨ getP (valsOf after fi) v = .Any := by
  rw [read_claim, read_claim]
  rcases weak.2 fi v.val with same | any
  · exact .inl (by rw [same])
  · exact .inr (by rw [any]; rfl)

theorem rejected_reads {before after : opt.facts.Facts} {fi : Nat}
    (defaults : FactDefaults.DefaultValues before) (weak : WeakenedValues before after)
    (rejected : bmem before.accepted fi = false) (v : ssa.ValId) :
    getP (valsOf after fi) v = getP (valsOf before fi) v := by
  rcases weaker_read weak fi v with same | any
  · exact same
  rw [any, read_claim]
  unfold valueClaim
  cases row : before.vals.val[fi]? with
  | none => rfl
  | some values =>
    simp only [Option.bind_some]
    cases slot : values.val[v.val]? with
    | none => rfl
    | some value =>
      exact (defaults fi rejected values row value (List.mem_iff_getElem?.mpr ⟨_, slot⟩)).symm

private theorem seen_in_range {f defs vals seen stack}
    (run : ExecutableRun f defs vals seen stack) : ∀ row, seen row → row < f.blocks.val.length := by
  induction run with
  | empty => exact fun _ dead => dead.elim
  | entry nonempty =>
    intro row equal
    change row = 0 at equal
    exact equal ▸ nonempty
  | pop _ inserted _ prior =>
    intro row live
    exact ((inserted row).mp live).elim (prior row) (·.1)

private theorem narrow_index {i : Usize} (fits : i.val < 2 ^ 32) :
    (UScalar.cast .U32 i).val = i.val := by
  rw [UScalar.cast_val_eq, UScalarTy.U32_numBits_eq, Nat.mod_eq_of_lt fits]

private theorem executable_use {f : ssa.SsaFunction} {cfg : opt.cfg.SegCfg}
    {facts : opt.facts.Facts} {fi : Nat} {defs : Slice opt.cfg.DefSite} {vals : Slice witness.ValFact}
    {bits : opt.util.BitSet} {row : Usize} {slot : U32} {blk : ssa.SsaBlock}
    {uses : alloc.vec.Vec ssa.ValId} {v : ssa.ValId}
    (built : opt.cfg.build_seg f = ok cfg) (fits : instructionCount f.blocks.val < 2 ^ 32)
    (edges : SegmentEdgesFit f cfg) (walked : ExecutableRun f defs vals (fun b => bmem bits b = true) [])
    (stored : facts.exec.val[fi]? = some bits)
    (found : f.blocks.val[row.val]? = some blk) (alive : bmem bits row.val = true)
    (within : slot.val ≤ blk.instrs.val.length)
    (checked : AvailableUses f defs cfg (UScalar.cast .U32 row) slot uses)
    (used : v ∈ uses.val) :
    ExecutableDefinition facts fi defs v.val := by
  obtain ⟨i, valueAt⟩ := List.mem_iff_getElem?.mp used
  obtain ⟨site, atSlot, available⟩ := checked i v valueAt
  have fitsRow := (List.getElem?_eq_some_iff.mp found).1.trans (production_block_count_fits built)
  have castRow := narrow_index fitsRow
  obtain ⟨defRow, defSlot, seen, shape⟩ := FactSegments.available_definition_seen built fits edges walked
    (by simpa only [castRow] using found) (by simpa only [castRow] using alive) within available
  have defInside := seen_in_range walked defRow.val seen
  let index := UScalar.cast .Usize defRow
  have value : index.val = defRow.val := cast_usize _
  have bounded : index.val < Usize.max := value ▸ defInside.trans_le f.blocks.slice.property
  have notMax : index ≠ core.num.Usize.MAX := by
    intro equal
    simp [equal, core.num.Usize.MAX] at bounded
  refine ⟨site, index, by simpa only [cast_usize] using atSlot, ?_, notMax, bits, stored, ?_⟩
  · rcases shape with rfl | rfl <;> rfl
  · exact value ▸ seen

/-- Every production operand of an executable instruction or terminator has
an executable definition in the same definition table used by cleanup. -/
structure Reads (f : ssa.SsaFunction) (defs : Slice opt.cfg.DefSite)
    (facts : opt.facts.Facts) (fi : Nat) : Prop where
  instruction : ∀ (row : Usize) blk, f.blocks.val[row.val]? = some blk → Exec facts fi row.val →
    ∀ (slot : Usize) ins, blk.instrs.val[slot.val]? = some ins →
    ∃ uses, opt.ir.instr_uses ins (alloc.vec.Vec.new ssa.ValId) = ok uses ∧
      ∀ v ∈ uses.val, ExecutableDefinition facts fi defs v.val
  terminator : ∀ (row : Usize) blk, f.blocks.val[row.val]? = some blk → Exec facts fi row.val →
    ∃ uses, opt.ir.term_uses blk.term (alloc.vec.Vec.new ssa.ValId) = ok uses ∧
      ∀ v ∈ uses.val, ExecutableDefinition facts fi defs v.val

theorem checked_reads {p : ssa.SsaProgram} {facts : opt.facts.Facts} {fi : Usize} {f : ssa.SsaFunction}
    {defs : alloc.vec.Vec opt.cfg.DefSite} {allDefs : alloc.vec.Vec (alloc.vec.Vec opt.cfg.DefSite)}
    (bounds : IndexBounds p) (valid : opt.wf.check_program p = ok (.Ok ()))
    (stored : p.functions.val[fi.val]? = some f) (row : allDefs.val[fi.val]? = some defs)
    (exactDef : opt.cfg.def_sites f = ok defs)
    (executable : FactExecRows.ExecutableRow allDefs facts fi.val f) :
    Reads f defs.deref facts fi.val := by
  obtain ⟨sites, sameRow, bits, bitsAt, executable⟩ := executable
  cases Option.some.inj (sameRow.symm.trans row)
  have marked {b : Nat} (exec : Exec facts fi.val b) : bmem bits b = true := by
    obtain ⟨actual, found, live⟩ := exec
    cases Option.some.inj (found.symm.trans bitsAt)
    exact live
  rcases executable with ⟨_, noneLive⟩ | ⟨_, _, walked⟩
  · exact ⟨fun b _ _ exec => by have live := marked exec; simp [noneLive] at live,
      fun b _ _ exec => by have live := marked exec; simp [noneLive] at live⟩
  obtain ⟨checkedDefs, cfg, defSites, built, _, available⟩ := WellFormed.program_reachable_uses valid stored
  cases Result.ok_injective (defSites.symm.trans exactDef)
  have member := List.mem_iff_getElem?.mpr ⟨_, stored⟩
  have fits := bounds.instructions f member
  have edges := bounds.edges f member cfg built
  have check {b : Usize} {blk : ssa.SsaBlock} (found : f.blocks.val[b.val]? = some blk)
      (exec : Exec facts fi.val b.val) :=
    available b blk found (FactSegments.executable_structurally_reachable built fits edges walked found (marked exec))
  have preserve {b : Usize} {blk : ssa.SsaBlock} {pos : Usize} {uses : alloc.vec.Vec ssa.ValId}
      (found : f.blocks.val[b.val]? = some blk) (exec : Exec facts fi.val b.val)
      (within : pos.val ≤ blk.instrs.val.length)
      (reads : AvailableUses f defs.deref cfg (UScalar.cast .U32 b) (UScalar.cast .U32 pos) uses) :
      ∀ v ∈ uses.val, ExecutableDefinition facts fi.val defs.deref v.val := by
    have count : blk.instrs.val.length ≤ instructionCount f.blocks.val :=
      List.le_sum_of_mem (List.mem_map.mpr ⟨blk, List.mem_iff_getElem?.mpr ⟨_, found⟩, rfl⟩)
    have castPos := narrow_index ((within.trans count).trans_lt fits)
    exact fun v used => executable_use built fits edges walked bitsAt found (marked exec)
      (by simpa only [castPos] using within) reads used
  constructor
  · intro b blk found exec pos ins atPos
    have inside := (List.getElem?_eq_some_iff.mp atPos).1
    obtain ⟨uses, listed, reads⟩ := (check found exec).1 pos inside ins atPos
    exact ⟨uses, listed, preserve found exec inside.le reads⟩
  · intro b blk found exec
    obtain ⟨uses, listed, reads⟩ := (check found exec).2
    exact ⟨uses, listed, preserve found exec (by simp) reads⟩

end BeamcProofs.Opt.Extracted.FactReadScope
