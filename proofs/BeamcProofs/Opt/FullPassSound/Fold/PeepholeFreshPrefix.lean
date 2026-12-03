import BeamcProofs.Opt.FullPassSound.Fold.PeepholeFreshRegisters
import BeamcProofs.Opt.FullPassSound.Fold.PeepholeIntegerLiteral
import BeamcProofs.Opt.FullPassSound.Fold.PeepholeAliasDominance

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa Extracted Gvn
open CoreToFullSsa (blockPc slot)

variable {input output fi initial final} {run : PeepholeExecution input output fi initial final}
  {source target : Program} {external : Exports} {coordinates : PeepholeCoordinates run}

/-- A fresh target value is inspected only at a PC carrying its SSA definition. -/
abbrev PeepholeFreshFrame (linked : LinkedPeephole run coordinates source target external)
    (frame : Frame) : Prop :=
  ScopedFreshIntegerRegisters linked.updated run.original.val_types.val.length
    (fun id => ∃ lo hi, opt.facts.Facts.val final fi id = ok (.SmallInt lo hi))
    frame.point.pc frame.regs

abbrev PeepholeFreshAt (linked : LinkedPeephole run coordinates source target external)
    (state : State World) : Prop := PeepholeFreshFrame linked state.frame

/-- An actual emitted primitive has the sequential edge for the exact
chunk position in the rewritten function. -/
theorem LinkedPeephole.scoped_emitted_primitive
    (linked : LinkedPeephole run coordinates source target external)
    {row : U32} {column offset : Nat} {block : ssa.SsaBlock} {chunk : List ssa.SsaInstr}
    {opcode : ssa.SsaInstr} {body : PrimBlock} {before after : RegFile}
    {width : Nat} {integerFact : ssa.ValId → Prop}
    (rowsFit : run.updated.blocks.val.length < 2 ^ 32)
    (atRow : run.original.blocks.val[row.val]? = some block)
    (piece : (coordinates.chunks row.val)[column]? = some chunk)
    (emitted : chunk[offset]? = some opcode)
    (loaded : (target.blocks run.updated.mod_atom.val)[blockPc run.updated run.replacement.referenceBase row.val +
      coordinates.column row.val column + offset]? = some (.prim body))
    (known : ScopedFreshIntegerRegisters linked.updated width integerFact
      (blockPc run.updated run.replacement.referenceBase row.val + coordinates.column row.val column + offset) before)
    (effect : RegisterEffect before after body.replacements)
    (written : ∀ (id : ssa.ValId) (value : Int64), width ≤ id.val → integerFact id →
      slot linked.updated.entry.params.val id ∈ body.replacements →
      after (slot linked.updated.entry.params.val id) = some (.i64 value) →
      fixMin ≤ value.toInt ∧ value.toInt ≤ fixMax) :
    ScopedFreshIntegerRegisters linked.updated width integerFact
      (blockPc run.updated run.replacement.referenceBase row.val + coordinates.column row.val column + (offset + 1)) after := by
  obtain ⟨_, _, _, targetRow, _, _⟩ := (coordinates.row atRow).code
  obtain ⟨lowered, targetOpcode, _⟩ := coordinates.instruction_at atRow targetRow piece emitted
  obtain ⟨actual, read, compiled⟩ := linked.updated.instruction_at targetRow targetOpcode
  rw [← Nat.add_assoc] at read
  cases Option.some.inj (read.symm.trans loaded)
  have atStart : ScopedFreshIntegerRegisters linked.updated width integerFact
      (blockPc run.updated run.replacement.referenceBase row.val + (coordinates.column row.val column + offset)) before := by
    rwa [← Nat.add_assoc]
  have nextPc : blockPc run.updated run.replacement.referenceBase row.val + coordinates.column row.val column + (offset + 1) =
      blockPc run.updated run.replacement.referenceBase row.val + ((coordinates.column row.val column + offset) + 1) := by omega
  rw [nextPc]
  intro id value fresh fact available contents
  exact atStart.primitive rowsFit targetRow targetOpcode compiled effect written fresh fact available contents

/-- An integer prefix establishes the range for every fresh literal it
writes and preserves previously scoped values. -/
theorem LinkedPeephole.scoped_integer_prefix
    (linked : LinkedPeephole run coordinates source target external)
    {row : U32} {column offset : Nat} {block : ssa.SsaBlock} {chunk : List ssa.SsaInstr}
    {width : Nat} {integerFact : ssa.ValId → Prop} {regs : RegFile}
    (rowsFit : run.updated.blocks.val.length < 2 ^ 32)
    (atRow : run.original.blocks.val[row.val]? = some block)
    (piece : (coordinates.chunks row.val)[column]? = some chunk)
    (constants : List (ssa.ValId × I64))
    (emitted : ∀ {i item}, constants[i]? = some item → chunk[offset + i]? = some (.ConstSmall item.1 item.2))
    (typed : ∀ item ∈ constants, run.updated.val_types.val[item.1.val]? = some .I64)
    (encodable : ∀ item ∈ constants, ∃ word, abi.encode_small item.2 = ok (some word))
    (known : ScopedFreshIntegerRegisters linked.updated width integerFact
      (blockPc run.updated run.replacement.referenceBase row.val + coordinates.column row.val column + offset) regs) :
    ScopedFreshIntegerRegisters linked.updated width integerFact
      (blockPc run.updated run.replacement.referenceBase row.val + coordinates.column row.val column + (offset + constants.length))
      (constants.foldl (fun file (id, value) => file.write (slot linked.original.entry.params.val id)
        (.i64 (Int64.ofInt value.val))) regs) := by
  induction constants generalizing offset regs with
  | nil =>
    intro id value fresh fact available read
    simp only [List.length_nil, Nat.add_zero] at available
    exact known fresh fact available read
  | cons first remaining ih =>
    have atFirst : chunk[offset]? = some (.ConstSmall first.1 first.2) := by
      simpa only [Nat.add_zero] using (emitted (i := 0) (item := first) rfl)
    have loaded := linked.raw_integer_at atRow piece atFirst (typed first List.mem_cons_self)
    let physical := slot linked.original.entry.params.val first.1
    let value := Int64.ofInt first.2.val
    let after := regs.write physical (.i64 value)
    obtain ⟨word, fits⟩ := encodable first List.mem_cons_self
    have rawBounds : fixMin ≤ value.toInt ∧ value.toInt ≤ fixMax := by
      have signed : -(2 ^ 63 : Int) ≤ first.2.val ∧ first.2.val < 2 ^ 63 := by scalar_tac
      change fixMin ≤ (Int64.ofInt first.2.val).toInt ∧ (Int64.ofInt first.2.val).toInt ≤ fixMax
      rw [Int64.toInt_ofInt_of_le signed.1 signed.2]
      exact small_literal_fits fits
    have next : ScopedFreshIntegerRegisters linked.updated width integerFact
        (blockPc run.updated run.replacement.referenceBase row.val + coordinates.column row.val column + (offset + 1)) after := by
      apply linked.scoped_emitted_primitive rowsFit atRow piece atFirst loaded known
        (RegisterEffect.write regs physical (.i64 value))
      intro id raw _ _ destinations read
      simp only [linked.entryParams, List.mem_singleton] at destinations
      change slot linked.original.entry.params.val id = physical at destinations
      rw [linked.entryParams, destinations] at read
      change (regs.write physical (.i64 value)) physical = some (.i64 raw) at read
      simp only [RegFile.write, ite_true, Option.some.injEq] at read
      cases FullVal.i64.inj read
      exact rawBounds
    have atNext {i : Nat} {item : ssa.ValId × I64} (member : remaining[i]? = some item) :
        chunk[offset + 1 + i]? = some (.ConstSmall item.1 item.2) := by
      rw [Nat.add_assoc]
      exact emitted (i := 1 + i) (by simpa only [Nat.add_comm 1 i, List.getElem?_cons_succ] using member)
    intro id raw fresh fact available read
    apply ih atNext (fun item member => typed item (List.mem_cons_of_mem _ member))
      (fun item member => encodable item (List.mem_cons_of_mem _ member)) next fresh fact _ read
    rwa [show offset + 1 + remaining.length = offset + (first :: remaining).length by simp; omega]

theorem ReferenceFunctionCode.scope_through_row_prefix
    {program : Program} {f : ssa.SsaFunction} {base row first last : Nat} {id : ssa.ValId}
    (code : ReferenceFunctionCode program f base) {block : ssa.SsaBlock}
    (atRow : f.blocks.val[row]? = some block) (valid : last ≤ block.instrs.val.length) (ordered : first ≤ last)
    (scope : ReferenceValueInScope code id (blockPc f base row + first)) :
    ReferenceValueInScope code id (blockPc f base row + last) := by
  induction last with
  | zero => cases Nat.eq_zero_of_le_zero ordered; exact scope
  | succ column ih =>
    rcases Nat.eq_or_lt_of_le ordered with rfl | earlier
    · exact scope
    · exact code.scope_through_continuation atRow valid
        (ih (Nat.le_of_succ_le valid) (Nat.le_of_lt_succ earlier)) dominates_self

/-- A rewritten opcode that commits one original SSA destination cannot
modify the fresh registers in its active frame. -/
theorem LinkedPeephole.scoped_original_destination
    (linked : LinkedPeephole run coordinates source target external)
    {row : U32} {column offset : Nat} {block : ssa.SsaBlock} {chunk : List ssa.SsaInstr}
    {sourceOpcode emittedOpcode : ssa.SsaInstr} {body : PrimBlock} {dst : ssa.ValId} {value : FullVal}
    {before : State World}
    (verified : ssa.verify.verify_code run.original = ok 0#u8)
    (codeFit : instructionCount run.original.blocks.val < 2 ^ 32)
    (rowsFit : run.original.blocks.val.length < 2 ^ 32)
    (atRow : run.original.blocks.val[row.val]? = some block)
    (atInstruction : block.instrs.val[column]? = some sourceOpcode)
    (defines : dst ∈ verifierDestinations sourceOpcode)
    (piece : (coordinates.chunks row.val)[column]? = some chunk)
    (emitted : chunk[offset]? = some emittedOpcode)
    (loaded : (target.blocks run.updated.mod_atom.val)[blockPc run.updated run.replacement.referenceBase row.val +
      coordinates.column row.val column + offset]? = some (.prim body))
    (pc : before.frame.point.pc = blockPc run.updated run.replacement.referenceBase row.val +
      coordinates.column row.val column + offset)
    (writes : body.replacements = [slot linked.original.entry.params.val dst])
    (known : PeepholeFreshAt linked before) :
    PeepholeFreshAt linked (before.advance.withRegs (before.frame.regs.write (slot linked.original.entry.params.val dst) value)) := by
  have targetRows : run.updated.blocks.val.length < 2 ^ 32 := run.function_frame.2.2.1.symm ▸ rowsFit
  have range := Licm.verified_destination_bounds verified codeFit (List.mem_of_getElem? atRow)
    (List.mem_of_getElem? atInstruction) dst defines
  change ScopedFreshIntegerRegisters linked.updated _ _ before.frame.point.pc before.frame.regs at known
  rw [pc] at known
  have effect : RegisterEffect before.frame.regs
      (before.frame.regs.write (slot linked.original.entry.params.val dst) value) body.replacements := by
    rw [writes]
    exact .write ..
  change ScopedFreshIntegerRegisters linked.updated _ _ (before.frame.point.pc + 1) _
  rw [pc, Nat.add_assoc]
  apply linked.scoped_emitted_primitive targetRows atRow piece emitted loaded known effect
  intro id _ fresh _ changed _
  rw [linked.entryParams, writes, List.mem_singleton] at changed
  cases CoreToFullSsa.slot_injective _ changed
  exact (Nat.not_lt_of_ge fresh range).elim

end BeamcProofs.Opt.FullPassSound.Fold
