import BeamcProofs.Opt.FullPassSound.Fold.PeepholeFreshRegisters
import BeamcProofs.Opt.FullPassSound.Fold.PeepholeIntegerLiteral

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa Extracted Gvn
open CoreToFullSsa (blockPc slot)

variable {input output fi initial final} {run : PeepholeExecution input output fi initial final}
  {source target : Program} {external : Exports} {coordinates : PeepholeCoordinates run}

/-- A fresh target value is inspected only at a PC carrying its SSA definition. -/
abbrev PeepholeFreshAt (linked : LinkedPeephole run coordinates source target external)
    (state : State World) : Prop :=
  ScopedFreshIntegerRegisters linked.updated run.original.val_types.val.length
    (fun id => ∃ lo hi, opt.facts.Facts.val final fi id = ok (.SmallInt lo hi))
    state.frame.point.pc state.frame.regs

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

end BeamcProofs.Opt.FullPassSound.Fold
