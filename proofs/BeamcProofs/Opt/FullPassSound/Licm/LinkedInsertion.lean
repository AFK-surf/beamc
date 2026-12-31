import BeamcProofs.Opt.FullPassSound.Licm.LoweredProgram
import BeamcProofs.Opt.FullPassSound.Licm.Eligible
import BeamcProofs.Opt.FullPassSound.Licm.ReferenceWalk

namespace BeamcProofs.Opt.FullPassSound.Licm

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa
open Gvn (instructionCount ReferenceFunctionCode ReferenceWriteSite referenceTypeReads
  rewriteInstructionExits verifierBlockDefinitions verified_unique_destinations)
open Extracted.CoreToFullSsa (blockPc slot instr)
open BeamcCore.Opt.InterfProofs (bmem)

theorem HoistRound.result_types {p q : ssa.SsaProgram} {fi : Usize} {fx fx' : opt.facts.Facts}
    (round : HoistRound fi p q fx fx')
    (supported : ∀ row ∈ round.source.blocks.val, ReferenceTerm row.term)
    {index : Nat} (inside : index < round.source.val_types.val.length) :
    round.result.val_types.val[index]? = round.source.val_types.val[index]? := by
  rw [motion_preserves_value_types round.move]
  obtain ⟨_, _, same | prepared⟩ := round.prepared_shape supported
  · rw [same.1]
  · obtain ⟨append⟩ := prepared
    exact append.slots.oldTypes _ inside

private theorem quiet_rewrite (callPc failPc : Nat → Nat) (body : PrimBlock)
    (quiet : body.failBlock = none) :
    rewriteInstructionExits callPc failPc (.prim body) = .prim body := by
  cases body with
  | mk op args results fail =>
    change fail = none at quiet
    subst fail
    simp [rewriteInstructionExits, rewriteBlock]

private theorem mapM_lookup {α β : Type} {translate : α → Option β}
    {inputs : List α} {outputs : List β} (ran : inputs.mapM translate = some outputs)
    {index : Nat} {input : α} (atIndex : inputs[index]? = some input) :
    outputs[index]? = translate input := by
  have located := List.mapM_eq_some_iff_forall₂.mp ran
  clear ran
  induction located generalizing index with
  | nil => simp at atIndex
  | @cons a b inputs outputs head _ ih =>
    cases index with
    | zero =>
      have same : a = input := Option.some.inj atIndex
      subst input
      exact head.symm
    | succ i => exact ih atIndex

/-- A hoisted primitive has one actual destination, which is exactly the
old definition slot reached at its original continuation. -/
theorem reference_hoist_destination {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {link : Extracted.CoreToFullSsa.Link} {row col : Nat} {block : ssa.SsaBlock}
    {i : ssa.SsaInstr} {body : PrimBlock} {physical : Nat}
    (atRow : f.blocks.val[row]? = some block) (atCol : block.instrs.val[col]? = some i)
    (compiled : Extracted.CoreToFullSsa.instr f base entry i link = some (.prim body))
    (write : body.replacements = [physical]) :
    ∃ id : ssa.ValId, Gvn.verifierDestinations i = [id] ∧
      physical = Extracted.CoreToFullSsa.slot entry id ∧
      Gvn.ReferenceWriteSite f base id (blockPc f base row + (col + 1)) := by
  have shape : ((0 : Nat) + 1, body.replacements) ∈ Gvn.referenceSuccessors 0 (.prim body) :=
    List.mem_cons_self
  rcases Gvn.lowered_instruction_transfer compiled shape with ⟨_, replaced⟩ | ⟨_, _, _, _, none, _⟩
  · rw [write] at replaced
    obtain ⟨id, definitions, slot⟩ := List.map_eq_singleton_iff.mp replaced.symm
    exact ⟨id, definitions, slot.symm, Gvn.ReferenceWriteSite.instruction atRow atCol (by simp [definitions])⟩
  · rw [write] at none
    cases none

structure SelectedPrimitive (f : ssa.SsaFunction) (base : Nat) (entry : List ssa.ValId)
    (link : Extracted.CoreToFullSsa.Link) (position : U32 × U32) (body : PrimBlock) where
  row : ssa.SsaBlock
  operation : ssa.SsaInstr
  id : ssa.ValId
  physical : Nat
  rowAt : f.blocks.val[position.1.val]? = some row
  operationAt : row.instrs.val[position.2.val]? = some operation
  lowered : instr f base entry operation link = some (.prim body)
  destination : Gvn.verifierDestinations operation = [id]
  slotAt : physical = slot entry id
  replaced : body.replacements = [physical]
  writer : ReferenceWriteSite f base id (blockPc f base position.1.val + (position.2.val + 1))
  replayable : body.op.valueNumberable = true ∨ body.op = .boxI64
  quiet : body.failBlock = none

def InsertionGeometry {p q : ssa.SsaProgram} {fi : Usize} {fx fx' : opt.facts.Facts}
    (round : HoistRound fi p q fx fx') (base start count : Nat) : Prop :=
  ∃ before after : ssa.SsaBlock,
    round.original.blocks.val[round.preheader.val]? = some before ∧
    round.result.blocks.val[round.preheader.val]? = some after ∧
    start = blockPc round.result base round.preheader.val +
      retainedColumn round.candidates.val round.preheader.val before.instrs.val.length ∧
    start + count = blockPc round.result base round.preheader.val + after.instrs.val.length

/-- Each production candidate has precisely the same pure reference
instruction at its original site and its actual insertion address. -/
theorem LinkedHoistRound.inserted_primitive_at {p q : ssa.SsaProgram} {fi : Usize}
    {fx fx' : opt.facts.Facts} {round : HoistRound fi p q fx fx'}
    {source target : Program} {external : Exports}
    (linked : LinkedHoistRound round source target external)
    (checked : ssa.verify.verify_code round.source = ok 0#u8)
    (fits : instructionCount round.source.blocks.val < 2 ^ 32)
    (rowsFit : round.source.blocks.val.length < 2 ^ 32) :
    ∃ start : Nat, InsertionGeometry round linked.edit.referenceBase start round.candidates.val.length ∧
      ∀ index position, round.candidates.val[index]? = some position →
        ∃ body : PrimBlock,
          (source.blocks round.source.mod_atom.val)[
            blockPc round.source linked.edit.referenceBase position.1.val + position.2.val]? =
            some (.prim body) ∧
          (target.blocks round.result.mod_atom.val)[start + index]? = some (.prim body) ∧
          bmem round.body position.1.val = true ∧
          Nonempty (SelectedPrimitive round.source linked.edit.referenceBase
            linked.original.entry.params.val linked.original.link position body) := by
  have supports := reference_term_supported linked.original
  have cols : ∀ row ∈ round.source.blocks.val, row.instrs.val.length ≤ 2 ^ 32 :=
    fun _ found => ((Gvn.block_instruction_width found).trans_lt fits).le
  obtain ⟨before, after, inserted, begin, sourceRow, atRow, origins, starting, ending, located⟩ :=
    round.inserted_at supports rowsFit cols
  obtain ⟨_, _, rows⟩ := round.retained_rows supports rowsFit cols
  have arity : KeepsEdgeArity round.source round.result id := by
    intro dest row found
    obtain ⟨next, atNext, params, _⟩ := rows dest.val row found
    exact ⟨next, atNext, congrArg (fun params : alloc.vec.Vec ssa.ValId => params.val.length) params⟩
  obtain ⟨_, _, _, ordered⟩ := round.candidate_order cols
  have sameSize := (List.mapM_eq_some_iff_forall₂.mp origins).length_eq
  refine ⟨blockPc round.result linked.edit.referenceBase round.preheader.val + begin,
    ⟨before, after, sourceRow, atRow, by rw [starting], by rw [ending, ← sameSize, Nat.add_assoc]⟩,
    fun index position atPosition => ?_⟩
  obtain ⟨_, opcode, fromSource, inside, eligible, _, _⟩ :=
    ordered.member (List.mem_of_getElem? atPosition)
  have witness : inserted[index]? = some opcode := by
    exact (mapM_lookup origins atPosition).trans fromSource
  unfold instructionAt at fromSource
  cases fromRow : round.source.blocks.val[position.1.val]? with
  | none => rw [fromRow] at fromSource; cases fromSource
  | some original =>
    rw [fromRow, Option.bind_some] at fromSource
    obtain ⟨old, sourceCode, lowered⟩ := linked.original.instruction_at fromRow fromSource
    obtain ⟨body, same, noExit, ⟨physical, writes⟩, replayable⟩ :=
      production_hoist_replayable round.sourceRead eligible lowered
    subst old
    have bounded := verified_destination_bounds checked fits (List.mem_of_getElem? fromRow)
      (List.mem_of_getElem? fromSource)
    have typed : ∀ id ∈ referenceTypeReads opcode,
        round.result.val_types.val[id.val]? = round.source.val_types.val[id.val]? :=
      fun id valid => round.result_types supports (reference_type_reads_fit bounded lowered id valid)
    obtain ⟨actual, targetRead, translated⟩ :=
      linked.updated.instruction_at atRow (located index opcode witness)
    have targetEq := lower_motion_instruction (newBase := linked.edit.referenceBase) linked.linkCode arity typed lowered
    rw [instructions_id, quiet_rewrite _ _ _ noExit] at targetEq
    rw [linked.entryParams, targetEq] at translated
    have sameBody := Option.some.inj translated
    obtain ⟨id, defined, slotAt, writer⟩ := reference_hoist_destination fromRow fromSource lowered writes
    refine ⟨body, sourceCode, ?_, inside,
      ⟨⟨original, opcode, id, physical, fromRow, fromSource, lowered, defined, slotAt,
        writes, writer, replayable, noExit⟩⟩⟩
    simpa only [← Nat.add_assoc, ← sameBody] using targetRead

structure LinkedInsertion {p q : ssa.SsaProgram} {fi : Usize}
    {fx fx' : opt.facts.Facts} {round : HoistRound fi p q fx fx'}
    {source target : Program} {external : Exports}
    (linked : LinkedHoistRound round source target external) where
  start : Nat
  bodies : List PrimBlock
  length : bodies.length = round.candidates.val.length
  geometry : InsertionGeometry round linked.edit.referenceBase start bodies.length
  location : ∀ {index : Nat} {body : PrimBlock}, bodies[index]? = some body →
    (target.blocks round.result.mod_atom.val)[start + index]? = some (.prim body)
  origin : ∀ {index : Nat} {body : PrimBlock}, bodies[index]? = some body → ∃ position,
    round.candidates.val[index]? = some position ∧ bmem round.body position.1.val = true ∧
    (source.blocks round.source.mod_atom.val)[
      blockPc round.source linked.edit.referenceBase position.1.val + position.2.val]? = some (.prim body) ∧
    Nonempty (SelectedPrimitive round.source linked.edit.referenceBase
      linked.original.entry.params.val linked.original.link position body)

/-- The actual hoist list, aligned with both linked machines and the
candidate coordinates returned by the production scan. -/
theorem LinkedHoistRound.insertion {p q : ssa.SsaProgram} {fi : Usize}
    {fx fx' : opt.facts.Facts} {round : HoistRound fi p q fx fx'}
    {source target : Program} {external : Exports}
    (linked : LinkedHoistRound round source target external)
    (checked : ssa.verify.verify_code round.source = ok 0#u8)
    (fits : instructionCount round.source.blocks.val < 2 ^ 32)
    (rowsFit : round.source.blocks.val.length < 2 ^ 32) :
    Nonempty (LinkedInsertion linked) := by
  classical
  obtain ⟨start, geometry, located⟩ := linked.inserted_primitive_at checked fits rowsFit
  let n := round.candidates.val.length
  have chosen (i : Fin n) := located i.val round.candidates.val[i.val]
    (List.getElem?_eq_getElem i.isLt)
  let operations (i : Fin n) := Classical.choose (chosen i)
  let bodies := List.ofFn operations
  have length : bodies.length = n := by simp [bodies]
  have recorded {i : Nat} {body : PrimBlock} (lookup : bodies[i]? = some body) :
      ∃ index : Fin n, index.val = i ∧ operations index = body := by
    obtain ⟨inside, result⟩ := List.getElem?_eq_some_iff.mp lookup
    let index : Fin n := ⟨i, length ▸ inside⟩
    refine ⟨index, rfl, ?_⟩
    simpa [bodies, index] using result
  refine ⟨⟨start, bodies, length, length.symm ▸ geometry, ?_, ?_⟩⟩
  · intro i body lookup
    obtain ⟨index, rfl, rfl⟩ := recorded lookup
    exact (Classical.choose_spec (chosen index)).2.1
  · intro i body lookup
    obtain ⟨index, rfl, rfl⟩ := recorded lookup
    obtain ⟨original, _, inside, detail⟩ := Classical.choose_spec (chosen index)
    exact ⟨round.candidates.val[index.val], List.getElem?_eq_getElem index.isLt, inside, original, detail⟩

theorem SelectedPrimitive.writePoint {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {link : Extracted.CoreToFullSsa.Link} {position : U32 × U32} {body : PrimBlock}
    (chosen : SelectedPrimitive f base entry link position body) :
    ∃ point : SourcePoint f, point.row = position.1 ∧ point.column = position.2.val + 1 ∧
      ReferenceWriteSite f base chosen.id (point.pc base) := by
  let point : SourcePoint f := ⟨position.1, chosen.row, chosen.rowAt, position.2.val + 1,
    (List.getElem?_eq_some_iff.mp chosen.operationAt).1⟩
  exact ⟨point, rfl, rfl, chosen.writer⟩

/-- A physical result slot belongs to exactly one instruction in the actual
hoist list. This follows from verifier single assignment and scan uniqueness. -/
theorem LinkedInsertion.unique_slot {p q : ssa.SsaProgram} {fi : Usize}
    {fx fx' : opt.facts.Facts} {round : HoistRound fi p q fx fx'}
    {source target : Program} {external : Exports}
    {linked : LinkedHoistRound round source target external} (insertion : LinkedInsertion linked)
    (checked : ssa.verify.verify_code round.source = ok 0#u8)
    (fits : instructionCount round.source.blocks.val < 2 ^ 32)
    {i j : Nat} {first second : PrimBlock} {physical : Nat}
    (left : insertion.bodies[i]? = some first) (right : insertion.bodies[j]? = some second)
    (firstWrites : physical ∈ first.replacements) (secondWrites : physical ∈ second.replacements) :
    i = j := by
  have cols : ∀ row ∈ round.source.blocks.val, row.instrs.val.length ≤ 2 ^ 32 :=
    fun _ found => ((Gvn.block_instruction_width found).trans_lt fits).le
  obtain ⟨_, _, unique, _⟩ := round.candidate_order cols
  obtain ⟨a, atA, _, _, ⟨first⟩⟩ := insertion.origin left
  obtain ⟨b, atB, _, _, ⟨second⟩⟩ := insertion.origin right
  have fromA : physical = first.physical := by simpa only [first.replaced, List.mem_singleton] using firstWrites
  have fromB : physical = second.physical := by simpa only [second.replaced, List.mem_singleton] using secondWrites
  have sameId : first.id = second.id := Extracted.CoreToFullSsa.slot_injective _
    (first.slotAt.symm.trans (fromA.symm.trans (fromB.trans second.slotAt)))
  obtain ⟨firstPoint, rowA, colA, writerA⟩ := first.writePoint
  obtain ⟨nextPoint, rowB, colB, writerB⟩ := second.writePoint
  have atSame := writerA.unique (verified_unique_destinations (BeamcProofs.Opt.Preserve.VerifiedFacts.of_verify checked) fits) (sameId.symm ▸ writerB)
  have points := SourcePoint.pc_injective atSame
  have rows : a.1 = b.1 := rowA.symm.trans ((congrArg SourcePoint.row points).trans rowB)
  have columns : a.2 = b.2 := by
    apply UScalar.eq_of_val_eq
    have value := colA.symm.trans ((congrArg SourcePoint.column points).trans colB)
    omega
  have same : a = b := Prod.ext rows columns
  obtain ⟨_, valueA⟩ := List.getElem?_eq_some_iff.mp atA
  obtain ⟨_, valueB⟩ := List.getElem?_eq_some_iff.mp atB
  exact unique.getElem_inj_iff.mp (valueA.trans (same.trans valueB.symm))

end BeamcProofs.Opt.FullPassSound.Licm
