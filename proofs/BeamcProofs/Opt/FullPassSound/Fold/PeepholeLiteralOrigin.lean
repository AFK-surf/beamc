import BeamcProofs.Opt.FullPassSound.Fold.PeepholeOriginScope
import BeamcProofs.Opt.FullPassSound.Fold.LiteralFacts
import BeamcProofs.Opt.FullPassSound.Fold.PeepholeFloatReplay

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok push_ok)
open Spec FullMachine FullSsa Extracted Gvn
open CoreToFullSsa (blockPc operand slot)

variable {input output : ssa.SsaProgram} {fi : Usize} {initial final : opt.facts.Facts}
  {run : PeepholeExecution input output fi initial final} {source target : Program}
  {external : Exports} {coordinates : PeepholeCoordinates run} {runtime : Runtime World}

/-- Peephole can move a literal load through the two substitution walks
only by retaining its original opcode at the end of the source chunk. -/
private theorem PeepholeChunkAt.literal_origin_definition {row : U32} {column : Nat}
    {start : PeepholeRowState} {block : ssa.SsaBlock} {leading chunk : List ssa.SsaInstr}
    {id : ssa.ValId} {literal : U32} {offset : Nat}
    (site : PeepholeChunkAt input.literals.deref fi block.instrs 0#usize start column leading chunk)
    (entry : PeepholeRowEntry run row start) (rowAt : run.original.blocks.val[row.val]? = some block)
    (atOffset : chunk[offset]? = some (.ConstLiteral id literal))
    (fits : run.updated.val_types.val.length ≤ 2 ^ 32) :
    ∃ opcode, block.instrs.val[column]? = some opcode ∧ id ∈ verifierDestinations opcode ∧
      offset + 1 = chunk.length := by
  obtain ⟨original, cursor, after, found, visited, ran, previous, emitted⟩ := site.origin
  have nonempty : chunk ≠ [] := fun empty => List.not_mem_nil (empty ▸ List.mem_of_getElem? atOffset)
  have pastPrefix {constants : List (ssa.ValId × I64)} {rest : List ssa.SsaInstr}
      (shape : chunk = constants.map (fun (id, n) => ssa.SsaInstr.ConstSmall id n) ++ rest) :
      constants.length ≤ offset := by
    by_contra! within
    have bound : offset < (constants.map (fun (id, n) => ssa.SsaInstr.ConstSmall id n)).length := by
      simpa only [List.length_map] using within
    have atPrefix := atOffset
    rw [shape, List.getElem?_append_left bound, List.getElem?_map] at atPrefix
    obtain ⟨⟨other, number⟩, _, impossible⟩ := Option.map_eq_some_iff.mp atPrefix
    cases impossible
  rcases peephole_chunk_shape ran (previous.symm ▸ emitted) nonempty with
      ⟨constants, last, shape, retained | transformed | ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩⟩ |
      ⟨operation, dst, lhs, rhs, raw, substituted, finalOpcode⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hchunk, _⟩
  · have past := pastPrefix shape
    have inside := (List.getElem?_eq_some_iff.mp atOffset).1
    rw [shape, List.length_append, List.length_map, List.length_singleton] at inside
    have atEnd : offset = constants.length := by omega
    have lastAt := atOffset
    rw [atEnd, shape, List.getElem?_append_right (by rw [List.length_map]), List.length_map, Nat.sub_self] at lastAt
    cases Option.some.inj lastAt
    have writes : id ∈ verifierDestinations (.ConstLiteral id literal) := List.mem_cons_self
    rw [verifier_destinations_substitution retained] at writes
    exact ⟨original, found, writes, by simp [shape, atEnd]⟩
  · have past := pastPrefix shape
    have inside := (List.getElem?_eq_some_iff.mp atOffset).1
    rw [shape, List.length_append, List.length_map, List.length_singleton] at inside
    have atEnd : offset = constants.length := by omega
    have lastAt := atOffset
    rw [atEnd, shape, List.getElem?_append_right (by rw [List.length_map]), List.length_map, Nat.sub_self] at lastAt
    cases Option.some.inj lastAt
    exact transformed.elim
  · have past := pastPrefix shape
    have inside := (List.getElem?_eq_some_iff.mp atOffset).1
    rw [shape, List.length_append, List.length_map, List.length_singleton] at inside
    have atEnd : offset = constants.length := by omega
    have lastAt := atOffset
    rw [atEnd, shape, List.getElem?_append_right (by rw [List.length_map]), List.length_map, Nat.sub_self] at lastAt
    cases Option.some.inj lastAt
  · have past := pastPrefix shape
    have inside := (List.getElem?_eq_some_iff.mp atOffset).1
    rw [shape, List.length_append, List.length_map, List.length_singleton] at inside
    have atEnd : offset = constants.length := by omega
    have lastAt := atOffset
    rw [atEnd, shape, List.getElem?_append_right (by rw [List.length_map]), List.length_map, Nat.sub_self] at lastAt
    cases Option.some.inj lastAt
  · obtain ⟨left, right, sourceShape⟩ := arithmetic_source_of_substitution substituted
    obtain ⟨_, constants, rawLeft, rawRight, _, _, _, _, _, _, _, _, _, _, _, _, _, shape⟩ :=
      site.expanded_arithmetic entry rowAt (sourceShape ▸ found) finalOpcode fits
    have past := pastPrefix shape
    have inside := (List.getElem?_eq_some_iff.mp atOffset).1
    rw [shape, List.length_append, List.length_map, List.length_cons, List.length_cons, List.length_nil] at inside
    have atLast := atOffset
    rw [shape, List.getElem?_append_right (by simpa only [List.length_map] using past), List.length_map] at atLast
    have position : offset - constants.length = 0 ∨ offset - constants.length = 1 := by omega
    rcases position with first | second
    · rw [first] at atLast
      cases operation <;> cases atLast
    · rw [second] at atLast
      cases atLast
  · rw [hchunk] at atOffset
    cases offset with
    | zero => cases atOffset
    | succ n => cases n with
      | zero => cases atOffset
      | succ _ => simp at atOffset

private theorem LinkedPeephole.OriginInstruction.float_literal_scope
    {linked : LinkedPeephole run coordinates source target external}
    {use : Licm.SourcePoint run.original} {id : ssa.ValId} {prefixLength : Nat} {bits : U64}
    (recorded : linked.OriginInstruction use.row prefixLength id (.FloatLit bits))
    (visited : use.row ∈ run.cfg.rpo.val)
    (verified : ssa.verify.verify_code run.original = ok 0#u8)
    (codeFit : instructionCount run.original.blocks.val < 2 ^ 32)
    (fits : run.updated.val_types.val.length ≤ 2 ^ 32) :
    id.val < run.original.val_types.val.length ∧
    (ReferenceValueInScope linked.original id (use.pc run.replacement.referenceBase) →
      ReferenceValueInScope linked.updated id
        (coordinates.layout run.original.mod_atom.val (use.pc run.replacement.referenceBase))) := by
  let base := run.replacement.referenceBase
  obtain ⟨originRow, oldBlock, column, offset, chunk, opcode, start, atRow, piece, atOffset,
    description, entry, site, _⟩ := recorded.source_site visited
  cases description
  obtain ⟨instruction, atInstruction, defines, terminal⟩ :=
    site.literal_origin_definition entry atRow atOffset fits
  refine ⟨Licm.verified_destination_bounds verified codeFit (List.mem_of_getElem? atRow)
    (List.mem_of_getElem? atInstruction) id defines, ?_⟩
  intro originalScope
  obtain ⟨targetBlock, targetRow, _, _⟩ := run.function_frame.2.2.2 atRow
  obtain ⟨actual, inTarget, remap⟩ := coordinates.instruction_at atRow targetRow piece atOffset
  have writes : id ∈ verifierDestinations actual := by
    rw [verifier_destinations_substitution remap]
    exact List.mem_cons_self
  let oldWrite := blockPc run.original base originRow.val + (column + 1)
  let newIndex := coordinates.column originRow.val column + offset
  let newWrite := blockPc run.updated base originRow.val + (newIndex + 1)
  have sourceSite : ReferenceWriteSite run.original base id oldWrite :=
    ReferenceWriteSite.instruction atRow atInstruction defines
  have targetSite : ReferenceWriteSite run.updated base id newWrite :=
    ReferenceWriteSite.instruction targetRow inTarget writes
  obtain ⟨writer, sourceWriter, known⟩ := originalScope
  rw [sourceWriter.unique (verified_unique_destinations (BeamcProofs.Opt.Preserve.VerifiedFacts.of_verify verified) codeFit) sourceSite] at known
  have address : coordinates.layout run.original.mod_atom.val oldWrite = newWrite := by
    have relation := coordinates.next_address atRow piece
    change coordinates.layout run.original.mod_atom.val (blockPc run.original base originRow.val + column + 1) = _ at relation
    have starting := coordinates.address atRow (List.getElem?_eq_some_iff.mp atInstruction).1.le
    rw [starting, Nat.add_assoc, ← terminal] at relation
    simpa only [oldWrite, newWrite, newIndex, Nat.add_assoc] using relation
  have afterBase : base < newWrite :=
    instruction_continuation_after_base (List.getElem?_eq_some_iff.mp targetRow).1
  refine ⟨newWrite, targetSite, ?_⟩
  rw [← address]
  exact linked.dominates_image fits known (address.symm ▸ afterBase)

/-- A dominated constant load gives the exact value of its last
committed write. -/
private theorem reference_constant_value {program : Program} {f : ssa.SsaFunction}
    {base row column : Nat} {code : ReferenceFunctionCode program f base}
    {block : ssa.SsaBlock} {instruction : ssa.SsaInstr} {dst : ssa.ValId} {value : FullVal}
    {state : State World} {process : Process World} {args : List FullVal}
    (verified : ssa.verify.verify_code f = ok 0#u8)
    (fits : instructionCount f.blocks.val < 2 ^ 32)
    (rowAt : f.blocks.val[row]? = some block) (atInstruction : block.instrs.val[column]? = some instruction)
    (defines : dst ∈ verifierDestinations instruction)
    (lowered : CoreToFullSsa.instr f base code.entry.params.val instruction code.link =
      some (.prim ⟨.move, [.constant value], [slot code.entry.params.val dst], none⟩))
    (history : ReferenceRun code.cfg runtime program process args state.stack state)
    (available : ReferenceValueInScope code dst state.frame.point.pc) :
    (operand code.entry.params.val dst).read state.frame.regs = some value := by
  let writePc := blockPc f base row + (column + 1)
  let destination := slot code.entry.params.val dst
  have site : ReferenceWriteSite f base dst writePc := ReferenceWriteSite.instruction rowAt atInstruction defines
  have aboveEntry : base < writePc :=
    instruction_continuation_after_base (List.getElem?_eq_some_iff.mp rowAt).1
  obtain ⟨writer, written, dominates⟩ := available
  rw [written.unique (verified_unique_destinations (BeamcProofs.Opt.Preserve.VerifiedFacts.of_verify verified) fits) site] at dominates
  have permanent : PathAvoids (CfgSuccessor code.cfg) writePc base state.frame.point.pc → False :=
    dominates.elim (fun atEntry => (Nat.ne_of_gt aboveEntry atEntry).elim) (fun impossible => impossible)
  clear dominates
  change state.frame.regs destination = _
  generalize stackEq : state.stack = callers at history
  clear stackEq
  induction history with
  | entry => exact (permanent .refl).elim
  | @take before after writes prior transfer edge ih =>
    have contains := prior.functionRun.inFunction code.closed
    by_cases now : after.frame.point.pc = writePc
    · have beforeAt := code.instruction_predecessor rowAt (List.getElem?_eq_some_iff.mp atInstruction).1
        contains (now ▸ edge)
      obtain ⟨actual, atCode, compiles⟩ := code.instruction_at rowAt atInstruction
      have locate : (program.blocks before.currentModule)[before.frame.point.pc]? =
          some (.prim ⟨.move, [.constant value], [destination], none⟩) := by
        rw [prior.functionRun.inModule, beforeAt]
        change (program.blocks f.mod_atom.val)[blockPc f base row + column]? = _
        exact atCode.trans (congrArg some (Option.some.inj (compiles.symm.trans lowered)))
      obtain ⟨_, _, localStep⟩ := transfer.primitive locate
      have actualStep := (scopedStep_next.mp localStep).1
      rw [step, locate] at actualStep
      have afterIs : after = before.advance.withRegs (before.frame.regs.write destination value) := by
        injection actualStep with _ states
        exact states.symm
      rw [afterIs]
      simp only [State.withRegs, State.advance, State.atPc, RegFile.write, ite_true]
    · have unchanged := transfer.registers.registers.unchanged destination
        (fun written => now (code.write_only_at (BeamcProofs.Opt.Preserve.VerifiedFacts.of_verify verified) fits site contains edge written))
      rw [unchanged]
      exact ih (fun avoids => permanent (avoids.tail ⟨⟨writes, edge⟩, now⟩))

private theorem LinkedPeephole.OriginInstruction.float_literal_value
    {linked : LinkedPeephole run coordinates source target external}
    {row : U32} {id : ssa.ValId} {prefixLength : Nat} {bits : U64}
    {state : State World} {process : Process World} {args : List FullVal}
    (recorded : linked.OriginInstruction row prefixLength id (.FloatLit bits))
    (verified : ssa.verify.verify_code run.updated = ok 0#u8)
    (codeFit : instructionCount run.updated.blocks.val < 2 ^ 32)
    (history : ReferenceRun linked.updated.cfg runtime target process args state.stack state)
    (available : ReferenceValueInScope linked.updated id state.frame.point.pc) :
    (operand linked.original.entry.params.val id).read state.frame.regs =
      some (.floatBits (UInt64.ofNat bits.val)) := by
  obtain ⟨originRow, targetBlock, column, opcode, rewritten, compiled, description, remap,
    atRow, atInstruction, _, lowers, _, _⟩ := recorded
  cases description with
  | floatLiteral literal _ _ =>
    have atInput : input.literals.val[literal.val]? = some (.FloatBits bits) := by
      simpa only [BeamcProofs.Ssa.deref_val] using
        (show input.literals.deref.val[literal.val]? = some (.FloatBits bits) from by assumption)
    change ok (ssa.SsaInstr.ConstLiteral id literal) = ok rewritten at remap
    cases Result.ok_injective remap
    obtain ⟨value, inTable, shape⟩ := CoreToFullSsa.instr_literal_resolved lowers
    have atLiteral : output.literals.val[literal.val]? = some (.FloatBits bits) := by
      rwa [run.outputIs]
    cases Option.some.inj (Option.some.inj (inTable.symm.trans (reference_float_literal_table atLiteral)))
    rw [← linked.entryParams, ← linked.updatedLink] at lowers
    rw [← linked.entryParams] at shape
    rw [shape] at lowers
    have actual := reference_constant_value verified codeFit atRow atInstruction
      (dst := id) List.mem_cons_self lowers history available
    simpa only [linked.entryParams] using actual

/-- A float conversion can emit this literal only after reading its bits
from the production origin table. -/
private theorem peephole_float_literal_read {lits : Slice ssa.LitNode} {fi : Usize}
    {f f' : ssa.SsaFunction} {facts facts' : opt.facts.Facts} {dsts args remapped : alloc.vec.Vec ssa.ValId}
    {dst used : ssa.ValId} {bits : U64} {conversion : FloatConversion} {fail : Option ssa.BlockId}
    {before after : opt.fold.PeepholeState} {prior output : alloc.vec.Vec ssa.SsaInstr}
    (unboxing : conversion.unboxes = true)
    (substituted : opt.ir.instr_subst_uses (.Prim dsts conversion.opcode args fail) before.subst.deref =
      ok (.Prim dsts conversion.opcode remapped fail))
    (singleDst : dsts.val = [dst]) (singleArg : remapped.val = [used])
    (ran : opt.fold.peephole_instr f facts fi lits (.Prim dsts conversion.opcode args fail) before prior =
      ok (f', facts', after, output))
    (emitted : output.val = prior.val ++ [.ConstFloatBits dst bits]) :
    opt.fold.origin before.origins.deref used = ok (.FloatLit bits) := by
  have dstLen : dsts.len = 1#usize := UScalar.eq_of_val_eq (by simp [singleDst])
  have argLen : remapped.len = 1#usize := UScalar.eq_of_val_eq (by simp [singleArg])
  have dstAt : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.ValId) dsts 0#usize = ok dst :=
    vector_index.mpr (by simp [singleDst])
  have argAt : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.ValId) remapped 0#usize = ok used :=
    vector_index.mpr (by simp [singleArg])
  have appended {temporary : alloc.vec.Vec ssa.SsaInstr} {opcode : ssa.SsaInstr}
      (pushed : alloc.vec.Vec.push prior opcode = ok temporary) (done : temporary = output) :
      opcode = .ConstFloatBits dst bits := by
    have same := List.append_cancel_left ((push_ok _ _ _ pushed).symm.trans
      ((congrArg alloc.vec.Vec.val done).trans emitted))
    exact (List.cons.inj same).1
  cases conversion
  case box => cases unboxing
  all_goals
    simp only [FloatConversion.opcode] at substituted ran
    simp only [opt.fold.peephole_instr, substituted, bind_ok, dstLen, argLen,
      ite_true, dstAt, argAt] at ran
    rw [bind_eq_ok] at ran
    obtain ⟨⟨fn, facts, instr, code, subst, origins, keep⟩, prepared, finish⟩ := ran
    rw [bind_eq_ok] at prepared
    obtain ⟨chosen, branch, formed⟩ := prepared
  case' unbox => rcases chosen with ⟨nextOpcode, nextSubst, nextOrigins, retain⟩
  case' fromTerm => rcases chosen with ⟨nextOpcode, nextSubst, retain⟩
  all_goals
    cases Result.ok_injective formed
    rw [bind_eq_ok] at branch
    obtain ⟨origin, read, prepared⟩ := branch
    cases origin
    all_goals
      first
      | cases Result.ok_injective prepared
      | (rw [bind_eq_ok] at prepared
         obtain ⟨_, _, prepared⟩ := prepared
         first
         | cases Result.ok_injective prepared
         | (rw [bind_eq_ok] at prepared
            obtain ⟨⟨_, _, _⟩, _, prepared⟩ := prepared
            cases Result.ok_injective prepared))
    all_goals
      first
      | (change ok _ = _ at finish
         cases Result.ok_injective finish
         have width := congrArg List.length emitted
         simp at width)
      | (change Std.bind (alloc.vec.Vec.push prior _) _ = _ at finish
         rw [bind_eq_ok] at finish
         obtain ⟨temporary, pushed, done⟩ := finish
         have chosen := appended pushed (congrArg Prod.snd (congrArg Prod.snd (congrArg Prod.snd
           (Result.ok_injective done))))
         first
         | (rw [(ssa.SsaInstr.ConstFloatBits.inj chosen).2] at read
            exact read)
         | cases chosen)

/-- An emitted float literal comes from the singleton conversion arm of
the extracted scan. Recover the exact original input and output slots. -/
theorem peephole_float_literal_shape {lits : Slice ssa.LitNode} {fi : Usize}
    {f f' : ssa.SsaFunction} {facts facts' : opt.facts.Facts}
    {dsts args remapped : alloc.vec.Vec ssa.ValId} {dst : ssa.ValId} {bits : U64}
    {conversion : FloatConversion} {failure : Option ssa.BlockId}
    {before after : opt.fold.PeepholeState} {prior output : alloc.vec.Vec ssa.SsaInstr}
    (unboxing : conversion.unboxes = true)
    (substituted : opt.ir.instr_subst_uses (.Prim dsts conversion.opcode args failure) before.subst.deref =
      ok (.Prim dsts conversion.opcode remapped failure))
    (ran : opt.fold.peephole_instr f facts fi lits (.Prim dsts conversion.opcode args failure) before prior =
      ok (f', facts', after, output))
    (emitted : output.val = prior.val ++ [.ConstFloatBits dst bits]) :
    dsts.val = [dst] ∧ ∃ src, args.val = [src] := by
  obtain ⟨revisedArgs, remapEq, mapped⟩ := remap_primitive_args substituted
  have sameArgs : revisedArgs = remapped := by
    have shape := ssa.SsaInstr.Prim.inj remapEq
    exact shape.2.2.1.symm
  subst revisedArgs
  have opcode {actual : ssa.SsaInstr} {subst : alloc.vec.Vec ssa.ValId}
      {origins : alloc.vec.Vec opt.fold.Origin}
      (finished : (do
        let after ← alloc.vec.Vec.push prior actual
        ok (f, facts, (⟨subst, origins⟩ : opt.fold.PeepholeState), after)) = ok (f', facts', after, output)) :
      actual = .ConstFloatBits dst bits := by
    rw [bind_eq_ok] at finished
    obtain ⟨next, pushed, shape⟩ := finished
    cases Result.ok_injective shape
    exact (List.cons.inj (List.append_cancel_left ((push_ok _ _ _ pushed).symm.trans emitted))).1
  cases conversion
  case box => cases unboxing
  all_goals
    simp only [FloatConversion.opcode] at substituted ran
    simp only [opt.fold.peephole_instr, substituted, bind_ok, bind_eq_ok] at ran
    obtain ⟨⟨fn, values, instruction, code, substitution, origins, keep⟩, selected, finish⟩ := ran
    obtain ⟨chosen, branch, selected⟩ := selected
  case' unbox => rcases chosen with ⟨nextOpcode, nextSubst, nextOrigins, retain⟩
  case' fromTerm => rcases chosen with ⟨nextOpcode, nextSubst, retain⟩
  all_goals
    cases Result.ok_injective selected
    split at branch
    swap
    · cases Result.ok_injective branch
      cases opcode finish
    rename_i dstWidth
    split at branch
    swap
    · cases Result.ok_injective branch
      cases opcode finish
    rename_i argWidth
    rw [bind_eq_ok] at branch
    obtain ⟨result, atResult, branch⟩ := branch
    rw [bind_eq_ok] at branch
    obtain ⟨used, arg, branch⟩ := branch
    rw [bind_eq_ok] at branch
    obtain ⟨origin, found, branch⟩ := branch
    have single {value : ssa.ValId} (found : dsts.val[0]? = some value) :
        dsts.val = [value] := by
      obtain ⟨entrySlot, shape⟩ := List.length_eq_one_iff.mp (congrArg UScalar.val dstWidth : dsts.val.length = 1)
      rw [shape] at found
      cases Option.some.inj found
      exact shape
    have remappedWidth : remapped.val.length = 1 := congrArg UScalar.val argWidth
    have inputWidth : args.val.length = 1 := by
      simpa only [mapped, List.length_map] using remappedWidth
    have input := List.length_eq_one_iff.mp inputWidth
    cases origin
    all_goals first
      | cases Result.ok_injective branch
      | (rw [bind_eq_ok] at branch
         obtain ⟨_, _, branch⟩ := branch
         first
         | cases Result.ok_injective branch
         | (rw [bind_eq_ok] at branch
            obtain ⟨⟨_, _, _⟩, _, branch⟩ := branch
            cases Result.ok_injective branch))
    all_goals first
      | solve | cases opcode finish
      | (cases Result.ok_injective finish
         have widths := congrArg List.length emitted
         simp at widths)
      | (have exactDst := (ssa.SsaInstr.ConstFloatBits.inj (opcode finish)).1
         exact ⟨exactDst ▸ single (vector_index.mp atResult), input⟩)

/-- The float literal in the singleton replacement is the value already
read by the source conversion at that live activation. -/
theorem PairedPeephole.float_literal_operand
    {linked : LinkedPeephole run coordinates source target external}
    {before compared : State World} (paired : PairedPeephole linked runtime before compared)
    {row : U32} {column : Nat} {block : ssa.SsaBlock} {conversion : FloatConversion}
    {destinations arguments : alloc.vec.Vec ssa.ValId} {dst src : ssa.ValId}
    {failure : Option ssa.BlockId} {bits : U64}
    (moduleAt : before.currentModule = run.original.mod_atom.val)
    (rowAt : run.original.blocks.val[row.val]? = some block)
    (instructionAt : block.instrs.val[column]? =
      some (.Prim destinations conversion.opcode arguments failure))
    (pc : before.frame.point.pc = blockPc run.original run.replacement.referenceBase row.val + column)
    (unboxing : conversion.unboxes = true) (oneDst : destinations.val = [dst]) (oneArg : arguments.val = [src])
    (piece : (coordinates.chunks row.val)[column]? = some [.ConstFloatBits dst bits])
    (verified : ssa.verify.verify_code run.original = ok 0#u8)
    (codeFit : instructionCount run.original.blocks.val < 2 ^ 32)
    (rowsFit : run.original.blocks.val.length < 2 ^ 32)
    (edgesFit : ∀ graph, ssa.verify.build_segments run.original = ok graph → graph.slist.val.length < 2 ^ 32)
    (targetVerified : ssa.verify.verify_code run.updated = ok 0#u8)
    (targetCodeFit : instructionCount run.updated.blocks.val < 2 ^ 32)
    (tableFit : run.scanned.val_types.val.length ≤ 2 ^ 32)
    (targetReached : ProgramReachable runtime target compared) :
    (operand linked.original.entry.params.val src).read before.frame.regs =
      some (.floatBits (UInt64.ofNat bits.val)) := by
  have inRow := (List.getElem?_eq_some_iff.mp instructionAt).1.le
  obtain ⟨_, _, history⟩ := paired.history_at moduleAt rowAt inRow pc
  obtain ⟨_, entry, site⟩ := linked.visited_chunk history rowsFit rowAt inRow piece pc
  obtain ⟨opcode, cursor, after, found, visited, ran, previous, emitted⟩ := site.origin
  cases Option.some.inj (found.symm.trans instructionAt)
  have inspected := ran
  unfold opt.fold.peephole_instr at inspected
  rw [bind_eq_ok] at inspected
  obtain ⟨opcode, remap, _⟩ := inspected
  obtain ⟨rewritten, rfl, argsMap⟩ := remap_primitive_args remap
  let used := replacementId cursor.origins.subst.deref src
  have rewrittenArgs : rewritten.val = [used] := by simpa only [oneArg, List.map_singleton] using argsMap
  have read := peephole_float_literal_read unboxing remap oneDst rewrittenArgs ran (previous ▸ emitted)
  have recorded := linked.origin_instruction rowAt entry visited previous read (by simp)
  have entryTrace := entry
  obtain ⟨rank, _, _, _, _, _, atRank, _⟩ := entryTrace
  have seen := List.mem_of_getElem? atRank
  obtain ⟨_, fields, _⟩ := Gvn.production_substitution_frame run.applied
  have typesFit : run.updated.val_types.val.length ≤ 2 ^ 32 := by
    rw [congrArg ssa.SsaFunction.val_types fields]
    exact tableFit
  let use : Licm.SourcePoint run.original := ⟨row, block, rowAt, column, inRow⟩
  have bound := (recorded.float_literal_scope (use := use) seen verified codeFit typesFit).1
  have sourceUse : src ∈ verifierInstructionUses (.Prim destinations conversion.opcode arguments failure) := by
    simp only [verifierInstructionUses, oneArg, List.mem_cons_self]
  obtain ⟨same, _, available, _, _, targetHistory⟩ := paired.register_read_at_use moduleAt rowAt
    instructionAt pc entry visited sourceUse (used := used) rfl verified codeFit rowsFit edgesFit typesFit
    tableFit targetReached bound (fun use same =>
      ((show linked.OriginInstruction use.row cursor.output.val.length used (.FloatLit bits) from
        same.symm ▸ recorded).float_literal_scope (same.symm ▸ seen) verified codeFit typesFit).2)
  exact same.trans (recorded.float_literal_value targetVerified targetCodeFit targetHistory available)

/-- The two production `opt::wf` checks needed for an UnboxI64 whose
literal operand becomes a raw ConstSmall. -/
structure IntegerLiteralWf (f : ssa.SsaFunction) : Prop where
  destination : ∀ {row column : Nat} {block : ssa.SsaBlock} {dst src : ssa.ValId} {fail : ssa.BlockId},
    f.blocks.val[row]? = some block → block.instrs.val[column]? = some (.UnboxI64 dst src fail) →
    f.val_types.val[dst.val]? = some .I64
  encoding : ∀ {row column : Nat} {block : ssa.SsaBlock} {dst : ssa.ValId} {number : I64},
    f.blocks.val[row]? = some block → block.instrs.val[column]? = some (.ConstSmall dst number) →
    ∃ word, abi.encode_small number = ok (some word)

/-- A SmallTerm origin carries the value of its actual dominating source
constant definition. -/
theorem PairedPeephole.small_literal_operand
    {linked : LinkedPeephole run coordinates source target external}
    {before compared : State World} (paired : PairedPeephole linked runtime before compared)
    {row : U32} {column : Nat} {block : ssa.SsaBlock} {opcode : ssa.SsaInstr}
    {src used : ssa.ValId} {number : I64} {start cursor : PeepholeRowState}
    (moduleAt : before.currentModule = run.original.mod_atom.val)
    (rowAt : run.original.blocks.val[row.val]? = some block)
    (instructionAt : block.instrs.val[column]? = some opcode)
    (pc : before.frame.point.pc = blockPc run.original run.replacement.referenceBase row.val + column)
    (entry : PeepholeRowEntry run row start)
    (visited : PeepholeRow input.literals.deref fi block.instrs 0#usize start column cursor)
    (usedOperand : src ∈ verifierInstructionUses opcode)
    (remapped : replacementId cursor.origins.subst.deref src = used)
    (read : opt.fold.origin cursor.origins.origins.deref used = ok (.SmallTerm number))
    (verified : ssa.verify.verify_code run.original = ok 0#u8)
    (codeFit : instructionCount run.original.blocks.val < 2 ^ 32)
    (rowsFit : run.original.blocks.val.length < 2 ^ 32)
    (edgesFit : ∀ graph, ssa.verify.build_segments run.original = ok graph → graph.slist.val.length < 2 ^ 32)
    (tableFit : run.scanned.val_types.val.length ≤ 2 ^ 32) :
    ∃ (originRow : Nat) (originBlock : ssa.SsaBlock) (originColumn : Nat),
      run.original.blocks.val[originRow]? = some originBlock ∧
      originBlock.instrs.val[originColumn]? = some (.ConstSmall used number) ∧
      (operand linked.original.entry.params.val src).read before.frame.regs = some (.int number.val) := by
  obtain ⟨_, _, history⟩ := paired.history_at moduleAt rowAt (List.getElem?_eq_some_iff.mp instructionAt).1.le pc
  obtain ⟨originRow, originBlock, originColumn, producerRow, producerLiteral, types, extension, typed⟩ :=
    entry.small_origin_source rowAt visited read
  have bound := Licm.verified_destination_bounds verified codeFit (List.mem_of_getElem? producerRow)
    (List.mem_of_getElem? producerLiteral) used List.mem_cons_self
  obtain ⟨added, attached⟩ := extension
  rw [← attached, List.getElem?_append_left bound] at typed
  have lowered : CoreToFullSsa.instr run.original run.replacement.referenceBase linked.original.entry.params.val
      (.ConstSmall used number) linked.original.link =
      some (.prim ⟨.move, [.constant (.int number.val)], [slot linked.original.entry.params.val used], none⟩) := by
    simp only [CoreToFullSsa.instr]
    change (match run.original.val_types.val[used.val]? with
      | some .Term => some (FullVal.int number.val)
      | some .I64 => some (FullVal.i64 (Int64.ofInt number.val))
      | some .Bool => if number.val = 0 then some (FullVal.bool false)
        else if number.val = 1 then some (FullVal.bool true) else none
      | _ => none).bind _ = _
    rw [typed]
    rfl
  obtain ⟨_, fields, _⟩ := Gvn.production_substitution_frame run.applied
  have typesFit : run.updated.val_types.val.length ≤ 2 ^ 32 := by
    rw [congrArg ssa.SsaFunction.val_types fields]
    exact tableFit
  obtain ⟨_, same, available⟩ := paired.original_representative moduleAt rowAt instructionAt pc entry visited
    usedOperand remapped verified codeFit rowsFit edgesFit
    typesFit tableFit bound
  have actual := reference_constant_value verified codeFit producerRow producerLiteral (dst := used)
    List.mem_cons_self lowered history available
  exact ⟨originRow, originBlock, originColumn, producerRow, producerLiteral, same.trans actual⟩

/-- The written raw constant takes its number from the actual boxed
literal definition of the source operand's representative. -/
theorem PairedPeephole.integer_literal_operand
    {linked : LinkedPeephole run coordinates source target external}
    {before compared : State World} (paired : PairedPeephole linked runtime before compared)
    {row : U32} {column : Nat} {block : ssa.SsaBlock} {dst src : ssa.ValId}
    {failure : ssa.BlockId} {number : I64}
    (moduleAt : before.currentModule = run.original.mod_atom.val)
    (rowAt : run.original.blocks.val[row.val]? = some block)
    (instructionAt : block.instrs.val[column]? = some (.UnboxI64 dst src failure))
    (pc : before.frame.point.pc = blockPc run.original run.replacement.referenceBase row.val + column)
    (piece : (coordinates.chunks row.val)[column]? = some [.ConstSmall dst number])
    (verified : ssa.verify.verify_code run.original = ok 0#u8)
    (codeFit : instructionCount run.original.blocks.val < 2 ^ 32)
    (rowsFit : run.original.blocks.val.length < 2 ^ 32)
    (edgesFit : ∀ graph, ssa.verify.build_segments run.original = ok graph → graph.slist.val.length < 2 ^ 32)
    (tableFit : run.scanned.val_types.val.length ≤ 2 ^ 32)
    (checked : IntegerLiteralWf run.original) :
    run.original.val_types.val[dst.val]? = some .I64 ∧
      (∃ word, abi.encode_small number = ok (some word)) ∧
      (operand linked.original.entry.params.val src).read before.frame.regs = some (.int number.val) := by
  have inRow := (List.getElem?_eq_some_iff.mp instructionAt).1.le
  obtain ⟨_, _, history⟩ := paired.history_at moduleAt rowAt inRow pc
  obtain ⟨_, entry, site⟩ := linked.visited_chunk history rowsFit rowAt inRow piece pc
  obtain ⟨opcode, cursor, after, found, visited, ran, previous, emitted⟩ := site.origin
  cases Option.some.inj (found.symm.trans instructionAt)
  obtain ⟨used, remapped, _, _, action⟩ := peephole_unbox_i64 ran
  have contents : after.output.val = cursor.output.val ++ [.ConstSmall dst number] := previous ▸ emitted
  have read : opt.fold.origin cursor.origins.origins.deref used = ok (.SmallTerm number) := by
    rcases after with ⟨learned, fn, origins, code⟩
    cases action with
    | «alias» origin tested written =>
      have width := congrArg List.length contents
      simp at width
    | literal origin written =>
      have same := List.append_cancel_left (written.symm.trans contents)
      cases same
      exact origin
    | preserve origin written =>
      have impossible := List.append_cancel_left (written.symm.trans contents)
      cases impossible
  obtain ⟨_, _, _, producerRow, producerLiteral, readOperand⟩ :=
    paired.small_literal_operand moduleAt rowAt instructionAt pc entry visited List.mem_cons_self
      (production_operand_replacement remapped).symm read verified codeFit rowsFit edgesFit tableFit
  exact ⟨checked.destination rowAt instructionAt, checked.encoding producerRow producerLiteral, readOperand⟩

private theorem PeepholeChunkAt.float_const_definition {row : U32} {column : Nat}
    {start : PeepholeRowState} {block : ssa.SsaBlock} {leading chunk : List ssa.SsaInstr}
    {id : ssa.ValId} {bits : U64} {offset : Nat}
    (site : PeepholeChunkAt input.literals.deref fi block.instrs 0#usize start column leading chunk)
    (entry : PeepholeRowEntry run row start) (rowAt : run.original.blocks.val[row.val]? = some block)
    (atOffset : chunk[offset]? = some (.ConstFloatBits id bits))
    (bound : id.val < run.original.val_types.val.length)
    (fits : run.updated.val_types.val.length ≤ 2 ^ 32) :
    ∃ opcode, block.instrs.val[column]? = some opcode ∧ id ∈ verifierDestinations opcode ∧
      offset + 1 = chunk.length := by
  obtain ⟨original, cursor, after, found, visited, ran, previous, emitted⟩ := site.origin
  have nonempty : chunk ≠ [] := fun empty => List.not_mem_nil (empty ▸ List.mem_of_getElem? atOffset)
  have pastPrefix {constants : List (ssa.ValId × I64)} {rest : List ssa.SsaInstr}
      (shape : chunk = constants.map (fun (id, n) => ssa.SsaInstr.ConstSmall id n) ++ rest) :
      constants.length ≤ offset := by
    by_contra! within
    have hlt : offset < (constants.map (fun (id, n) => ssa.SsaInstr.ConstSmall id n)).length := by
      simpa only [List.length_map] using within
    have atPrefix := atOffset
    rw [shape, List.getElem?_append_left hlt, List.getElem?_map] at atPrefix
    obtain ⟨⟨other, number⟩, _, impossible⟩ := Option.map_eq_some_iff.mp atPrefix
    cases impossible
  rcases peephole_chunk_shape ran (previous.symm ▸ emitted) nonempty with
      ⟨constants, last, shape, retained | transformed | ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩⟩ |
      ⟨operation, dst, lhs, rhs, raw, substituted, finalOpcode⟩ |
      ⟨_, _, _, _, _, _, _, rc, _, _, _, _, _, _, _, _, _, hchunk, hrcFresh⟩
  · have past := pastPrefix shape
    have inside := (List.getElem?_eq_some_iff.mp atOffset).1
    rw [shape, List.length_append, List.length_map, List.length_singleton] at inside
    have atEnd : offset = constants.length := by omega
    have lastAt := atOffset
    rw [atEnd, shape, List.getElem?_append_right (by rw [List.length_map]), List.length_map, Nat.sub_self] at lastAt
    cases Option.some.inj lastAt
    have writes : id ∈ verifierDestinations (.ConstFloatBits id bits) := List.mem_cons_self
    rw [verifier_destinations_substitution retained] at writes
    exact ⟨original, found, writes, by simp [shape, atEnd]⟩
  · have past := pastPrefix shape
    have inside := (List.getElem?_eq_some_iff.mp atOffset).1
    rw [shape, List.length_append, List.length_map, List.length_singleton] at inside
    have atEnd : offset = constants.length := by omega
    have lastAt := atOffset
    rw [atEnd, shape, List.getElem?_append_right (by rw [List.length_map]), List.length_map, Nat.sub_self] at lastAt
    cases Option.some.inj lastAt
    have hshape : constants = [] := by
      -- For FloatUnbox/FloatFromTerm converted to ConstFloatBits, constants is empty
      by_cases hc : constants = []
      · exact hc
      · exfalso
        have := peephole_chunk_change ran (previous.symm ▸ emitted) nonempty
        rcases this with ⟨c2, l2, sh2, _, _, f2, sub2, hpref2, hchg2⟩ | ⟨_, _, _, _, _, _, hl2⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hc2, _⟩
        · have hlen2 : c2.length = constants.length := by
            have := congrArg List.length (shape.symm.trans sh2)
            simp at this; omega
          have hlast2 : l2 = .ConstFloatBits id bits := by
            have := congrArg (fun l => l[constants.length]?) (shape.symm.trans sh2)
            simp [← hlen2] at this; exact this.symm
          subst hlast2
          rcases hchg2 with rfl | hchg2
          · exact hc (by
              rcases hpref2 with h0 | hp
              · rw [h0] at hlen2; exact List.eq_nil_of_length_eq_zero hlen2.symm
              · cases hp)
          · cases f2 <;> simp [PeepholeOpcodeChange] at hchg2
            all_goals (rename_i op _ _; cases op <;> simp [PeepholeOpcodeChange] at hchg2)
            all_goals (have hc2nil : c2 = [] := hchg2.2; rw [hc2nil] at hlen2; exact hc (List.eq_nil_of_length_eq_zero hlen2.symm))
        · rw [shape] at hl2; simp at hl2
        · rw [shape] at hc2
          have := congrArg List.getLast? hc2
          simp at this
    subst hshape
    simp only [List.map_nil, List.nil_append] at shape
    have ranSub := ran
    unfold opt.fold.peephole_instr at ranSub
    rw [bind_eq_ok] at ranSub
    obtain ⟨rewritten, hsub, _⟩ := ranSub
    have hw : after.output.val = cursor.output.val ++ [.ConstFloatBits id bits] := by
      rw [previous, emitted, shape]
    have hdef : id ∈ verifierDestinations original := by
      cases original
      case' RecvWait t _ => cases t
      case Prim dsts op args fail =>
        obtain ⟨newArgs, rfl, _⟩ := remap_primitive_args hsub
        cases op
        case FloatUnbox =>
          have ⟨hd, _, _⟩ := peephole_float_literal_shape (conversion := .unbox) rfl hsub ran hw
          simp [verifierDestinations, hd]
        case FloatFromTerm =>
          have ⟨hd, _, _⟩ := peephole_float_literal_shape (conversion := .fromTerm) rfl hsub ran hw
          simp [verifierDestinations, hd]
        all_goals
          have := peephole_chunk_change ran hw (by simp)
          rcases this with ⟨c2, l2, sh2, _, _, f2, sub2, _, hchg2⟩ | ⟨_, _, _, _, _, _, hl2⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hc2, _⟩
          · have : f2 = .Prim dsts _ newArgs fail := Result.ok_injective (sub2.symm.trans hsub)
            subst this
            have hl : l2 = .ConstFloatBits id bits := by
              have := congrArg List.getLast? sh2; simp at this; exact this.symm
            subst hl
            rcases hchg2 with h | h <;> simp [PeepholeOpcodeChange] at h
          · simp at hl2
          · simp at hc2
      all_goals
        have := peephole_chunk_change ran hw (by simp)
        rcases this with ⟨c2, l2, sh2, _, _, f2, sub2, _, hchg2⟩ | ⟨_, _, _, _, _, _, hl2⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hc2, _⟩
        · have hf2 : f2 = rewritten := Result.ok_injective (sub2.symm.trans hsub)
          subst hf2
          have hl : l2 = .ConstFloatBits id bits := by
            have := congrArg List.getLast? sh2; simp at this; exact this.symm
          subst hl
          rcases hchg2 with rfl | hchg2
          · rw [← verifier_destinations_substitution hsub]; exact List.mem_cons_self
          · cases hsub_eq : f2 <;> rw [hsub_eq] at hchg2 <;> simp [PeepholeOpcodeChange] at hchg2
            case Prim =>
              rw [hsub_eq] at hsub
              simp only [opt.ir.instr_subst_uses, lift, alloc.vec.Vec.deref_mut, bind_ok,
                BeamcProofs.Ssa.bind_eq_ok] at hsub
              (repeat' first
                | obtain ⟨_, _, hsub⟩ := hsub
                | (change Std.bind (opt.ir.r_all _ cursor.origins.subst.deref) _ = _ at hsub
                   rw [BeamcProofs.Ssa.bind_eq_ok] at hsub))
              cases Result.ok_injective hsub
        · simp at hl2
        · simp at hc2
    exact ⟨original, found, hdef, by simp [shape, atEnd]⟩
  · have past := pastPrefix shape
    have inside := (List.getElem?_eq_some_iff.mp atOffset).1
    rw [shape, List.length_append, List.length_map, List.length_singleton] at inside
    have atEnd : offset = constants.length := by omega
    have lastAt := atOffset
    rw [atEnd, shape, List.getElem?_append_right (by rw [List.length_map]), List.length_map, Nat.sub_self] at lastAt
    cases Option.some.inj lastAt
  · have past := pastPrefix shape
    have inside := (List.getElem?_eq_some_iff.mp atOffset).1
    rw [shape, List.length_append, List.length_map, List.length_singleton] at inside
    have atEnd : offset = constants.length := by omega
    have lastAt := atOffset
    rw [atEnd, shape, List.getElem?_append_right (by rw [List.length_map]), List.length_map, Nat.sub_self] at lastAt
    cases Option.some.inj lastAt
  · obtain ⟨left, right, sourceShape⟩ := arithmetic_source_of_substitution substituted
    obtain ⟨_, constants, rawLeft, rawRight, _, _, _, _, _, _, _, _, _, _, _, _, _, shape⟩ :=
      site.expanded_arithmetic entry rowAt (sourceShape ▸ found) finalOpcode fits
    have past := pastPrefix shape
    have inside := (List.getElem?_eq_some_iff.mp atOffset).1
    rw [shape, List.length_append, List.length_map, List.length_cons, List.length_cons, List.length_nil] at inside
    have atLast := atOffset
    rw [shape, List.getElem?_append_right (by simpa only [List.length_map] using past), List.length_map] at atLast
    have position : offset - constants.length = 0 ∨ offset - constants.length = 1 := by omega
    rcases position with first | second
    · rw [first] at atLast
      cases operation <;> cases atLast
    · rw [second] at atLast
      cases atLast
  · rw [hchunk] at atOffset
    cases offset with
    | zero =>
      cases Option.some.inj atOffset
      have hlen : run.original.val_types.val.length ≤ cursor.fn.val_types.val.length :=
        (entry.type_prefixes rowAt visited (List.getElem?_eq_some_iff.mp found).1.le).1.length_le
      have inside := (List.getElem?_eq_some_iff.mp found).1
      have capacity := block.instrs.slice.property
      let index : Usize := UScalar.ofNatCore column (by scalar_tac)
      have atIndex : index.val = column := UScalar.ofNatCore_val_eq ..
      have stepped := PeepholeRow.next (atIndex.symm ▸ visited) (atIndex.symm ▸ found) ran
      have through : index.val + 1 ≤ block.instrs.val.length := by rw [atIndex]; exact inside
      have hfitAfter : after.fn.val_types.val.length ≤ 2 ^ 32 :=
        (entry.type_prefixes rowAt stepped through).2.length_le.trans
          ((congrArg (fun f => f.val_types.val.length) (Gvn.production_substitution_frame run.applied).2.1).symm ▸ fits)
      have hrcGe := (hrcFresh hfitAfter).1
      omega
    | succ n => cases n with
      | zero => cases atOffset
      | succ _ => simp at atOffset

private theorem LinkedPeephole.OriginInstruction.float_const_scope
    {linked : LinkedPeephole run coordinates source target external}
    {use : Licm.SourcePoint run.original} {id : ssa.ValId} {prefixLength : Nat} {bits : U64}
    (recorded : linked.OriginInstruction use.row prefixLength id (.FloatConst bits))
    (visited : use.row ∈ run.cfg.rpo.val)
    (bound : id.val < run.original.val_types.val.length)
    (verified : ssa.verify.verify_code run.original = ok 0#u8)
    (codeFit : instructionCount run.original.blocks.val < 2 ^ 32)
    (fits : run.updated.val_types.val.length ≤ 2 ^ 32) :
    ReferenceValueInScope linked.original id (use.pc run.replacement.referenceBase) →
      ReferenceValueInScope linked.updated id
        (coordinates.layout run.original.mod_atom.val (use.pc run.replacement.referenceBase)) := by
  let base := run.replacement.referenceBase
  obtain ⟨originRow, oldBlock, column, offset, chunk, opcode, start, atRow, piece, atOffset,
    description, entry, site, _⟩ := recorded.source_site visited
  cases description
  obtain ⟨instruction, atInstruction, defines, terminal⟩ :=
    site.float_const_definition entry atRow atOffset bound fits
  intro originalScope
  obtain ⟨targetBlock, targetRow, _, _⟩ := run.function_frame.2.2.2 atRow
  obtain ⟨actual, inTarget, remap⟩ := coordinates.instruction_at atRow targetRow piece atOffset
  have writes : id ∈ verifierDestinations actual := by
    rw [verifier_destinations_substitution remap]
    exact List.mem_cons_self
  let oldWrite := blockPc run.original base originRow.val + (column + 1)
  let newIndex := coordinates.column originRow.val column + offset
  let newWrite := blockPc run.updated base originRow.val + (newIndex + 1)
  have sourceSite : ReferenceWriteSite run.original base id oldWrite :=
    ReferenceWriteSite.instruction atRow atInstruction defines
  have targetSite : ReferenceWriteSite run.updated base id newWrite :=
    ReferenceWriteSite.instruction targetRow inTarget writes
  obtain ⟨writer, sourceWriter, known⟩ := originalScope
  rw [sourceWriter.unique (verified_unique_destinations (BeamcProofs.Opt.Preserve.VerifiedFacts.of_verify verified) codeFit) sourceSite] at known
  have address : coordinates.layout run.original.mod_atom.val oldWrite = newWrite := by
    have relation := coordinates.next_address atRow piece
    change coordinates.layout run.original.mod_atom.val (blockPc run.original base originRow.val + column + 1) = _ at relation
    have starting := coordinates.address atRow (List.getElem?_eq_some_iff.mp atInstruction).1.le
    rw [starting, Nat.add_assoc, ← terminal] at relation
    simpa only [oldWrite, newWrite, newIndex, Nat.add_assoc] using relation
  have afterBase : base < newWrite :=
    instruction_continuation_after_base (List.getElem?_eq_some_iff.mp targetRow).1
  refine ⟨newWrite, targetSite, ?_⟩
  rw [← address]
  exact linked.dominates_image fits known (address.symm ▸ afterBase)

private theorem LinkedPeephole.OriginInstruction.float_const_value
    {linked : LinkedPeephole run coordinates source target external}
    {row : U32} {id : ssa.ValId} {prefixLength : Nat} {bits : U64}
    {state : State World} {process : Process World} {args : List FullVal}
    (recorded : linked.OriginInstruction row prefixLength id (.FloatConst bits))
    (isF64 : run.updated.val_types.val[id.val]? = some .F64)
    (verified : ssa.verify.verify_code run.updated = ok 0#u8)
    (codeFit : instructionCount run.updated.blocks.val < 2 ^ 32)
    (history : ReferenceRun linked.updated.cfg runtime target process args state.stack state)
    (available : ReferenceValueInScope linked.updated id state.frame.point.pc) :
    (operand linked.original.entry.params.val id).read state.frame.regs =
      some (.f64 (UInt64.ofNat bits.val)) := by
  obtain ⟨originRow, targetBlock, column, opcode, rewritten, compiled, description, remap,
    atRow, atInstruction, _, lowers, _, _⟩ := recorded
  cases description
  change ok (ssa.SsaInstr.ConstFloatBits id bits) = ok rewritten at remap
  cases Result.ok_injective remap
  rw [← linked.entryParams, ← linked.updatedLink] at lowers
  have shape : compiled = .prim ⟨.move, [.constant (.f64 (UInt64.ofNat bits.val))],
      [slot linked.updated.entry.params.val id], none⟩ := by
    simp only [CoreToFullSsa.instr] at lowers
    change (match run.updated.val_types.val[id.val]? with
      | some .Term => some (Block.prim ⟨.move, [.constant (.floatBits (UInt64.ofNat bits.val))], [slot linked.updated.entry.params.val id], none⟩)
      | some .F64 => some (Block.prim ⟨.move, [.constant (.f64 (UInt64.ofNat bits.val))], [slot linked.updated.entry.params.val id], none⟩)
      | _ => none) = some compiled at lowers
    rw [isF64] at lowers
    exact (Option.some.inj lowers).symm
  rw [shape] at lowers
  have actual := reference_constant_value verified codeFit atRow atInstruction
    (dst := id) List.mem_cons_self lowers history available
  simpa only [linked.entryParams] using actual

theorem PairedPeephole.float_const_operand
    {linked : LinkedPeephole run coordinates source target external}
    {before compared : State World} (paired : PairedPeephole linked runtime before compared)
    {row : U32} {column : Nat} {block : ssa.SsaBlock} {instruction : ssa.SsaInstr}
    {src used : ssa.ValId} {bits : U64} {start cursor : PeepholeRowState}
    (moduleAt : before.currentModule = run.original.mod_atom.val)
    (rowAt : run.original.blocks.val[row.val]? = some block)
    (instructionAt : block.instrs.val[column]? = some instruction)
    (pc : before.frame.point.pc = blockPc run.original run.replacement.referenceBase row.val + column)
    (entry : PeepholeRowEntry run row start)
    (visited : PeepholeRow input.literals.deref fi block.instrs 0#usize start column cursor)
    (sourceUse : src ∈ verifierInstructionUses instruction)
    (substituted : replacementId cursor.origins.subst.deref src = used)
    (bound : used.val < run.original.val_types.val.length)
    (isF64 : run.updated.val_types.val[used.val]? = some .F64)
    (read : opt.fold.origin cursor.origins.origins.deref used = ok (.FloatConst bits))
    (previous : ((coordinates.chunks row.val).take column).flatten = cursor.output.val)
    (verified : ssa.verify.verify_code run.original = ok 0#u8)
    (codeFit : instructionCount run.original.blocks.val < 2 ^ 32)
    (rowsFit : run.original.blocks.val.length < 2 ^ 32)
    (edgesFit : ∀ graph, ssa.verify.build_segments run.original = ok graph → graph.slist.val.length < 2 ^ 32)
    (targetVerified : ssa.verify.verify_code run.updated = ok 0#u8)
    (targetCodeFit : instructionCount run.updated.blocks.val < 2 ^ 32)
    (tableFit : run.scanned.val_types.val.length ≤ 2 ^ 32)
    (targetReached : ProgramReachable runtime target compared) :
    (operand linked.original.entry.params.val src).read before.frame.regs =
      some (.f64 (UInt64.ofNat bits.val)) := by
  have inRow := (List.getElem?_eq_some_iff.mp instructionAt).1.le
  have recorded := linked.origin_instruction rowAt entry visited previous.symm read (by simp)
  have entryTrace := entry
  obtain ⟨rank, _, _, _, _, _, atRank, _⟩ := entryTrace
  have seen := List.mem_of_getElem? atRank
  obtain ⟨_, fields, _⟩ := Gvn.production_substitution_frame run.applied
  have typesFit : run.updated.val_types.val.length ≤ 2 ^ 32 := by
    rw [congrArg ssa.SsaFunction.val_types fields]
    exact tableFit
  obtain ⟨same, _, available, _, _, targetHistory⟩ := paired.register_read_at_use moduleAt rowAt
    instructionAt pc entry visited sourceUse substituted verified codeFit rowsFit edgesFit typesFit
    tableFit targetReached bound (fun use same =>
      (show linked.OriginInstruction use.row cursor.output.val.length used (.FloatConst bits) from
        same.symm ▸ recorded).float_const_scope (same.symm ▸ seen) bound verified codeFit typesFit)
  exact same.trans (recorded.float_const_value isF64 targetVerified targetCodeFit targetHistory available)

theorem peephole_float_fail_elide_fact {lits : Slice ssa.LitNode} {fi : Usize}
    {f f' : ssa.SsaFunction} {facts facts' : opt.facts.Facts}
    {dsts args remapped : alloc.vec.Vec ssa.ValId}
    {conversion : FloatConversion} {fail : ssa.BlockId}
    {before after : opt.fold.PeepholeState} {prior output : alloc.vec.Vec ssa.SsaInstr}
    (unboxing : conversion.unboxes = true)
    (substituted : opt.ir.instr_subst_uses (.Prim dsts conversion.opcode args (some fail)) before.subst.deref =
      ok (.Prim dsts conversion.opcode remapped (some fail)))
    (ran : opt.fold.peephole_instr f facts fi lits (.Prim dsts conversion.opcode args (some fail)) before prior =
      ok (f', facts', after, output))
    (emitted : output.val = prior.val ++ [.Prim dsts conversion.opcode remapped none]) :
    ∃ dst src used fact,
      dsts.val = [dst] ∧ args.val = [src] ∧ remapped.val = [used] ∧
      opt.facts.Facts.val facts fi used = ok fact ∧
      (conversion = .unbox → fact = .Float) ∧
      (conversion = .fromTerm → (∃ lo hi, fact = .SmallInt lo hi) ∨ fact = .Float) := by
  obtain ⟨revisedArgs, remapEq, mapped⟩ := remap_primitive_args substituted
  have sameArgs : revisedArgs = remapped := (ssa.SsaInstr.Prim.inj remapEq).2.2.1.symm
  subst revisedArgs
  have opcode {actual : ssa.SsaInstr} {subst : alloc.vec.Vec ssa.ValId}
      {origins : alloc.vec.Vec opt.fold.Origin}
      (finished : (do
        let after ← alloc.vec.Vec.push prior actual
        ok (f, facts, (⟨subst, origins⟩ : opt.fold.PeepholeState), after)) = ok (f', facts', after, output)) :
      actual = .Prim dsts conversion.opcode remapped none := by
    rw [bind_eq_ok] at finished
    obtain ⟨next, pushed, shape⟩ := finished
    cases Result.ok_injective shape
    exact (List.cons.inj (List.append_cancel_left ((push_ok _ _ _ pushed).symm.trans emitted))).1
  cases conversion
  case box => cases unboxing
  case unbox =>
    simp only [FloatConversion.opcode] at substituted ran
    simp only [opt.fold.peephole_instr, substituted, bind_ok, bind_eq_ok] at ran
    obtain ⟨⟨fn, values, instruction, code, substitution, origins, keep⟩, selected, finish⟩ := ran
    obtain ⟨⟨nextOpcode, nextSubst, nextOrigins, retain⟩, branch, selected⟩ := selected
    cases Result.ok_injective selected
    split at branch
    swap
    · cases Result.ok_injective branch; cases opcode finish
    rename_i dstWidth
    split at branch
    swap
    · cases Result.ok_injective branch; cases opcode finish
    rename_i argWidth
    rw [bind_eq_ok] at branch; obtain ⟨dst, atDst, branch⟩ := branch
    rw [bind_eq_ok] at branch; obtain ⟨used, atUsed, branch⟩ := branch
    rw [bind_eq_ok] at branch; obtain ⟨origin, _, branch⟩ := branch
    have oneDst : dsts.val = [dst] := by
      obtain ⟨e, h⟩ := List.length_eq_one_iff.mp (congrArg UScalar.val dstWidth : dsts.val.length = 1)
      have h0 := vector_index.mp atDst
      rw [h] at h0; cases Option.some.inj h0; exact h
    have oneRem : remapped.val = [used] := by
      obtain ⟨e, h⟩ := List.length_eq_one_iff.mp (congrArg UScalar.val argWidth : remapped.val.length = 1)
      have h0 := vector_index.mp atUsed
      rw [h] at h0; cases Option.some.inj h0; exact h
    have oneArg : ∃ src, args.val = [src] := by
      have hlen : remapped.val.length = 1 := congrArg UScalar.val argWidth
      rw [mapped, List.length_map] at hlen
      exact List.length_eq_one_iff.mp hlen
    obtain ⟨src, hsrc⟩ := oneArg
    cases origin
    all_goals first
      | (rw [bind_eq_ok] at branch; obtain ⟨_, _, branch⟩ := branch
         first
         | (cases Result.ok_injective branch
            first
            | (cases Result.ok_injective finish; have w := congrArg List.length emitted; simp at w)
            | cases opcode finish)
         | (rw [bind_eq_ok] at branch; obtain ⟨⟨v2, v3, o3⟩, hstrip, branch⟩ := branch
            cases Result.ok_injective branch
            have hop := opcode finish
            have ho3 : o3 = none := (ssa.SsaInstr.Prim.inj hop).2.2.2
            rw [ho3] at hstrip
            simp only [core.option.Option.is_some, Option.isSome, ite_true] at hstrip
            rw [bind_eq_ok] at hstrip
            obtain ⟨tf, htf, hstrip⟩ := hstrip
            rw [bind_eq_ok] at hstrip
            obtain ⟨safe, hsafe, hstrip⟩ := hstrip
            split at hstrip
            · rename_i htrue
              subst htrue
              have htfEq : tf = .Float := by
                cases tf <;> simp [witness.ValFact.Insts.CoreCmpPartialEqValFact.eq,
                  witness.ValFact.read_discriminant] at hsafe
                rfl
              exact ⟨dst, src, used, tf, oneDst, hsrc, oneRem, htf, fun _ => htfEq, fun h => by cases h⟩
            · cases Result.ok_injective hstrip))
  case fromTerm =>
    simp only [FloatConversion.opcode] at substituted ran
    simp only [opt.fold.peephole_instr, substituted, bind_ok, bind_eq_ok] at ran
    obtain ⟨⟨fn, values, instruction, code, substitution, origins, keep⟩, selected, finish⟩ := ran
    obtain ⟨⟨nextOpcode, nextSubst, retain⟩, branch, selected⟩ := selected
    cases Result.ok_injective selected
    split at branch
    swap
    · cases Result.ok_injective branch; cases opcode finish
    rename_i dstWidth
    split at branch
    swap
    · cases Result.ok_injective branch; cases opcode finish
    rename_i argWidth
    rw [bind_eq_ok] at branch; obtain ⟨dst, atDst, branch⟩ := branch
    rw [bind_eq_ok] at branch; obtain ⟨used, atUsed, branch⟩ := branch
    rw [bind_eq_ok] at branch; obtain ⟨origin, _, branch⟩ := branch
    have oneDst : dsts.val = [dst] := by
      obtain ⟨e, h⟩ := List.length_eq_one_iff.mp (congrArg UScalar.val dstWidth : dsts.val.length = 1)
      have h0 := vector_index.mp atDst
      rw [h] at h0; cases Option.some.inj h0; exact h
    have oneRem : remapped.val = [used] := by
      obtain ⟨e, h⟩ := List.length_eq_one_iff.mp (congrArg UScalar.val argWidth : remapped.val.length = 1)
      have h0 := vector_index.mp atUsed
      rw [h] at h0; cases Option.some.inj h0; exact h
    have oneArg : ∃ src, args.val = [src] := by
      have hlen : remapped.val.length = 1 := congrArg UScalar.val argWidth
      rw [mapped, List.length_map] at hlen
      exact List.length_eq_one_iff.mp hlen
    obtain ⟨src, hsrc⟩ := oneArg
    cases origin
    all_goals first
      | (rw [bind_eq_ok] at branch; obtain ⟨_, _, branch⟩ := branch
         cases Result.ok_injective branch
         first
         | (cases Result.ok_injective finish; have w := congrArg List.length emitted; simp at w)
         | cases opcode finish)
      | (rw [bind_eq_ok] at branch; obtain ⟨⟨v2, v3, o3⟩, hstrip, branch⟩ := branch
         cases Result.ok_injective branch
         have hop := opcode finish
         have ho3 : o3 = none := (ssa.SsaInstr.Prim.inj hop).2.2.2
         rw [ho3] at hstrip
         simp only [core.option.Option.is_some, Option.isSome, ite_true] at hstrip
         rw [bind_eq_ok] at hstrip
         obtain ⟨tf, htf, hstrip⟩ := hstrip
         rw [bind_eq_ok] at hstrip
         obtain ⟨o4, ho4, hstrip⟩ := hstrip
         rw [bind_eq_ok] at hstrip
         obtain ⟨safe, hsafe, hstrip⟩ := hstrip
         split at hstrip
         · rename_i htrue
           subst htrue
           have htfCase : (∃ lo hi, tf = .SmallInt lo hi) ∨ tf = .Float := by
             cases tf <;> simp [opt.facts.int_range] at ho4
             all_goals
               subst ho4
               simp [Option.isSome,
                 witness.ValFact.Insts.CoreCmpPartialEqValFact.eq,
                 witness.ValFact.read_discriminant] at hsafe
             · exact .inl ⟨_, _, rfl⟩
             · exact .inr rfl
           exact ⟨dst, src, used, tf, oneDst, hsrc, oneRem, htf, (fun h => by cases h), fun _ => htfCase⟩
         · cases Result.ok_injective hstrip)

end BeamcProofs.Opt.FullPassSound.Fold
