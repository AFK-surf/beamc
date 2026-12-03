import BeamcProofs.Opt.FullPassSound.Fold.PeepholeCanonical
import BeamcProofs.Opt.FullPassSound.Fold.PeepholeIntegerRules
import BeamcProofs.Opt.FullPassSound.Fold.PeepholeValues

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa Extracted Gvn
open CoreToFullSsa (blockPc operand slot)

variable {input output : ssa.SsaProgram} {fi : Usize} {initial final : opt.facts.Facts}
  {run : PeepholeExecution input output fi initial final} {source target : Program}
  {external : Exports} {coordinates : PeepholeCoordinates run} {runtime : Runtime World}

theorem LinkedPeephole.visited_chunk (linked : LinkedPeephole run coordinates source target external)
    {state : State World} {process : Process World} {args : List FullVal}
    (history : ReferenceRun linked.original.cfg runtime source process args state.stack state)
    {row : U32} {column : Nat} {block : ssa.SsaBlock} {chunk : List ssa.SsaInstr}
    (fits : run.original.blocks.val.length < 2 ^ 32)
    (rowAt : run.original.blocks.val[row.val]? = some block) (columnAt : column ≤ block.instrs.val.length)
    (piece : (coordinates.chunks row.val)[column]? = some chunk)
    (pc : state.frame.point.pc = blockPc run.original run.replacement.referenceBase row.val + column) :
    ∃ start, PeepholeChunkAt input.literals.deref fi block.instrs 0#usize start column
      (((coordinates.chunks row.val).take column).flatten) chunk := by
  let point : Licm.SourcePoint run.original := ⟨row, block, rowAt, column, columnAt⟩
  have visit := linked.reached_row history fits (point := point) pc.symm
  obtain ⟨start, scanned⟩ := (coordinates.row rowAt).visited row rfl visit
  exact ⟨start, scanned piece⟩

/-- When the real scan removes a box, it did so using the recorded term
of an earlier unbox. Execute that source box in the stationary target frame. -/
theorem PairedPeephole.erase_integer_box
    {linked : LinkedPeephole run coordinates source target external}
    {before compared : State World} (paired : PairedPeephole linked runtime before compared)
    {process : Process World} {args : List FullVal}
    (history : ReferenceRun linked.original.cfg runtime source process args before.stack before)
    {row : U32} {column : Nat} {block : ssa.SsaBlock} {dst src : ssa.ValId}
    (fits : run.original.blocks.val.length < 2 ^ 32)
    (rowAt : run.original.blocks.val[row.val]? = some block)
    (instructionAt : block.instrs.val[column]? = some (.BoxI64 dst src))
    (piece : (coordinates.chunks row.val)[column]? = some [])
    (pc : before.frame.point.pc = blockPc run.original run.replacement.referenceBase row.val + column)
    (originValue : ∀ {scanned updated : PeepholeRowState} {used term : ssa.ValId},
      opt.fold.peephole_instr scanned.fn scanned.facts fi input.literals.deref (.BoxI64 dst src)
        scanned.origins scanned.output = ok (updated.fn, updated.facts, updated.origins, updated.output) →
      opt.ir.r src scanned.origins.subst.deref = ok used →
      opt.fold.origin scanned.origins.origins.deref used = ok (.Unboxed term) →
      opt.fold.subst_set scanned.origins.subst dst term = ok updated.origins.subst →
      replacementId run.resolved dst ≠ dst ∧
      ∃ raw : Int64, (operand linked.original.entry.params.val src).read before.frame.regs = some (.i64 raw) ∧
        compared.frame.regs (slot linked.original.entry.params.val (replacementId run.resolved dst)) =
          some (.int raw.toInt)) :
    ∃ after, step runtime source before = .next [] after ∧
      after.currentModule = before.currentModule ∧ after.frame.point.pc = before.frame.point.pc + 1 ∧
      PairedPeephole linked runtime after compared := by
  obtain ⟨_, scanned⟩ := linked.visited_chunk history fits rowAt
    (List.getElem?_eq_some_iff.mp instructionAt).1.le piece pc
  obtain ⟨old, cursor, updated, readAt, _, rewrite, prefixAt, suffixAt⟩ := scanned.origin
  have same : old = .BoxI64 dst src := Option.some.inj (readAt.symm.trans instructionAt)
  subst old
  obtain ⟨used, read, _, _, changed | retained⟩ := peephole_box_i64 rewrite
  · obtain ⟨term, origin, assigned, _, _⟩ := changed
    obtain ⟨removed, raw, operandRead, targetRead⟩ := originValue rewrite read origin assigned
    obtain ⟨actual, atCode, lowered⟩ := linked.original.instruction_at rowAt instructionAt
    let prim : PrimBlock := ⟨.boxI64, [operand linked.original.entry.params.val src],
      [slot linked.original.entry.params.val dst], none⟩
    have correct : actual = .prim prim := (Option.some.inj lowered).symm
    have moduleAt : before.currentModule = run.original.mod_atom.val := history.functionRun.inModule
    have loaded : (source.blocks before.currentModule)[before.frame.point.pc]? = some (.prim prim) := by
      rw [moduleAt, pc, atCode, correct]
    exact paired.erase_primitive fits moduleAt rowAt instructionAt rfl piece pc loaded
      (args := [.i64 raw]) (by simp [prim, operandRead]) rfl rfl removed targetRead
  · have extended := retained.2.2
    rw [prefixAt, suffixAt] at extended
    have lengths := congrArg List.length extended
    simp at lengths

/-- An erased unbox was selected by a real boxed origin and the production
integer check. With that origin's fixnum value, its original failure edge
is unreachable. -/
theorem PairedPeephole.erase_integer_unbox
    {linked : LinkedPeephole run coordinates source target external}
    {before compared : State World} (paired : PairedPeephole linked runtime before compared)
    {process : Process World} {args : List FullVal}
    (history : ReferenceRun linked.original.cfg runtime source process args before.stack before)
    {row : U32} {column : Nat} {block : ssa.SsaBlock} {dst src : ssa.ValId} {failure : ssa.BlockId}
    (fits : run.original.blocks.val.length < 2 ^ 32)
    (rowAt : run.original.blocks.val[row.val]? = some block)
    (instructionAt : block.instrs.val[column]? = some (.UnboxI64 dst src failure))
    (piece : (coordinates.chunks row.val)[column]? = some [])
    (pc : before.frame.point.pc = blockPc run.original run.replacement.referenceBase row.val + column)
    (originValue : ∀ {scanned updated : PeepholeRowState} {used raw : ssa.ValId},
      opt.fold.peephole_instr scanned.fn scanned.facts fi input.literals.deref (.UnboxI64 dst src failure)
        scanned.origins scanned.output = ok (updated.fn, updated.facts, updated.origins, updated.output) →
      opt.ir.r src scanned.origins.subst.deref = ok used →
      opt.fold.origin scanned.origins.origins.deref used = ok (.Boxed raw) →
      opt.fold.is_int scanned.facts fi raw = ok true →
      opt.fold.subst_set scanned.origins.subst dst raw = ok updated.origins.subst →
      replacementId run.resolved dst ≠ dst ∧
      ∃ value : Int64, (operand linked.original.entry.params.val src).read before.frame.regs = some (.int value.toInt) ∧
        fixMin ≤ value.toInt ∧ value.toInt ≤ fixMax ∧
        compared.frame.regs (slot linked.original.entry.params.val (replacementId run.resolved dst)) = some (.i64 value)) :
    ∃ after, step runtime source before = .next [] after ∧
      after.currentModule = before.currentModule ∧ after.frame.point.pc = before.frame.point.pc + 1 ∧
      PairedPeephole linked runtime after compared := by
  obtain ⟨_, scanned⟩ := linked.visited_chunk history fits rowAt
    (List.getElem?_eq_some_iff.mp instructionAt).1.le piece pc
  obtain ⟨old, cursor, updated, readAt, _, rewrite, prefixAt, suffixAt⟩ := scanned.origin
  have same : old = .UnboxI64 dst src failure := Option.some.inj (readAt.symm.trans instructionAt)
  subst old
  rcases updated with ⟨learned, function, nextState, nextCode⟩
  obtain ⟨used, read, _, _, selected⟩ := peephole_unbox_i64 rewrite
  cases selected with
  | «alias» origin tested assigned =>
    obtain ⟨removed, value, operandRead, lo, hi, targetRead⟩ := originValue rewrite read origin tested assigned
    obtain ⟨actual, atCode, lowered⟩ := linked.original.instruction_at rowAt instructionAt
    obtain ⟨exit, _, operation⟩ := Option.bind_eq_some_iff.mp lowered
    let prim : PrimBlock := ⟨.unboxI64, [operand linked.original.entry.params.val src],
      [slot linked.original.entry.params.val dst], exit⟩
    have correct : actual = .prim prim := (Option.some.inj operation).symm
    have moduleAt : before.currentModule = run.original.mod_atom.val := history.functionRun.inModule
    have loaded : (source.blocks before.currentModule)[before.frame.point.pc]? = some (.prim prim) := by
      rw [moduleAt, pc, atCode, correct]
    exact paired.erase_primitive fits moduleAt rowAt instructionAt rfl piece pc loaded
      (args := [.int value.toInt]) (by simp [prim, operandRead])
      (unbox_after_box runtime before.currentModule before.process value ⟨lo, hi⟩) rfl removed targetRead
  | literal origin emitted | preserve origin emitted =>
    rw [prefixAt, suffixAt] at emitted
    have lengths := congrArg List.length emitted
    simp at lengths

end BeamcProofs.Opt.FullPassSound.Fold
