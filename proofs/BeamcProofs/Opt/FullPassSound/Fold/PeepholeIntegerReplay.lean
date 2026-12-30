import BeamcProofs.Opt.FullPassSound.Fold.PeepholeOriginScope
import BeamcProofs.Opt.FullPassSound.Fold.PeepholeIntegerErasure

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa Extracted Gvn
open CoreToFullSsa (blockPc operand slot)

variable {input output : ssa.SsaProgram} {fi : Usize} {initial final : opt.facts.Facts}
  {run : PeepholeExecution input output fi initial final} {source target : Program}
  {external : Exports} {coordinates : PeepholeCoordinates run} {runtime : Runtime World}

/-- When the real scan removes a box, it did so using the recorded term
of an earlier unbox. Execute that source box in the stationary target frame. -/
theorem PairedPeephole.replay_erased_integer_box
    {linked : LinkedPeephole run coordinates source target external}
    {before compared : State World} (paired : PairedPeephole linked runtime before compared)
    {process : Process World} {args : List FullVal}
    (history : ReferenceRun linked.original.cfg runtime source process args before.stack before)
    {row : U32} {column : Nat} {block : ssa.SsaBlock} {dst src : ssa.ValId}
    (fits : run.original.blocks.val.length < 2 ^ 32)
    (verified : ssa.verify.verify_code run.original = ok 0#u8)
    (codeFit : instructionCount run.original.blocks.val < 2 ^ 32)
    (edgesFit : ∀ graph, ssa.verify.build_segments run.original = ok graph → graph.slist.val.length < 2 ^ 32)
    (targetVerified : ssa.verify.verify_code run.updated = ok 0#u8)
    (targetCodeFit : instructionCount run.updated.blocks.val < 2 ^ 32)
    (targetEdgesFit : ∀ graph, ssa.verify.build_segments run.updated = ok graph → graph.slist.val.length < 2 ^ 32)
    (tableFit : run.scanned.val_types.val.length ≤ 2 ^ 32)
    (within : run.rawSubstitution.val.length ≤ run.scanned.val_types.val.length)
    (fixed : ∀ (index : Nat) (representative : ssa.ValId), run.rawSubstitution.val[index]? = some representative →
      replacementId run.rawSubstitution.slice representative = representative)
    (rowAt : run.original.blocks.val[row.val]? = some block)
    (instructionAt : block.instrs.val[column]? = some (.BoxI64 dst src))
    (piece : (coordinates.chunks row.val)[column]? = some [])
    (pc : before.frame.point.pc = blockPc run.original run.replacement.referenceBase row.val + column)
    (targetReached : ProgramReachable runtime target compared) :
    ∃ after, step runtime source before = .next [] after ∧
      after.currentModule = before.currentModule ∧ after.frame.point.pc = before.frame.point.pc + 1 ∧
      PairedPeephole linked runtime after compared := by
  obtain ⟨_, entry, scanned⟩ := linked.visited_chunk history fits rowAt
    (List.getElem?_eq_some_iff.mp instructionAt).1.le piece pc
  obtain ⟨old, cursor, updated, readAt, visited, rewrite, prefixAt, suffixAt⟩ := scanned.origin
  have same : old = .BoxI64 dst src := Option.some.inj (readAt.symm.trans instructionAt)
  subst old
  obtain ⟨used, read, _, _, changed | retained⟩ := peephole_box_i64 rewrite
  · obtain ⟨term, origin, assigned, _, _⟩ := changed
    have recorded := linked.origin_instruction rowAt entry visited prefixAt origin (by simp)
    obtain ⟨sameRead, fixedTerm, different, _, distinct, available, _, _, targetHistory⟩ :=
      paired.erased_registers history rowAt instructionAt pc entry visited
        List.mem_cons_self (dst := dst) List.mem_cons_self (production_operand_replacement read).symm recorded (payload := term) rfl
        verified codeFit fits edgesFit targetVerified targetCodeFit targetEdgesFit tableFit targetReached
    obtain ⟨raw, rawRead, termRead⟩ :=
      recorded.unbox_values targetVerified targetCodeFit targetEdgesFit targetHistory available distinct
    have operandRead := sameRead.trans rawRead
    have targetRead : compared.frame.regs (slot linked.original.entry.params.val term) = some (.int raw.toInt) := by
      rw [fixedTerm] at termRead
      exact termRead
    have resolved := entry.resolved_assignment rowAt instructionAt visited rewrite List.mem_cons_self
      assigned different verified codeFit tableFit within fixed
    have removed : replacementId run.resolved dst ≠ dst := by rw [resolved]; exact Ne.symm different
    rw [← resolved] at targetRead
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

/-- The integer guard certifies that the actual raw representative of
an erased unbox is in range. -/
def IntegerUnboxOriginRange
    (linked : LinkedPeephole run coordinates source target external)
    (compared : State World) (row : U32) (block : ssa.SsaBlock) (column : Nat) (src : ssa.ValId)
    (selected : ssa.ValId → Prop := fun _ => True) : Prop :=
  ∀ {start scanned : PeepholeRowState} {used raw : ssa.ValId} {value : Int64},
  PeepholeRowEntry run row start →
  PeepholeRow input.literals.deref fi block.instrs 0#usize start column scanned →
  opt.ir.r src scanned.origins.subst.deref = ok used →
  linked.OriginInstruction row scanned.output.val.length used (.Boxed raw) →
  opt.fold.is_int scanned.facts fi raw = ok true →
  compared.frame.regs (slot linked.original.entry.params.val raw) = some (.i64 value) →
  ReferenceValueInScope linked.updated raw compared.frame.point.pc →
  selected raw →
  fixMin ≤ value.toInt ∧ value.toInt ≤ fixMax

/-- An erased unbox was selected by a real boxed origin and the production
integer check. With that origin's fixnum value, its original failure edge
is unreachable. -/
theorem PairedPeephole.replay_erased_integer_unbox
    {linked : LinkedPeephole run coordinates source target external}
    {before compared : State World} (paired : PairedPeephole linked runtime before compared)
    {process : Process World} {args : List FullVal}
    (history : ReferenceRun linked.original.cfg runtime source process args before.stack before)
    {row : U32} {column : Nat} {block : ssa.SsaBlock} {dst src : ssa.ValId} {failure : ssa.BlockId}
    (fits : run.original.blocks.val.length < 2 ^ 32)
    (verified : ssa.verify.verify_code run.original = ok 0#u8)
    (codeFit : instructionCount run.original.blocks.val < 2 ^ 32)
    (edgesFit : ∀ graph, ssa.verify.build_segments run.original = ok graph → graph.slist.val.length < 2 ^ 32)
    (targetVerified : ssa.verify.verify_code run.updated = ok 0#u8)
    (targetCodeFit : instructionCount run.updated.blocks.val < 2 ^ 32)
    (targetEdgesFit : ∀ graph, ssa.verify.build_segments run.updated = ok graph → graph.slist.val.length < 2 ^ 32)
    (tableFit : run.scanned.val_types.val.length ≤ 2 ^ 32)
    (within : run.rawSubstitution.val.length ≤ run.scanned.val_types.val.length)
    (fixed : ∀ (index : Nat) (representative : ssa.ValId), run.rawSubstitution.val[index]? = some representative →
      replacementId run.rawSubstitution.slice representative = representative)
    (rowAt : run.original.blocks.val[row.val]? = some block)
    (instructionAt : block.instrs.val[column]? = some (.UnboxI64 dst src failure))
    (piece : (coordinates.chunks row.val)[column]? = some [])
    (pc : before.frame.point.pc = blockPc run.original run.replacement.referenceBase row.val + column)
    (targetReached : ProgramReachable runtime target compared)
    (originRange : IntegerUnboxOriginRange linked compared row block column src) :
    ∃ after, step runtime source before = .next [] after ∧
      after.currentModule = before.currentModule ∧ after.frame.point.pc = before.frame.point.pc + 1 ∧
      PairedPeephole linked runtime after compared := by
  obtain ⟨_, entry, scanned⟩ := linked.visited_chunk history fits rowAt
    (List.getElem?_eq_some_iff.mp instructionAt).1.le piece pc
  obtain ⟨old, cursor, updated, readAt, visited, rewrite, prefixAt, suffixAt⟩ := scanned.origin
  have same : old = .UnboxI64 dst src failure := Option.some.inj (readAt.symm.trans instructionAt)
  subst old
  rcases updated with ⟨learned, function, nextState, nextCode⟩
  obtain ⟨used, read, _, _, selected⟩ := peephole_unbox_i64 rewrite
  cases selected with
  | @«alias» raw _ origin tested assigned =>
    have recorded := linked.origin_instruction rowAt entry visited prefixAt origin (by simp)
    obtain ⟨sameRead, fixedRaw, different, _, distinct, available, _, _, targetHistory⟩ :=
      paired.erased_registers history rowAt instructionAt pc entry visited
        List.mem_cons_self (dst := dst) List.mem_cons_self (production_operand_replacement read).symm recorded (payload := raw) rfl
        verified codeFit fits edgesFit targetVerified targetCodeFit targetEdgesFit tableFit targetReached
    obtain ⟨value, termRead, rawRead, rawScope⟩ :=
      recorded.box_values targetVerified targetCodeFit targetEdgesFit targetHistory available distinct
    have operandRead := sameRead.trans termRead
    have targetRead : compared.frame.regs (slot linked.original.entry.params.val raw) = some (.i64 value) := by
      rw [fixedRaw] at rawRead
      exact rawRead
    obtain ⟨lo, hi⟩ := originRange entry visited read recorded tested targetRead (fixedRaw ▸ rawScope) trivial
    have resolved := entry.resolved_assignment rowAt instructionAt visited rewrite List.mem_cons_self
      assigned different verified codeFit tableFit within fixed
    have removed : replacementId run.resolved dst ≠ dst := by rw [resolved]; exact Ne.symm different
    rw [← resolved] at targetRead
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
