import BeamcProofs.Opt.FullPassSound.Fold.PeepholeLiteralOrigin
import BeamcProofs.Opt.FullPassSound.Fold.PeepholeFloatReplay
import BeamcProofs.Opt.FullPassSound.Fold.PeepholeProjectionReplay
import BeamcProofs.Opt.FullPassSound.Fold.PeepholeUnboxFacts
import BeamcProofs.Opt.FullPassSound.Fold.PeepholeArithmeticRule
import BeamcProofs.Opt.FullPassSound.Fold.PeepholeSourceFacts
import BeamcProofs.Opt.FullPassSound.Fold.PeepholeRpo
import BeamcProofs.Opt.FullPassSound.Fold.PeepholeFloat
import BeamcProofs.Opt.FullPassSound.Fold.PeepholeProjections
import BeamcProofs.Opt.FullPassSound.Fold.PeepholeIntegerLiteral
import BeamcProofs.Opt.FullPassSound.Fold.PeepholeArithmeticPairing
import BeamcProofs.Opt.FullPassSound.Fold.PeepholeArithmeticExecution
import BeamcProofs.Opt.FullPassSound.Fold.PeepholeUnchanged
import BeamcProofs.Opt.FullPassSound.Fold.PeepholeDispatch
import BeamcProofs.Opt.FullPassSound.Fold.PeepholeAliasTyping
import BeamcProofs.Opt.FullPassSound.Fold.PeepholeSingleton
import BeamcProofs.Opt.FullPassSound.Fold.PeepholeFreshPrefix
import BeamcProofs.Opt.FullPassSound.Gvn.ProgramPassUnder
import BeamcProofs.Opt.FullPassSound.Licm.PrefixSimulation
import BeamcProofs.Opt.FullPassSound.Licm.LoweringInputs
import BeamcProofs.Opt.FullPassSound.Licm.ReferenceUnblocked

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa Extracted Gvn
open Licm (BeforePairedStep simulateWithTargetPrefixes)
open CoreToFullSsa (blockPc)

variable {input output : ssa.SsaProgram} {fi : Usize} {initial final : opt.facts.Facts}
  {run : PeepholeExecution input output fi initial final} {source target : Program} {external : Exports}
  {coordinates : PeepholeCoordinates run}

/-- The source is in an unchanged activation, or has reached a column
whose production chunk has a target step. -/
def PeepholeSourceAtChunk (_linked : LinkedPeephole run coordinates source target external)
    (runtime : Runtime World) (s : State World) (prefixLength : Nat) : Prop :=
  (∃ active : ReplacementActivation run.replacement source target runtime s,
    active.start ≠ ⟨run.original.mod_atom.val, run.replacement.referenceBase⟩ ∧ prefixLength = 0) ∨
  ∃ (row : U32) (block : ssa.SsaBlock) (column : Nat),
    s.currentModule = run.original.mod_atom.val ∧ run.original.blocks.val[row.val]? = some block ∧
    s.frame.point.pc = blockPc run.original run.replacement.referenceBase row.val + column ∧
    column ≤ block.instrs.val.length ∧
    ((column = block.instrs.val.length ∧ prefixLength = 0) ∨
      ∃ first rest, (coordinates.chunks row.val)[column]? = some (first :: rest) ∧ prefixLength = rest.length)

/-- The aligned step starts after the actual target prefix has run, with
the source fixed at the chunk's original instruction. -/
def PeepholeAlignedStep (linked : LinkedPeephole run coordinates source target external)
    (runtime : Runtime World) (t s : State World) : Prop :=
  ∃ prefixLength chunkStart, PairedPeephole linked runtime s chunkStart ∧
    ProgramReachable runtime target chunkStart ∧ PeepholeSourceAtChunk linked runtime s prefixLength ∧ Segment (step runtime target) chunkStart prefixLength [] t

private theorem PeepholeSourceAtChunk.prefix_bound {linked : LinkedPeephole run coordinates source target external}
    {runtime : Runtime World} {state : State World} {count : Nat}
    (boundary : PeepholeSourceAtChunk linked runtime state count) : count ≤ instructionCount run.updated.blocks.val := by
  rcases boundary with ⟨_, _, rfl⟩ | ⟨row, block, column, _, atRow, _, _, finished | emitted⟩
  · exact Nat.zero_le _
  · rw [finished.2]
    exact Nat.zero_le _
  · obtain ⟨first, rest, found, rfl⟩ := emitted
    obtain ⟨staged, updated, _, updatedAt, contents, rewrites⟩ := (coordinates.row atRow).code
    obtain ⟨earlier, later, layout⟩ := List.append_of_mem (List.mem_of_getElem? found)
    rw [layout, List.flatten_append, List.flatten_cons] at contents
    have width := congrArg List.length contents
    simp only [List.length_append, List.length_cons] at width
    have updatedWidth := rewrites.code.1
    have total := block_instruction_width (List.mem_of_getElem? updatedAt)
    omega

private def ReductionAt (run : PeepholeExecution input output fi initial final) (s : State World) : Prop :=
  ∃ (row : U32) (block : ssa.SsaBlock) (column : Nat) (cost : U32),
    s.currentModule = run.original.mod_atom.val ∧ run.original.blocks.val[row.val]? = some block ∧
    block.instrs.val[column]? = some (.RedsCheck cost) ∧
    s.frame.point.pc = blockPc run.original run.replacement.referenceBase row.val + column

private theorem PeepholeAlignedStep.replay_reduction {linked : LinkedPeephole run coordinates source target external}
    {runtime : Runtime World} {t s : State World} (aligned : PeepholeAlignedStep linked runtime t s)
    (rowsFit : run.original.blocks.val.length < 2 ^ 32) (atReduction : ReductionAt run s) :
    ∃ trace after next, step runtime source s = .next trace after ∧
      step runtime target t = .next trace next ∧ PairedPeephole linked runtime after next := by
  obtain ⟨row, block, column, cost, moduleAt, rowAt, instructionAt, pc⟩ := atReduction
  obtain ⟨count, chunkStart, paired, _, boundary, ranPrefix⟩ := aligned
  have noPrefix : count = 0 := by
    rcases boundary with ⟨_, _, equal⟩ | ⟨otherRow, otherBlock, otherColumn, _, otherAt, otherPc, inside, stepAt⟩
    · exact equal
    · let current : Licm.SourcePoint run.original :=
        ⟨row, block, rowAt, column, (List.getElem?_eq_some_iff.mp instructionAt).1.le⟩
      let other : Licm.SourcePoint run.original := ⟨otherRow, otherBlock, otherAt, otherColumn, inside⟩
      have equal : current = other := Licm.SourcePoint.pc_injective (pc.symm.trans otherPc)
      have sameRow : row = otherRow := congrArg Licm.SourcePoint.row equal
      have sameColumn : column = otherColumn := congrArg Licm.SourcePoint.column equal
      have sameBlock : block = otherBlock := congrArg Licm.SourcePoint.block equal
      subst_vars
      rcases stepAt with ⟨_, equal⟩ | ⟨first, rest, chunk, countAt⟩
      · exact equal
      · have singleton := (linked.retained_reductions_code rowAt instructionAt).1
        have same := Option.some.inj (chunk.symm.trans singleton)
        exact countAt.trans (by cases same; rfl)
  subst count
  cases ranPrefix
  exact paired.replay_reductions rowsFit moduleAt rowAt instructionAt pc

private def ReturnAt (run : PeepholeExecution input output fi initial final) (s : State World) : Prop :=
  ∃ (row : U32) (block : ssa.SsaBlock) (values : alloc.vec.Vec ssa.ValId),
    s.currentModule = run.original.mod_atom.val ∧ run.original.blocks.val[row.val]? = some block ∧
    block.term = .Return values ∧
    s.frame.point.pc = blockPc run.original run.replacement.referenceBase row.val + block.instrs.val.length

private theorem PeepholeSourceAtChunk.terminator_prefix {linked : LinkedPeephole run coordinates source target external}
    {runtime : Runtime World} {s : State World} {count : Nat} (boundary : PeepholeSourceAtChunk linked runtime s count)
    {row : U32} {block : ssa.SsaBlock} (rowAt : run.original.blocks.val[row.val]? = some block)
    (pc : s.frame.point.pc = blockPc run.original run.replacement.referenceBase row.val + block.instrs.val.length) :
    count = 0 := by
  rcases boundary with ⟨_, _, equal⟩ | ⟨otherRow, otherBlock, otherColumn, _, otherAt, otherPc, inside, stepAt⟩
  · exact equal
  · let current : Licm.SourcePoint run.original :=
      ⟨row, block, rowAt, block.instrs.val.length, Nat.le_refl _⟩
    let other : Licm.SourcePoint run.original := ⟨otherRow, otherBlock, otherAt, otherColumn, inside⟩
    have equal : current = other := Licm.SourcePoint.pc_injective (pc.symm.trans otherPc)
    have sameRow : row = otherRow := congrArg Licm.SourcePoint.row equal
    have sameColumn : block.instrs.val.length = otherColumn := congrArg Licm.SourcePoint.column equal
    subst otherRow otherColumn
    rcases stepAt with ⟨_, equal⟩ | ⟨first, rest, chunk, _⟩
    · exact equal
    · have width := (coordinates.row rowAt).sourceWidth
      have insideChunk := (List.getElem?_eq_some_iff.mp chunk).1
      rw [width] at insideChunk
      omega

private def SavingCallAt (linked : LinkedPeephole run coordinates source target external)
    (s : State World) : Prop :=
  ∃ (row : U32) (block : ssa.SsaBlock) (column : Nat) (instruction : ssa.SsaInstr) (call : Term) (mode : CallMode),
    s.currentModule = run.original.mod_atom.val ∧
    run.original.blocks.val[row.val]? = some block ∧ block.instrs.val[column]? = some instruction ∧
    s.frame.point.pc = blockPc run.original run.replacement.referenceBase row.val + column ∧
    CoreToFullSsa.instr run.original run.replacement.referenceBase linked.original.entry.params.val
      instruction linked.original.link = some (.control call) ∧ controlCallMode call = some mode

private def TailCallAt (linked : LinkedPeephole run coordinates source target external)
    (s : State World) : Prop :=
  ∃ (row : U32) (block : ssa.SsaBlock) (call : Term),
    s.currentModule = run.original.mod_atom.val ∧ run.original.blocks.val[row.val]? = some block ∧
    s.frame.point.pc = blockPc run.original run.replacement.referenceBase row.val + block.instrs.val.length ∧
    CoreToFullSsa.term run.original run.replacement.referenceBase linked.original.entry.params.val
      linked.original.resolve block.term linked.original.link = some call ∧ controlCallMode call = some .tail

private def BranchAt (linked : LinkedPeephole run coordinates source target external)
    (s : State World) : Prop :=
  ∃ (row : U32) (block : ssa.SsaBlock) (condition : Operand) (yes no : Edge),
    s.currentModule = run.original.mod_atom.val ∧ run.original.blocks.val[row.val]? = some block ∧
    s.frame.point.pc = blockPc run.original run.replacement.referenceBase row.val + block.instrs.val.length ∧
    CoreToFullSsa.term run.original run.replacement.referenceBase linked.original.entry.params.val
      linked.original.resolve block.term linked.original.link = some (.condBr condition yes no)

private def UnreachableAt (run : PeepholeExecution input output fi initial final) (s : State World) : Prop :=
  ∃ (row : U32) (block : ssa.SsaBlock),
    s.currentModule = run.original.mod_atom.val ∧ run.original.blocks.val[row.val]? = some block ∧
    block.term = .Unreachable ∧
    s.frame.point.pc = blockPc run.original run.replacement.referenceBase row.val + block.instrs.val.length

private def UnchangedActivationAt (run : PeepholeExecution input output fi initial final)
    (source target : Program) (runtime : Runtime World) (s : State World) : Prop :=
  ∃ active : ReplacementActivation run.replacement source target runtime s,
    active.start ≠ ⟨run.original.mod_atom.val, run.replacement.referenceBase⟩

private inductive PeepholeMatchedAt (linked : LinkedPeephole run coordinates source target external)
    (runtime : Runtime World) (s : State World) : Prop
  | returning : ReturnAt run s → PeepholeMatchedAt linked runtime s
  | saving : SavingCallAt linked s → PeepholeMatchedAt linked runtime s
  | tail : TailCallAt linked s → PeepholeMatchedAt linked runtime s
  | branch : BranchAt linked s → PeepholeMatchedAt linked runtime s
  | unreachable : UnreachableAt run s → PeepholeMatchedAt linked runtime s
  | unchanged : UnchangedActivationAt run source target runtime s → PeepholeMatchedAt linked runtime s

private def PeepholePrimitiveAt (linked : LinkedPeephole run coordinates source target external)
    (s : State World) : Prop :=
  ∃ (row : U32) (block : ssa.SsaBlock) (column : Nat) (instruction : ssa.SsaInstr) (primitive : PrimBlock),
    s.currentModule = run.original.mod_atom.val ∧
    run.original.blocks.val[row.val]? = some block ∧ block.instrs.val[column]? = some instruction ∧
    s.frame.point.pc = blockPc run.original run.replacement.referenceBase row.val + column ∧
    CoreToFullSsa.instr run.original run.replacement.referenceBase linked.original.entry.params.val
      instruction linked.original.link = some (.prim primitive)

private def RetainedPrimitiveAt (linked : LinkedPeephole run coordinates source target external)
    (s : State World) : Prop :=
  ∃ (row : U32) (block : ssa.SsaBlock) (column : Nat) (instruction staged : ssa.SsaInstr) (primitive : PrimBlock),
    s.currentModule = run.original.mod_atom.val ∧
    run.original.blocks.val[row.val]? = some block ∧ block.instrs.val[column]? = some instruction ∧
    s.frame.point.pc = blockPc run.original run.replacement.referenceBase row.val + column ∧
    CoreToFullSsa.instr run.original run.replacement.referenceBase linked.original.entry.params.val
      instruction linked.original.link = some (.prim primitive) ∧
    (coordinates.chunks row.val)[column]? = some [staged] ∧
    ∀ {start cursor after : PeepholeRowState},
      PeepholeRowEntry run row start →
      PeepholeRow input.literals.deref fi block.instrs 0#usize start column cursor →
      opt.fold.peephole_instr cursor.fn cursor.facts fi input.literals.deref instruction
        cursor.origins cursor.output = ok (after.fn, after.facts, after.origins, after.output) →
      after.output.val = cursor.output.val ++ [staged] →
      opt.ir.instr_subst_uses instruction cursor.origins.subst.deref = ok staged

/-- The singleton literal conversions supported by the reference bridge. -/
inductive PeepholeLiteralConversion : ssa.SsaInstr → ssa.SsaInstr → Prop
  | integer {dst src : ssa.ValId} {fail : ssa.BlockId} {number : I64} :
      PeepholeLiteralConversion (.UnboxI64 dst src fail) (.ConstSmall dst number)
  | float {dst src : ssa.ValId} {conversion : FloatConversion} {destinations arguments : alloc.vec.Vec ssa.ValId}
      {fail : Option ssa.BlockId} {bits : U64} :
      conversion.unboxes = true → destinations.val = [dst] → arguments.val = [src] →
      PeepholeLiteralConversion (.Prim destinations conversion.opcode arguments fail) (.ConstFloatBits dst bits)
  | floatFailElide {dst src used : ssa.ValId} {conversion : FloatConversion}
      {destinations arguments substArgs : alloc.vec.Vec ssa.ValId} {fail : ssa.BlockId} :
      conversion.unboxes = true → destinations.val = [dst] → arguments.val = [src] → substArgs.val = [used] →
      PeepholeLiteralConversion (.Prim destinations conversion.opcode arguments (some fail))
        (.Prim destinations conversion.opcode substArgs none)

/-- The original instruction and the actual emitted literal at a source PC. -/
private def LiteralPrimitiveAt (run : PeepholeExecution input output fi initial final)
    (coordinates : PeepholeCoordinates run) (s : State World) : Prop :=
  ∃ (row : U32) (block : ssa.SsaBlock) (column : Nat) (instruction literal : ssa.SsaInstr),
    s.currentModule = run.original.mod_atom.val ∧
    run.original.blocks.val[row.val]? = some block ∧ block.instrs.val[column]? = some instruction ∧
    s.frame.point.pc = blockPc run.original run.replacement.referenceBase row.val + column ∧
    (coordinates.chunks row.val)[column]? = some [literal] ∧ PeepholeLiteralConversion instruction literal

private theorem PeepholeSourceAtChunk.instruction_chunk
    {linked : LinkedPeephole run coordinates source target external} {runtime : Runtime World}
    {s : State World} {count : Nat} (boundary : PeepholeSourceAtChunk linked runtime s count)
    {row : U32} {block : ssa.SsaBlock} {column : Nat} {instruction : ssa.SsaInstr}
    (moduleAt : s.currentModule = run.original.mod_atom.val)
    (rowAt : run.original.blocks.val[row.val]? = some block)
    (instructionAt : block.instrs.val[column]? = some instruction)
    (pc : s.frame.point.pc = blockPc run.original run.replacement.referenceBase row.val + column) :
    ∃ first rest, (coordinates.chunks row.val)[column]? = some (first :: rest) ∧ count = rest.length := by
  have inside := (List.getElem?_eq_some_iff.mp instructionAt).1
  let here : Licm.SourcePoint run.original := ⟨row, block, rowAt, column, inside.le⟩
  rcases boundary with ⟨otherActive, away, _⟩ |
    ⟨otherRow, otherBlock, otherColumn, _, otherAt, otherPc, otherInside, finish | emitted⟩
  · exact (away (selected_at_coordinate otherActive moduleAt rowAt inside.le pc)).elim
  · let other : Licm.SourcePoint run.original := ⟨otherRow, otherBlock, otherAt, otherColumn, otherInside⟩
    have coincides : here.pc run.replacement.referenceBase = other.pc run.replacement.referenceBase := pc.symm.trans otherPc
    have same := Licm.SourcePoint.pc_injective coincides
    have sameBlock : block = otherBlock := congrArg Licm.SourcePoint.block same
    have sameColumn : column = otherColumn := congrArg Licm.SourcePoint.column same
    rw [sameBlock, sameColumn] at inside
    omega
  · let other : Licm.SourcePoint run.original := ⟨otherRow, otherBlock, otherAt, otherColumn, otherInside⟩
    have coincides : here.pc run.replacement.referenceBase = other.pc run.replacement.referenceBase := pc.symm.trans otherPc
    have same := Licm.SourcePoint.pc_injective coincides
    have sameRow : row = otherRow := congrArg Licm.SourcePoint.row same
    have sameColumn : column = otherColumn := congrArg Licm.SourcePoint.column same
    rwa [sameRow, sameColumn]

private theorem PeepholeSourceAtChunk.singleton_prefix
    {linked : LinkedPeephole run coordinates source target external} {runtime : Runtime World}
    {s : State World} {count : Nat} (boundary : PeepholeSourceAtChunk linked runtime s count)
    {row : U32} {block : ssa.SsaBlock} {column : Nat} {instruction emitted : ssa.SsaInstr}
    (rowAt : run.original.blocks.val[row.val]? = some block)
    (instructionAt : block.instrs.val[column]? = some instruction)
    (pc : s.frame.point.pc = blockPc run.original run.replacement.referenceBase row.val + column)
    (piece : (coordinates.chunks row.val)[column]? = some [emitted]) : count = 0 := by
  rcases boundary with ⟨_, _, noPrefix⟩ | ⟨otherRow, otherBlock, otherColumn, _, otherAt, otherPc, inside, ready⟩
  · exact noPrefix
  · let current : Licm.SourcePoint run.original :=
      ⟨row, block, rowAt, column, (List.getElem?_eq_some_iff.mp instructionAt).1.le⟩
    let other : Licm.SourcePoint run.original := ⟨otherRow, otherBlock, otherAt, otherColumn, inside⟩
    have equal : current = other := Licm.SourcePoint.pc_injective (pc.symm.trans otherPc)
    have rowEqual : row = otherRow := congrArg Licm.SourcePoint.row equal
    have columnEqual : column = otherColumn := congrArg Licm.SourcePoint.column equal
    subst otherRow otherColumn
    rcases ready with ⟨_, rfl⟩ | ⟨head, tail, chunk, countAt⟩
    · rfl
    · have same := List.cons.inj (Option.some.inj (chunk.symm.trans piece))
      exact countAt.trans (congrArg List.length same.2)

private theorem PeepholeAlignedStep.classify {linked : LinkedPeephole run coordinates source target external}
    {runtime : Runtime World} {t s : State World} (aligned : PeepholeAlignedStep linked runtime t s)
    (rowsFit : run.original.blocks.val.length < 2 ^ 32) :
    ReductionAt run s ∨ PeepholeMatchedAt linked runtime s ∨ PeepholePrimitiveAt linked s := by
  obtain ⟨_, _, ⟨active, _, _, _, _, _⟩, _, _, _⟩ := aligned
  by_cases selected : active.start = ⟨run.original.mod_atom.val, run.replacement.referenceBase⟩
  swap
  · exact .inr (.inl (.unchanged ⟨active, selected⟩))
  obtain ⟨_, _, actual, history, _, atInstruction⟩ := linked.selected_activation active selected
  have moduleAt : s.currentModule = run.original.mod_atom.val := history.functionRun.inModule
  have rowIndex {row : Nat} {block : ssa.SsaBlock}
      (found : run.original.blocks.val[row]? = some block) : ∃ id : U32, id.val = row :=
    ⟨UScalar.ofNatCore row ((List.getElem?_eq_some_iff.mp found).1.trans rowsFit), UScalar.ofNatCore_val_eq ..⟩
  cases atInstruction with
  | instruction row column block opcode _ found instructionAt pc lowered =>
    obtain ⟨rowId, rfl⟩ := rowIndex found
    cases actual with
    | ext _ => exact (CoreToFullSsa.instr_not_ext lowered).elim
    | prim primitive => exact .inr (.inr ⟨rowId, block, column, opcode, primitive, moduleAt, found, instructionAt, pc, lowered⟩)
    | control control =>
      have shape := Licm.lowered_instruction_shape lowered
      cases control <;> try contradiction
      case checkReductions cost =>
        obtain ⟨words, rfl⟩ := lowered_reduction_opcode lowered
        exact .inl ⟨rowId, block, column, words, moduleAt, found, instructionAt, pc⟩
      all_goals
        exact .inr (.inl (.saving ⟨rowId, block, column, opcode, _, _, moduleAt,
          found, instructionAt, pc, lowered, rfl⟩))
  | terminator row block control found pc lowered =>
    obtain ⟨rowId, rfl⟩ := rowIndex found
    have returns (isReturn : (∃ values, control = .retMany values) ∨ ∃ value, control = .ret value) :
        PeepholeMatchedAt linked runtime s := by
      rcases lowered_return_opcode lowered isReturn with ⟨values, returns⟩ | unreachable
      · exact .returning ⟨rowId, block, values, moduleAt, found, returns, pc⟩
      · exact .unreachable ⟨rowId, block, moduleAt, found, unreachable, pc⟩
    have tail {mode : CallMode} (modeAt : controlCallMode control = some mode) : PeepholeMatchedAt linked runtime s :=
      .tail ⟨rowId, block, control, moduleAt, found, pc, lowered,
        lowered_terminator_call_is_tail lowered modeAt⟩
    apply Or.inr
    apply Or.inl
    have shape := Licm.lowered_terminator_shape lowered
    cases control <;> try contradiction
    case condBr =>
      exact .branch ⟨rowId, block, _, _, _, moduleAt, found, pc, lowered⟩
    case ret => exact returns (.inr ⟨_, rfl⟩)
    case retMany => exact returns (.inl ⟨_, rfl⟩)
    all_goals exact tail rfl

private theorem PeepholeSourceAtChunk.saving_call_prefix {linked : LinkedPeephole run coordinates source target external}
    {runtime : Runtime World} {s : State World} {count : Nat} (boundary : PeepholeSourceAtChunk linked runtime s count)
    {row : U32} {block : ssa.SsaBlock} {column : Nat} {instruction : ssa.SsaInstr}
    (rowAt : run.original.blocks.val[row.val]? = some block)
    (pc : s.frame.point.pc = blockPc run.original run.replacement.referenceBase row.val + column)
    (atSource : block.instrs.val[column]? = some instruction) (saving : Licm.SavingCallOpcode instruction) :
    count = 0 := by
  rcases boundary with ⟨_, _, zero⟩ | ⟨otherRow, otherBlock, otherColumn, _, otherAt, otherPc, inside, segment⟩
  · exact zero
  · let current : Licm.SourcePoint run.original :=
        ⟨row, block, rowAt, column, (List.getElem?_eq_some_iff.mp atSource).1.le⟩
    let other : Licm.SourcePoint run.original := ⟨otherRow, otherBlock, otherAt, otherColumn, inside⟩
    have equal : current = other := Licm.SourcePoint.pc_injective (pc.symm.trans otherPc)
    have rowEq : row = otherRow := congrArg Licm.SourcePoint.row equal
    have colEq : column = otherColumn := congrArg Licm.SourcePoint.column equal
    subst otherRow otherColumn
    rcases segment with ⟨_, zero⟩ | ⟨first, rest, piece, rfl⟩
    · exact zero
    · have chunkStep := coordinates.next_address rowAt piece
      have callStep := coordinates.saving_call_address rowAt atSource saving
      rw [callStep] at chunkStep
      simp only [List.length_cons] at chunkStep
      omega

private theorem LiteralOrigins.encodable {row : U32} {block : ssa.SsaBlock} {column : Nat}
    {start cursor : PeepholeRowState} {constants : List (ssa.ValId × I64)}
    (literals : LiteralOrigins cursor.origins.origins constants)
    (checked : IntegerLiteralWf run.original)
    (entry : PeepholeRowEntry run row start) (rowAt : run.original.blocks.val[row.val]? = some block)
    (visited : PeepholeRow input.literals.deref fi block.instrs 0#usize start column cursor) :
    ∀ item ∈ constants, ∃ word, abi.encode_small item.2 = ok (some word) := by
  intro item member
  obtain ⟨id, origin⟩ := literals item member
  obtain ⟨_, _, _, atRow, atInstruction, _⟩ := entry.small_origin_source rowAt visited origin
  exact checked.encoding atRow atInstruction

/-- The actual target prefix is a sequence of constants ending before
the chunk's last instruction. Each load runs without a machine input. -/
def ConstantPrefixAt (run : PeepholeExecution input output fi initial final) (coordinates : PeepholeCoordinates run)
    (s : State World) (count : Nat) : Prop :=
  ∃ (row : U32) (block : ssa.SsaBlock) (column : Nat) (constants : List (ssa.ValId × I64))
      (last : ssa.SsaInstr),
    s.currentModule = run.original.mod_atom.val ∧ run.original.blocks.val[row.val]? = some block ∧
    s.frame.point.pc = blockPc run.original run.replacement.referenceBase row.val + column ∧
    (coordinates.chunks row.val)[column]? =
      some (constants.map (fun (id, n) => ssa.SsaInstr.ConstSmall id n) ++ [last]) ∧
    count = constants.length ∧
    (∀ item ∈ constants, run.updated.val_types.val[item.1.val]? = some .I64) ∧
    (IntegerLiteralWf run.original → ∀ item ∈ constants, ∃ word, abi.encode_small item.2 = ok (some word))

private theorem ConstantPrefixAt.execute {linked : LinkedPeephole run coordinates source target external}
    {runtime : Runtime World} {s t : State World} {count : Nat}
    (code : ConstantPrefixAt run coordinates s count)
    (paired : PairedPeephole linked runtime s t) :
    ∃ next, Segment (step runtime target) t count [] next ∧ next.stack = t.stack ∧
      (run.updated.blocks.val.length < 2 ^ 32 → IntegerLiteralWf run.original →
        PeepholeFreshAt linked t → PeepholeFreshAt linked next) := by
  obtain ⟨row, block, column, constants, last, moduleAt, rowAt, pc, chunk, rfl, typed, encodable⟩ := code
  obtain ⟨_, _, _, _, same, _⟩ := paired
  have columnAt : column ≤ block.instrs.val.length := by
    have fits := (List.getElem?_eq_some_iff.mp chunk).1
    rw [(coordinates.row rowAt).sourceWidth] at fits
    exact fits.le
  have targetMod : t.currentModule = run.updated.mod_atom.val :=
    same.moduleAtom.trans (moduleAt.trans (congrArg UScalar.val linked.linked.moduleAtom).symm)
  have targetPc : t.frame.point.pc =
      blockPc run.updated run.replacement.referenceBase row.val + coordinates.column row.val column + 0 := by
    have moved := congrArg Point.pc same.point
    change t.frame.point.pc = coordinates.layout s.currentModule s.frame.point.pc at moved
    rw [moved, moduleAt, pc, coordinates.address rowAt columnAt, Nat.add_zero]
  have emits {index : Nat} {item : ssa.ValId × I64} (atConstant : constants[index]? = some item) :
      (constants.map (fun (id, n) => ssa.SsaInstr.ConstSmall id n) ++ [last])[0 + index]? =
        some (.ConstSmall item.1 item.2) := by
    rw [Nat.zero_add, List.getElem?_append_left (by
      rw [List.length_map]
      exact (List.getElem?_eq_some_iff.mp atConstant).1), List.getElem?_map, atConstant]
    rfl
  obtain ⟨next, executes, frame, regs⟩ := linked.integer_prefix_steps rowAt chunk constants
    (@emits) typed runtime t targetMod targetPc
  have stack := congrArg (fun state : State World => state.stack) frame
  refine ⟨next, executes, stack, ?_⟩
  intro rowsFit checked known
  have endPc : next.frame.point.pc =
      blockPc run.updated run.replacement.referenceBase row.val + coordinates.column row.val column + (0 + constants.length) := by
    have moves := congrArg (fun state : State World => state.frame.point.pc) frame
    change next.frame.point.pc = t.frame.point.pc + constants.length at moves
    rw [moves, targetPc, Nat.add_assoc]
  change ScopedFreshIntegerRegisters linked.updated _ _ t.frame.point.pc t.frame.regs at known
  rw [targetPc] at known
  intro id value fresh declared available read
  rw [endPc] at available
  rw [regs] at read
  exact linked.scoped_integer_prefix rowsFit rowAt chunk constants (@emits) typed (encodable checked)
    known fresh declared available read

/-- `CoreToFullSsa.prim` does not lower `FloatArith`, so any `FloatArith.Div`
chunk is unreachable on lowered functions. -/
private theorem float_div_not_lowered {f : ssa.SsaFunction} {base : Nat}
    {entry : List ssa.ValId} {link : CoreToFullSsa.Link}
    {instruction : ssa.SsaInstr} {aliases : Slice ssa.ValId}
    {dsts args : alloc.vec.Vec ssa.ValId} {exit : Option ssa.BlockId} {compiled : Block}
    (hsub : opt.ir.instr_subst_uses instruction aliases = ok (.Prim dsts (.FloatArith .Div) args exit))
    (hlow : CoreToFullSsa.instr f base entry instruction link = some compiled) : False := by
  cases instruction
  case' RecvWait timeout _ => cases timeout
  case Prim d op a ex =>
    obtain ⟨na, heq, _⟩ := remap_primitive_args hsub
    rcases ssa.SsaInstr.Prim.inj heq with ⟨rfl, rfl, rfl, rfl⟩
    change (none : Option Block) = some compiled at hlow
    cases hlow
  all_goals
    simp only [opt.ir.instr_subst_uses, lift, alloc.vec.Vec.deref_mut, bind_ok,
      BeamcProofs.Ssa.bind_eq_ok] at hsub
    repeat' first
      | obtain ⟨_, _, hsub⟩ := hsub
      | change Std.bind (opt.ir.r_all _ aliases) _ = _ at hsub
        rw [BeamcProofs.Ssa.bind_eq_ok] at hsub
    cases Result.ok_injective hsub

private theorem exponent_ofNat_lt_aux (P Q : Nat) (hP : 0 < P) (hQ : 2047 ≤ Q)
    (s e f : Nat) (hs : s = 0 ∨ s = Q * P) (he : e < 2047) (hf : f < P) :
    (((s + e * P + f) % (Q * P + Q * P)) / P) % Q < 2047 := by
  have heQ : e < Q := Nat.lt_of_lt_of_le he hQ
  have hmul : e * P + f < Q * P := by
    have hle : e + 1 ≤ Q := heQ
    have hmul1 : (e + 1) * P ≤ Q * P := Nat.mul_le_mul_right P hle
    rw [Nat.add_mul, Nat.one_mul] at hmul1
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hf (e * P)) hmul1
  have h1 : s + e * P + f < Q * P + Q * P := by
    rcases hs with rfl | rfl
    · rw [Nat.zero_add]
      exact Nat.lt_of_lt_of_le hmul (Nat.le_add_right _ _)
    · rw [Nat.add_assoc]
      exact Nat.add_lt_add_left hmul (Q * P)
  rw [Nat.mod_eq_of_lt h1]
  rcases hs with rfl | rfl
  · rw [Nat.zero_add, Nat.mul_comm e P, Nat.mul_add_div hP, Nat.div_eq_of_lt hf, Nat.add_zero,
      Nat.mod_eq_of_lt heQ]
    exact he
  · rw [← Nat.add_mul, Nat.mul_comm (Q + e) P, Nat.mul_add_div hP, Nat.div_eq_of_lt hf, Nat.add_zero,
      Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt heQ]
    exact he

private theorem exponent_ofNat_lt (s e f : Nat) (hs : s = 0 ∨ s = 2 ^ 63) (he : e < 2047) (hf : f < 2 ^ 52) :
    Sim.F64.exponent (BitVec.ofNat 64 (s + e * 2 ^ 52 + f)) < 2047 := by
  unfold Sim.F64.exponent
  rw [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  have h63 : 2 ^ 63 = 2 ^ 11 * 2 ^ 52 := by rw [← Nat.pow_add]
  have h64 : 2 ^ 64 = 2 ^ 11 * 2 ^ 52 + 2 ^ 11 * 2 ^ 52 := by
    rw [← h63, Nat.pow_succ, Nat.mul_two]
  rw [h64]
  rw [h63] at hs
  exact exponent_ofNat_lt_aux (2 ^ 52) (2 ^ 11) (Nat.pow_pos Nat.zero_lt_two) (by decide) s e f hs he hf

private theorem integerFloatBits_isSome_of_i64 {lo hi : I64} {value : Int}
    (hlo : lo.val ≤ value) (hhi : value ≤ hi.val) :
    ∃ bits, Spec.integerFloatBits value = some bits := by
  unfold Spec.integerFloatBits
  split
  · exact ⟨_, rfl⟩
  · have hloB : -(2 ^ 63 : Int) ≤ lo.val := lo.hBounds.1
    have hhiB : hi.val < 2 ^ 63 := hi.hBounds.2
    have hnat : value.natAbs ≤ 2 ^ 63 := by omega
    have hlt : Sim.F64.exponent (Sim.F64.rounded (Rat.ofInt value) false) < 2047 := by
      change Sim.F64.exponent (
        let q := Rat.ofInt value
        let sign := if q.num < 0 ∨ (q.num = 0 ∧ false) then 2 ^ 63 else 0
        if q.num = 0 then BitVec.ofNat 64 sign
        else
          let e := Sim.F64.floorExp q.num.natAbs q.den
          let (n, d) := Sim.F64.units q.num.natAbs q.den (max (-1074) (e - 52))
          let m := Sim.F64.roundQuot n d
          if m < 2 ^ 52 then BitVec.ofNat 64 (sign + m)
          else
            let e' := max (-1022) e + if m = 2 ^ 53 then 1 else 0
            if 1024 ≤ e' then BitVec.ofNat 64 (sign + 2047 * 2 ^ 52)
            else BitVec.ofNat 64 (sign + (e' + 1023).toNat * 2 ^ 52 + m % 2 ^ 52)) < 2047
      dsimp only [Rat.ofInt]
      have hsign : (if value < 0 ∨ (value = 0 ∧ false) then 2 ^ 63 else 0) = 0 ∨
          (if value < 0 ∨ (value = 0 ∧ false) then 2 ^ 63 else 0) = 2 ^ 63 := by split <;> simp
      split
      · simpa only [Nat.zero_mul, Nat.add_zero] using exponent_ofNat_lt _ 0 0 hsign (by decide) (by decide)
      · rename_i hne
        have hlog : value.natAbs.log2 ≤ 63 := by
          have hlt64 : value.natAbs < 2 ^ 64 := by omega
          have hnz : value.natAbs ≠ 0 := by omega
          have := (Nat.log2_lt hnz).mpr hlt64
          omega
        have he : Sim.F64.floorExp value.natAbs 1 ≤ 63 := by
          unfold Sim.F64.floorExp
          dsimp only
          have h1 : Nat.log2 1 = 0 := by decide
          rw [h1]
          split <;> omega
        split
        · rename_i hm
          simpa only [Nat.zero_mul, Nat.add_zero] using exponent_ofNat_lt _ 0 _ hsign (by decide) hm
        · have he' : max (-1022) (Sim.F64.floorExp value.natAbs 1) +
              (if Sim.F64.roundQuot (Sim.F64.units value.natAbs 1 (max (-1074) (Sim.F64.floorExp value.natAbs 1 - 52))).1
                (Sim.F64.units value.natAbs 1 (max (-1074) (Sim.F64.floorExp value.natAbs 1 - 52))).2 = 2 ^ 53 then 1 else 0) < 1024 := by
            split <;> omega
          rw [ite_eq_right (by omega)]
          exact exponent_ofNat_lt _ _ _ hsign (by omega) (Nat.mod_lt _ (Nat.pow_pos (by omega)))
    rw [ite_eq_left hlt]
    exact ⟨_, rfl⟩

/-- The scan evidence for an expanded arithmetic prefix. The produced
bounds are the exact intervals read at the original instruction. -/
structure ArithmeticPrefixCode (run : PeepholeExecution input output fi initial final)
    (coordinates : PeepholeCoordinates run) (s : State World) (count : Nat) where
  row : U32
  block : ssa.SsaBlock
  column : Nat
  constants : List (ssa.ValId × I64)
  op : I64Op
  dst : ssa.ValId
  sourceLeft : ssa.ValId
  sourceRight : ssa.ValId
  temporary : ssa.ValId
  lhs : ssa.ValId
  rhs : ssa.ValId
  al : I64
  ah : I64
  bl : I64
  bh : I64
  low : I64
  high : I64
  start : PeepholeRowState
  cursor : PeepholeRowState
  moduleAt : s.currentModule = run.original.mod_atom.val
  rowAt : run.original.blocks.val[row.val]? = some block
  pc : s.frame.point.pc = blockPc run.original run.replacement.referenceBase row.val + column
  piece : (coordinates.chunks row.val)[column]? =
    some (constants.map (fun (id, n) => ssa.SsaInstr.ConstSmall id n) ++
      [arithmeticInstruction op temporary lhs rhs, .BoxI64 dst temporary])
  countAt : count = constants.length + 1
  sourceAt : block.instrs.val[column]? = some (arithmeticInstruction op dst sourceLeft sourceRight)
  entry : PeepholeRowEntry run row start
  reached : PeepholeRow input.literals.deref fi block.instrs 0#usize start column cursor
  leftFact : opt.facts.Facts.val cursor.facts fi (replacementId cursor.origins.subst.deref sourceLeft) =
    ok (.SmallInt al ah)
  rightFact : opt.facts.Facts.val cursor.facts fi (replacementId cursor.origins.subst.deref sourceRight) =
    ok (.SmallInt bl bh)
  rawType : run.updated.val_types.val[temporary.val]? = some .I64
  fresh : cursor.fn.val_types.val.length ≤ temporary.val
  constantsFresh : ∀ item ∈ constants, cursor.fn.val_types.val.length ≤ item.1.val
  constantsDistinct : (constants.map Prod.fst).Nodup
  constantsTyped : ∀ item ∈ constants, run.updated.val_types.val[item.1.val]? = some .I64
  leftOrigin : PeepholeOperandOrigin cursor.origins.origins (replacementId cursor.origins.subst.deref sourceLeft) lhs constants
  rightOrigin : PeepholeOperandOrigin cursor.origins.origins (replacementId cursor.origins.subst.deref sourceRight) rhs constants
  boxedType : cursor.fn.val_types.val[dst.val]? = some .Term
  interval : opt.facts.arith_interval (i64ArithmeticCode op) (al, ah) (bl, bh) = ok (some (low, high))
  literals : LiteralOrigins cursor.origins.origins constants
  resultFact : PeepholeFactRowMatches run.original initial fi →
    ∀ {lo hi}, opt.facts.Facts.val final fi temporary = ok (.SmallInt lo hi) →
      opt.facts.arith_proven_small (i64ArithmeticCode op) (.SmallInt al ah) (.SmallInt bl bh) =
        ok (some (.SmallInt lo hi))

private def ArithmeticPrimitiveAt (run : PeepholeExecution input output fi initial final)
    (coordinates : PeepholeCoordinates run) (s : State World) : Prop :=
  ∃ count, Nonempty (ArithmeticPrefixCode run coordinates s count)

/-- The two boxed reads and the corresponding raw reads at the terminal
arithmetic operation, within the intervals selected by the scan. -/
private def ArithmeticPrefixReads (linked : LinkedPeephole run coordinates source target external)
    (runtime : Runtime World) (t : State World) {s : State World} {count : Nat}
    (code : ArithmeticPrefixCode run coordinates s count) : Prop :=
  ∃ left right : Int64,
    (code.al.val ≤ left.toInt ∧ left.toInt ≤ code.ah.val) ∧
    (code.bl.val ≤ right.toInt ∧ right.toInt ≤ code.bh.val) ∧
    (CoreToFullSsa.operand linked.original.entry.params.val code.sourceLeft).read s.frame.regs =
      some (.int left.toInt) ∧
    (CoreToFullSsa.operand linked.original.entry.params.val code.sourceRight).read s.frame.regs =
      some (.int right.toInt) ∧
    ∀ atRaw, Segment (step runtime target) t code.constants.length [] atRaw →
      (CoreToFullSsa.operand linked.original.entry.params.val (replacementId run.resolved code.lhs)).read
        atRaw.frame.regs = some (.i64 left) ∧
      (CoreToFullSsa.operand linked.original.entry.params.val (replacementId run.resolved code.rhs)).read
        atRaw.frame.regs = some (.i64 right)

private theorem arithmetic_code_at
    {s : State World} {count : Nat} {row : U32} {block : ssa.SsaBlock}
    {column : Nat} {first : ssa.SsaInstr} {rest : List ssa.SsaInstr} {start : PeepholeRowState}
    {instruction : ssa.SsaInstr} {aliases : Slice ssa.ValId}
    {op : I64Op} {dst lhs rhs temporary : ssa.ValId}
    (moduleAt : s.currentModule = run.original.mod_atom.val)
    (rowAt : run.original.blocks.val[row.val]? = some block)
    (pc : s.frame.point.pc = blockPc run.original run.replacement.referenceBase row.val + column)
    (piece : (coordinates.chunks row.val)[column]? = some (first :: rest)) (countAt : count = rest.length)
    (entry : PeepholeRowEntry run row start)
    (site : PeepholeChunkAt input.literals.deref fi block.instrs 0#usize start column
      ((coordinates.chunks row.val).take column).flatten (first :: rest))
    (found : block.instrs.val[column]? = some instruction)
    (remapped : opt.ir.instr_subst_uses instruction aliases = ok (arithmeticInstruction op dst lhs rhs))
    (last : (first :: rest).getLast? = some (.BoxI64 dst temporary))
    (typesFit : run.scanned.val_types.val.length ≤ 2 ^ 32) :
    Nonempty (ArithmeticPrefixCode run coordinates s count) := by
  obtain ⟨sourceLeft, sourceRight, rfl⟩ := arithmetic_source_of_substitution remapped
  obtain ⟨_, sameTypes, _⟩ := Gvn.production_substitution_frame run.applied
  have width : run.updated.val_types.val.length ≤ 2 ^ 32 := by
    rw [congrArg ssa.SsaFunction.val_types sameTypes]
    exact typesFit
  obtain ⟨cursor, constants, lhs, rhs, al, ah, bl, bh, low, high, reached, leftFact, rightFact, interval,
    rawType, fresh, constantsFresh, _, boxedType, _, distinct, constantTypes, leftOrigin, rightOrigin, literals, resultFact, code⟩ :=
    site.expanded_arithmetic_details entry rowAt found last width
  have width := congrArg List.length code
  simp only [List.length_cons, List.length_append, List.length_map, List.length_nil, Nat.zero_add] at width
  exact ⟨⟨row, block, column, constants, op, dst, sourceLeft, sourceRight, temporary, lhs, rhs,
    al, ah, bl, bh, low, high, start, cursor, moduleAt, rowAt, pc, piece.trans (congrArg some code),
    by omega, found, entry, reached, leftFact, rightFact, rawType, fresh, constantsFresh,
    distinct, constantTypes, leftOrigin, rightOrigin, boxedType, interval, literals, resultFact⟩⟩

private theorem PeepholeSourceAtChunk.classify_positive
    {linked : LinkedPeephole run coordinates source target external}
    {runtime : Runtime World} {s t : State World} {count : Nat}
    (boundary : PeepholeSourceAtChunk linked runtime s count)
    (paired : PairedPeephole linked runtime s t)
    (positive : 0 < count)
    (rowsFit : run.original.blocks.val.length < 2 ^ 32)
    (typesFit : run.scanned.val_types.val.length ≤ 2 ^ 32) :
    ConstantPrefixAt run coordinates s count ∨
      Nonempty (ArithmeticPrefixCode run coordinates s count) := by
  rcases boundary with ⟨_, _, zero⟩ | ⟨row, block, column, moduleAt, rowAt, pc, inside, endAt | emitted⟩
  · omega
  · omega
  obtain ⟨first, rest, piece, countAt⟩ := emitted
  obtain ⟨_, _, history⟩ := paired.history_at moduleAt rowAt inside pc
  obtain ⟨start, entry, site⟩ := linked.visited_chunk history rowsFit rowAt inside piece pc
  obtain ⟨instruction, before, after, found, visited, ran, preceding, appended⟩ := site.origin
  have written := appended.trans (congrArg (fun code => code ++ _) preceding.symm)
  rcases peephole_chunk_change ran written (List.cons_ne_nil _ _) with
    ⟨constants, last, code, fresh, literals, _⟩ | ⟨op, dst, _, _, temporary, remapped, last⟩ |
    ⟨_, hsub0, dsts, args, _, _, _, _, exit, _, _, rfl, _⟩
  · left
    refine ⟨row, block, column, constants, last, moduleAt, rowAt, pc, piece.trans (congrArg some code),
      ?_, ?_, fun checked => literals.encodable checked entry rowAt visited⟩
    · have width := congrArg List.length code
      simp only [List.length_cons, List.length_append, List.length_map, List.length_nil, Nat.zero_add] at width
      omega
    · intro item present
      have inside := (List.getElem?_eq_some_iff.mp found).1
      let index : Usize := UScalar.ofNatCore column (by
        have capacity := block.instrs.slice.property
        scalar_tac)
      have atIndex : index.val = column := UScalar.ofNatCore_val_eq ..
      have stepped := PeepholeRow.next (atIndex.symm ▸ visited) (atIndex.symm ▸ found) ran
      have through : index.val + 1 ≤ block.instrs.val.length := by rw [atIndex]; exact inside
      have appendTypes := (entry.type_prefixes rowAt stepped through).2
      obtain ⟨_, sameTypes, _⟩ := Gvn.production_substitution_frame run.applied
      have limit := appendTypes.length_le.trans
        (show run.updated.val_types.val.length ≤ 2 ^ 32 by
          rw [congrArg ssa.SsaFunction.val_types sameTypes]
          exact typesFit)
      have typed := (fresh limit item present).2
      have atItem := (List.getElem?_eq_some_iff.mp typed).1
      rw [List.getElem?_eq_getElem atItem] at typed
      exact (List.prefix_iff_getElem?.mp appendTypes _ atItem).trans typed
  · exact .inr (arithmetic_code_at moduleAt rowAt pc piece countAt entry site found remapped last typesFit)
  · obtain ⟨_, _, hlow⟩ := linked.original.instruction_at rowAt found
    exact (float_div_not_lowered hsub0 hlow).elim

private def ArithmeticPrefixCode.writes
    (linked : LinkedPeephole run coordinates source target external)
    {s : State World} {count : Nat} (code : ArithmeticPrefixCode run coordinates s count) : List Nat :=
  code.constants.map (fun (id, _) => CoreToFullSsa.slot linked.original.entry.params.val id) ++
    [CoreToFullSsa.slot linked.original.entry.params.val code.temporary]

private theorem ArithmeticPrefixCode.fresh_writes
    {linked : LinkedPeephole run coordinates source target external} {s : State World} {count : Nat}
    (code : ArithmeticPrefixCode run coordinates s count)
    {physical : Nat} (written : physical ∈ code.writes linked) :
    ∃ id : ssa.ValId, CoreToFullSsa.slot linked.original.entry.params.val id = physical ∧
      code.cursor.fn.val_types.val.length ≤ id.val := by
  rcases List.mem_append.mp written with constant | raw
  · obtain ⟨item, member, atSlot⟩ := List.mem_map.mp constant
    exact ⟨item.1, atSlot, code.constantsFresh item member⟩
  · exact ⟨code.temporary, (List.mem_singleton.mp raw).symm, code.fresh⟩

private theorem boxed_arithmetic_lowering {f : ssa.SsaFunction} {base : Nat}
    {entry : List ssa.ValId} {link : CoreToFullSsa.Link}
    {op : I64Op} {dst lhs rhs : ssa.ValId}
    (typed : f.val_types.val[dst.val]? = some .Term) :
    CoreToFullSsa.instr f base entry (arithmeticInstruction op dst lhs rhs) link =
      some (.prim ⟨boxedArithmetic op, [CoreToFullSsa.operand entry lhs, CoreToFullSsa.operand entry rhs],
        [CoreToFullSsa.slot entry dst], none⟩) := by
  cases op <;>
    change some (Block.prim ⟨(if (match f.val_types.val[dst.val]? with
      | some .I64 => true | _ => false) = true then _ else _), _, _, _⟩) = _
  all_goals rw [typed]; rfl

private theorem arithmetic_instruction_destination (op : I64Op) (dst lhs rhs : ssa.ValId) :
    dst ∈ verifierDestinations (arithmeticInstruction op dst lhs rhs) := by
  cases op <;> exact List.mem_singleton.mpr rfl

private theorem ArithmeticPrefixCode.source_result_type {s : State World} {count : Nat}
    (code : ArithmeticPrefixCode run coordinates s count)
    (verified : ssa.verify.verify_code run.original = ok 0#u8)
    (codeFit : instructionCount run.original.blocks.val < 2 ^ 32) :
    run.original.val_types.val[code.dst.val]? = some .Term := by
  have inside := (List.getElem?_eq_some_iff.mp code.sourceAt).1
  have bounded := Licm.verified_destination_bounds verified codeFit (List.mem_of_getElem? code.rowAt)
    (List.mem_of_getElem? code.sourceAt) code.dst (arithmetic_instruction_destination ..)
  obtain ⟨extra, types⟩ := (code.entry.type_prefixes code.rowAt code.reached inside.le).1
  simpa only [← types, List.getElem?_append_left bounded] using code.boxedType

private theorem PeepholeSourceAtChunk.arithmetic_prefix
    {linked : LinkedPeephole run coordinates source target external} {runtime : Runtime World}
    {s : State World} {count arithmeticCount : Nat}
    (boundary : PeepholeSourceAtChunk linked runtime s count)
    (code : ArithmeticPrefixCode run coordinates s arithmeticCount) : count = arithmeticCount := by
  obtain ⟨first, rest, piece, countAt⟩ :=
    boundary.instruction_chunk code.moduleAt code.rowAt code.sourceAt code.pc
  have width := congrArg List.length (Option.some.inj (piece.symm.trans code.piece))
  simp only [List.length_append, List.length_map, List.length_cons, List.length_nil, Nat.zero_add] at width
  have measured := code.countAt
  omega

private theorem segment_same_end {runStep : StepFn S} {start finish other : S} {count : Nat} {first second : Trace}
    (left : Segment runStep start count first finish) (right : Segment runStep start count second other) :
    finish = other := by
  induction left generalizing other second with
  | nil => cases right; rfl
  | cons initial _ ih =>
    cases right with
    | cons comparing rest =>
      cases (TracedStep.next_deterministic initial comparing).2
      exact ih rest

private theorem ArithmeticPrefixReads.execute {linked : LinkedPeephole run coordinates source target external}
    {runtime : Runtime World} {s t : State World} {count : Nat}
    {code : ArithmeticPrefixCode run coordinates s count}
    (readPrefix : ArithmeticPrefixReads linked runtime t code)
    (paired : PairedPeephole linked runtime s t)
    (verified : ssa.verify.verify_code run.original = ok 0#u8)
    (codeFit : instructionCount run.original.blocks.val < 2 ^ 32)
    (tableFit : run.scanned.val_types.val.length ≤ 2 ^ 32) :
    ∃ next value,
      Segment (step runtime target) t count [] next ∧
      next.frame.point.pc = t.frame.point.pc + count ∧
      next = (t.atPc next.frame.point.pc).withRegs next.frame.regs ∧
      RegisterEffect t.frame.regs next.frame.regs (code.writes linked) ∧
      (run.updated.blocks.val.length < 2 ^ 32 → PeepholeFactRowMatches run.original initial fi →
        IntegerLiteralWf run.original → PeepholeFreshAt linked t →
        PeepholeFreshAt linked next ∧ PeepholeFreshAt linked
          (next.advance.withRegs (next.frame.regs.write (CoreToFullSsa.slot linked.original.entry.params.val code.dst) value))) ∧
      step runtime source s = .next [] (s.advance.withRegs
        (s.frame.regs.write (CoreToFullSsa.slot linked.original.entry.params.val code.dst) value)) ∧
      step runtime target next = .next [] (next.advance.withRegs
        (next.frame.regs.write (CoreToFullSsa.slot linked.original.entry.params.val code.dst) value)) := by
  obtain ⟨left, right, leftRange, rightRange, sourceLeft, sourceRight, reads⟩ := readPrefix
  let leading := code.constants.map (fun (id, n) => ssa.SsaInstr.ConstSmall id n)
  let entry := linked.original.entry.params.val
  let base := run.replacement.referenceBase
  let freshSlot := CoreToFullSsa.slot entry code.temporary
  let dstSlot := CoreToFullSsa.slot entry code.dst
  let targetBase := blockPc run.updated base code.row.val + coordinates.column code.row.val code.column
  obtain ⟨_, _, _, _, same, _⟩ := paired
  have columnInside := (List.getElem?_eq_some_iff.mp code.sourceAt).1
  have typePrefix := (code.entry.type_prefixes code.rowAt code.reached columnInside.le).1
  have dstTyped := code.source_result_type verified codeFit
  have targetMod : t.currentModule = run.updated.mod_atom.val :=
    same.moduleAtom.trans (code.moduleAt.trans (congrArg UScalar.val linked.linked.moduleAtom).symm)
  have targetPc : t.frame.point.pc = targetBase := by
    have moved := congrArg Point.pc same.point
    change t.frame.point.pc = coordinates.layout s.currentModule s.frame.point.pc at moved
    rw [moved, code.moduleAt, code.pc, coordinates.address code.rowAt columnInside.le]
  have emits {index : Nat} {item : ssa.ValId × I64} (atConstant : code.constants[index]? = some item) :
      (leading ++ [arithmeticInstruction code.op code.temporary code.lhs code.rhs,
        .BoxI64 code.dst code.temporary])[0 + index]? = some (.ConstSmall item.1 item.2) := by
    rw [Nat.zero_add, List.getElem?_append_left (by
      rw [show leading.length = code.constants.length from List.length_map _]
      exact (List.getElem?_eq_some_iff.mp atConstant).1), List.getElem?_map, atConstant]
    rfl
  obtain ⟨atRaw, ranConstants, rawFrame, rawRegs⟩ := linked.integer_prefix_steps code.rowAt code.piece
    code.constants (@emits) code.constantsTyped runtime t targetMod (by simpa only [Nat.add_zero] using targetPc)
  have constantEffect : RegisterEffect t.frame.regs atRaw.frame.regs
      (code.constants.map (fun item => CoreToFullSsa.slot entry item.1)) :=
    rawRegs.symm ▸ integer_prefix_register_effect entry t.frame.regs code.constants
  have rawPc : atRaw.frame.point.pc = targetBase + code.constants.length := by
    have point := congrArg (fun state : State World => state.frame.point.pc) rawFrame
    exact point.trans (congrArg (· + code.constants.length) targetPc)
  have rawModule : atRaw.currentModule = run.updated.mod_atom.val :=
    (congrArg (fun state : State World => state.currentModule) rawFrame).trans targetMod
  obtain ⟨leftRead, rightRead⟩ := reads atRaw ranConstants
  have width : leading.length = code.constants.length := List.length_map _
  have arithmetic : (leading ++ [arithmeticInstruction code.op code.temporary code.lhs code.rhs,
      .BoxI64 code.dst code.temporary])[code.constants.length]? =
        some (arithmeticInstruction code.op code.temporary code.lhs code.rhs) := by
    rw [← width, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
    rfl
  have box : (leading ++ [arithmeticInstruction code.op code.temporary code.lhs code.rhs,
      .BoxI64 code.dst code.temporary])[code.constants.length + 1]? = some (.BoxI64 code.dst code.temporary) := by
    rw [← width, List.getElem?_append_right (Nat.le_succ _), show leading.length + 1 - leading.length = 1 by omega]
    rfl
  have fixed : replacementId run.resolved code.temporary = code.temporary :=
    run.fresh_alias_fixed verified codeFit tableFit (typePrefix.length_le.trans code.fresh)
  obtain ⟨atCode, boxCode⟩ := linked.arithmetic_chunk_code code.rowAt code.piece arithmetic box code.rawType fixed
  obtain ⟨result, value, boxed, computed⟩ :=
    specialized_arithmetic_value code.op left right code.interval leftRange rightRange
      runtime atRaw.currentModule atRaw.process
  let next := atRaw.advance.withRegs (atRaw.frame.regs.write freshSlot (.i64 result))
  have rawStep : step runtime target atRaw = .next [] next := by
    have loaded := atCode
    change (target.blocks run.updated.mod_atom.val)[targetBase + code.constants.length]? = _ at loaded
    rw [← rawPc, ← rawModule] at loaded
    have arguments :
        [CoreToFullSsa.operand entry (replacementId run.resolved code.lhs),
          CoreToFullSsa.operand entry (replacementId run.resolved code.rhs)].mapM
          (Operand.read atRaw.frame.regs) = some [.i64 left, .i64 right] := by simp [entry, leftRead, rightRead]
    exact prim_step_with_result loaded arguments (Prim.eval_wrapI64_of_checked value) rfl
  have ran : Segment (step runtime target) t count [] next := by
    rw [code.countAt]
    simpa only [List.append_nil] using ranConstants.append (.cons rawStep (.nil _))
  let answer := FullVal.int (code.op.eval left.toInt right.toInt)
  refine ⟨next, answer, ran, ?_, ?_, constantEffect.append (RegisterEffect.write _ _ _), ?_, ?_, ?_⟩
  · change atRaw.frame.point.pc + 1 = _
    have follows := congrArg (fun n => t.frame.point.pc + n) code.countAt
    rw [rawPc, ← targetPc, Nat.add_assoc]
    exact follows.symm
  · have geometry := congrArg (fun state : State World =>
      (state.atPc (atRaw.frame.point.pc + 1)).withRegs next.frame.regs) rawFrame
    exact geometry
  · intro rowsFit alignedFacts checked known
    have inputFresh : ScopedFreshIntegerRegisters linked.updated run.original.val_types.val.length
        (fun id => ∃ lo hi, opt.facts.Facts.val final fi id = ok (.SmallInt lo hi))
        (targetBase + 0) t.frame.regs := by
      rw [Nat.add_zero, ← targetPc]
      intro id value fresh fact available read
      exact known fresh fact available read
    have rawKnown : ScopedFreshIntegerRegisters linked.updated run.original.val_types.val.length
        (fun id => ∃ lo hi, opt.facts.Facts.val final fi id = ok (.SmallInt lo hi))
        (targetBase + code.constants.length) atRaw.frame.regs := by
      rw [rawRegs, ← Nat.zero_add code.constants.length]
      intro id value fresh fact available read
      exact linked.scoped_integer_prefix rowsFit code.rowAt code.piece code.constants (@emits) code.constantsTyped
        (code.literals.encodable checked code.entry code.rowAt code.reached) inputFresh fresh fact available read
    have endPc : next.frame.point.pc = targetBase + (code.constants.length + 1) := by
      change atRaw.frame.point.pc + 1 = _
      rw [rawPc, Nat.add_assoc]
    have scopedRaw : PeepholeFreshAt linked next := by
      change ScopedFreshIntegerRegisters linked.updated _ _ next.frame.point.pc next.frame.regs
      rw [endPc]
      apply linked.scoped_emitted_primitive rowsFit code.rowAt code.piece arithmetic atCode rawKnown
        (RegisterEffect.write _ _ _)
      intro id integer _ declared changed read
      obtain ⟨lo, hi, fact⟩ := declared
      rw [linked.entryParams, List.mem_singleton] at changed
      have same := CoreToFullSsa.slot_injective _ changed
      subst id
      rw [linked.entryParams] at read
      change (atRaw.frame.regs.write freshSlot (.i64 result)) freshSlot = some (.i64 integer) at read
      simp only [RegFile.write, ite_true, Option.some.injEq] at read
      cases FullVal.i64.inj read
      exact fresh_arithmetic_register_value leftRange rightRange computed (code.resultFact alignedFacts fact)
    exact ⟨scopedRaw, linked.scoped_original_destination verified codeFit
      (run.function_frame.2.2.1 ▸ rowsFit) code.rowAt code.sourceAt (arithmetic_instruction_destination ..)
      code.piece box boxCode endPc rfl scopedRaw⟩
  · obtain ⟨old, loaded, lower⟩ := linked.original.instruction_at code.rowAt code.sourceAt
    rw [boxed_arithmetic_lowering dstTyped] at lower
    cases Option.some.inj lower
    have atSource := loaded
    rw [← code.pc, ← code.moduleAt] at atSource
    have arguments : [CoreToFullSsa.operand entry code.sourceLeft,
        CoreToFullSsa.operand entry code.sourceRight].mapM (Operand.read s.frame.regs) =
          some [.int left.toInt, .int right.toInt] := by simp [entry, sourceLeft, sourceRight]
    exact prim_step_with_result atSource arguments
      (boxed_arithmetic_eval _ _ _ _ _ _ (intFits_int64_op _ _ _)) rfl
  · have boxAt : (target.blocks next.currentModule)[next.frame.point.pc]? =
        some (.prim ⟨.boxI64, [CoreToFullSsa.operand entry code.temporary], [dstSlot], none⟩) := by
      change (target.blocks atRaw.currentModule)[atRaw.frame.point.pc + 1]? = _
      rw [rawModule, rawPc]
      exact boxCode
    have argument : [CoreToFullSsa.operand entry code.temporary].mapM (Operand.read next.frame.regs) =
        some [.i64 result] := by
      have assigned : Operand.read next.frame.regs (CoreToFullSsa.operand entry code.temporary) =
          some (.i64 result) := by
        change (atRaw.frame.regs.write freshSlot (.i64 result)) freshSlot = _
        simp [RegFile.write]
      simp [assigned]
    exact prim_step_with_result boxAt argument boxed rfl


/-- The verified code and slot types used by the Peephole replay. -/
structure PeepholeReplayChecks (linked : LinkedPeephole run coordinates source target external) where
  verified : ssa.verify.verify_code run.original = ok 0#u8
  codeFit : instructionCount run.original.blocks.val < 2 ^ 32
  edgesFit : ∀ g, ssa.verify.build_segments run.original = ok g → g.slist.val.length < 2 ^ 32
  targetVerified : ssa.verify.verify_code run.updated = ok 0#u8
  targetCodeFit : instructionCount run.updated.blocks.val < 2 ^ 32
  targetEdgesFit : ∀ g, ssa.verify.build_segments run.updated = ok g → g.slist.val.length < 2 ^ 32
  tableFit : run.scanned.val_types.val.length ≤ 2 ^ 32
  rowsFit : run.original.blocks.val.length < 2 ^ 32
  sourceAliasWf : PeepholeAliasFunctionWf run.original
  targetAliasWf : PeepholeAliasFunctionWf run.updated
  floatAliasSlots : PeepholeFloatAliasSlots linked
  integerLiteral : IntegerLiteralWf run.original
  floatLiteralTypes : FloatLiteralResultsAreRaw coordinates
  floatFailElideBoxed : ∀ {W : Type} {runtime : Runtime W} {id : ssa.ValId}
    {row : alloc.vec.Vec witness.ValFact} {fact : witness.ValFact} {value : FullVal},
    initial.vals.val[fi.val]? = some row →
    row.val[id.val]? = some fact →
    fact ≠ .Any →
    run.original.val_types.val[id.val]? = some .Term →
    ReferenceSlotValues linked.original runtime fi fi.val id.val value →
    (∀ b, value ≠ .f64 b) ∧ (∀ n, value ≠ .i64 n)

/-- At the last operation of a target chunk, the source may skip erased
instructions before matching that operation. The target can then run the
silent prefix of its next chunk. -/
structure PeepholeReplay (linked : LinkedPeephole run coordinates source target external)
    (runtime : Runtime World) extends PeepholeReplayChecks linked where
  sourceFacts : PeepholeSourceFacts linked runtime

private theorem PeepholeReplay.aliasTypes
    {linked : LinkedPeephole run coordinates source target external} {runtime : Runtime World}
    (replay : PeepholeReplay linked runtime) :
    ∀ id : ssa.ValId, run.updated.val_types.val[id.val]? =
      run.updated.val_types.val[(replacementId run.resolved id).val]? :=
  linked.resolved_alias_types
    (PeepholeAliasSlotChecks.of_wf replay.sourceAliasWf replay.targetAliasWf replay.floatAliasSlots)
    replay.verified replay.codeFit replay.rowsFit replay.edgesFit replay.tableFit

private theorem PeepholeReplay.arithmetic_reads
    {linked : LinkedPeephole run coordinates source target external} {runtime : Runtime World}
    (replay : PeepholeReplay linked runtime) {t s : State World} {count : Nat}
    (paired : PairedPeephole linked runtime s t) (reached : ProgramReachable runtime target t)
    (code : ArithmeticPrefixCode run coordinates s count) : ArithmeticPrefixReads linked runtime t code := by
  have pairedFrame := paired
  obtain ⟨_, _, _, _, same, _⟩ := pairedFrame
  have inside := (List.getElem?_eq_some_iff.mp code.sourceAt).1
  have targetMod : t.currentModule = run.updated.mod_atom.val :=
    same.moduleAtom.trans (code.moduleAt.trans (congrArg UScalar.val linked.linked.moduleAtom).symm)
  have targetPc : t.frame.point.pc =
      blockPc run.updated run.replacement.referenceBase code.row.val + coordinates.column code.row.val code.column + 0 := by
    have mapped := congrArg Point.pc same.point
    change t.frame.point.pc = coordinates.layout s.currentModule s.frame.point.pc at mapped
    rw [Nat.add_zero, mapped, code.moduleAt, code.pc, coordinates.address code.rowAt inside.le]
  obtain ⟨last, steps, _, values⟩ := linked.integer_prefix_steps code.rowAt code.piece
    code.constants (offset := 0) (fun {index constant} atIndex => by
      rw [Nat.zero_add, List.getElem?_append_left (by
        rw [List.length_map]
        exact (List.getElem?_eq_some_iff.mp atIndex).1), List.getElem?_map, atIndex]
      rfl) code.constantsTyped runtime t targetMod targetPc
  have leftUsed : code.sourceLeft ∈
      verifierInstructionUses (arithmeticInstruction code.op code.dst code.sourceLeft code.sourceRight) := by
    cases code.op <;> simp [arithmeticInstruction, verifierInstructionUses]
  have rightUsed : code.sourceRight ∈
      verifierInstructionUses (arithmeticInstruction code.op code.dst code.sourceLeft code.sourceRight) := by
    cases code.op <;> simp [arithmeticInstruction, verifierInstructionUses]
  obtain ⟨left, leftSource, leftRaw⟩ := paired.arithmetic_operand_reads code.moduleAt code.rowAt code.sourceAt
    code.pc code.entry code.reached leftUsed code.leftOrigin code.constantsFresh code.constantsDistinct values
    replay.verified replay.codeFit replay.rowsFit replay.edgesFit replay.targetVerified replay.targetCodeFit
      replay.targetEdgesFit replay.tableFit reached
  obtain ⟨right, rightSource, rightRaw⟩ := paired.arithmetic_operand_reads code.moduleAt code.rowAt code.sourceAt
    code.pc code.entry code.reached rightUsed code.rightOrigin code.constantsFresh code.constantsDistinct values
    replay.verified replay.codeFit replay.rowsFit replay.edgesFit replay.targetVerified replay.targetCodeFit
      replay.targetEdgesFit replay.tableFit reached
  have leftRange : code.al.val ≤ left.toInt ∧ left.toInt ≤ code.ah.val :=
    paired.arithmetic_operand_fact replay.sourceFacts code.moduleAt code.rowAt code.sourceAt code.pc
      code.entry code.reached leftUsed code.leftOrigin code.leftFact leftSource
      replay.verified replay.codeFit replay.rowsFit replay.edgesFit replay.tableFit
  have rightRange : code.bl.val ≤ right.toInt ∧ right.toInt ≤ code.bh.val :=
    paired.arithmetic_operand_fact replay.sourceFacts code.moduleAt code.rowAt code.sourceAt code.pc
      code.entry code.reached rightUsed code.rightOrigin code.rightFact rightSource
      replay.verified replay.codeFit replay.rowsFit replay.edgesFit replay.tableFit
  exact ⟨left, right, leftRange, rightRange, leftSource, rightSource,
    fun _ executed => (segment_same_end steps executed) ▸ ⟨leftRaw, rightRaw⟩⟩

private theorem PeepholeReplay.aligned_fresh
    {linked : LinkedPeephole run coordinates source target external} {runtime : Runtime World}
    (replay : PeepholeReplay linked runtime) {t s : State World}
    (aligned : PeepholeAlignedStep linked runtime t s)
    (selected : ∀ active : ReplacementActivation run.replacement source target runtime s,
      active.start = ⟨run.original.mod_atom.val, run.replacement.referenceBase⟩) :
    PeepholeFreshAt linked t := by
  obtain ⟨count, chunkStart, paired, reached, boundary, ranPrefix⟩ := aligned
  have witness := paired
  obtain ⟨active, _, _, _, _, _, fresh⟩ := witness
  have known : PeepholeFreshAt linked chunkStart := fresh (selected active)
  cases count with
  | zero =>
    cases ranPrefix
    intro id value allocated fact available read
    exact known allocated fact available read
  | succ count =>
    have targetRows : run.updated.blocks.val.length < 2 ^ 32 := run.function_frame.2.2.1.symm ▸ replay.rowsFit
    rcases boundary.classify_positive paired (Nat.zero_lt_succ _) replay.rowsFit replay.tableFit with constants | arithmetic
    · obtain ⟨finish, executed, _, preserves⟩ := constants.execute paired
      cases segment_same_end executed ranPrefix
      intro id value allocated fact available read
      exact preserves targetRows replay.integerLiteral known allocated fact available read
    · obtain ⟨code⟩ := arithmetic
      obtain ⟨finish, _, executed, _, _, _, preserves, _, _⟩ :=
        (replay.arithmetic_reads paired reached code).execute paired replay.verified replay.codeFit replay.tableFit
      cases segment_same_end executed ranPrefix
      intro id value allocated fact available read
      exact (preserves targetRows replay.sourceFacts.table replay.integerLiteral known).1 allocated fact available read

private theorem PeepholeReplay.tableWithin
    {linked : LinkedPeephole run coordinates source target external} {runtime : Runtime World}
    (replay : PeepholeReplay linked runtime) :
    run.rawSubstitution.val.length ≤ run.scanned.val_types.val.length :=
  run.raw_substitution_within replay.verified replay.codeFit

private theorem PeepholeReplay.fixedAliases
    {linked : LinkedPeephole run coordinates source target external} {runtime : Runtime World}
    (replay : PeepholeReplay linked runtime) :
    ∀ (index : Nat) (representative : ssa.ValId), run.rawSubstitution.val[index]? = some representative →
      replacementId run.rawSubstitution.slice representative = representative := by
  apply linked.fixed_aliases replay.verified replay.codeFit replay.rowsFit replay.edgesFit
  obtain ⟨_, fields, _⟩ := Gvn.production_substitution_frame run.applied
  rw [congrArg ssa.SsaFunction.val_types fields]
  exact replay.tableFit

private theorem PeepholeReplay.aliasDominance
    {linked : LinkedPeephole run coordinates source target external} {runtime : Runtime World}
    (replay : PeepholeReplay linked runtime) :
    AliasDefinitionsDominate linked.original (replacementId run.resolved) :=
  linked.alias_definitions_dominate replay.verified replay.codeFit replay.rowsFit replay.edgesFit replay.tableFit

private def PeepholeReachableAligned
    (linked : LinkedPeephole run coordinates source target external) (runtime : Runtime World) (t s : State World) : Prop :=
  ProgramReachable runtime target t ∧
    ∃ count atChunk, Segment (step runtime source) s count [] atChunk ∧ PeepholeAlignedStep linked runtime t atChunk

private theorem PeepholeReplay.erase {linked : LinkedPeephole run coordinates source target external}
    {runtime : Runtime World} (replay : PeepholeReplay linked runtime) {t s : State World}
    {row : U32} {block : ssa.SsaBlock} {index : Nat} {opcode : ssa.SsaInstr}
    (paired : PairedPeephole linked runtime s t) (reached : ProgramReachable runtime target t)
    (moduleAt : s.currentModule = run.original.mod_atom.val)
    (rowAt : run.original.blocks.val[row.val]? = some block)
    (located : s.frame.point.pc = blockPc run.original run.replacement.referenceBase row.val + index)
    (empty : (coordinates.chunks row.val)[index]? = some [])
    (instructionAt : block.instrs.val[index]? = some opcode) (erasable : PeepholeErasedOpcode opcode) :
    ∃ after, step runtime source s = .next [] after ∧
      after.currentModule = s.currentModule ∧ after.frame.point.pc = s.frame.point.pc + 1 ∧
      PairedPeephole linked runtime after t := by
  obtain ⟨_, _, history⟩ := paired.history_at moduleAt rowAt (List.getElem?_eq_some_iff.mp instructionAt).1.le located
  cases opcode <;> try contradiction
  case BoxI64 =>
    exact paired.replay_erased_integer_box history replay.rowsFit replay.verified replay.codeFit replay.edgesFit
      replay.targetVerified replay.targetCodeFit replay.targetEdgesFit replay.tableFit
      replay.tableWithin replay.fixedAliases rowAt instructionAt empty located reached
  case UnboxI64 =>
    have witness := paired
    obtain ⟨active, _, _, _, _, _, fresh⟩ := witness
    have inside := (List.getElem?_eq_some_iff.mp instructionAt).1.le
    have selected := selected_at_coordinate active moduleAt rowAt inside located
    exact paired.replay_erased_integer_unbox history replay.rowsFit replay.verified replay.codeFit replay.edgesFit
      replay.targetVerified replay.targetCodeFit replay.targetEdgesFit replay.tableFit
      replay.tableWithin replay.fixedAliases rowAt instructionAt empty located reached
      (paired.integer_unbox_range replay.sourceFacts moduleAt rowAt instructionAt located
        replay.verified replay.codeFit replay.rowsFit replay.edgesFit replay.tableFit reached
        (fresh_integer_unbox_range (fresh selected) rowAt inside))
  case Prim destinations operation operands fail =>
    have conversion : ∃ conv : FloatConversion, operation = conv.opcode := by
      cases operation <;> first | contradiction | exact ⟨.box, rfl⟩ | exact ⟨.unbox, rfl⟩ | exact ⟨.fromTerm, rfl⟩
    obtain ⟨conv, rfl⟩ := conversion
    exact paired.replay_erased_float_conversion history replay.rowsFit replay.verified replay.codeFit replay.edgesFit
      replay.targetVerified replay.targetCodeFit replay.targetEdgesFit replay.tableFit
      replay.tableWithin replay.fixedAliases rowAt instructionAt empty located reached
  all_goals
    have projection : ∃ (kind : Projection) (dst src : ssa.ValId),
        block.instrs.val[index]? = some (kind.instruction dst src) := by
      first | exact ⟨.head, _, _, instructionAt⟩ | exact ⟨.tail, _, _, instructionAt⟩ |
        exact ⟨.tuple _, _, _, instructionAt⟩
    obtain ⟨kind, dst, src, projected⟩ := projection
    exact paired.replay_erased_projection history replay.rowsFit replay.verified replay.codeFit replay.edgesFit
      replay.targetVerified replay.targetCodeFit replay.targetEdgesFit replay.tableFit
      replay.tableWithin replay.fixedAliases rowAt projected empty located reached

private theorem PeepholeReplay.return_matches {linked : LinkedPeephole run coordinates source target external}
    {runtime : Runtime World} (replay : PeepholeReplay linked runtime) {t s : State World}
    (aligned : PeepholeAlignedStep linked runtime t s) (returning : ReturnAt run s) :
    MatchedMachineResult (fun next compared =>
      ProgramReachable runtime source next → PairedPeephole linked runtime next compared)
      (step runtime source s) (step runtime target t) := by
  obtain ⟨row, block, values, moduleAt, rowAt, isReturn, pc⟩ := returning
  obtain ⟨count, chunkStart, paired, _, boundary, ranPrefix⟩ := aligned
  have countAt := boundary.terminator_prefix rowAt pc
  subst count
  cases ranPrefix
  exact paired.replay_return moduleAt rowAt isReturn pc replay.rowsFit replay.verified replay.codeFit
    replay.edgesFit replay.tableFit replay.tableWithin replay.fixedAliases

private theorem PeepholeReplay.saving_call_matches {linked : LinkedPeephole run coordinates source target external}
    {runtime : Runtime World} (replay : PeepholeReplay linked runtime) {t s : State World}
    (aligned : PeepholeAlignedStep linked runtime t s) (saving : SavingCallAt linked s) :
    MatchedMachineResult (fun next compared =>
      ProgramReachable runtime source next → PairedPeephole linked runtime next compared)
      (step runtime source s) (step runtime target t) := by
  obtain ⟨row, block, column, instruction, call, mode, moduleAt, rowAt, atSource, pc, lowered, called⟩ := saving
  obtain ⟨count, chunkStart, paired, _, boundary, ranPrefix⟩ := aligned
  have countAt := boundary.saving_call_prefix rowAt pc atSource (Licm.lowered_saving_call_opcode lowered called)
  subst count
  cases ranPrefix
  have separate (id : ssa.ValId) (available : ReferenceValueInScope linked.original id s.frame.point.pc)
      (overwritten : CoreToFullSsa.slot linked.original.entry.params.val (replacementId run.resolved id) ∈
        (callDestinations mode).getD []) :
      CoreToFullSsa.slot linked.original.entry.params.val id ∈ (callDestinations mode).getD [] := by
    cases written : callDestinations mode with
    | none => exact (List.not_mem_nil (by simpa only [written, Option.getD_none] using overwritten)).elim
    | some writes =>
      have inside := (List.getElem?_eq_some_iff.mp atSource).1
      let point : Licm.SourcePoint run.original := ⟨row, block, rowAt, column, inside.le⟩
      have atPoint : point.pc run.replacement.referenceBase = s.frame.point.pc := pc.symm
      obtain ⟨_, _, history⟩ := paired.history_at moduleAt rowAt inside.le pc
      obtain ⟨actual, loaded, decoded⟩ := linked.original.instruction_at rowAt atSource
      have exactCode : (source.blocks run.original.mod_atom.val)[s.frame.point.pc]? = some (.control call) := by
        rw [pc, loaded, Option.some.inj (decoded.symm.trans lowered)]
      have edge : linked.original.cfg.edge (point.pc run.replacement.referenceBase) (s.frame.point.pc + 1) writes := by
        rw [atPoint]
        simpa only [FunctionCfg.edge, ReferenceFunctionCode.cfg, FunctionCfg.ofProgram, exactCode] using
          call_continuation called written s.frame.point.pc
      have prior : ReferenceValueInScope linked.original id (blockPc run.original run.replacement.referenceBase row.val + column) :=
        pc ▸ available
      have nextAddress : blockPc run.original run.replacement.referenceBase row.val + (column + 1) = s.frame.point.pc + 1 := by
        rw [pc, Nat.add_assoc]
      have live := linked.original.scope_through_continuation rowAt inside prior dominates_self
      rw [nextAddress] at live
      have path := reference_history_path history
      rw [← atPoint] at path
      have representativeWritten : CoreToFullSsa.slot linked.original.entry.params.val
          (replacementId run.resolved id) ∈ writes := by
        simpa only [written, Option.getD_some] using overwritten
      exact reference_edge_separates_alias linked.original replay.verified replay.codeFit replay.rowsFit point
        edge path live representativeWritten replay.aliasDominance
  exact paired.replay_saving_call moduleAt rowAt atSource pc lowered called replay.verified replay.codeFit
    replay.rowsFit replay.edgesFit replay.tableFit replay.fixedAliases separate

private theorem PeepholeReplay.aligned_matches {linked : LinkedPeephole run coordinates source target external}
    {runtime : Runtime World} (replay : PeepholeReplay linked runtime) {t s : State World}
    (aligned : PeepholeAlignedStep linked runtime t s) (matched : PeepholeMatchedAt linked runtime s) :
    MatchedMachineResult (fun next compared =>
      ProgramReachable runtime source next → PairedPeephole linked runtime next compared)
      (step runtime source s) (step runtime target t) := by
  rcases matched with ⟨returning⟩ | ⟨saving⟩ | ⟨tail⟩ | ⟨branch⟩ | ⟨unreachable⟩ | ⟨unchanged⟩
  · exact replay.return_matches aligned returning
  · exact replay.saving_call_matches aligned saving
  · obtain ⟨row, block, call, moduleAt, rowAt, pc, lowered, called⟩ := tail
    obtain ⟨count, chunkStart, paired, _, boundary, ranPrefix⟩ := aligned
    have countAt := boundary.terminator_prefix rowAt pc
    subst count
    cases ranPrefix
    exact paired.replay_tail moduleAt rowAt pc lowered called replay.verified replay.codeFit replay.rowsFit
      replay.edgesFit replay.tableFit replay.fixedAliases
  · obtain ⟨row, block, condition, yes, no, moduleAt, rowAt, pc, lowered⟩ := branch
    obtain ⟨count, chunkStart, paired, _, boundary, ranPrefix⟩ := aligned
    have countAt := boundary.terminator_prefix rowAt pc
    subst count
    cases ranPrefix
    exact paired.replay_branch moduleAt rowAt pc lowered replay.verified replay.codeFit replay.rowsFit
      replay.edgesFit replay.tableFit replay.fixedAliases
      (by
        intro trace after writes _ arm id _ available overwritten
        let point : Licm.SourcePoint run.original := ⟨row, block, rowAt, block.instrs.val.length, Nat.le_refl _⟩
        have atPoint : point.pc run.replacement.referenceBase = s.frame.point.pc := pc.symm
        obtain ⟨_, _, history⟩ := paired.history_at moduleAt rowAt (Nat.le_refl _) pc
        obtain ⟨actual, loaded, decoded⟩ := linked.original.terminator_at rowAt
        have exactCode : (source.blocks run.original.mod_atom.val)[s.frame.point.pc]? = some (.control (.condBr condition yes no)) := by
          rw [pc, loaded, Option.some.inj (decoded.symm.trans lowered)]
        have edge : linked.original.cfg.edge (point.pc run.replacement.referenceBase) after.frame.point.pc writes := by
          rw [atPoint]
          simpa only [FunctionCfg.edge, ReferenceFunctionCode.cfg, FunctionCfg.ofProgram, exactCode] using arm
        have path := reference_history_path history
        rw [← atPoint] at path
        exact reference_edge_separates_alias linked.original replay.verified replay.codeFit replay.rowsFit point
          edge path available overwritten replay.aliasDominance)
  · obtain ⟨row, block, moduleAt, rowAt, unreachable, pc⟩ := unreachable
    obtain ⟨count, chunkStart, paired, _, boundary, ranPrefix⟩ := aligned
    have countAt := boundary.terminator_prefix rowAt pc
    subst count
    cases ranPrefix
    obtain ⟨_, _, _, _, same, _⟩ := paired
    obtain ⟨original, snapshot, _, sourceAt, targetAt⟩ := linked.terminator rowAt
    obtain ⟨actual, located, decoded⟩ := linked.original.terminator_at rowAt
    rw [unreachable] at decoded
    have termAt : actual = .ret (.param 0) := (Option.some.inj decoded).symm
    subst actual
    have originalAt := Block.control.inj (Option.some.inj (sourceAt.symm.trans located))
    subst original
    have targetPc : t.frame.point.pc = coordinates.layout s.currentModule s.frame.point.pc :=
      congrArg Point.pc same.point
    rw [step, step, same.moduleAtom, targetPc, moduleAt, pc, sourceAt, targetAt]
    cases snapshot <;> exact .stuck
  · obtain ⟨active, outside⟩ := unchanged
    obtain ⟨count, chunkStart, paired, _, boundary, ranPrefix⟩ := aligned
    have countAt : count = 0 := by
      rcases boundary with ⟨_, _, noPrefix⟩ | ⟨row, block, column, moduleAt, rowAt, pc, inside, _⟩
      · exact noPrefix
      · exact (outside (selected_at_coordinate active moduleAt rowAt inside pc)).elim
    subst count
    cases ranPrefix
    obtain ⟨body, read, located⟩ := active.location
    cases isLocal : ssaLocalBlock body with
    | true => exact replay_unchanged_local paired active outside read isLocal
    | false =>
      cases body with
      | ext _ =>
        cases located with
        | instruction _ _ _ _ _ _ _ _ lowered => exact absurd lowered CoreToFullSsa.instr_not_ext
      | prim => cases isLocal
      | control call =>
        exact paired.replay_unchanged_nonlocal active outside read isLocal replay.rowsFit
          (run.entry_alias_fixed linked.original.entryRead replay.verified replay.codeFit replay.tableFit replay.tableWithin)
          (fun id member => linked.entry_param_bounded replay.verified replay.codeFit member)

private theorem PeepholeReplay.literal_matches {linked : LinkedPeephole run coordinates source target external}
    {runtime : Runtime World} (replay : PeepholeReplay linked runtime) {t s : State World}
    (aligned : PeepholeAlignedStep linked runtime t s) (targetReached : ProgramReachable runtime target t)
    (literal : LiteralPrimitiveAt run coordinates s) :
    MatchedMachineResult (fun next compared =>
      ProgramReachable runtime source next → PairedPeephole linked runtime next compared)
      (step runtime source s) (step runtime target t) := by
  obtain ⟨row, block, column, instruction, emitted, inModule, rowAt, opcodeAt, pc, piece, conversion⟩ := literal
  obtain ⟨count, chunkStart, paired, _, boundary, ranPrefix⟩ := aligned
  have countAt := boundary.singleton_prefix rowAt opcodeAt pc piece
  subst count
  cases ranPrefix
  obtain ⟨active, masks, reachable, callers, same, registers⟩ := paired
  have related : PairedPeephole linked runtime s t := ⟨active, masks, reachable, callers, same, registers⟩
  have selected := selected_at_coordinate active inModule rowAt (List.getElem?_eq_some_iff.mp opcodeAt).1.le pc
  have freshRegisters : PeepholeFreshAt linked t := registers.2 selected
  have targetModule : t.currentModule = run.updated.mod_atom.val := by
    exact same.moduleAtom.trans (inModule.trans (congrArg UScalar.val linked.linked.moduleAtom).symm)
  have targetPosition := congrArg Point.pc same.point
  change t.frame.point.pc = coordinates.layout s.currentModule s.frame.point.pc at targetPosition
  rw [inModule, pc, coordinates.address rowAt (List.getElem?_eq_some_iff.mp opcodeAt).1.le] at targetPosition
  obtain ⟨actual, _, lowered⟩ := linked.original.instruction_at rowAt opcodeAt
  cases conversion with
  | @integer dst src fail number =>
    obtain ⟨typed, ⟨word, encoding⟩, reads⟩ := related.integer_literal_operand inModule rowAt opcodeAt pc piece
      replay.verified replay.codeFit replay.rowsFit replay.edgesFit replay.tableFit replay.integerLiteral
    have semantics := linked.integer_literal_steps rowAt opcodeAt piece typed encoding runtime s t
      inModule targetModule pc targetPosition reads
    obtain ⟨exit, _, primitiveAt⟩ := Option.bind_eq_some_iff.mp lowered
    cases Option.some.inj primitiveAt
    obtain ⟨added, extend⟩ := run.function_frame.2.1
    have targetType : run.updated.val_types.val[dst.val]? = some .I64 := by
      rw [← extend, List.getElem?_append_left (List.getElem?_eq_some_iff.mp typed).1, typed]
    have decoded := linked.raw_integer_at rowAt piece (offset := 0) rfl targetType
    exact related.replay_singleton_write inModule rowAt opcodeAt pc lowered List.mem_cons_self rfl piece
      replay.verified replay.codeFit replay.rowsFit replay.tableFit replay.aliasDominance semantics.1 semantics.2
      (linked.scoped_original_destination replay.verified replay.codeFit replay.rowsFit rowAt opcodeAt
        List.mem_cons_self piece (offset := 0) rfl decoded (by simpa only [Nat.add_zero] using targetPosition) rfl freshRegisters)
  | @float dst src kind destinations arguments fail bits readsBoxed oneDst oneArg =>
    have read := related.float_literal_operand inModule rowAt opcodeAt pc readsBoxed oneDst oneArg piece
      replay.verified replay.codeFit replay.rowsFit replay.edgesFit replay.targetVerified replay.targetCodeFit
      replay.tableFit targetReached
    have semantics := linked.float_literal_steps replay.floatLiteralTypes readsBoxed rowAt opcodeAt oneDst oneArg piece
      runtime s t inModule targetModule pc targetPosition read
    have defines : dst ∈ verifierDestinations (.Prim destinations kind.opcode arguments fail) := by
      simp only [verifierDestinations, oneDst, List.mem_cons_self]
    have primitive : ∃ body : PrimBlock, actual = .prim body ∧
        body.replacements = [CoreToFullSsa.slot linked.original.entry.params.val dst] := by
      cases kind
      case box => cases readsBoxed
      all_goals
        simp only [CoreToFullSsa.instr, CoreToFullSsa.prim, FloatConversion.opcode] at lowered
        obtain ⟨tag, tagAt, tail⟩ := Option.bind_eq_some_iff.mp lowered
        cases Option.some.inj tagAt
        obtain ⟨exit, _, primitiveAt⟩ := Option.bind_eq_some_iff.mp tail
        exact ⟨_, (Option.some.inj primitiveAt).symm, by rw [oneDst]; rfl⟩
    obtain ⟨body, rfl, slots⟩ := primitive
    have decoded := linked.raw_float_at replay.floatLiteralTypes rowAt opcodeAt
      (by cases kind <;> first | contradiction | exact .inl rfl | exact .inr rfl) oneDst piece
    exact related.replay_singleton_write inModule rowAt opcodeAt pc lowered defines slots piece
      replay.verified replay.codeFit replay.rowsFit replay.tableFit replay.aliasDominance semantics.1 semantics.2
      (linked.scoped_original_destination replay.verified replay.codeFit replay.rowsFit rowAt opcodeAt defines
        piece (offset := 0) rfl (by simpa only [Nat.add_zero] using decoded)
        (by simpa only [Nat.add_zero] using targetPosition) rfl freshRegisters)
  | @floatFailElide dst src used kind destinations arguments substArgs fail readsBoxed oneDst oneArg oneSubst =>
    have inRow := (List.getElem?_eq_some_iff.mp opcodeAt).1.le
    obtain ⟨_, _, history⟩ := related.history_at inModule rowAt inRow pc
    obtain ⟨_, entry, site⟩ := linked.visited_chunk history replay.rowsFit rowAt inRow piece pc
    obtain ⟨opcode', cursor, after, found, visited, ran, previous, emitted⟩ := site.origin
    cases Option.some.inj (found.symm.trans opcodeAt)
    have hrun := ran
    unfold opt.fold.peephole_instr at hrun
    rw [BeamcProofs.Ssa.bind_eq_ok] at hrun
    obtain ⟨staged0, hsub0, _⟩ := hrun
    obtain ⟨newArgs, rfl, hmap⟩ := remap_primitive_args hsub0
    have hnewArgs : newArgs = substArgs := by
      have hch := peephole_chunk_change ran (previous ▸ emitted) (by simp)
      rcases hch with ⟨c2, l2, sh2, _, _, f2, hsub2, _, hchg2⟩ | ⟨_, _, _, _, _, _, hl2⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hc2, _⟩
      · have hf2 : f2 = .Prim destinations kind.opcode newArgs (some fail) := Result.ok_injective (hsub2.symm.trans hsub0)
        subst hf2
        have hl2' : l2 = .Prim destinations kind.opcode substArgs none := by
          have := congrArg List.getLast? sh2; simp at this; exact this.symm
        subst hl2'
        rcases hchg2 with h | h
        · cases h
        · cases kind <;> simp [FloatConversion.opcode, PeepholeOpcodeChange] at readsBoxed h
          all_goals exact h.2.symm
      · simp at hl2
      · simp at hc2
    subst hnewArgs
    obtain ⟨dst', src', used', fact, hdst', hsrc', hused', hfact, hunboxF, hfromF⟩ :=
      peephole_float_fail_elide_fact readsBoxed hsub0 ran (previous ▸ emitted)
    have hdstEq : dst' = dst := (List.cons.inj (hdst'.symm.trans oneDst)).1
    have hsrcEq : src' = src := (List.cons.inj (hsrc'.symm.trans oneArg)).1
    have husedEq : used' = used := (List.cons.inj (hused'.symm.trans oneSubst)).1
    subst dst' src' used'
    have hsubRead : replacementId cursor.origins.subst.deref src = used := by
      rw [oneArg, oneSubst, List.map_singleton] at hmap
      exact (List.cons.inj hmap).1.symm
    have hsrcUse : src ∈ verifierInstructionUses (.Prim destinations kind.opcode arguments (some fail)) := by
      simp [verifierInstructionUses, oneArg]
    have hsrcScope := ReferenceFunctionCode.verifier_use_in_scope linked.original replay.verified replay.codeFit replay.edgesFit rowAt opcodeAt hsrcUse
    have hsrcLt : src.val < run.original.val_types.val.length := by
      obtain ⟨_, w, _⟩ := hsrcScope
      exact ReferenceWriteSite.slot_bounded w replay.verified replay.codeFit
    have hsrcTerm : run.original.val_types.val[src.val]? = some .Term := by
      have hwf := replay.sourceAliasWf rowAt opcodeAt
      cases kind with
      | box => cases readsBoxed
      | unbox | fromTerm => exact hwf src (by simp [oneArg])
    have entryAt := entry
    obtain ⟨rank, _, _, _, _, _, atRank, _⟩ := entryAt
    have husedRaw : replacementId run.rawSubstitution.slice src = used :=
      (entry.lookup_is_final_of_scope rowAt visited inRow linked.original replay.rowsFit replay.verified replay.codeFit src hsrcScope).trans
        (by rw [← hsubRead]; simp only [replacementId, BeamcProofs.Ssa.deref_val]; rfl)
    have husedLt : used.val < run.original.val_types.val.length := by
      rw [← husedRaw]
      exact PeepholeAliasFunctionWf.non_i64_rep_lt replay.sourceAliasWf linked replay.aliasTypes replay.verified replay.codeFit
        replay.rowsFit replay.edgesFit replay.tableFit replay.fixedAliases atRank rowAt inRow hsrcLt
        (by rw [hsrcTerm]; intro h; cases h) hsrcScope
    obtain ⟨_, fields, _⟩ := Gvn.production_substitution_frame run.applied
    have typesFit : run.updated.val_types.val.length ≤ 2 ^ 32 := by
      rw [congrArg ssa.SsaFunction.val_types fields]; exact replay.tableFit
    obtain ⟨targetBlock, targetRow, _, _⟩ := run.function_frame.2.2.2 rowAt
    obtain ⟨targetInstr, inTarget, targetRemap⟩ := coordinates.instruction_at rowAt targetRow piece (offset := 0) rfl
    obtain ⟨targetArgs, rfl, htargetArgs⟩ := remap_primitive_args targetRemap
    rw [oneSubst, List.map_singleton] at htargetArgs
    have hfinalUsed : replacementId run.resolved used = used := by
      rw [run.resolved_of_fixed_aliases replay.tableFit replay.tableWithin replay.fixedAliases,
        run.completed_replacement replay.tableFit replay.tableWithin]
      have h2 := (linked.raw_representative_at_use replay.verified replay.codeFit replay.rowsFit replay.edgesFit typesFit
        (use := ⟨row, block, rowAt, column, inRow⟩) atRank hsrcScope).1
      simpa only [husedRaw] using h2
    have hsrcAgree : (CoreToFullSsa.operand linked.original.entry.params.val used).read t.frame.regs =
        (CoreToFullSsa.operand linked.original.entry.params.val src).read s.frame.regs := by
      have hreg := registers.1 selected src (pc ▸ hsrcScope)
      rw [run.resolved_of_fixed_aliases replay.tableFit replay.tableWithin replay.fixedAliases,
        run.completed_replacement replay.tableFit replay.tableWithin, husedRaw] at hreg
      exact hreg
    obtain ⟨_, atSourceCode, hlowS⟩ := linked.original.instruction_at rowAt opcodeAt
    obtain ⟨_, atTargetCode, hlowT⟩ := linked.updated.instruction_at targetRow inTarget
    have ⟨srcPrim, hsrcPrim, hsrcSlots⟩ : ∃ p : PrimBlock,
        actual = .prim p ∧ p.op = kind.primitive ∧
        p.args = [CoreToFullSsa.operand linked.original.entry.params.val src] ∧
        p.replacements = [CoreToFullSsa.slot linked.original.entry.params.val dst] := by
      cases kind with
      | box => cases readsBoxed
      | unbox | fromTerm =>
        simp only [FloatConversion.opcode, CoreToFullSsa.instr, CoreToFullSsa.prim] at lowered
        obtain ⟨tag, tagAt, tail⟩ := Option.bind_eq_some_iff.mp lowered
        cases Option.some.inj tagAt
        obtain ⟨ex0, _, hlow⟩ := Option.bind_eq_some_iff.mp tail
        exact ⟨_, (Option.some.inj hlow).symm, rfl, by rw [oneArg]; rfl, by rw [oneDst]; rfl⟩
    have hloadS : (source.blocks s.currentModule)[s.frame.point.pc]? = some (.prim srcPrim) := by
      rw [inModule, pc, atSourceCode, Option.some.inj (hlowS.symm.trans lowered), hsrcPrim]
    obtain ⟨tgtPrim, htgtPrim, htgtOp, htgtArgs, htgtSlots⟩ : ∃ p : PrimBlock,
        (target.blocks t.currentModule)[t.frame.point.pc]? = some (.prim p) ∧ p.op = kind.primitive ∧
        p.args = [CoreToFullSsa.operand linked.original.entry.params.val used] ∧
        p.replacements = [CoreToFullSsa.slot linked.original.entry.params.val dst] := by
      cases kind with
      | box => cases readsBoxed
      | unbox | fromTerm =>
        simp only [FloatConversion.opcode, CoreToFullSsa.instr, CoreToFullSsa.prim] at hlowT
        obtain ⟨tag, tagAt, tail⟩ := Option.bind_eq_some_iff.mp hlowT
        cases Option.some.inj tagAt
        obtain ⟨ex0, _, hlow⟩ := Option.bind_eq_some_iff.mp tail
        simp only [CoreToFullSsa.resultRep] at hlow
        cases Option.some.inj hlow
        refine ⟨⟨_, targetArgs.val.map (CoreToFullSsa.operand linked.updated.entry.params.val),
          destinations.val.map (CoreToFullSsa.slot linked.updated.entry.params.val), ex0⟩, ?_, rfl, ?_, ?_⟩
        · rw [targetModule, targetPosition]
          simpa only [Nat.add_zero] using atTargetCode
        · rw [htargetArgs, hfinalUsed, linked.entryParams]; rfl
        · rw [oneDst, linked.entryParams]; rfl
    cases hsrcRead : (CoreToFullSsa.operand linked.original.entry.params.val src).read s.frame.regs with
    | none =>
      rw [step, step, hloadS, htgtPrim]
      simp [exec, execPrim, hsrcSlots.2.1, htgtArgs, hsrcAgree, hsrcRead]
      exact .stuck
    | some srcVal =>
      have husedTerm : run.original.val_types.val[used.val]? = some .Term := by
        have h1 := replay.aliasTypes src
        rw [run.resolved_of_fixed_aliases replay.tableFit replay.tableWithin replay.fixedAliases,
          run.completed_replacement replay.tableFit replay.tableWithin, husedRaw] at h1
        obtain ⟨added, hExt⟩ := run.function_frame.2.1
        rw [← hExt, List.getElem?_append_left hsrcLt, List.getElem?_append_left husedLt] at h1
        exact h1.symm.trans hsrcTerm
      have hboxed : (∀ b, srcVal ≠ .f64 b) ∧ (∀ n, srcVal ≠ .i64 n) := by
        obtain ⟨table, atTable, width⟩ := replay.sourceFacts.table
        obtain ⟨process, args, history⟩ := related.reachable_history_at inModule rowAt inRow pc
        obtain ⟨_, sameRead, scope⟩ := related.original_representative inModule rowAt opcodeAt pc entry visited
          hsrcUse hsubRead replay.verified replay.codeFit replay.rowsFit replay.edgesFit typesFit replay.tableFit husedLt
        have claim := PeepholeFactRowsExtend.original_read (entry.value_facts_extend visited)
          atTable (width.symm ▸ husedLt) hfact
        have hneAny : fact ≠ .Any := by
          cases kind with
          | box => cases readsBoxed
          | unbox => rw [hunboxF rfl]; intro h; cases h
          | fromTerm => rcases hfromF rfl with ⟨lo, hi, rfl⟩ | rfl <;> (intro h; cases h)
        exact replay.floatFailElideBoxed atTable claim hneAny husedTerm
          ⟨rfl, used, process, args, s.stack, s, rfl, reachable, history, scope, sameRead.symm.trans hsrcRead⟩
      have hgamma := related.original_slot_fact replay.sourceFacts inModule rowAt opcodeAt pc entry visited
        hsrcUse hsubRead husedLt hfact hsrcRead replay.verified replay.codeFit replay.rowsFit replay.edgesFit replay.tableFit
      have ⟨outBits, hprimEval⟩ : ∃ b : UInt64,
          Spec.Prim.eval runtime s.currentModule s.process kind.primitive [srcVal] = .values [.f64 b] s.process := by
        cases kind with
        | box => cases readsBoxed
        | unbox =>
          have hf := hunboxF rfl
          subst hf
          cases srcVal <;> simp [FactsProofs.gamma, factValue] at hgamma
          case bool b => cases b <;> simp [FactsProofs.gamma, factValue] at hgamma
          case floatBits b => exact ⟨b, rfl⟩
          case f64 b => exact (hboxed.1 b rfl).elim
        | fromTerm =>
          rcases hfromF rfl with ⟨lo, hi, rfl⟩ | rfl
          · cases srcVal <;> simp [FactsProofs.gamma, factValue] at hgamma
            case bool b => cases b <;> simp [FactsProofs.gamma, factValue] at hgamma
            case int z =>
              obtain ⟨b, hb⟩ := integerFloatBits_isSome_of_i64 hgamma.1 hgamma.2
              exact ⟨b, by simp [Spec.Prim.eval, FloatConversion.primitive, hb]⟩
            case i64 n => exact (hboxed.2 n rfl).elim
          · cases srcVal <;> simp [FactsProofs.gamma, factValue] at hgamma
            case bool b => cases b <;> simp [FactsProofs.gamma, factValue] at hgamma
            case floatBits b => exact ⟨b, rfl⟩
            case f64 b => exact (hboxed.1 b rfl).elim
      have hsrcStep : step runtime source s = .next []
          (s.advance.withRegs (s.frame.regs.write (CoreToFullSsa.slot linked.original.entry.params.val dst) (.f64 outBits))) :=
        prim_step_with_result hloadS
          (by rw [hsrcSlots.2.1]; simp only [List.mapM_cons, List.mapM_nil, hsrcRead, Option.bind_some, Option.pure_def]; rfl)
          (by rw [hsrcSlots.1]; exact hprimEval) (by rw [hsrcSlots.2.2])
      have htgtStep : step runtime target t = .next []
          (t.advance.withRegs (t.frame.regs.write (CoreToFullSsa.slot linked.original.entry.params.val dst) (.f64 outBits))) := by
        have hmodEq : t.currentModule = s.currentModule := same.moduleAtom
        have hprocEq : t.process = s.process := same.process
        exact prim_step_with_result htgtPrim
          (by rw [htgtArgs]; simp only [List.mapM_cons, List.mapM_nil, hsrcAgree, hsrcRead, Option.bind_some, Option.pure_def]; rfl)
          (by rw [htgtOp, hmodEq, hprocEq]; exact hprimEval) (by rw [htgtSlots])
      have defines : dst ∈ verifierDestinations (.Prim destinations kind.opcode arguments (some fail)) := by
        simp [verifierDestinations, oneDst]
      have htgtFresh : PeepholeFreshAt linked
          (t.advance.withRegs (t.frame.regs.write (CoreToFullSsa.slot linked.original.entry.params.val dst) (.f64 outBits))) :=
        linked.scoped_original_destination replay.verified replay.codeFit replay.rowsFit rowAt opcodeAt defines
          piece (offset := 0) rfl (by simpa only [targetModule, targetPosition, Nat.add_zero] using htgtPrim)
          (by simpa only [Nat.add_zero] using targetPosition) htgtSlots freshRegisters
      exact related.replay_singleton_write inModule rowAt opcodeAt pc (hsrcPrim ▸ lowered) defines hsrcSlots.2.2 piece
        replay.verified replay.codeFit replay.rowsFit replay.tableFit replay.aliasDominance hsrcStep htgtStep htgtFresh

/-- The raw comparison path never requests new operands. -/
private theorem peephole_raw_comparison {f after : ssa.SsaFunction} {facts learned : opt.facts.Facts} {fi : Usize}
    {lits : Slice ssa.LitNode} {before final : opt.fold.PeepholeState}
    {instruction : ssa.SsaInstr} {previous output : alloc.vec.Vec ssa.SsaInstr}
    (equality : Bool) {dst left right : ssa.ValId}
    (substituted : opt.ir.instr_subst_uses instruction before.subst.deref =
      ok (if equality then .CmpEq dst left right else .CmpLt dst left right))
    (typed : f.val_types.val[left.val]? = some .I64)
    (ran : opt.fold.peephole_instr f facts fi lits instruction before previous =
      ok (after, learned, final, output)) :
    output.val = previous.val ++ [if equality then .CmpEq dst left right else .CmpLt dst left right] := by
  have kind : opt.fold.ty f left = ok .I64 := by
    simpa only [opt.fold.ty, lift, bind_ok] using
      (vector_index.mpr (by simpa only [BeamcProofs.Ssa.cast_usize] using typed) :
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.ValType) f.val_types
          (UScalar.cast .Usize left) = ok .I64)
  have guard : ssa.ValType.Insts.CoreCmpPartialEqValType.eq .I64 .Term = ok false := by
    simp [ssa.ValType.Insts.CoreCmpPartialEqValType.eq, ssa.ValType.read_discriminant]
  cases equality
  all_goals
    simp only [Bool.false_eq_true, ↓reduceIte] at substituted ⊢
    simp only [opt.fold.peephole_instr, substituted, kind, guard, bind_ok, Bool.false_eq_true,
      ↓reduceIte] at ran
    rw [BeamcProofs.Ssa.bind_eq_ok] at ran
    obtain ⟨prepared, ready, ran⟩ := ran
    cases Result.ok_injective ready
    change Std.bind (alloc.vec.Vec.push previous _) _ = _ at ran
    rw [BeamcProofs.Ssa.bind_eq_ok] at ran
    obtain ⟨emitted, pushed, done⟩ := ran
    cases Result.ok_injective done
    exact BeamcProofs.Ssa.push_ok _ _ _ pushed

private theorem lowered_comparison_lhs_type {f : ssa.SsaFunction} {base : Nat}
    {entry : List ssa.ValId} {link : CoreToFullSsa.Link} {body : PrimBlock}
    (equality : Bool) {dst lhs rhs : ssa.ValId}
    (lowered : CoreToFullSsa.instr f base entry (if equality then .CmpEq dst lhs rhs else .CmpLt dst lhs rhs)
      link = some (.prim body)) : f.val_types.val[lhs.val]? = some .I64 := by
  cases equality
  all_goals
    simp only [Bool.false_eq_true, ↓reduceIte, CoreToFullSsa.instr] at lowered
    change (if (match f.val_types.val[lhs.val]? with | some .I64 => true | _ => false) &&
      _ then _ else none) = _ at lowered
    generalize tyAt : f.val_types.val[lhs.val]? = ty at lowered
    cases ty with
    | none => cases lowered
    | some tag => cases tag <;> first | rfl | cases lowered

private theorem PeepholeReplay.raw_comparison_retained {linked : LinkedPeephole run coordinates source target external}
    {runtime : Runtime World} (replay : PeepholeReplay linked runtime) {t s : State World}
    (aligned : PeepholeAlignedStep linked runtime t s) {row : U32} {block : ssa.SsaBlock} {column : Nat}
    (equality : Bool) {dst lhs rhs : ssa.ValId} {body : PrimBlock}
    (moduleAt : s.currentModule = run.original.mod_atom.val)
    (rowAt : run.original.blocks.val[row.val]? = some block)
    (atInstruction : block.instrs.val[column]? = some (if equality then .CmpEq dst lhs rhs else .CmpLt dst lhs rhs))
    (pc : s.frame.point.pc = blockPc run.original run.replacement.referenceBase row.val + column)
    (lowered : CoreToFullSsa.instr run.original run.replacement.referenceBase linked.original.entry.params.val
      (if equality then .CmpEq dst lhs rhs else .CmpLt dst lhs rhs) linked.original.link = some (.prim body)) :
    RetainedPrimitiveAt linked s := by
  obtain ⟨count, chunkStart, paired, _, boundary, ranPrefix⟩ := aligned
  have inside := (List.getElem?_eq_some_iff.mp atInstruction).1
  let here : Licm.SourcePoint run.original := ⟨row, block, rowAt, column, inside.le⟩
  obtain ⟨first, rest, piece, _⟩ := boundary.instruction_chunk moduleAt rowAt atInstruction pc
  obtain ⟨_, _, history⟩ := paired.history_at moduleAt rowAt inside.le pc
  obtain ⟨_, entry, site⟩ := linked.visited_chunk history replay.rowsFit rowAt inside.le piece pc
  have raw := lowered_comparison_lhs_type equality lowered
  have sourceFits := (List.getElem?_eq_some_iff.mp raw).1
  have updated : run.updated.val_types.val[lhs.val]? = some .I64 := by
    obtain ⟨_, types⟩ := run.function_frame.2.1
    rwa [← types, List.getElem?_append_left sourceFits]
  let instruction := if equality then ssa.SsaInstr.CmpEq dst lhs rhs else .CmpLt dst lhs rhs
  have keep {start cursor after : PeepholeRowState}
      (fromRow : PeepholeRowEntry run row start)
      (visited : PeepholeRow input.literals.deref fi block.instrs 0#usize start column cursor)
      (ran : opt.fold.peephole_instr cursor.fn cursor.facts fi input.literals.deref instruction
        cursor.origins cursor.output = ok (after.fn, after.facts, after.origins, after.output)) :
      ∃ staged, after.output.val = cursor.output.val ++ [staged] ∧
        opt.ir.instr_subst_uses instruction cursor.origins.subst.deref = ok staged := by
    have aliases := fromRow.snapshot_resolves rowAt visited inside.le replay.verified replay.codeFit
      replay.tableFit replay.tableWithin replay.fixedAliases
    have validLhs : lhs ∈ verifierInstructionUses instruction := by
      cases equality <;> exact List.mem_cons_self
    have inScope := ReferenceFunctionCode.verifier_use_in_scope linked.original replay.verified replay.codeFit
      replay.edgesFit rowAt atInstruction validLhs
    have representation := linked.representative_width replay.verified replay.codeFit replay.rowsFit replay.edgesFit
      replay.tableFit (use := here) fromRow visited inScope
    have shape := ran
    unfold opt.fold.peephole_instr at shape
    rw [BeamcProofs.Ssa.bind_eq_ok] at shape
    obtain ⟨staged, remap, _⟩ := shape
    have decoded : ∃ left right, opt.ir.r lhs cursor.origins.subst.deref = ok left ∧
        staged = (if equality then .CmpEq dst left right else .CmpLt dst left right) := by
      cases equality <;>
        simp only [instruction, Bool.false_eq_true, ↓reduceIte, opt.ir.instr_subst_uses,
          BeamcProofs.Ssa.bind_eq_ok] at remap ⊢
      all_goals
        obtain ⟨left, leftAt, right, _, done⟩ := remap
        exact ⟨left, right, leftAt, (Result.ok_injective done).symm⟩
    obtain ⟨left, right, leftRead, rfl⟩ := decoded
    have physical := Gvn.production_operand_replacement leftRead
    have isRaw := (aliases.preserves_types replay.aliasTypes leftRead).symm.trans updated
    have cursorBound : left.val < cursor.fn.val_types.val.length := by
      rw [physical]
      -- The snapshot representative is already fixed in the final table.
      have fixed := fromRow.lookup_is_final_of_scope rowAt visited inside.le linked.original replay.rowsFit
        replay.verified replay.codeFit lhs inScope
      have same : replacementId cursor.origins.subst.deref lhs = replacementId run.resolved lhs := by
        rw [run.resolved_of_fixed_aliases replay.tableFit replay.tableWithin replay.fixedAliases,
          run.completed_replacement replay.tableFit replay.tableWithin lhs, fixed]
        simp only [replacementId, BeamcProofs.Ssa.deref_val]
        rfl
      exact same.symm ▸ representation
    obtain ⟨suffix, types⟩ := (fromRow.type_prefixes rowAt visited inside.le).2
    have typed : cursor.fn.val_types.val[left.val]? = some .I64 := by
      simpa only [← types, List.getElem?_append_left cursorBound] using isRaw
    exact ⟨_, peephole_raw_comparison equality remap typed ran, remap⟩
  obtain ⟨original, cursor, after, found, visited, ran, preceding, written⟩ := site.origin
  cases Option.some.inj (found.symm.trans atInstruction)
  obtain ⟨staged, append, _⟩ := keep entry visited ran
  have chunk := List.append_cancel_left (written.symm.trans (preceding ▸ append))
  refine ⟨row, block, column, instruction, staged, body, moduleAt, rowAt, atInstruction, pc, lowered,
    piece.trans (congrArg some chunk), ?_⟩
  intro _ _ _ actualEntry actualVisit executed written
  obtain ⟨actual, contents, remapped⟩ := keep actualEntry actualVisit executed
  have equal := List.cons.inj (List.append_cancel_left (contents.symm.trans written))
  rwa [← equal.1]

private theorem PeepholeReplay.arithmetic_matches {linked : LinkedPeephole run coordinates source target external}
    {runtime : Runtime World} (replay : PeepholeReplay linked runtime) {t s : State World}
    (aligned : PeepholeAlignedStep linked runtime t s) (arithmetic : ArithmeticPrimitiveAt run coordinates s) :
    MatchedMachineResult (fun next compared =>
      ProgramReachable runtime source next → PairedPeephole linked runtime next compared)
      (step runtime source s) (step runtime target t) := by
  obtain ⟨_, ⟨code⟩⟩ := arithmetic
  obtain ⟨count, chunkStart, paired, reached, boundary, ran⟩ := aligned
  have sameCount := boundary.arithmetic_prefix code
  subst count
  obtain ⟨atLast, value, executes, lastPc, frame, effect, preserves, sourceStep, targetStep⟩ :=
    (replay.arithmetic_reads paired reached code).execute paired replay.verified replay.codeFit replay.tableFit
  have equal := segment_same_end executes ran
  subst t
  have inside := (List.getElem?_eq_some_iff.mp code.sourceAt).1
  have initialWidth := (code.entry.type_prefixes code.rowAt code.reached inside.le).1
  have defines := arithmetic_instruction_destination code.op code.dst code.sourceLeft code.sourceRight
  have boxed := code.source_result_type replay.verified replay.codeFit
  obtain ⟨first, rest, shape⟩ := List.exists_cons_of_ne_nil
    (show code.constants.map (fun (id, n) => ssa.SsaInstr.ConstSmall id n) ++
      [arithmeticInstruction code.op code.temporary code.lhs code.rhs, .BoxI64 code.dst code.temporary] ≠ [] by simp)
  have width := congrArg List.length shape
  simp only [List.length_append, List.length_map, List.length_cons, List.length_nil, Nat.zero_add] at width
  have lastPosition : atLast.frame.point.pc + 1 = chunkStart.frame.point.pc + (first :: rest).length := by
    have measured := code.countAt
    simp only [List.length_cons]
    omega
  have hidden : ∀ slot ∈ code.writes linked, linked.omittedRegister slot = true := by
    intro physical written
    obtain ⟨id, rfl, fresh⟩ := code.fresh_writes written
    exact linked.omitted_fresh (initialWidth.length_le.trans fresh)
  have kept : ∀ id, ReferenceValueInScope linked.original id s.frame.point.pc →
      CoreToFullSsa.slot linked.original.entry.params.val (replacementId run.resolved id) ∉ code.writes linked := by
    intro id scope written
    obtain ⟨changed, physical, fresh⟩ := code.fresh_writes written
    have same := CoreToFullSsa.slot_injective _ physical
    let point : Licm.SourcePoint run.original := ⟨code.row, code.block, code.rowAt, code.column, inside.le⟩
    have available : ReferenceValueInScope linked.original id (point.pc run.replacement.referenceBase) := by
      change ReferenceValueInScope linked.original id
        (blockPc run.original run.replacement.referenceBase code.row.val + code.column)
      rwa [← code.pc]
    have bound := linked.representative_width replay.verified replay.codeFit replay.rowsFit replay.edgesFit
      replay.tableFit (use := point) code.entry code.reached available
    exact Nat.not_lt_of_ge (same ▸ fresh) bound
  have witness := paired
  obtain ⟨active, _, _, _, _, _, fresh⟩ := witness
  have selected := selected_at_coordinate active code.moduleAt code.rowAt inside.le code.pc
  have targetRows : run.updated.blocks.val.length < 2 ^ 32 := run.function_frame.2.2.1.symm ▸ replay.rowsFit
  exact paired.replay_chunk_write code.moduleAt code.rowAt code.sourceAt code.pc
    (boxed_arithmetic_lowering boxed) defines rfl (code.piece.trans (congrArg some shape))
    replay.verified replay.codeFit replay.rowsFit replay.tableFit replay.aliasDominance effect frame lastPosition
    hidden kept sourceStep targetStep
    (preserves targetRows replay.sourceFacts.table replay.integerLiteral (fresh selected)).2

private theorem retained_prefix_opcode {instruction staged : ssa.SsaInstr} {aliases : Slice ssa.ValId}
    (mapped : opt.ir.instr_subst_uses instruction aliases = ok staged)
    (possible : PeepholeOperandPrefix staged) : PeepholeOperandPrefix instruction := by
  cases instruction
  case' RecvWait timeout _ => cases timeout
  case' Add _ _ _ exit => cases exit
  case' Sub _ _ _ exit => cases exit
  case' Mul _ _ _ exit => cases exit
  case' Prim _ prim _ exit => cases prim <;> cases exit
  all_goals
    simp only [opt.ir.instr_subst_uses, lift, alloc.vec.Vec.deref_mut, bind_ok,
      BeamcProofs.Ssa.bind_eq_ok] at mapped
    repeat' first
      | obtain ⟨_, _, mapped⟩ := mapped
      | change Std.bind (opt.ir.r_all _ aliases) _ = _ at mapped
        rw [BeamcProofs.Ssa.bind_eq_ok] at mapped
    cases Result.ok_injective mapped
    exact possible

private theorem retained_prefix_no_failure {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {link : CoreToFullSsa.Link} {instruction : ssa.SsaInstr} {body : PrimBlock}
    (possible : PeepholeOperandPrefix instruction)
    (lowered : CoreToFullSsa.instr f base entry instruction link = some (.prim body)) :
    body.failBlock = none := by
  have arithmetic {op : I64Op} {dst lhs rhs : ssa.ValId}
      (actual : CoreToFullSsa.instr f base entry (arithmeticInstruction op dst lhs rhs) link =
        some (.prim body)) : body.failBlock = none := by
    cases op <;>
      change some (Block.prim ⟨_, [CoreToFullSsa.operand entry lhs, CoreToFullSsa.operand entry rhs],
        [CoreToFullSsa.slot entry dst], none⟩) = some (.prim body) at actual
    all_goals exact (congrArg PrimBlock.failBlock (Block.prim.inj (Option.some.inj actual))).symm
  cases instruction <;> try solve | exact False.elim possible
  case' Add _ _ _ exit => cases exit
  case' Sub _ _ _ exit => cases exit
  case' Mul _ _ _ exit => cases exit
  case' Prim _ prim _ exit =>
    cases prim <;> try solve | exact False.elim possible
    case Cmp =>
      cases exit
      · cases lowered
      · exact False.elim possible
  all_goals
    first
    | exact False.elim possible
    | exact arithmetic (op := .add) lowered
    | exact arithmetic (op := .sub) lowered
    | exact arithmetic (op := .mul) lowered
    | (simp only [CoreToFullSsa.instr] at lowered
       split at lowered
       · obtain ⟨_, _, exactBody⟩ := Option.map_eq_some_iff.mp lowered
         exact (congrArg PrimBlock.failBlock (Block.prim.inj exactBody)).symm
       · cases lowered)

private theorem PeepholeReplay.retained_chunk_matches
    {linked : LinkedPeephole run coordinates source target external} {runtime : Runtime World}
    (replay : PeepholeReplay linked runtime) {s chunkStart t : State World} {count : Nat}
    (paired : PairedPeephole linked runtime s chunkStart)
    (ranPrefix : Segment (step runtime target) chunkStart count [] t)
    {row : U32} {block : ssa.SsaBlock} {column : Nat} {instruction staged : ssa.SsaInstr} {body : PrimBlock}
    (moduleAt : s.currentModule = run.original.mod_atom.val)
    (rowAt : run.original.blocks.val[row.val]? = some block)
    (sourceAt : block.instrs.val[column]? = some instruction)
    (pc : s.frame.point.pc = blockPc run.original run.replacement.referenceBase row.val + column)
    (lowered : CoreToFullSsa.instr run.original run.replacement.referenceBase linked.original.entry.params.val
      instruction linked.original.link = some (.prim body))
    {constants : List (ssa.ValId × I64)} (length : count = constants.length)
    (piece : (coordinates.chunks row.val)[column]? =
      some (constants.map (fun (id, n) => ssa.SsaInstr.ConstSmall id n) ++ [staged]))
    {start cursor after : PeepholeRowState} (entry : PeepholeRowEntry run row start)
    (visited : PeepholeRow input.literals.deref fi block.instrs 0#usize start column cursor)
    (ran : opt.fold.peephole_instr cursor.fn cursor.facts fi input.literals.deref instruction
      cursor.origins cursor.output = ok (after.fn, after.facts, after.origins, after.output))
    (written : after.output.val = cursor.output.val ++
      (constants.map (fun (id, n) => ssa.SsaInstr.ConstSmall id n) ++ [staged]))
    (mapped : opt.ir.instr_subst_uses instruction cursor.origins.subst.deref = ok staged)
    (fresh : ∀ item ∈ constants, cursor.fn.val_types.val.length ≤ item.1.val)
    (allowed : constants = [] ∨ PeepholeOperandPrefix staged)
    (freshAtLast : PeepholeFreshAt linked t) :
    MatchedMachineResult (fun next compared =>
      ProgramReachable runtime source next → PairedPeephole linked runtime next compared)
      (step runtime source s) (step runtime target t) := by
  subst count
  have inside := (List.getElem?_eq_some_iff.mp sourceAt).1
  have guard : (constants.map (fun (id, n) => ssa.SsaInstr.ConstSmall id n)).length = 0 ∨ body.failBlock = none := by
    rcases allowed with rfl | allowed
    · exact .inl rfl
    · exact .inr (retained_prefix_no_failure (retained_prefix_opcode mapped allowed) lowered)
  let point : Licm.SourcePoint run.original := ⟨row, block, rowAt, column, inside.le⟩
  have selected (active : ReplacementActivation run.replacement source target runtime s) :
      active.start = ⟨run.original.mod_atom.val, run.replacement.referenceBase⟩ :=
    selected_at_coordinate active moduleAt rowAt inside.le pc
  have sourceTypes := (entry.type_prefixes rowAt visited inside.le).1.length_le
  have agreement := paired
  obtain ⟨_, _, _, _, same, _⟩ := agreement
  have targetMod : chunkStart.currentModule = run.updated.mod_atom.val :=
    same.moduleAtom.trans (moduleAt.trans (congrArg UScalar.val linked.linked.moduleAtom).symm)
  have targetPc : chunkStart.frame.point.pc =
      blockPc run.updated run.replacement.referenceBase row.val + coordinates.column row.val column + 0 := by
    have atTarget := congrArg Point.pc same.point
    change chunkStart.frame.point.pc = coordinates.layout s.currentModule s.frame.point.pc at atTarget
    rw [atTarget, moduleAt, pc, coordinates.address rowAt inside.le, Nat.add_zero]
  obtain ⟨last, prefixRan, frame, effect⟩ := linked.constant_prefix_effect rowAt piece constants
    (fun {index item} atConstant => by
      rw [Nat.zero_add, List.getElem?_append_left (by
        rw [List.length_map]
        exact (List.getElem?_eq_some_iff.mp atConstant).1), List.getElem?_map, atConstant]
      rfl) runtime chunkStart targetMod targetPc
  have exactEnd := segment_same_end prefixRan ranPrefix
  subst t
  let slots := constants.map (fun item => CoreToFullSsa.slot linked.original.entry.params.val item.1)
  have hidden : ∀ physical ∈ slots, linked.omittedRegister physical = true := by
    intro physical changed
    obtain ⟨item, member, rfl⟩ := List.mem_map.mp changed
    exact linked.omitted_fresh (sourceTypes.trans (fresh item member))
  have kept : ∀ id, ReferenceValueInScope linked.original id s.frame.point.pc →
      CoreToFullSsa.slot linked.original.entry.params.val (replacementId run.resolved id) ∉ slots := by
    intro id available changed
    obtain ⟨item, member, sameSlot⟩ := List.mem_map.mp changed
    have same := CoreToFullSsa.slot_injective _ sameSlot
    have inScope : ReferenceValueInScope linked.original id (point.pc run.replacement.referenceBase) := by
      change ReferenceValueInScope linked.original id (blockPc run.original run.replacement.referenceBase row.val + column)
      rwa [← pc]
    have below := linked.representative_width replay.verified replay.codeFit replay.rowsFit replay.edgesFit
      replay.tableFit (use := point) entry visited inScope
    exact Nat.not_lt_of_ge (same ▸ fresh item member) below
  obtain ⟨_, finalRow, _, targetRow, _, _⟩ := (coordinates.row rowAt).code
  have terminalAt : (constants.map (fun (id, n) => ssa.SsaInstr.ConstSmall id n) ++ [staged])[constants.length]? = some staged := by
    rw [List.getElem?_append_right (by simp), List.length_map, Nat.sub_self]
    rfl
  obtain ⟨_, foundAt, _⟩ := coordinates.instruction_at rowAt targetRow piece terminalAt
  have finalPc := congrArg (fun state : State World => state.frame.point.pc) frame
  change last.frame.point.pc = chunkStart.frame.point.pc + constants.length at finalPc
  have anchoredFresh : PeepholeFreshAt linked (chunkStart.withRegs last.frame.regs) := by
    intro id value fresh fact here read
    change ReferenceValueInScope linked.updated id chunkStart.frame.point.pc at here
    rw [targetPc, Nat.add_zero] at here
    have live := ReferenceFunctionCode.scope_through_row_prefix linked.updated targetRow (List.getElem?_eq_some_iff.mp foundAt).1.le
      (Nat.le_add_right _ _) here
    exact freshAtLast fresh fact (by rwa [finalPc, targetPc, Nat.add_zero, Nat.add_assoc]) read
  have state := paired.with_hidden_prefix_regs selected effect hidden kept anchoredFresh
  have lastAt : (chunkStart.withRegs last.frame.regs).atPc
      ((chunkStart.withRegs last.frame.regs).frame.point.pc +
        (constants.map (fun (id, n) => ssa.SsaInstr.ConstSmall id n)).length) = last := by
    rw [List.length_map, frame]
    rfl
  have driven := state.replay_retained_at_end moduleAt rowAt sourceAt pc lowered piece guard entry visited
    ran written mapped (reference_type_reads_bounded rowAt sourceAt replay.verified replay.codeFit)
    replay.aliasTypes replay.verified replay.codeFit replay.rowsFit replay.edgesFit replay.tableFit
    replay.fixedAliases replay.aliasDominance (by rwa [lastAt])
  rwa [lastAt] at driven


set_option maxHeartbeats 900000 in
private theorem literal_conversion_of_chunk
    {literals : Slice ssa.LitNode} {f after loweredIn : ssa.SsaFunction} {facts learned : opt.facts.Facts}
    {before final : opt.fold.PeepholeState} {previous output : alloc.vec.Vec ssa.SsaInstr}
    {instruction staged opcode : ssa.SsaInstr} {constants : List (ssa.ValId × I64)} {body : PrimBlock}
    {base : Nat} {entry : List ssa.ValId} {link : CoreToFullSsa.Link}
    (lowered : CoreToFullSsa.instr loweredIn base entry instruction link = some (.prim body))
    (notLegacy : ∀ (equality : Bool) (dst lhs rhs : ssa.ValId), instruction ≠ (if equality then .CmpEq dst lhs rhs else .CmpLt dst lhs rhs))
    (substituted : opt.ir.instr_subst_uses instruction before.subst.deref = ok staged)
    (ran : opt.fold.peephole_instr f facts fi literals instruction before previous =
      ok (after, learned, final, output))
    (written : output.val = previous.val ++
      (constants.map (fun (id, n) => ssa.SsaInstr.ConstSmall id n) ++ [opcode]))
    (changed : PeepholeOpcodeChange constants staged opcode) :
    constants = [] ∧ PeepholeLiteralConversion instruction opcode := by
  cases instruction
  case' CmpEq dst lhs rhs => exact (notLegacy true dst lhs rhs rfl).elim
  case' CmpLt dst lhs rhs => exact (notLegacy false dst lhs rhs rfl).elim
  case' RecvWait timeout _ => cases timeout
  case' Prim _ prim _ failure => cases prim <;> cases failure
  all_goals
    have mapped := substituted
    simp only [opt.ir.instr_subst_uses, lift, alloc.vec.Vec.deref_mut, bind_ok,
      BeamcProofs.Ssa.bind_eq_ok] at mapped
    repeat' first
      | obtain ⟨_, _, mapped⟩ := mapped
      | change Std.bind (opt.ir.r_all _ before.subst.deref) _ = _ at mapped
        rw [BeamcProofs.Ssa.bind_eq_ok] at mapped
    cases Result.ok_injective mapped
  case UnboxI64 dst src failure =>
    cases opcode <;> try solve | exact False.elim changed
    case ConstSmall actual number =>
      have empty : constants = [] := changed.2
      subst constants
      simp only [List.map_nil, List.nil_append] at written
      obtain ⟨_, _, _, _, selected⟩ := peephole_unbox_i64 ran
      cases selected with
      | «alias» _ _ _ =>
        have width := congrArg List.length written
        simp at width
      | literal _ emitted =>
        have same := List.append_cancel_left (emitted.symm.trans written)
        cases same
        exact ⟨rfl, .integer⟩
      | preserve _ emitted =>
        cases List.append_cancel_left (emitted.symm.trans written)
  all_goals
    cases opcode <;> simp only [PeepholeOpcodeChange, PeepholeLiteralOrComparison,
      true_and] at changed
  all_goals first
    | (change (none : Option Block) = some (Block.prim body) at lowered; cases lowered)
    | (rcases changed with rfl
       simp only [List.map_nil, List.nil_append] at written
       first
       | (obtain ⟨destinations, src, arguments⟩ :=
            peephole_float_literal_shape (conversion := .unbox) rfl substituted ran written
          exact ⟨rfl, .float (conversion := .unbox) rfl destinations arguments⟩)
       | (obtain ⟨destinations, src, arguments⟩ :=
            peephole_float_literal_shape (conversion := .fromTerm) rfl substituted ran written
          exact ⟨rfl, .float (conversion := .fromTerm) rfl destinations arguments⟩))
    | (rename_i _ op2 _ fail2
       cases op2 <;> cases fail2 <;> simp only [PeepholeOpcodeChange] at changed
       all_goals
         rcases changed with ⟨rfl, rfl, rfl⟩
         simp only [List.map_nil, List.nil_append] at written
         first
         | (obtain ⟨dst, src, used, _, hdst, hsrc, hused, _, _, _⟩ :=
              peephole_float_fail_elide_fact (conversion := .unbox) rfl substituted ran written
            exact ⟨rfl, .floatFailElide (conversion := .unbox) rfl hdst hsrc hused⟩)
         | (obtain ⟨dst, src, used, _, hdst, hsrc, hused, _, _, _⟩ :=
              peephole_float_fail_elide_fact (conversion := .fromTerm) rfl substituted ran written
            exact ⟨rfl, .floatFailElide (conversion := .fromTerm) rfl hdst hsrc hused⟩))

private theorem PeepholeReplay.primitive_matches {linked : LinkedPeephole run coordinates source target external}
    {runtime : Runtime World} (replay : PeepholeReplay linked runtime) {t s : State World}
    (aligned : PeepholeAlignedStep linked runtime t s) (reaches : ProgramReachable runtime target t)
    (primitive : PeepholePrimitiveAt linked s) :
    MatchedMachineResult (fun next compared =>
      ProgramReachable runtime source next → PairedPeephole linked runtime next compared)
      (step runtime source s) (step runtime target t) := by
  classical
  by_cases retained : RetainedPrimitiveAt linked s
  · obtain ⟨row, block, column, instruction, staged, body, inModule, rowAt, instructionAt, pc, lowered, piece, kept⟩ := retained
    obtain ⟨count, chunkStart, paired, _, boundary, ranPrefix⟩ := aligned
    have countAt := boundary.singleton_prefix rowAt instructionAt pc piece
    subst count
    cases ranPrefix
    exact paired.replay_retained_primitive inModule rowAt instructionAt pc lowered piece kept
      (reference_type_reads_bounded rowAt instructionAt replay.verified replay.codeFit) replay.aliasTypes
      replay.verified replay.codeFit replay.rowsFit replay.edgesFit replay.tableFit replay.fixedAliases replay.aliasDominance
  have alignedWitness := aligned
  obtain ⟨count, chunkStart, paired, chunkReached, boundary, ranPrefix⟩ := alignedWitness
  obtain ⟨row, block, column, instruction, body, inModule, rowAt, instructionAt, pc, lowered⟩ := primitive
  have inside := (List.getElem?_eq_some_iff.mp instructionAt).1
  obtain ⟨first, rest, piece, countAt⟩ := boundary.instruction_chunk inModule rowAt instructionAt pc
  obtain ⟨_, _, history⟩ := paired.history_at inModule rowAt inside.le pc
  obtain ⟨_, entry, site⟩ := linked.visited_chunk history replay.rowsFit rowAt inside.le piece pc
  obtain ⟨original, cursor, after, found, visited, ran, previous, output⟩ := site.origin
  cases Option.some.inj (found.symm.trans instructionAt)
  have written : after.output.val = cursor.output.val ++ (first :: rest) := previous ▸ output
  rcases peephole_chunk_change ran written (List.cons_ne_nil _ _) with expanded | arithmetic | floatDiv
  · obtain ⟨constants, terminal, shape, fresh, _, staged, remap, allowed, kept | changed⟩ := expanded
    · subst terminal
      have width := congrArg List.length shape
      simp only [List.length_cons, List.length_append, List.length_map, List.length_nil, Nat.zero_add] at width
      have prefixLength : count = constants.length := by omega
      have outputAt := written.trans (congrArg (fun code => cursor.output.val ++ code) shape)
      have capacity := block.instrs.slice.property
      let index : Usize := UScalar.ofNatCore column
        (Nat.lt_of_lt_of_le inside (Nat.le_trans capacity (by simp only [Usize.max, Usize.numBits]; exact Nat.sub_le ..)))
      have indexAt : index.val = column := UScalar.ofNatCore_val_eq ..
      have reached := PeepholeRow.next (indexAt.symm ▸ visited) (indexAt.symm ▸ instructionAt) ran
      have bound : index.val + 1 ≤ block.instrs.val.length := by rw [indexAt]; exact inside
      have afterWithin := (entry.type_prefixes rowAt reached bound).2.length_le
      obtain ⟨_, sameTypes, _⟩ := Gvn.production_substitution_frame run.applied
      have finalWithin : run.updated.val_types.val.length ≤ 2 ^ 32 := by
        rw [congrArg ssa.SsaFunction.val_types sameTypes]
        exact replay.tableFit
      exact replay.retained_chunk_matches paired ranPrefix inModule rowAt instructionAt pc lowered
        prefixLength (piece.trans (congrArg some shape)) entry visited ran outputAt remap
        (fun item present => (fresh (afterWithin.trans finalWithin) item present).1) allowed
        (replay.aligned_fresh aligned (fun active => selected_at_coordinate active inModule rowAt inside.le pc))
    · have noLegacy (equality : Bool) (dst lhs rhs : ssa.ValId)
          (same : instruction = (if equality then .CmpEq dst lhs rhs else .CmpLt dst lhs rhs)) : False :=
        retained (replay.raw_comparison_retained aligned equality inModule rowAt
          (same ▸ instructionAt) pc (same ▸ lowered))
      obtain ⟨empty, conversion⟩ := literal_conversion_of_chunk lowered
        (fun equality dst lhs rhs => noLegacy equality dst lhs rhs)
        remap ran (written.trans (congrArg (fun code => cursor.output.val ++ code) shape)) changed
      simp only [empty, List.map_nil, List.nil_append] at shape
      exact replay.literal_matches aligned reaches ⟨row, block, column, instruction, terminal,
        inModule, rowAt, instructionAt, pc, piece.trans (congrArg some shape), conversion⟩
  · obtain ⟨op, dst, lhs, rhs, temporary, remapped, last⟩ := arithmetic
    exact replay.arithmetic_matches aligned ⟨count, arithmetic_code_at inModule rowAt pc
      piece countAt entry site instructionAt remapped last replay.tableFit⟩
  · obtain ⟨_, hsub0, _, _, _, _, _, _, _, _, _, rfl, _⟩ := floatDiv
    exact (float_div_not_lowered hsub0 lowered).elim

private theorem peephole_matched_done {linked : LinkedPeephole run coordinates source target external}
    {runtime : Runtime World} {t s : State World} {trace : Trace} {exit : Final}
    (matched : MatchedMachineResult (fun next compared =>
      ProgramReachable runtime source next → PairedPeephole linked runtime next compared)
      (step runtime source s) (step runtime target t))
    (done : step runtime target t = .done trace exit) :
    step runtime source s = .done trace exit := by
  rw [done] at matched
  generalize step runtime source s = actual at matched ⊢
  cases matched
  rfl

private theorem PeepholeAlignedStep.matched_next {linked : LinkedPeephole run coordinates source target external}
    {runtime : Runtime World} {t s t' : State World} {trace : Trace}
    (aligned : PeepholeAlignedStep linked runtime t s)
    (matched : MatchedMachineResult (fun next compared =>
      ProgramReachable runtime source next → PairedPeephole linked runtime next compared)
      (step runtime source s) (step runtime target t))
    (continued : step runtime target t = .next trace t') :
    ∃ s', step runtime source s = .next trace s' ∧ PairedPeephole linked runtime s' t' := by
  obtain ⟨_, _, ⟨_, _, reachable, _, _, _⟩, _, _, _⟩ := aligned
  rw [continued] at matched
  generalize sourceExec : step runtime source s = actual at matched
  cases matched with
  | next preserved => exact ⟨_, rfl, preserved (.next reachable sourceExec)⟩

private theorem PeepholeReplay.source_prefix {linked : LinkedPeephole run coordinates source target external}
    {runtime : Runtime World} (replay : PeepholeReplay linked runtime) {t s : State World}
    (paired : PairedPeephole linked runtime s t) (reached : ProgramReachable runtime target t) :
    ∃ count atChunk prefixLength, Segment (step runtime source) s count [] atChunk ∧
      PairedPeephole linked runtime atChunk t ∧ PeepholeSourceAtChunk linked runtime atChunk prefixLength := by
  have activePair := paired
  obtain ⟨active, _, _, _, _, _⟩ := activePair
  by_cases selected : active.start = ⟨run.original.mod_atom.val, run.replacement.referenceBase⟩
  · obtain ⟨process, args, _, history, _, _⟩ := linked.selected_activation active selected
    obtain ⟨_, walked, _⟩ := history.functionRun.reaching
    obtain ⟨point, location, _⟩ := Licm.ReferenceFunctionCode.projects_walk
      linked.original run.built replay.rowsFit walked
    have current : s.currentModule = run.original.mod_atom.val := history.functionRun.inModule
    obtain ⟨count, atChunk, path, pair, moduleAt, following, bounded, ready⟩ :=
      paired.skip_erased_prefix point.atRow point.inRow current location.symm
        (by
          intro state index atErased moduleAt pc empty
          obtain ⟨_, atInstruction, candidate⟩ := coordinates.erased_source_opcode point.atRow empty
          exact replay.erase atErased reached moduleAt point.atRow pc empty atInstruction candidate)
    rcases ready with terminator | ⟨first, rest, found⟩
    · exact ⟨count, atChunk, 0, path, pair, .inr ⟨_, _, _, moduleAt, point.atRow, following, bounded,
        .inl ⟨terminator, rfl⟩⟩⟩
    · exact ⟨count, atChunk, rest.length, path, pair, .inr ⟨_, _, _, moduleAt, point.atRow, following, bounded,
        .inr ⟨first, rest, found, rfl⟩⟩⟩
  · exact ⟨0, s, 0, .nil _, paired, .inl ⟨active, selected, rfl⟩⟩

private theorem PeepholeReplay.reachable_prefix {linked : LinkedPeephole run coordinates source target external}
    {runtime : Runtime World} (replay : PeepholeReplay linked runtime) {t s : State World}
    (reached : ProgramReachable runtime target t) (pair : PairedPeephole linked runtime s t) :
    BeforePairedStep (step runtime target) (PeepholeReachableAligned linked runtime)
      (instructionCount run.updated.blocks.val) t s := by
  obtain ⟨beforeCount, atChunk, count, sourcePath, paired, boundary⟩ := replay.source_prefix pair reached
  cases count with
  | zero => exact ⟨0, t, Nat.zero_le _, .nil _, reached, beforeCount, atChunk, sourcePath,
      0, t, paired, reached, boundary, .nil _⟩
  | succ count =>
    have executed : ∃ next, Segment (step runtime target) t (count + 1) [] next := by
      rcases boundary.classify_positive paired (Nat.zero_lt_succ _) replay.rowsFit replay.tableFit with constants | arithmetic
      · obtain ⟨finish, ran, _, _⟩ := constants.execute paired
        exact ⟨finish, ran⟩
      · obtain ⟨code⟩ := arithmetic
        obtain ⟨finish, _, ran, _, _, _, _, _, _⟩ := (replay.arithmetic_reads paired reached code).execute paired
          replay.verified replay.codeFit replay.tableFit
        exact ⟨finish, ran⟩
    obtain ⟨next, path⟩ := executed
    exact ⟨count + 1, next, boundary.prefix_bound, path, reached.segment path, beforeCount, atChunk, sourcePath,
      count + 1, t, paired, reached, boundary, path⟩

noncomputable def PeepholeReplay.simulation {linked : LinkedPeephole run coordinates source target external}
    {runtime : Runtime World} (replay : PeepholeReplay linked runtime) :
    StutteringSimulation (step runtime target) (step runtime source) := by
  refine simulateWithTargetPrefixes (PeepholeReachableAligned linked runtime)
    (instructionCount run.updated.blocks.val) ?_ ?_ ?_
  · intro t s t' trace ready after
    obtain ⟨reached, skipped, atChunk, prefixPath, ready⟩ := ready
    have continuation : ∃ n earlier s', 0 < n ∧ Segment (step runtime source) atChunk n earlier s' ∧
        PairedPeephole linked runtime s' t' ∧ eraseInternalEvents earlier = eraseInternalEvents trace := by
      rcases ready.classify replay.rowsFit with reduction | matched | primitive
      · obtain ⟨events, s', t'', sourceStep, targetStep, paired⟩ := ready.replay_reduction replay.rowsFit reduction
        obtain ⟨traceEqual, nextEqual⟩ := TracedStep.next.inj (targetStep.symm.trans after)
        subst events t''
        have path : Segment (step runtime source) atChunk 1 trace s' := by
          simpa only [List.append_nil] using Segment.cons sourceStep (Segment.nil _)
        exact ⟨1, trace, s', by decide, path, paired, rfl⟩
      · obtain ⟨resumed, sourceStep, paired⟩ := ready.matched_next (replay.aligned_matches ready matched) after
        refine ⟨1, trace, resumed, by decide, ?_, paired, rfl⟩
        simpa only [List.append_nil] using Segment.cons sourceStep (Segment.nil _)
      · obtain ⟨resumed, sourceStep, paired⟩ := ready.matched_next (replay.primitive_matches ready reached primitive) after
        refine ⟨1, trace, resumed, by decide, ?_, paired, rfl⟩
        simpa only [List.append_nil] using Segment.cons sourceStep (Segment.nil _)
    obtain ⟨count, earlier, s', positive, segment, pair, same⟩ := continuation
    exact ⟨skipped + count, earlier, s', by omega, prefixPath.append segment,
      replay.reachable_prefix (.next reached after) pair, same⟩
  · intro t s trace final ready done
    obtain ⟨reached, skipped, atChunk, prefixPath, ready⟩ := ready
    rcases ready.classify replay.rowsFit with reduction | matched | primitive
    · obtain ⟨_, _, _, _, targetStep, _⟩ := ready.replay_reduction replay.rowsFit reduction
      cases targetStep.symm.trans done
    · have finish := peephole_matched_done (replay.aligned_matches ready matched) done
      exact ⟨skipped, [], trace, atChunk, prefixPath, finish, by simp⟩
    · have finish := peephole_matched_done (replay.primitive_matches ready reached primitive) done
      exact ⟨skipped, [], trace, atChunk, prefixPath, finish, by simp⟩
  · intro t s t' trace _ after
    exact (Licm.reference_step_unblocked linked.targetTranslation after).elim

/-- Package the replay for the exact linked production result. -/
theorem LinkedPeephole.soundUnder
    (linked : LinkedPeephole run coordinates source target external) {runtime : Runtime World}
    (replay : PeepholeReplay linked runtime) : ProgramPipelineSound runtime source target := by
  refine linkedProgramSoundUnder coordinates.layout linked.targetTranslation linked.reference_tables replay.simulation ?_
  intro call process t s valid after before
  have signatures : funSignatures target.funs = funSignatures source.funs := by
    rw [linked.reference_tables.2.1]
    exact coordinates.layout.closure_signatures _
  have validTarget : call.ValidFor target := by
    simpa only [ExportedCall.ValidFor, signatures] using valid
  change BeforePairedStep (step runtime target) (PeepholeReachableAligned linked runtime)
    (instructionCount run.updated.blocks.val)
    (State.initial t process call.args) (State.initial s process call.args)
  exact replay.reachable_prefix (.entry call process t validTarget after)
    (linked.exported_initial_pair replay.verified replay.codeFit replay.tableFit replay.tableWithin
      call process valid before after)

theorem production_peephole_program_pass
    {contract : ProgramPassContract}
    (executed : opt.fold.peephole input fi initial = ok (output, final))
    (before : CoreToFullSsa.program (funIndex := none) input external = some source)
    (entries : ReferenceExternalEntries input external)
    (declarations : Dce.checkClosureDeclarations input output = true)
    (lowered : ∀ (run : PeepholeExecution input output fi initial final) (coordinates : PeepholeCoordinates run),
      ∃ target, CoreToFullSsa.program (funIndex := none) output (coordinates.layout.exports external) = some target)
    (replay : ∀ (run : PeepholeExecution input output fi initial final)
      (coordinates : PeepholeCoordinates run) (target : Program)
      (linked : LinkedPeephole run coordinates source target external) {W : Type} (runtime : Runtime W),
      contract runtime → PeepholeReplay linked runtime) :
    ∃ (exports : Exports) (target : Program) (pass : ProgramPassUnder contract),
      ReferenceExternalEntries output exports ∧ CoreToFullSsa.program (funIndex := none) output exports = some target ∧
      pass.apply source = target := by
  obtain ⟨run⟩ := peephole_execution executed
  obtain ⟨coordinates⟩ := run.coordinates
  obtain ⟨target, after⟩ := lowered run coordinates
  obtain ⟨linked⟩ := linked_peephole coordinates before after entries declarations
  have sound {W : Type} (runtime : Runtime W) (valid : contract runtime) :
      ProgramPipelineSound runtime source target :=
    linked.soundUnder (replay run coordinates target linked runtime valid)
  exact ⟨coordinates.layout.exports external, target, ProgramPassUnder.forProgram sound,
    linked.external_relocation, after, ProgramPassUnder.forProgram_apply sound⟩

/-! ## The resumable hop (P2)

Appended only; nothing above is changed. These expose what the stage needs to hand the
peephole simulation over as a resumable hop (`ProductionOptStageR.ofPeepholeVerified`) instead
of collapsing it into `ProgramPipelineSound`. A stuck target state is at a paired point (the
silent preheader prefix only takes `.next` steps), where the matched row's `MatchedMachineResult`
pairs a stuck target step only with a stuck source step. The `suspended` case of
`PeepholeReplay.simulation` is discharged by `Licm.reference_step_unblocked` (registered under
`OPT-BLOCK`). -/

private theorem PeepholeReplay.ready_stuck {linked : LinkedPeephole run coordinates source target external}
    {runtime : Runtime World} (replay : PeepholeReplay linked runtime) {t s : State World}
    (aligned : PeepholeReachableAligned linked runtime t s) (stuck : step runtime target t = .stuck) :
    ∃ n trace s', Segment (step runtime source) s n trace s' ∧ step runtime source s' = .stuck := by
  obtain ⟨reached, skipped, atChunk, prefixPath, ready⟩ := aligned
  rcases ready.classify replay.rowsFit with reduction | matched | primitive
  · obtain ⟨_, _, _, _, targetStep, _⟩ := ready.replay_reduction replay.rowsFit reduction
    cases targetStep.symm.trans stuck
  · have result := replay.aligned_matches ready matched
    rw [stuck] at result
    generalize found : step runtime source atChunk = sourceResult at result
    cases result
    exact ⟨skipped, [], atChunk, prefixPath, found⟩
  · have result := replay.primitive_matches ready reached primitive
    rw [stuck] at result
    generalize found : step runtime source atChunk = sourceResult at result
    cases result
    exact ⟨skipped, [], atChunk, prefixPath, found⟩

/-- A stuck target related by the peephole simulation is matched by a source stuck after the
source's prefix. -/
theorem PeepholeReplay.simulation_stuck {linked : LinkedPeephole run coordinates source target external}
    {runtime : Runtime World} (replay : PeepholeReplay linked runtime) {t s : State World}
    (related : replay.simulation.related t s) (stuck : step runtime target t = .stuck) :
    ∃ n trace s', Segment (step runtime source) s n trace s' ∧ step runtime source s' = .stuck := by
  change BeforePairedStep (step runtime target) (PeepholeReachableAligned linked runtime)
    (instructionCount run.updated.blocks.val) t s at related
  exact replay.ready_stuck (Licm.BeforePairedStep.stuck_ready related stuck) stuck

/-- The peephole simulation relates the entry states of every valid exported call. -/
theorem PeepholeReplay.simulation_initial {linked : LinkedPeephole run coordinates source target external}
    {runtime : Runtime World} (replay : PeepholeReplay linked runtime)
    (call : ExportedCall) (process : Process World) {t s : Point} (valid : call.ValidFor source)
    (after : call.entry target = some t) (before : call.entry source = some s) :
    replay.simulation.related (State.initial t process call.args) (State.initial s process call.args) := by
  have signatures : funSignatures target.funs = funSignatures source.funs := by
    rw [linked.reference_tables.2.1]
    exact coordinates.layout.closure_signatures _
  have validTarget : call.ValidFor target := by
    simpa only [ExportedCall.ValidFor, signatures] using valid
  change BeforePairedStep (step runtime target) (PeepholeReachableAligned linked runtime)
    (instructionCount run.updated.blocks.val)
    (State.initial t process call.args) (State.initial s process call.args)
  exact replay.reachable_prefix (.entry call process t validTarget after)
    (linked.exported_initial_pair replay.verified replay.codeFit replay.tableFit replay.tableWithin
      call process valid before after)

end BeamcProofs.Opt.FullPassSound.Fold
