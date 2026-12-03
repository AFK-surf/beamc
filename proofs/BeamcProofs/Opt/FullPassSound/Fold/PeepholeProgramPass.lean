import BeamcProofs.Opt.FullPassSound.Fold.PeepholeIntegerReplay
import BeamcProofs.Opt.FullPassSound.Fold.PeepholeArithmeticRule
import BeamcProofs.Opt.FullPassSound.Fold.PeepholeRpo
import BeamcProofs.Opt.FullPassSound.Fold.PeepholeFloat
import BeamcProofs.Opt.FullPassSound.Fold.PeepholeProjections
import BeamcProofs.Opt.FullPassSound.Fold.PeepholeIntegerLiteral
import BeamcProofs.Opt.FullPassSound.Fold.PeepholeArithmeticPairing
import BeamcProofs.Opt.FullPassSound.Fold.PeepholeUnchanged
import BeamcProofs.Opt.FullPassSound.Fold.PeepholeDispatch
import BeamcProofs.Opt.FullPassSound.Fold.PeepholeAliasScope
import BeamcProofs.Opt.FullPassSound.Fold.PeepholeSingleton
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
    PeepholeSourceAtChunk linked runtime s prefixLength ∧ Segment (step runtime target) chunkStart prefixLength [] t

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
  obtain ⟨count, chunkStart, paired, boundary, ranPrefix⟩ := aligned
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
    ∀ {cursor after : PeepholeRowState},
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

/-- The original instruction and the actual emitted literal at a source PC. -/
private def LiteralPrimitiveAt (run : PeepholeExecution input output fi initial final)
    (coordinates : PeepholeCoordinates run) (s : State World) : Prop :=
  ∃ (row : U32) (block : ssa.SsaBlock) (column : Nat) (instruction literal : ssa.SsaInstr),
    s.currentModule = run.original.mod_atom.val ∧
    run.original.blocks.val[row.val]? = some block ∧ block.instrs.val[column]? = some instruction ∧
    s.frame.point.pc = blockPc run.original run.replacement.referenceBase row.val + column ∧
    (coordinates.chunks row.val)[column]? = some [literal] ∧ PeepholeLiteralConversion instruction literal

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
  obtain ⟨_, _, ⟨active, _, _, _, _, _⟩, _, _⟩ := aligned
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
    count = constants.length

private theorem ConstantPrefixAt.execute {linked : LinkedPeephole run coordinates source target external}
    {runtime : Runtime World} {s t : State World} {count : Nat}
    (code : ConstantPrefixAt run coordinates s count)
    (paired : PairedPeephole linked runtime s t) :
    ∃ next, Segment (step runtime target) t count [] next := by
  obtain ⟨row, block, column, constants, last, moduleAt, rowAt, pc, chunk, rfl⟩ := code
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
  obtain ⟨next, executes, _, _⟩ := linked.constant_prefix_steps rowAt chunk constants
    (fun {index entry} atConstant => by
      rw [Nat.zero_add, List.getElem?_append_left (by
        rw [List.length_map]
        exact (List.getElem?_eq_some_iff.mp atConstant).1), List.getElem?_map, atConstant]
      rfl) runtime t targetMod targetPc
  exact ⟨next, executes⟩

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
  fresh : run.original.val_types.val.length ≤ temporary.val
  interval : opt.facts.arith_interval (i64ArithmeticCode op) (al, ah) (bl, bh) = ok (some (low, high))

/-- Replay needs register reads as well as the scan's exact arithmetic
intervals. The prefix classifier supplies the code and the fact reads. -/
def ArithmeticPrefixReads (linked : LinkedPeephole run coordinates source target external)
    (runtime : Runtime World) (t : State World) {s : State World} {count : Nat}
    (code : ArithmeticPrefixCode run coordinates s count) : Prop :=
  ∃ left right : Int64,
    (code.al.val ≤ left.toInt ∧ left.toInt ≤ code.ah.val) ∧
    (code.bl.val ≤ right.toInt ∧ right.toInt ≤ code.bh.val) ∧
    ∀ atRaw, Segment (step runtime target) t code.constants.length [] atRaw →
      (CoreToFullSsa.operand linked.original.entry.params.val (replacementId run.resolved code.lhs)).read
        atRaw.frame.regs = some (.i64 left) ∧
      (CoreToFullSsa.operand linked.original.entry.params.val (replacementId run.resolved code.rhs)).read
        atRaw.frame.regs = some (.i64 right)

private theorem PeepholeSourceAtChunk.classify_positive
    {linked : LinkedPeephole run coordinates source target external}
    {runtime : Runtime World} {s t : State World} {count : Nat}
    (boundary : PeepholeSourceAtChunk linked runtime s count)
    (paired : PairedPeephole linked runtime s t)
    (positive : 0 < count)
    (rowsFit : run.original.blocks.val.length < 2 ^ 32)
    (typesFit : run.scanned.val_types.val.length ≤ 2 ^ 32) :
    ConstantPrefixAt run coordinates s count ∨ Nonempty (ArithmeticPrefixCode run coordinates s count) := by
  rcases boundary with ⟨_, _, zero⟩ | ⟨row, block, column, moduleAt, rowAt, pc, inside, endAt | emitted⟩
  · omega
  · omega
  obtain ⟨first, rest, piece, countAt⟩ := emitted
  obtain ⟨_, _, history⟩ := paired.history_at moduleAt rowAt inside pc
  obtain ⟨start, entry, site⟩ := linked.visited_chunk history rowsFit rowAt inside piece pc
  obtain ⟨instruction, before, after, found, _, ran, preceding, appended⟩ := site.origin
  rcases peephole_prefix_kind ran (appended.trans (congrArg (fun code => code ++ _) preceding.symm))
    (List.cons_ne_nil _ _) with ⟨constants, last, code⟩ | ⟨op, dst, _, _, temporary, remapped, last⟩
  · left
    refine ⟨row, block, column, constants, last, moduleAt, rowAt, pc, piece.trans (congrArg some code), ?_⟩
    have width := congrArg List.length code
    simp only [List.length_cons, List.length_append, List.length_map, List.length_nil, Nat.zero_add] at width
    omega
  · right
    obtain ⟨sourceLeft, sourceRight, rfl⟩ := arithmetic_source_of_substitution remapped
    obtain ⟨_, sameTypes, _⟩ := Gvn.production_substitution_frame run.applied
    have width : run.updated.val_types.val.length ≤ 2 ^ 32 := by
      rw [congrArg ssa.SsaFunction.val_types sameTypes]
      exact typesFit
    obtain ⟨cursor, constants, lhs, rhs, al, ah, bl, bh, low, high, reached, leftFact, rightFact, interval,
      rawType, fresh, _, code⟩ := site.expanded_arithmetic entry rowAt found last width
    have width := congrArg List.length code
    simp only [List.length_cons, List.length_append, List.length_map, List.length_nil, Nat.zero_add] at width
    exact ⟨⟨row, block, column, constants, op, dst, sourceLeft, sourceRight, temporary, lhs, rhs,
      al, ah, bl, bh, low, high, start, cursor, moduleAt, rowAt, pc, piece.trans (congrArg some code),
      by omega, found, entry, reached, leftFact, rightFact, rawType, fresh, interval⟩⟩

private theorem ArithmeticPrefixReads.execute {linked : LinkedPeephole run coordinates source target external}
    {runtime : Runtime World} {s t : State World} {count : Nat}
    {prefixCode : ArithmeticPrefixCode run coordinates s count}
    (readPrefix : ArithmeticPrefixReads linked runtime t prefixCode)
    (paired : PairedPeephole linked runtime s t)
    (verified : ssa.verify.verify_code run.original = ok 0#u8)
    (codeFit : instructionCount run.original.blocks.val < 2 ^ 32)
    (tableFit : run.scanned.val_types.val.length ≤ 2 ^ 32) :
    ∃ next, Segment (step runtime target) t count [] next := by
  obtain ⟨left, right, leftRange, rightRange, reads⟩ := readPrefix
  obtain ⟨row, block, column, constants, op, dst, _, _, raw, lhs, rhs, al, ah, bl, bh, low, high, _, _,
    moduleAt, rowAt, pc, chunk, rfl, _, _, _, _, _, rawType, fresh, range⟩ := prefixCode
  obtain ⟨_, _, _, _, same, _⟩ := paired
  let prefixCode := constants.map (fun (id, n) => ssa.SsaInstr.ConstSmall id n)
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
  obtain ⟨atRaw, ranConstants, rawPc, inModule⟩ := linked.constant_prefix_steps rowAt chunk constants
    (fun {index entry} atConstant => by
      rw [Nat.zero_add, List.getElem?_append_left (by
        rw [List.length_map]
        exact (List.getElem?_eq_some_iff.mp atConstant).1), List.getElem?_map, atConstant]
      rfl) runtime t targetMod targetPc
  obtain ⟨leftRead, rightRead⟩ := reads atRaw ranConstants
  have width : prefixCode.length = constants.length := List.length_map _
  have arithmetic : (prefixCode ++ [arithmeticInstruction op raw lhs rhs, .BoxI64 dst raw])[constants.length]? =
      some (arithmeticInstruction op raw lhs rhs) := by
    rw [← width, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
    rfl
  have box : (prefixCode ++ [arithmeticInstruction op raw lhs rhs, .BoxI64 dst raw])[constants.length + 1]? =
      some (.BoxI64 dst raw) := by
    rw [← width, List.getElem?_append_right (Nat.le_succ _), show prefixCode.length + 1 - prefixCode.length = 1 by omega]
    rfl
  have fixed : replacementId run.resolved raw = raw :=
    run.fresh_alias_fixed verified codeFit tableFit fresh
  obtain ⟨atCode, _⟩ := linked.arithmetic_chunk_code rowAt chunk arithmetic box rawType fixed
  have current : atRaw.currentModule = run.updated.mod_atom.val := inModule.trans targetMod
  rw [targetPc, Nat.add_zero] at rawPc
  obtain ⟨result, value, _, _⟩ :=
    specialized_arithmetic_value op left right range leftRange rightRange runtime atRaw.currentModule atRaw.process
  let next := atRaw.advance.withRegs
    (atRaw.frame.regs.write (CoreToFullSsa.slot linked.original.entry.params.val raw) (.i64 result))
  have finalStep : step runtime target atRaw = .next [] next := by
    rw [step, current, rawPc, atCode]
    change execPrim runtime atRaw _ = _
    have arguments :
        [CoreToFullSsa.operand linked.original.entry.params.val (replacementId run.resolved lhs),
          CoreToFullSsa.operand linked.original.entry.params.val (replacementId run.resolved rhs)].mapM
          (Operand.read atRaw.frame.regs) = some [.i64 left, .i64 right] := by simp [leftRead, rightRead]
    simp only [execPrim, arguments, value]
    rfl
  exact ⟨next, by simpa only [List.append_nil] using ranConstants.append (.cons finalStep (.nil _))⟩

/-- The register facts consumed by the source semantics of an actual
empty chunk. The scan determines the operation and identifies its origin. -/
inductive ErasedOriginReads (linked : LinkedPeephole run coordinates source target external)
    (before compared : State World) (row : U32) (block : ssa.SsaBlock) (column : Nat) : ssa.SsaInstr → Prop where
  | box {dst src : ssa.ValId} :
      ErasedOriginReads linked before compared row block column (.BoxI64 dst src)
  | unbox {dst src : ssa.ValId} {failure : ssa.BlockId} :
      IntegerUnboxOriginRange linked compared row block column →
      ErasedOriginReads linked before compared row block column (.UnboxI64 dst src failure)
  | float {conversion : FloatConversion} {dsts args : alloc.vec.Vec ssa.ValId} {fail : Option ssa.BlockId} :
      FloatOriginReads linked before compared row conversion dsts args fail →
      ErasedOriginReads linked before compared row block column (.Prim dsts conversion.opcode args fail)
  | projection {kind : Projection} {dst src : ssa.ValId} :
      ProjectionOriginReads linked before compared row kind dst src →
      ErasedOriginReads linked before compared row block column (kind.instruction dst src)

/-- At the last operation of a target chunk, the source may skip erased
instructions before matching that operation. The target can then run the
silent prefix of its next chunk. -/
structure PeepholeReplay (linked : LinkedPeephole run coordinates source target external)
    (runtime : Runtime World) where
  verified : ssa.verify.verify_code run.original = ok 0#u8
  codeFit : instructionCount run.original.blocks.val < 2 ^ 32
  edgesFit : ∀ g, ssa.verify.build_segments run.original = ok g → g.slist.val.length < 2 ^ 32
  targetVerified : ssa.verify.verify_code run.updated = ok 0#u8
  targetCodeFit : instructionCount run.updated.blocks.val < 2 ^ 32
  targetEdgesFit : ∀ g, ssa.verify.build_segments run.updated = ok g → g.slist.val.length < 2 ^ 32
  tableFit : run.scanned.val_types.val.length ≤ 2 ^ 32
  rowsFit : run.original.blocks.val.length < 2 ^ 32
  erasedReads : ∀ {t s : State World} {row : U32} {block : ssa.SsaBlock} {index : Nat} {opcode : ssa.SsaInstr},
    PairedPeephole linked runtime s t → s.currentModule = run.original.mod_atom.val →
    run.original.blocks.val[row.val]? = some block →
    s.frame.point.pc = blockPc run.original run.replacement.referenceBase row.val + index →
    (coordinates.chunks row.val)[index]? = some [] →
    block.instrs.val[index]? = some opcode → PeepholeErasedOpcode opcode →
    ErasedOriginReads linked s t row block index opcode
  arithmeticReads : ∀ {t s count}, PairedPeephole linked runtime s t →
    ∀ code : ArithmeticPrefixCode run coordinates s count, ArithmeticPrefixReads linked runtime t code
  aliasTypes : ∀ id : ssa.ValId, run.updated.val_types.val[id.val]? =
    run.updated.val_types.val[(replacementId run.resolved id).val]?
  integerLiteral : ∀ {s t : State World} {row : U32} {column : Nat} {block : ssa.SsaBlock}
    {dst src : ssa.ValId} {fail : ssa.BlockId} {number : I64},
    PairedPeephole linked runtime s t → run.original.blocks.val[row.val]? = some block →
    block.instrs.val[column]? = some (.UnboxI64 dst src fail) →
    s.frame.point.pc = blockPc run.original run.replacement.referenceBase row.val + column →
    (coordinates.chunks row.val)[column]? = some [.ConstSmall dst number] →
    run.original.val_types.val[dst.val]? = some .I64 ∧
      (∃ word, abi.encode_small number = ok (some word)) ∧
      (CoreToFullSsa.operand linked.original.entry.params.val src).read s.frame.regs = some (.int number.val)
  floatLiteralTypes : FloatLiteralResultsAreRaw coordinates
  floatLiteral : ∀ {s t : State World} {row : U32} {column : Nat} {block : ssa.SsaBlock}
    {conversion : FloatConversion} {destinations arguments : alloc.vec.Vec ssa.ValId}
    {dst src : ssa.ValId} {fail : Option ssa.BlockId} {bits : U64},
    PairedPeephole linked runtime s t → conversion.unboxes = true →
    run.original.blocks.val[row.val]? = some block →
    block.instrs.val[column]? = some (.Prim destinations conversion.opcode arguments fail) →
    s.frame.point.pc = blockPc run.original run.replacement.referenceBase row.val + column →
    destinations.val = [dst] → arguments.val = [src] →
    (coordinates.chunks row.val)[column]? = some [.ConstFloatBits dst bits] →
    (CoreToFullSsa.operand linked.original.entry.params.val src).read s.frame.regs =
      some (.floatBits (UInt64.ofNat bits.val))
  rewrittenPrimitive : ∀ {t s}, PeepholeAlignedStep linked runtime t s → ProgramReachable runtime target t →
    PeepholePrimitiveAt linked s → ¬ RetainedPrimitiveAt linked s → ¬ LiteralPrimitiveAt run coordinates s →
    MatchedMachineResult (fun next compared =>
      ProgramReachable runtime source next → PairedPeephole linked runtime next compared)
      (step runtime source s) (step runtime target t)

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
  have observed := replay.erasedReads paired moduleAt rowAt located empty instructionAt erasable
  cases observed with
  | box =>
    exact paired.replay_erased_integer_box history replay.rowsFit replay.verified replay.codeFit replay.edgesFit
      replay.targetVerified replay.targetCodeFit replay.targetEdgesFit replay.tableFit
      replay.tableWithin replay.fixedAliases rowAt instructionAt empty located reached
  | unbox reads =>
    exact paired.replay_erased_integer_unbox history replay.rowsFit replay.verified replay.codeFit replay.edgesFit
      replay.targetVerified replay.targetCodeFit replay.targetEdgesFit replay.tableFit
      replay.tableWithin replay.fixedAliases rowAt instructionAt empty located reached reads
  | float reads => exact paired.erase_float_conversion history replay.rowsFit rowAt instructionAt empty located reads
  | projection reads => exact paired.erase_projection history replay.rowsFit rowAt instructionAt empty located reads

private theorem PeepholeReplay.return_matches {linked : LinkedPeephole run coordinates source target external}
    {runtime : Runtime World} (replay : PeepholeReplay linked runtime) {t s : State World}
    (aligned : PeepholeAlignedStep linked runtime t s) (returning : ReturnAt run s) :
    MatchedMachineResult (fun next compared =>
      ProgramReachable runtime source next → PairedPeephole linked runtime next compared)
      (step runtime source s) (step runtime target t) := by
  obtain ⟨row, block, values, moduleAt, rowAt, isReturn, pc⟩ := returning
  obtain ⟨count, chunkStart, paired, boundary, ranPrefix⟩ := aligned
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
  obtain ⟨count, chunkStart, paired, boundary, ranPrefix⟩ := aligned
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
    obtain ⟨count, chunkStart, paired, boundary, ranPrefix⟩ := aligned
    have countAt := boundary.terminator_prefix rowAt pc
    subst count
    cases ranPrefix
    exact paired.replay_tail moduleAt rowAt pc lowered called replay.verified replay.codeFit replay.rowsFit
      replay.edgesFit replay.tableFit replay.fixedAliases
  · obtain ⟨row, block, condition, yes, no, moduleAt, rowAt, pc, lowered⟩ := branch
    obtain ⟨count, chunkStart, paired, boundary, ranPrefix⟩ := aligned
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
    obtain ⟨count, chunkStart, paired, boundary, ranPrefix⟩ := aligned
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
    obtain ⟨count, chunkStart, paired, boundary, ranPrefix⟩ := aligned
    have countAt : count = 0 := by
      rcases boundary with ⟨_, _, noPrefix⟩ | ⟨row, block, column, moduleAt, rowAt, pc, inside, _⟩
      · exact noPrefix
      · exact (outside (selected_at_coordinate active moduleAt rowAt inside pc)).elim
    subst count
    cases ranPrefix
    obtain ⟨body, read, _⟩ := active.location
    cases isLocal : ssaLocalBlock body with
    | true => exact replay_unchanged_local paired active outside read isLocal
    | false =>
      cases body with
      | prim => cases isLocal
      | control call =>
        exact paired.replay_unchanged_nonlocal active outside read isLocal replay.rowsFit
          (run.entry_alias_fixed linked.original.entryRead replay.verified replay.codeFit replay.tableFit replay.tableWithin)

private theorem PeepholeReplay.literal_matches {linked : LinkedPeephole run coordinates source target external}
    {runtime : Runtime World} (replay : PeepholeReplay linked runtime) {t s : State World}
    (aligned : PeepholeAlignedStep linked runtime t s) (literal : LiteralPrimitiveAt run coordinates s) :
    MatchedMachineResult (fun next compared =>
      ProgramReachable runtime source next → PairedPeephole linked runtime next compared)
      (step runtime source s) (step runtime target t) := by
  obtain ⟨row, block, column, instruction, emitted, inModule, rowAt, opcodeAt, pc, piece, conversion⟩ := literal
  obtain ⟨count, chunkStart, paired, boundary, ranPrefix⟩ := aligned
  have countAt := boundary.singleton_prefix rowAt opcodeAt pc piece
  subst count
  cases ranPrefix
  obtain ⟨active, masks, reachable, callers, same, registers⟩ := paired
  have related : PairedPeephole linked runtime s t := ⟨active, masks, reachable, callers, same, registers⟩
  have targetModule : t.currentModule = run.updated.mod_atom.val := by
    exact same.moduleAtom.trans (inModule.trans (congrArg UScalar.val linked.linked.moduleAtom).symm)
  have targetPosition := congrArg Point.pc same.point
  change t.frame.point.pc = coordinates.layout s.currentModule s.frame.point.pc at targetPosition
  rw [inModule, pc, coordinates.address rowAt (List.getElem?_eq_some_iff.mp opcodeAt).1.le] at targetPosition
  obtain ⟨actual, _, lowered⟩ := linked.original.instruction_at rowAt opcodeAt
  cases conversion with
  | @integer dst src fail number =>
    obtain ⟨typed, ⟨word, encoding⟩, reads⟩ := replay.integerLiteral related rowAt opcodeAt pc piece
    have semantics := linked.integer_literal_steps rowAt opcodeAt piece typed encoding runtime s t
      inModule targetModule pc targetPosition reads
    obtain ⟨exit, _, primitiveAt⟩ := Option.bind_eq_some_iff.mp lowered
    cases Option.some.inj primitiveAt
    exact related.replay_singleton_write inModule rowAt opcodeAt pc lowered List.mem_cons_self rfl piece
      replay.verified replay.codeFit replay.rowsFit replay.tableFit replay.aliasDominance semantics.1 semantics.2
  | @float dst src kind destinations arguments fail bits readsBoxed oneDst oneArg =>
    have read := replay.floatLiteral related readsBoxed rowAt opcodeAt pc oneDst oneArg piece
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
    exact related.replay_singleton_write inModule rowAt opcodeAt pc lowered defines slots piece
      replay.verified replay.codeFit replay.rowsFit replay.tableFit replay.aliasDominance semantics.1 semantics.2

private theorem PeepholeReplay.primitive_matches {linked : LinkedPeephole run coordinates source target external}
    {runtime : Runtime World} (replay : PeepholeReplay linked runtime) {t s : State World}
    (aligned : PeepholeAlignedStep linked runtime t s) (reaches : ProgramReachable runtime target t)
    (primitive : PeepholePrimitiveAt linked s) :
    MatchedMachineResult (fun next compared =>
      ProgramReachable runtime source next → PairedPeephole linked runtime next compared)
      (step runtime source s) (step runtime target t) := by
  classical
  by_cases retained : RetainedPrimitiveAt linked s
  swap
  · by_cases literal : LiteralPrimitiveAt run coordinates s
    · exact replay.literal_matches aligned literal
    · exact replay.rewrittenPrimitive aligned reaches primitive retained literal
  obtain ⟨row, block, column, instruction, staged, body, inModule, rowAt, instructionAt, pc, lowered, piece, kept⟩ := retained
  obtain ⟨count, chunkStart, paired, boundary, ranPrefix⟩ := aligned
  have countAt := boundary.singleton_prefix rowAt instructionAt pc piece
  subst count
  cases ranPrefix
  exact paired.replay_retained_primitive inModule rowAt instructionAt pc lowered piece kept
    (reference_type_reads_bounded rowAt instructionAt replay.verified replay.codeFit) replay.aliasTypes
    replay.verified replay.codeFit replay.rowsFit replay.edgesFit replay.tableFit replay.fixedAliases replay.aliasDominance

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
  obtain ⟨_, _, ⟨_, _, reachable, _, _, _⟩, _, _⟩ := aligned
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
      0, t, paired, boundary, .nil _⟩
  | succ count =>
    have executed : ∃ next, Segment (step runtime target) t (count + 1) [] next := by
      rcases boundary.classify_positive paired (Nat.zero_lt_succ _) replay.rowsFit replay.tableFit with constants | arithmetic
      · exact constants.execute paired
      · obtain ⟨code⟩ := arithmetic
        exact (replay.arithmeticReads paired code).execute paired
          replay.verified replay.codeFit replay.tableFit
    obtain ⟨next, path⟩ := executed
    exact ⟨count + 1, next, boundary.prefix_bound, path, reached.segment path, beforeCount, atChunk, sourcePath,
      count + 1, t, paired, boundary, path⟩

noncomputable def PeepholeReplay.simulation {linked : LinkedPeephole run coordinates source target external}
    {runtime : Runtime World} (replay : PeepholeReplay linked runtime) :
    StutteringSimulation (step runtime target) (step runtime source) := by
  refine simulateWithTargetPrefixes (PeepholeReachableAligned linked runtime)
    (instructionCount run.updated.blocks.val) ?_ ?_ ?_
  · intro t s t' trace ready after
    obtain ⟨reached, skipped, atChunk, prefixPath, ready⟩ := ready
    have continuation : ∃ n earlier s', 0 < n ∧ Segment (step runtime source) atChunk n earlier s' ∧
        PairedPeephole linked runtime s' t' ∧ eraseRuntimeEvents earlier = eraseRuntimeEvents trace := by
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
  · intro t s t' trace ready after
    exact (Licm.reference_step_unblocked linked.targetTranslation ready.1 after).elim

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
    (before : CoreToFullSsa.program input external = some source)
    (entries : ReferenceExternalEntries input external)
    (declarations : Dce.checkClosureDeclarations input output = true)
    (lowered : ∀ (run : PeepholeExecution input output fi initial final) (coordinates : PeepholeCoordinates run),
      ∃ target, CoreToFullSsa.program output (coordinates.layout.exports external) = some target)
    (replay : ∀ (run : PeepholeExecution input output fi initial final)
      (coordinates : PeepholeCoordinates run) (target : Program)
      (linked : LinkedPeephole run coordinates source target external) {W : Type} (runtime : Runtime W),
      contract runtime → PeepholeReplay linked runtime) :
    ∃ (exports : Exports) (target : Program) (pass : ProgramPassUnder contract),
      ReferenceExternalEntries output exports ∧ CoreToFullSsa.program output exports = some target ∧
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

end BeamcProofs.Opt.FullPassSound.Fold
