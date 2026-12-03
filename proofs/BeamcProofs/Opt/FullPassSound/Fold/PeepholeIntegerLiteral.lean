import BeamcProofs.Opt.FullPassSound.Fold.PeepholeLinked
import BeamcProofs.Opt.FullPassSound.Fold.ConstantTransfer
import BeamcProofs.Opt.FullPassSound.Fold.ReferenceRules

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa Extracted
open CoreToFullSsa (blockPc operand slot)

variable {input output : ssa.SsaProgram} {fi : Usize} {initial final : opt.facts.Facts}
  {run : PeepholeExecution input output fi initial final}
  {source target : Program} {external : Exports} {coordinates : PeepholeCoordinates run}

/-- Each raw integer emitted for an integer operand or literal-unbox
replacement is an actual constant at its chunk offset. -/
theorem LinkedPeephole.raw_integer_at (linked : LinkedPeephole run coordinates source target external)
    {row column offset : Nat} {block : ssa.SsaBlock} {chunk : List ssa.SsaInstr}
    {dst : ssa.ValId} {number : I64}
    (found : run.original.blocks.val[row]? = some block)
    (piece : (coordinates.chunks row)[column]? = some chunk)
    (literal : chunk[offset]? = some (.ConstSmall dst number))
    (typed : run.updated.val_types.val[dst.val]? = some .I64) :
    (target.blocks run.updated.mod_atom.val)[blockPc run.updated run.replacement.referenceBase row +
        coordinates.column row column + offset]? =
      some (.prim ⟨.move, [.constant (.i64 (Int64.ofInt number.val))],
        [slot linked.original.entry.params.val dst], none⟩) := by
  obtain ⟨rewritten, compiled, same, loaded, lowers⟩ := linked.emitted_reference_code found piece literal
  change ok (ssa.SsaInstr.ConstSmall dst number) = ok rewritten at same
  cases Result.ok_injective same
  have expected : CoreToFullSsa.instr run.updated run.replacement.referenceBase linked.original.entry.params.val
      (.ConstSmall dst number) linked.updated.link =
        some (.prim ⟨.move, [.constant (.i64 (Int64.ofInt number.val))],
          [slot linked.original.entry.params.val dst], none⟩) := by
    unfold CoreToFullSsa.instr
    change (match run.updated.val_types.val[dst.val]? with
      | some .Term => some (FullVal.int number.val)
      | some .I64 => some (FullVal.i64 (Int64.ofInt number.val))
      | some .Bool => if number.val = 0 then some (.bool false) else if number.val = 1 then some (.bool true) else none
      | _ => none).bind _ = _
    rw [typed]
    rfl
  have actual := lowers.symm.trans expected
  exact loaded.trans actual

/-- The raw literals inserted before a specialized arithmetic operation
run silently and initialize exactly the target slots assigned to them. -/
theorem LinkedPeephole.integer_prefix_steps
    (linked : LinkedPeephole run coordinates source target external)
    {row column offset : Nat} {block : ssa.SsaBlock} {chunk : List ssa.SsaInstr}
    (found : run.original.blocks.val[row]? = some block)
    (piece : (coordinates.chunks row)[column]? = some chunk)
    (constants : List (ssa.ValId × I64))
    (emitted : ∀ {index entry}, constants[index]? = some entry →
      chunk[offset + index]? = some (.ConstSmall entry.1 entry.2))
    (typed : ∀ entry ∈ constants, run.updated.val_types.val[entry.1.val]? = some .I64)
    (runtime : Runtime World) (state : State World)
    (current : state.currentModule = run.updated.mod_atom.val)
    (position : state.frame.point.pc =
      blockPc run.updated run.replacement.referenceBase row + coordinates.column row column + offset) :
    ∃ finish, Segment (step runtime target) state constants.length [] finish ∧
      finish.frame.point.pc = state.frame.point.pc + constants.length ∧
      finish.currentModule = state.currentModule ∧ finish.process = state.process ∧
      finish.frame.regs = constants.foldl (fun regs (dst, number) =>
        regs.write (slot linked.original.entry.params.val dst) (.i64 (Int64.ofInt number.val))) state.frame.regs := by
  induction constants generalizing offset state with
  | nil => exact ⟨state, .nil _, (Nat.add_zero _).symm, rfl, rfl, rfl⟩
  | cons entry rest ih =>
    have taken := linked.raw_integer_at found piece
      (emitted (index := 0) (entry := entry) rfl) (typed entry List.mem_cons_self)
    rw [Nat.add_zero] at taken
    let next := state.advance.withRegs (state.frame.regs.write
      (slot linked.original.entry.params.val entry.1) (.i64 (Int64.ofInt entry.2.val)))
    have first : step runtime target state = .next [] next := by
      rw [step, current, position, taken]
      rfl
    have nextPc : next.frame.point.pc =
        blockPc run.updated run.replacement.referenceBase row + coordinates.column row column + (offset + 1) := by
      change state.frame.point.pc + 1 = _
      rw [position, Nat.add_assoc]
    have suffix {index : Nat} {item : ssa.ValId × I64} (present : rest[index]? = some item) :
        chunk[offset + 1 + index]? = some (.ConstSmall item.1 item.2) := by
      rw [show offset + 1 + index = offset + (index + 1) by omega]
      exact emitted (index := index + 1) (by simpa only [List.getElem?_cons_succ] using present)
    obtain ⟨finish, segment, atFinish, moduleAt, processAt, values⟩ :=
      ih suffix (fun item member => typed item (List.mem_cons_of_mem _ member)) next current nextPc
    refine ⟨finish, .cons first segment, ?_, moduleAt, processAt, values⟩
    change finish.frame.point.pc = state.frame.point.pc + (rest.length + 1)
    change finish.frame.point.pc = state.frame.point.pc + 1 + rest.length at atFinish
    omega

/-- A list of emitted integer constants executes silently before the
last instruction of a production chunk. Successful lowering identifies
the concrete constant and its destination without inspecting the runtime. -/
theorem LinkedPeephole.constant_prefix_effect
    (linked : LinkedPeephole run coordinates source target external)
    {row column offset : Nat} {block : ssa.SsaBlock} {chunk : List ssa.SsaInstr}
    (found : run.original.blocks.val[row]? = some block)
    (piece : (coordinates.chunks row)[column]? = some chunk)
    (constants : List (ssa.ValId × I64))
    (emitted : ∀ {index entry}, constants[index]? = some entry →
      chunk[offset + index]? = some (.ConstSmall entry.1 entry.2))
    (runtime : Runtime World) (state : State World)
    (current : state.currentModule = run.updated.mod_atom.val)
    (position : state.frame.point.pc =
      blockPc run.updated run.replacement.referenceBase row + coordinates.column row column + offset) :
    ∃ finish, Segment (step runtime target) state constants.length [] finish ∧
      finish = (state.atPc (state.frame.point.pc + constants.length)).withRegs finish.frame.regs ∧
      RegisterEffect state.frame.regs finish.frame.regs
        (constants.map fun item => slot linked.original.entry.params.val item.1) := by
  induction constants generalizing offset state with
  | nil =>
    exact ⟨state, .nil _, by cases state; simp [State.atPc, State.withRegs], .nil _⟩
  | cons entry rest ih =>
    obtain ⟨rewritten, compiled, substitution, atCode, lowers⟩ := linked.emitted_reference_code found piece
      (emitted (index := 0) (entry := entry) rfl)
    change ok (ssa.SsaInstr.ConstSmall entry.1 entry.2) = ok rewritten at substitution
    cases Result.ok_injective substitution
    simp only [CoreToFullSsa.instr] at lowers
    obtain ⟨value, _, constant⟩ := Option.bind_eq_some_iff.mp lowers
    have compiledAt : compiled =
        .prim ⟨.move, [.constant value], [slot linked.original.entry.params.val entry.1], none⟩ :=
      (Option.some.inj constant).symm
    subst compiled
    rw [Nat.add_zero] at atCode
    let next := state.advance.withRegs (state.frame.regs.write
      (slot linked.original.entry.params.val entry.1) value)
    have first : step runtime target state = .next [] next := by
      rw [step, current, position, atCode]
      rfl
    have nextPc : next.frame.point.pc =
        blockPc run.updated run.replacement.referenceBase row + coordinates.column row column + (offset + 1) := by
      change state.frame.point.pc + 1 = _
      rw [position, Nat.add_assoc]
    have suffix {index : Nat} {item : ssa.ValId × I64} (present : rest[index]? = some item) :
        chunk[offset + 1 + index]? = some (.ConstSmall item.1 item.2) := by
      rw [show offset + 1 + index = offset + (index + 1) by omega]
      exact emitted (index := index + 1) (by simpa only [List.getElem?_cons_succ] using present)
    obtain ⟨finish, segment, frame, effect⟩ := ih suffix next current nextPc
    refine ⟨finish, .cons first segment, ?_, ?_⟩
    · conv_lhs => rw [frame]
      change (((state.advance.withRegs _).atPc (state.frame.point.pc + 1 + rest.length)).withRegs _) = _
      rw [show state.frame.point.pc + 1 + rest.length = state.frame.point.pc + (rest.length + 1) by omega]
      rfl
    · exact (RegisterEffect.write state.frame.regs (slot linked.original.entry.params.val entry.1) value).append effect

/-- A list of emitted integer constants executes silently before the
last instruction of a production chunk. Successful lowering identifies
the concrete constant and its destination without inspecting the runtime. -/
theorem LinkedPeephole.constant_prefix_steps
    (linked : LinkedPeephole run coordinates source target external)
    {row column offset : Nat} {block : ssa.SsaBlock} {chunk : List ssa.SsaInstr}
    (found : run.original.blocks.val[row]? = some block)
    (piece : (coordinates.chunks row)[column]? = some chunk)
    (constants : List (ssa.ValId × I64))
    (emitted : ∀ {index entry}, constants[index]? = some entry →
      chunk[offset + index]? = some (.ConstSmall entry.1 entry.2))
    (runtime : Runtime World) (state : State World)
    (current : state.currentModule = run.updated.mod_atom.val)
    (position : state.frame.point.pc =
      blockPc run.updated run.replacement.referenceBase row + coordinates.column row column + offset) :
    ∃ finish, Segment (step runtime target) state constants.length [] finish ∧
      finish.frame.point.pc = state.frame.point.pc + constants.length ∧
      finish.currentModule = state.currentModule := by
  obtain ⟨finish, ran, frame, _⟩ := linked.constant_prefix_effect found piece constants emitted runtime state current position
  have inModule := congrArg (fun state : State World => state.currentModule) frame
  exact ⟨finish, ran, congrArg (fun state : State World => state.frame.point.pc) frame,
    inModule⟩

/-- The original UnboxI64 of a fixnum and the actual emitted raw
constant have the same result and both take their success continuation. -/
theorem LinkedPeephole.integer_literal_steps
    (linked : LinkedPeephole run coordinates source target external)
    {row column : Nat} {block : ssa.SsaBlock} {dst src : ssa.ValId}
    {fail : ssa.BlockId} {number : I64} {word : U64}
    (found : run.original.blocks.val[row]? = some block)
    (instruction : block.instrs.val[column]? = some (.UnboxI64 dst src fail))
    (piece : (coordinates.chunks row)[column]? = some [.ConstSmall dst number])
    (typed : run.original.val_types.val[dst.val]? = some .I64)
    (encoding : abi.encode_small number = ok (some word))
    (runtime : Runtime World) (s t : State World)
    (sourceMod : s.currentModule = run.original.mod_atom.val)
    (targetMod : t.currentModule = run.updated.mod_atom.val)
    (sourcePosition : s.frame.point.pc = blockPc run.original run.replacement.referenceBase row + column)
    (targetPosition : t.frame.point.pc =
      blockPc run.updated run.replacement.referenceBase row + coordinates.column row column)
    (reads : (operand linked.original.entry.params.val src).read s.frame.regs = some (.int number.val)) :
    let result := FullVal.i64 (Int64.ofInt number.val)
    let register := slot linked.original.entry.params.val dst
    FullSsa.step runtime source s = .next [] (s.advance.withRegs (s.frame.regs.write register result)) ∧
      FullSsa.step runtime target t = .next [] (t.advance.withRegs (t.frame.regs.write register result)) := by
  obtain ⟨actual, atSource, compiled⟩ := linked.original.instruction_at found instruction
  simp only [CoreToFullSsa.instr] at compiled
  obtain ⟨exit, _, chosen⟩ := Option.bind_eq_some_iff.mp compiled
  cases Option.some.inj chosen
  have extendedType : run.updated.val_types.val[dst.val]? = some .I64 := by
    obtain ⟨tail, types⟩ := run.function_frame.2.1
    rw [← types, List.getElem?_append_left (List.getElem?_eq_some_iff.mp typed).1, typed]
  have atTarget := linked.raw_integer_at found piece
    (show [ssa.SsaInstr.ConstSmall dst number][0]? = some (.ConstSmall dst number) from rfl)
    extendedType
  dsimp only
  constructor
  · rw [FullSsa.step, sourceMod, sourcePosition, atSource]
    change execPrim runtime s _ = _
    have arguments : [operand linked.original.entry.params.val src].mapM (Operand.read s.frame.regs) =
        some [.int number.val] := by simp [reads]
    have range := small_literal_fits encoding
    have evaluated : Prim.eval runtime s.currentModule s.process .unboxI64 [.int number.val] =
        .values [.i64 (Int64.ofInt number.val)] s.process [] := by
      change (if fixMin ≤ number.val ∧ number.val ≤ fixMax then _ else _) = _
      rw [ite_eq_left range]
    simp only [execPrim, arguments, evaluated]
    rfl
  · rw [FullSsa.step, targetMod, targetPosition, ← Nat.add_zero
      (blockPc run.updated run.replacement.referenceBase row + coordinates.column row column), atTarget]
    rfl

end BeamcProofs.Opt.FullPassSound.Fold
