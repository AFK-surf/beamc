/-
The strip compaction keeps the row after every wait row of `programExt` (`WaitNextKept`).

A wait row translates a `RecvWait`, which is the last instruction of its block
(`functionExt_waits`), so the row after it is the block's terminator. A terminator row is never a
check row, and the strip omits only check rows.
-/
import BeamcProofs.Sim.SsaToMach.LowerRtReductionHandlers

namespace BeamcProofs.Sim.SsaToMach.LowerRtReductionLink

open Aeneas.Std BeamcCore.Opt
open Spec FullMachine FullSsa
open Opt.Extracted
open Opt.Extracted.CoreToFullSsa (blockPc resumeAt ExtFunctionCode programExt
  programExt_function_code programExt_pc_origin functionExt_position instrExt termBlockExt
  isWait isRuntimeCheck Link)
open Opt.FullPassSound

/-! ## Row shapes -/

theorem lowerPrimitive_not_wait {op : ExtPrim} {args : List Operand} {writes : List Nat}
    {failure : Option Nat} {body : ExtBlock}
    (run : CoreToFullSsa.lowerPrimitive op args writes failure = .ext body) : ¬ body.waits := by
  unfold CoreToFullSsa.lowerPrimitive at run
  split at run
  all_goals first
    | (cases run; done)
    | (simp only [Block.ext.injEq] at run; subst run; simp [ExtBlock.waits])

theorem primitiveBlock_not_wait {f : ssa.SsaFunction} {base : Nat} {op : ExtPrim}
    {args : List Operand} {writes : List Nat} {raw : Option ssa.BlockId} {lowered : Option Nat}
    {body : ExtBlock}
    (run : CoreToFullSsa.primitiveBlock f base op args writes raw lowered = .ext body) :
    ¬ body.waits := by
  unfold CoreToFullSsa.primitiveBlock at run
  split at run
  · cases run; simp [ExtBlock.waits]
  · exact lowerPrimitive_not_wait run

/-- Only a `RecvWait` translates to a wait row. -/
theorem instrExt_waits {names : CoreToFullSsa.ExtCtx} {f : ssa.SsaFunction} {base : Nat}
    {entry : List ssa.ValId} {i : ssa.SsaInstr} {link : Link} {r : Option Edge} {body : ExtBlock}
    (run : instrExt names f base entry i link r = some (.ext body)) (waits : body.waits) :
    isWait i = true := by
  cases wait : isWait i
  · exfalso
    unfold instrExt at run
    split at run
    · split at run
      · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at run
        obtain ⟨b, _, run⟩ := run
        split at run
        · simp only [Option.pure_def, Option.some.injEq, Block.ext.injEq] at run
          subst run
          exact waits
        · cases run
      · -- A fail-label BIF row is a primitive row, never a wait row.
        unfold CoreToFullSsa.bifFailure at run
        repeat' split at run
        all_goals simp [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at run
    · split at run
      · exact primitiveBlock_not_wait (Option.some.inj run) waits
      · cases run
        exact CoreToFullSsa.instr_not_ext (by assumption)
      · split at run
        · simp only [Option.bind_eq_bind] at run
          repeat' split at run
          all_goals first
            | (simp only [Option.some.injEq, Block.ext.injEq] at run; subst run; exact waits)
            | (cases run)
            | (simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Block.ext.injEq] at run
               obtain ⟨_, _, run⟩ := run
               subst run
               simp [ExtBlock.waits] at waits)
            | (simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at run
               obtain ⟨_, _, _, _, _, _, run⟩ := run
               exact primitiveBlock_not_wait run waits)
            | (simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at run
               obtain ⟨_, _, _, _, run⟩ := run
               exact primitiveBlock_not_wait run waits)
        · simp only [Option.some.injEq, Block.ext.injEq] at run; subst run; exact waits
        · split at run
          · simp only [Option.some.injEq, Block.ext.injEq] at run; subst run; exact waits
          · cases run
        · simp [isWait] at wait
        · simp [isWait] at wait
        · cases run
  · rfl

/-- A terminator row is not a wait row. -/
theorem termBlockExt_not_wait {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {control : ssa.SsaTerm} {link : Link} {pc : Nat} {body : ExtBlock}
    (run : termBlockExt f base entry control link pc = some (.ext body)) : ¬ body.waits := by
  unfold termBlockExt at run
  split at run
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at run
    obtain ⟨_, _, _, _, run⟩ := run
    unfold CoreToFullSsa.lowerSelect at run
    repeat' split at run
    all_goals
      (try simp only [Block.ext.injEq] at run)
      (try subst run)
      simp_all [ExtBlock.waits]
  · simp [Option.map_eq_some_iff] at run

/-- A terminator row is not a check row. -/
theorem termBlockExt_not_check {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {control : ssa.SsaTerm} {link : Link} {pc : Nat} {b : Block}
    (run : termBlockExt f base entry control link pc = some b) :
    (∀ c, b ≠ .control (.checkReductions c)) ∧ (∀ w, b ≠ .prim ⟨.gcSafepoint w, [], [], none⟩) := by
  constructor <;> intro x same <;> subst same
  all_goals
    unfold termBlockExt at run
    split at run
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at run
      obtain ⟨_, _, _, _, run⟩ := run
      unfold CoreToFullSsa.lowerSelect at run
      repeat' split at run
      all_goals
        (try simp only [Block.prim.injEq, Block.control.injEq] at run)
        simp_all
    · simp only [Option.map_eq_some_iff] at run
      obtain ⟨t, lowered, same⟩ := run
      cases same <;>
      · unfold CoreToFullSsa.termExt at lowered
        split at lowered
        · simp [Option.bind_eq_some_iff] at lowered
        · rcases CoreToFullSsa.term_shape_of_some lowered with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, _, h, _⟩ |
            ⟨_, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, h⟩ <;> cases h

/-! ## The strip keeps the row after a wait -/

section
variable (policy : RowFilter) {p : ssa.SsaProgram} {slot : Usize} {f : ssa.SsaFunction}
  (atSlot : p.functions.val[slot.val]? = some f)

local notation "edit" => stripEdit policy atSlot

/-- **`WaitNextKept` of the strip compaction**, for a policy that omits only runtime checks. -/
theorem waitNextKept_strip {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable} (checksOnly : ∀ i, policy.keepInstruction i = false → isRuntimeCheck i = true)
    {external : Exports} {source : FullSsa.Program} (before : programExt p external funIndex = some source) :
    Compaction.WaitNextKept ((stripEdit policy atSlot).keepPc (stripEdit policy atSlot).referenceBase)
      source := by
  intro m pc body read waits _
  -- the wait row is the last instruction of a block of some function `g`
  obtain ⟨g, base, code, _, moduleG, _, _, _, within, atOffset⟩ := programExt_pc_origin before read
  obtain ⟨row, block, index, blockAt, position, origin⟩ :=
    functionExt_position code.entryRead code.lowered atOffset
  have last : index + 1 = block.instrs.val.length := by
    rcases origin with ⟨i, instrAt, translated⟩ | ⟨_, translated⟩
    · have wait := instrExt_waits translated waits
      have notEarly := CoreToFullSsa.functionExt_waits code.lowered row block blockAt
      have inside := (List.getElem?_eq_some_iff.mp instrAt).1
      by_contra early
      have : block.instrs.val.dropLast[index]? = some i := by
        rw [List.getElem?_dropLast, ite_eq_left (by omega)]
        exact instrAt
      rw [notEarly i (List.mem_of_getElem? this)] at wait
      cases wait
    · exact absurd waits (termBlockExt_not_wait translated)
  -- so the next row is that block's terminator
  obtain ⟨terminal, terminalRead, terminalRow⟩ := code.terminator_at blockAt
  have nextPc : blockPc g base row + block.instrs.val.length = pc + 1 := by omega
  rw [nextPc, moduleG] at terminalRead
  -- and the strip omits only check rows of `f`
  cases kept : (stripEdit policy atSlot).keepPc (stripEdit policy atSlot).referenceBase m (pc + 1)
  · exfalso
    have sameModule : m = f.mod_atom.val := by
      by_contra different
      rw [(edit).keepPc_other_module _ _ _ different] at kept
      cases kept
    subst sameModule
    have start : (edit).referenceBase ≤ pc + 1 := by
      by_contra beyond
      rw [(edit).keepPc_before _ _ _ (by omega)] at kept
      cases kept
    obtain ⟨codeF, linkF, namesF⟩ := programExt_function_code before (List.mem_of_getElem? atSlot)
      (edit).selected_locations.1
    have sized := CoreToFullSsa.extMember_sized p (CoreToFullSsa.programLink p funIndex) f (edit).referenceBase
      codeF.compiled (by
        have run := codeF.lowered
        rw [linkF, namesF] at run
        exact run)
    have finish : pc + 1 - (edit).referenceBase < codeF.compiled.size := by
      by_contra beyond
      have endAt := (edit).keepPc_after (edit).referenceBase f.mod_atom.val (pc + 1) (by
        change blockPc f (edit).referenceBase f.blocks.val.length ≤ pc + 1
        omega)
      exact Bool.noConfusion (kept.symm.trans endAt)
    have cellF : codeF.compiled[pc + 1 - (edit).referenceBase]? = some terminal := by
      rw [← codeF.codeRead _ finish, Nat.add_sub_cancel' start]
      exact terminalRead
    obtain ⟨rowF, blockF, column, blockAtF, positionF, originF⟩ :=
      functionExt_position codeF.entryRead codeF.lowered cellF
    rw [Nat.add_sub_cancel' start] at positionF
    have within : column ≤ blockF.instrs.val.length := by
      rcases originF with ⟨i, instrAt, _⟩ | ⟨isTerm, _⟩
      · exact (List.getElem?_eq_some_iff.mp instrAt).1.le
      · exact isTerm.le
    have policyAt := (edit).keepPc_instruction (edit).referenceBase (row := rowF) (column := column)
      (block := blockF) blockAtF within
    change (edit).keepPc (edit).referenceBase f.mod_atom.val (pc + 1) = false at kept
    rw [positionF] at kept
    change (edit).keepPc (edit).referenceBase f.mod_atom.val (blockPc f (edit).referenceBase rowF + column) =
      (if column < blockF.instrs.val.length then retainRow policy f rowF column else true) at policyAt
    rw [policyAt] at kept
    rcases originF with ⟨i, instrAt, translated⟩ | ⟨isTerm, _⟩
    · have inside := (List.getElem?_eq_some_iff.mp instrAt).1
      rw [ite_eq_left inside] at kept
      have dropped : policy.keepInstruction i = false := by
        simpa [retainRow, blockAtF, instrAt] using kept
      have check := checksOnly i dropped
      have notCheck := termBlockExt_not_check terminalRow
      rcases CoreToFullSsa.instrExt_check_row (f := f) check translated with ⟨c, same⟩ | ⟨w, same⟩
      · exact notCheck.1 c same
      · exact notCheck.2 w same
    · rw [ite_eq_right (by omega)] at kept
      cases kept
  · rfl

/-- The strip premises of `LowerRtResumable.ErasedExtPremises` that concern waits. -/
theorem waitNextKept_strip_check {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable} (check : LowerRtPlacement.RuntimeCheck)
    {external : Exports} {source : FullSsa.Program} (before : programExt p external funIndex = some source) :
    Compaction.WaitNextKept ((stripEdit (checkFilter check) atSlot).keepPc
      (stripEdit (checkFilter check) atSlot).referenceBase) source :=
  waitNextKept_strip (checkFilter check) atSlot (checks_only check) before

end

end BeamcProofs.Sim.SsaToMach.LowerRtReductionLink
