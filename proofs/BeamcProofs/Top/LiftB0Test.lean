import Batteries.Tactic.OpenPrivate
import BeamcProofs.Top.LiftHopF0AtStop
import BeamcProofs.Top.LiftReadPrefix
import BeamcProofs.Top.LiftHopReads
import BeamcProofs.Opt.Extracted.UnboxFloatsVerifyBridge
import BeamcProofs.Sim.BeamToSsa.LiftClosedRows
import BeamcProofs.Top.LiftFreshRow

/-! Batch-0 lift rows, test-branch group (L5 `is_map`, L6 `is_eq_exact`, L7 `has_map_fields`):
a test bytecode with a fail label at a frame placement is a `LocalStepSite.guardToLabel`.

The source lowers each to one fallible primitive with no results and a fail label
(`Frontend.lowerStructured` 156 / 157, `lowerInstruction` 43): the step advances when the test
passes and jumps to the fail label otherwise. The lifter emits the test primitive into the current
block and closes it with `branch_on` (`condBr` on the fresh condition; the pass edge opens a fresh
continuation block, the fail edge goes to the label's block). No `F0Only`, no opcode allowlist. -/


namespace BeamcProofs.Top.LiftB0Test

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt Result Spec FullMachine
open BeamcProofs.Opt.Extracted
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftMixed
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok)

variable {World : Type}

open private mapGetMany from BeamcProofs.Spec.FullPrim
open private unary_guard_dispatch_fields unary_guard_reads guardPrimitive liftUnaryGuard
  extended_guard_dispatch_fields readGuardArg readGuardKeys extendGuard
  from BeamcProofs.Sim.BeamToSsa.LiftLiteral
open private mapGet from BeamcProofs.Spec.FullPrim
open private caughtPayload from BeamcProofs.Sim.BeamToSsa.LiftMixed
open private primitiveBlock continuation_none from BeamcProofs.Sim.BeamToSsa.LiftSsaExt
open private extend_from_slice_valId_val from BeamcProofs.Opt.Extracted.UnboxFloatsVerifyBridge

/-- `is_map`'s answer: the operand is a map. -/
def isMapValue : FullVal → Bool
  | .map _ => true
  | _ => false

/-- **`is_map` (156), source side.** `hasMapFields [m]` with no keys returns no values on a map
and fails otherwise, so the step advances on a map and jumps to the fail label otherwise. -/
theorem is_map_source_step (runtime : Runtime World) (source : LiftGuard.SourceProgram)
    (s : State World) {src : FullBeam.Src} {failure : Nat} {value : FullVal}
    (fetched : source.fetch s.frame.point =
      some (.reference (.exec .hasMapFields [src] [] (some failure))))
    (read : src.read s.frame.regs = some value) :
    LiftGuard.sourceStep runtime source s =
      if isMapValue value then .next [] s.advance else jump runtime s failure := by
  have step := LiftGuard.source_fetch_reference runtime source s fetched
  have nilPrepend : ∀ x : TracedStep (State World), x.prepend [] = x := fun x => by cases x <;> rfl
  rw [step]
  cases value <;>
    simp [FullBeam.exec, read, Prim.eval, mapGetMany, isMapValue, RegFile.writeMany,
      nilPrepend, State.withRegs, State.advance, State.atPc]

/-- **A test site from its rows.** The source step decided by `passes`, the target's test row and
branch, and the chosen arm's landing give the continuing site. -/
theorem guard_site {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {program : LiftSsaExt.Program} {core : ssa.SsaProgram} [ProgOf core] {s t ready : State World}
    {events : Trace} (site : FramePlacement core s.frame t.frame)
    {op : LiftSsaExt.Primitive} {inputs : List FullSsa.Operand} {terms : List FullVal}
    {dst failure : Nat} {yes no : FullSsa.Edge} {passes : Bool} {test : LiftSsaExt.Block}
    {values : List (Nat × FullVal)} {landing : Frame} {count : Nat}
    (setup : LiftBranchTrace.Prefix runtime program t ready events)
    (beamStep : LiftGuard.sourceStep runtime source s =
      if passes then .next [] s.advance else jump runtime s failure)
    (testAt : program.fetch ready.frame.point = some test)
    (testShape : LiftSsaExt.PrimitiveBlock op inputs [dst] none test)
    (branchAt : program.fetch ready.advance.frame.point =
      some (.reference (.control (.condBr (.param (dst + 1)) yes no))))
    (readInputs : inputs.mapM (FullSsa.Operand.read ready.frame.regs) = some terms)
    (eval : op.eval runtime ready.currentModule ready.process terms = .values [.bool passes] ready.process [])
    (readEdge : (if passes then yes else no).arguments.mapM (fun (slot, operand) =>
      (operand.read (ready.frame.regs.write dst (.bool passes))).map (slot, ·)) = some values)
    (path : LandingPrefixAt program
      ((ready.withRegs (values.foldl (fun rs (slot, value) => rs.write slot value)
        (ready.frame.regs.write dst (.bool passes)))).atPc (if passes then yes else no).target).frame
      landing count)
    (destination : FrameSite core (s.atPc (if passes then s.frame.point.pc + 1 else failure)).frame landing ∨
      PendingBlockLabel core (s.atPc (if passes then s.frame.point.pc + 1 else failure)).frame landing) :
    ∃ width, ContinuingSite runtime source program core s t width :=
  ⟨none, .placed site (.guardToLabel setup beamStep testAt testShape branchAt readInputs eval readEdge path
    destination)⟩

/-- **The dispatch's final state fits.** A placed in-block dispatch ends with at most as many rows as
the emitted function (fewer than `NONE`) and fewer than `2 ^ 32` value types. -/
theorem dispatch_bounds {core : ssa.SsaProgram} [ProgOf core] {s t : Frame} (site : FramePlacement core s t)
    (fits : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {stop skip : Usize} {after : FnLift}
    (stopAt : site.state.bend.val[site.block.val]? = some stop) (within : site.bytecode < stop)
    (dispatch : FnLift.lift_instr site.state site.lifted.input site.bytecode site.block = ok (.Ok skip, after)) :
    after.blocks.val.length ≤ 2 ^ 32 ∧ after.val_types.val <+: site.fn.val_types.val ∧
      after.new_lits.val <+: site.lifted.emitted.new_lits.val ∧ after.val_types.val.length < 2 ^ 32 := by
  obtain ⟨types, lits⟩ :=
    BeamcProofs.Top.LiftHopGeneric.dispatch_kept site.lifted site.emission site.active stopAt within dispatch
  refine ⟨?_, types, lits, site.lifted.values_fit types⟩
  obtain ⟨_, _, rest⟩ := site.lifted.emitsIn_successor site.emission site.active stopAt within dispatch
  obtain ⟨_, _, blockOut, _, _, _, _, _, suffix, _, _, remaining, last⟩ := rest
  have grown := (LiftEmissionGrowth.emission_steps_grow remaining).trans
    (LiftEmissionGrowth.block_finish_grows last)
  have tail := (LiftEmissionGrowth.function_steps_grow suffix).2.2.length_le
  dsimp only at tail
  have rows := grown.rows.length_le
  dsimp only at rows
  have bounded : site.lifted.emitted.blocks.val.length < 2 ^ 32 := by
    have := fits
    rw [BeamcProofs.Ssa.none_val] at this
    simp [U32.max, U32.numBits] at this
    omega
  omega

/-! ### The test emission: one boolean row, then the branch that closes the row -/

/-- `prim1` allocates its result value and appends its row to the active row. -/
theorem prim1_shape {state after : FnLift} {op : ssa.PrimOp} {args : alloc.vec.Vec ssa.ValId}
    {ty : ssa.ValType} {fail : Option ssa.BlockId} {id : ssa.ValId} {current : U32} {row : ssa.SsaBlock}
    (run : FnLift.prim1 state op args ty fail = ok (id, after))
    (fits : state.val_types.val.length < 2 ^ 32)
    (active : state.cur = some current) (rowAt : state.blocks.val[current.val]? = some row) :
    ∃ instruction instrs, ssa.lift.result_primitive id op args fail = ok instruction ∧
      after = { state with val_types := after.val_types, blocks := after.blocks } ∧
      after.val_types.val = state.val_types.val ++ [ty] ∧ id.val = state.val_types.val.length ∧
      after.blocks.val = state.blocks.val.set current.val { row with instrs := instrs } ∧
      instrs.val = row.instrs.val ++ [instruction] := by
  unfold FnLift.prim1 at run
  obtain ⟨⟨dst, allocated⟩, fresh, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨instruction, made, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨emitted, emitRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  obtain ⟨allocatedEq, types, number⟩ := LiftReadPrefix.new_val_shape fresh fits
  obtain ⟨emittedEq, blocks⟩ := LiftLiteral.emit_fields emitRun
  have activeAllocated : allocated.cur = some current := by rw [allocatedEq]; exact active
  rw [activeAllocated] at blocks
  obtain ⟨original, instrs, found, updated, appended⟩ := blocks
  have sameBlocks : allocated.blocks = state.blocks := by rw [allocatedEq]
  rw [sameBlocks, rowAt] at found
  obtain rfl := Option.some.inj found
  refine ⟨instruction, instrs, made, ?_, ?_, number, ?_, appended⟩
  · rw [emittedEq, allocatedEq]
  · rw [emittedEq]; exact types
  · rw [updated, sameBlocks]

/-- `new_val` appends its type, whatever the count. -/
theorem new_val_types {state after : FnLift} {ty : ssa.ValType} {id : ssa.ValId}
    (run : FnLift.new_val state ty = ok (id, after)) :
    after.val_types.val = state.val_types.val ++ [ty] := by
  unfold FnLift.new_val at run
  obtain ⟨types, pushed, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  simp only [lift, bind_ok] at run
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  exact BeamcProofs.Ssa.push_ok _ _ _ pushed

/-- `prim1` appends its result type, whatever the count. -/
theorem prim1_types {state after : FnLift} {op : ssa.PrimOp} {args : alloc.vec.Vec ssa.ValId}
    {ty : ssa.ValType} {fail : Option ssa.BlockId} {id : ssa.ValId}
    (run : FnLift.prim1 state op args ty fail = ok (id, after)) :
    after.val_types.val = state.val_types.val ++ [ty] := by
  unfold FnLift.prim1 at run
  obtain ⟨⟨dst, allocated⟩, fresh, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨instruction, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨emitted, emitRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  obtain ⟨emittedEq, _⟩ := LiftLiteral.emit_fields emitRun
  have kept : emitted.val_types = allocated.val_types := by rw [emittedEq]
  rw [kept]
  exact new_val_types fresh

/-- `branch_on` keeps the value types and the literal nodes. -/
theorem branch_on_fields {tested after : FnLift} {input : LiftInput} {cond : ssa.ValId} {label : U32}
    {index : Usize} (run : FnLift.branch_on tested input cond label index = ok (.Ok (), after)) :
    after.val_types = tested.val_types ∧ after.new_lits = tested.new_lits ∧ after.regs = tested.regs ∧
      after.param_regs = tested.param_regs ∧ after.label_block = tested.label_block ∧
      after.ssa_of = tested.ssa_of ∧ after.hstack = tested.hstack ∧ after.lay = tested.lay := by
  unfold FnLift.branch_on at run
  obtain ⟨r, _, run⟩ := (bind_eq_ok _ _ _).mp run
  cases r with
  | Err err =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok pair =>
    obtain ⟨failure, failureArgs⟩ := pair
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
    obtain ⟨⟨cont, opened⟩, newBlock, run⟩ := (bind_eq_ok _ _ _).mp run
    unfold FnLift.new_block at newBlock
    simp only [lift, bind_ok] at newBlock
    obtain ⟨pushed, _, newBlock⟩ := (bind_eq_ok _ _ _).mp newBlock
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective newBlock)
    simp only [lift, alloc.vec.Vec.deref_mut, bind_ok] at run
    obtain ⟨⟨s1, o⟩, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **`branch_on`** on the active row: the fail label resolves to an edge and the row is closed
with `Branch cond cont [] fail args`, `cont` a fresh empty row that becomes the cursor. -/
theorem branch_on_shape {tested after : FnLift} {input : LiftInput} {cond : ssa.ValId} {label : U32}
    {index : Usize} {current : U32} {row : ssa.SsaBlock}
    (run : FnLift.branch_on tested input cond label index = ok (.Ok (), after))
    (rowsFit : after.blocks.val.length ≤ 2 ^ 32)
    (active : tested.cur = some current) (rowAt : tested.blocks.val[current.val]? = some row) :
    ∃ (cont : U32) (failure : ssa.BlockId) (failureArgs : alloc.vec.Vec ssa.ValId),
      FnLift.target tested input label index = ok (.Ok (failure, failureArgs)) ∧
      cont.val = tested.blocks.val.length ∧ after.cur = some cont ∧
      after.blocks.val[current.val]? = some ({ row with term := .Branch cond cont (alloc.vec.Vec.new ssa.ValId) failure failureArgs } : ssa.SsaBlock) ∧
      ∃ contRow : ssa.SsaBlock, after.blocks.val[cont.val]? = some contRow ∧ contRow.instrs.val = [] := by
  unfold FnLift.branch_on at run
  obtain ⟨r, targeted, run⟩ := (bind_eq_ok _ _ _).mp run
  cases r with
  | Err err =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok pair =>
    obtain ⟨failure, failureArgs⟩ := pair
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
    obtain ⟨⟨cont, opened⟩, newBlock, run⟩ := (bind_eq_ok _ _ _).mp run
    unfold FnLift.new_block at newBlock
    simp only [lift, bind_ok] at newBlock
    obtain ⟨pushed, pushRun, newBlock⟩ := (bind_eq_ok _ _ _).mp newBlock
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective newBlock)
    have pushedShape := BeamcProofs.Ssa.push_ok _ _ _ pushRun
    have inside : current.val < tested.blocks.val.length := (List.getElem?_eq_some_iff.mp rowAt).1
    have insidePushed : current.val < pushed.val.length := by
      rw [pushedShape, List.length_append]; omega
    have key : ∀ (blocks : Slice ssa.SsaBlock) (o : Option U32) (s1 : Slice ssa.SsaBlock) (c : U32),
        current.val < blocks.val.length →
        ssa.lift.finish_branch blocks (some current) cond c failure failureArgs = ok (s1, o) →
        o = some c ∧ ∃ b, blocks.val[current.val]? = some b ∧ s1.val = blocks.val.set current.val
          { b with term := ssa.SsaTerm.Branch cond c (alloc.vec.Vec.new ssa.ValId) failure failureArgs } := by
      intro blocks o s1 c within fb
      obtain ⟨out, finished, outShape⟩ := LiftCompare.finish_branch_block blocks current cond c failure
        failureArgs within
      rw [finished] at fb
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fb)
      exact ⟨rfl, blocks.val[current.val], List.getElem?_eq_getElem within, outShape⟩
    simp only [lift, alloc.vec.Vec.deref_mut, bind_ok] at run
    obtain ⟨⟨s1, o⟩, fb, run⟩ := (bind_eq_ok _ _ _).mp run
    rw [active] at fb
    obtain ⟨rfl, b, bAt, s1Shape⟩ := key _ _ _ _ insidePushed fb
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    have rows : tested.blocks.val.length < 2 ^ 32 := by
      have bound : s1.val.length ≤ 2 ^ 32 := rowsFit
      rw [s1Shape, List.length_set] at bound
      change pushed.val.length ≤ 2 ^ 32 at bound
      rw [pushedShape, List.length_append, List.length_singleton] at bound
      omega
    have contVal : (UScalar.cast .U32 (alloc.vec.Vec.len tested.blocks)).val = tested.blocks.val.length := by
      rw [UScalar.cast_val_eq]
      simp only [alloc.vec.Vec.len]
      exact Nat.mod_eq_of_lt rows
    have atPushed : pushed.val[current.val]? = some row := by
      rw [pushedShape, List.getElem?_append_left inside, rowAt]
    refine ⟨_, failure, failureArgs, targeted, contVal, rfl, ?_,
      { id := UScalar.cast .U32 (alloc.vec.Vec.len tested.blocks), params := alloc.vec.Vec.new ssa.ValId,
        instrs := alloc.vec.Vec.new ssa.SsaInstr, term := ssa.SsaTerm.Unreachable }, ?_, ?_⟩
    · show s1.val[current.val]? = _
      have bEq : b = row := Option.some.inj (bAt.symm.trans atPushed)
      rw [s1Shape, List.getElem?_set_self, bEq]
      exact insidePushed
    · show s1.val[_]? = _
      rw [s1Shape, List.getElem?_set_ne (by rw [contVal]; omega)]
      change pushed.val[_]? = _
      rw [pushedShape, contVal, List.getElem?_append_right (le_refl _)]
      simp
    · simp [alloc.vec.Vec.new]

/-- **`test`** (the lifter's type test emitter, `FnLift.test`): the boolean row is appended to the
active row, then `branch_on_shape`. -/
theorem test_shape {state after : FnLift} {input : LiftInput} {op : ssa.PrimOp}
    {args : alloc.vec.Vec ssa.ValId} {label : U32} {index : Usize} {current : U32} {row : ssa.SsaBlock}
    (run : FnLift.test state input op args label index = ok (.Ok (), after))
    (valuesFit : after.val_types.val.length < 2 ^ 32) (rowsFit : after.blocks.val.length ≤ 2 ^ 32)
    (active : state.cur = some current) (rowAt : state.blocks.val[current.val]? = some row) :
    ∃ (cond : ssa.ValId) (instruction : ssa.SsaInstr) (instrs : alloc.vec.Vec ssa.SsaInstr)
      (cont : U32) (failure : ssa.BlockId) (failureArgs : alloc.vec.Vec ssa.ValId) (tested : FnLift),
      ssa.lift.result_primitive cond op args none = ok instruction ∧
      instrs.val = row.instrs.val ++ [instruction] ∧ cond.val = state.val_types.val.length ∧
      FnLift.target tested input label index = ok (.Ok (failure, failureArgs)) ∧
      cont.val = state.blocks.val.length ∧ after.cur = some cont ∧
      after.val_types.val = state.val_types.val ++ [.Bool] ∧ after.new_lits = state.new_lits ∧
      after.blocks.val[current.val]? = some ({ row with instrs := instrs, term := .Branch cond cont (alloc.vec.Vec.new ssa.ValId) failure failureArgs } : ssa.SsaBlock) ∧
      ∃ contRow : ssa.SsaBlock, after.blocks.val[cont.val]? = some contRow ∧ contRow.instrs.val = [] := by
  unfold FnLift.test at run
  obtain ⟨⟨cond, tested⟩, prim, run⟩ := (bind_eq_ok _ _ _).mp run
  have fits : state.val_types.val.length < 2 ^ 32 := by
    have bound := valuesFit
    rw [(branch_on_fields run).1, prim1_types prim, List.length_append, List.length_singleton] at bound
    omega
  obtain ⟨instruction, instrs, made, testedEq, _, number, testedBlocks, appended⟩ :=
    prim1_shape prim fits active rowAt
  have testedLen : tested.blocks.val.length = state.blocks.val.length := by
    rw [testedBlocks, List.length_set]
  have testedActive : tested.cur = some current := by rw [testedEq]; exact active
  have inside : current.val < state.blocks.val.length := (List.getElem?_eq_some_iff.mp rowAt).1
  have testedRow : tested.blocks.val[current.val]? = some { row with instrs := instrs } := by
    rw [testedBlocks, List.getElem?_set_self inside]
  obtain ⟨cont, failure, failureArgs, targeted, contVal, moved, closed, contRow⟩ :=
    branch_on_shape run rowsFit testedActive testedRow
  have afterTypes : after.val_types.val = state.val_types.val ++ [.Bool] := by
    rw [(branch_on_fields run).1]; exact prim1_types prim
  have afterLits : after.new_lits = state.new_lits := by
    have same : tested.new_lits = state.new_lits := by rw [testedEq]
    rw [(branch_on_fields run).2.1, same]
  exact ⟨cond, instruction, instrs, cont, failure, failureArgs, tested, made, appended, number, targeted,
    contVal.trans testedLen, moved, afterTypes, afterLits, closed, contRow⟩

/-- **A comparison** (`comparison_dispatch_parts` after the operand reads): a fresh boolean, the
compare row appended to the active row, then `branch_on_shape`. -/
theorem compare_shape {state after allocated emitted : FnLift} {input : LiftInput}
    {cond : ssa.ValId} {compare : ssa.SsaInstr} {label : U32} {index : Usize} {current : U32}
    {row : ssa.SsaBlock}
    (fresh : FnLift.new_val state .Bool = ok (cond, allocated))
    (emit : FnLift.emit allocated compare = ok emitted)
    (branch : FnLift.branch_on emitted input cond label index = ok (.Ok (), after))
    (valuesFit : after.val_types.val.length < 2 ^ 32) (rowsFit : after.blocks.val.length ≤ 2 ^ 32)
    (active : state.cur = some current) (rowAt : state.blocks.val[current.val]? = some row) :
    ∃ (instrs : alloc.vec.Vec ssa.SsaInstr) (cont : U32) (failure : ssa.BlockId)
      (failureArgs : alloc.vec.Vec ssa.ValId),
      instrs.val = row.instrs.val ++ [compare] ∧ cond.val = state.val_types.val.length ∧
      cont.val = state.blocks.val.length ∧ after.cur = some cont ∧
      after.val_types.val = state.val_types.val ++ [.Bool] ∧ after.new_lits = state.new_lits ∧
      after.blocks.val[current.val]? = some ({ row with instrs := instrs, term := .Branch cond cont (alloc.vec.Vec.new ssa.ValId) failure failureArgs } : ssa.SsaBlock) ∧
      FnLift.target emitted input label index = ok (.Ok (failure, failureArgs)) ∧ emitted.regs = state.regs ∧
      emitted.hstack = state.hstack ∧ emitted.lay = state.lay ∧
      ∃ contRow : ssa.SsaBlock, after.blocks.val[cont.val]? = some contRow ∧ contRow.instrs.val = [] := by
  have allocatedEq := LiftRegisters.value_allocation_shape fresh
  obtain ⟨emittedEq, blocks⟩ := LiftLiteral.emit_fields emit
  obtain ⟨typesEq, litsEq, _⟩ := branch_on_fields branch
  have afterTypes : after.val_types.val = state.val_types.val ++ [.Bool] := by
    have kept : emitted.val_types = allocated.val_types := by rw [emittedEq]
    rw [typesEq, kept]
    exact new_val_types fresh
  have afterLits : after.new_lits = state.new_lits := by
    have kept : emitted.new_lits = allocated.new_lits := by rw [emittedEq]
    have same : allocated.new_lits = state.new_lits := by rw [allocatedEq]
    rw [litsEq, kept, same]
  have fits : state.val_types.val.length < 2 ^ 32 := by
    have bound := valuesFit
    rw [afterTypes, List.length_append, List.length_singleton] at bound
    omega
  have number := (LiftReadPrefix.new_val_shape fresh fits).2.2
  have activeAllocated : allocated.cur = some current := by rw [allocatedEq]; exact active
  rw [activeAllocated] at blocks
  obtain ⟨original, instrs, found, updated, appended⟩ := blocks
  have sameBlocks : allocated.blocks = state.blocks := by rw [allocatedEq]
  rw [sameBlocks, rowAt] at found
  obtain rfl := Option.some.inj found
  have inside : current.val < state.blocks.val.length := (List.getElem?_eq_some_iff.mp rowAt).1
  have emittedActive : emitted.cur = some current := by rw [emittedEq]; exact activeAllocated
  have emittedRow : emitted.blocks.val[current.val]? = some { row with instrs := instrs } := by
    rw [updated, sameBlocks, List.getElem?_set_self inside]
  have emittedLen : emitted.blocks.val.length = state.blocks.val.length := by
    rw [updated, sameBlocks, List.length_set]
  obtain ⟨cont, failure, failureArgs, targeted, contVal, moved, closed, contRow⟩ :=
    branch_on_shape branch rowsFit emittedActive emittedRow
  have regsKept : emitted.regs = state.regs := by
    have kept : emitted.regs = allocated.regs := by rw [emittedEq]
    have same : allocated.regs = state.regs := by rw [allocatedEq]
    exact kept.trans same
  have hstackKept : emitted.hstack = state.hstack := by
    have kept : emitted.hstack = allocated.hstack := by rw [emittedEq]
    have same : allocated.hstack = state.hstack := by rw [allocatedEq]
    exact kept.trans same
  have layKept : emitted.lay = state.lay := by
    have kept : emitted.lay = allocated.lay := by rw [emittedEq]
    have same : allocated.lay = state.lay := by rw [allocatedEq]
    exact kept.trans same
  exact ⟨instrs, cont, failure, failureArgs, appended, number, contVal.trans emittedLen, moved,
    afterTypes, afterLits, closed, targeted, regsKept,
    hstackKept, layKept, contRow⟩

/-- **The test row and its branch at the placement.** When the dispatch at the placement grows the
active row from the placement's prefix to `row` (operand reads: `row.length - prefix.length`
silent rows), appends one data row and closes the row with `Branch cond cont [] fail args` (moving
the cursor to a fresh row), the read point fetches the linked row and the next pc the linked
`condBr` on `cond`. -/
theorem guard_target {core : ssa.SsaProgram} [ProgOf core] {s t : Frame}
    (site : FramePlacement core s t)
    {program : LiftSsaExt.Program} {external : Exports}
    (projected : LiftSsaExt.program core external = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {skip stop : Usize} {after : FnLift} {instruction : ssa.SsaInstr}
    {instrs : alloc.vec.Vec ssa.SsaInstr} {cond : ssa.ValId} {cont : U32} {failure : ssa.BlockId}
    {failureArgs : alloc.vec.Vec ssa.ValId}
    (stopAt : site.state.bend.val[site.block.val]? = some stop) (within : site.bytecode < stop)
    (dispatch : FnLift.lift_instr site.state site.lifted.input site.bytecode site.block = ok (.Ok skip, after))
    (moved : after.cur = some cont) (fresh : cont ≠ site.current)
    {row : ssa.SsaBlock} (grows : site.prefixRow.instrs.val <+: row.instrs.val)
    (closedAt : after.blocks.val[site.current.val]? = some ({ row with instrs := instrs, term := .Branch cond cont (alloc.vec.Vec.new ssa.ValId) failure failureArgs } : ssa.SsaBlock))
    (appended : instrs.val = row.instrs.val ++ [instruction])
    (noEdge : ssa.verify.instr_edge instruction = ok none)
    {contRow : ssa.SsaBlock} (contAt : after.blocks.val[cont.val]? = some contRow) :
    ∃ (body : LiftSsaExt.Block) (yes no : FullSsa.Edge),
      site.original.instrs.val = row.instrs.val ++ [instruction] ∧
      program.lowerInstr (.ofProgram core) site.fn site.base site.entry.params.val instruction
        (CoreToFullSsa.programLink core) = some body ∧
      program.fetch { t.point with pc := t.point.pc + (row.instrs.val.length - site.prefixRow.instrs.val.length) } = some body ∧
      program.fetch { t.point with pc := t.point.pc + (row.instrs.val.length - site.prefixRow.instrs.val.length) + 1 } =
        some (.reference (.control (.condBr (CoreToFullSsa.operand site.entry.params.val cond) yes no))) ∧
      site.original.term = .Branch cond cont (alloc.vec.Vec.new ssa.ValId) failure failureArgs ∧
      (∃ newYes : U32, newYes.val = LiftNumbering.reachableRank site.visited.val cont.val ∧
        yes = ⟨CoreToFullSsa.blockPc site.fn site.base newYes.val, []⟩) ∧
      ∃ newNo : U32, (∀ r, site.lifted.emitted.blocks.val[failure.val]? = some r →
          LiftReachability.Reachable site.lifted.emitted.blocks failure.val →
          newNo.val = LiftNumbering.reachableRank site.visited.val failure.val) ∧
        CoreToFullSsa.edge site.fn site.base site.entry.params.val newNo failureArgs.val = some no := by
  have le := grows.length_le
  have bounded : site.lifted.emitted.blocks.val.length < 2 ^ 32 := by
    have := fits
    rw [BeamcProofs.Ssa.none_val] at this
    simp [U32.max, U32.numBits] at this
    omega
  have final := LiftClosedRows.closed_row_final site.lifted site.emission site.active stopAt within dispatch
    (by rw [moved]; intro same; exact fresh (Option.some.inj same))
    (List.getElem?_eq_some_iff.mp closedAt).1 bounded
  rw [← final, site.originalAt] at closedAt
  have rawEq := Option.some.inj closedAt
  have rawBody : site.original.instrs.val = row.instrs.val ++ [instruction] := by
    rw [rawEq]; exact appended
  have rawTerm : site.original.term =
      .Branch cond cont (alloc.vec.Vec.new ssa.ValId) failure failureArgs := by rw [rawEq]
  -- the test row
  have located := LiftSsaExt.module_function_at_of_callee unique site.linked
  obtain ⟨body, lowered, fetchedBody⟩ := site.fetch_data_instruction projected located fits
    (i := row.instrs.val.length - site.prefixRow.instrs.val.length)
    (by rw [rawBody, Nat.add_sub_cancel' le]; simp) noEdge
  -- the compacted row and its branch
  obtain ⟨visited, ids, _, width, _, _, reachable, _, retained⟩ :=
    LiftLayout.compacted_retained_block fits site.lifted.compaction
  obtain ⟨dense, mapped, final, header, _, rank, remap, finalAt, _, _, termAt, instructions⟩ :=
    retained _ _ site.originalAt site.reachable
  -- the fresh row's dense number
  obtain ⟨_, _, emission⟩ := site.lifted.emitsIn_successor site.emission site.active stopAt within dispatch
  obtain ⟨contOriginal, contOriginalAt, _, _⟩ := (site.lifted.emitsIn_retained emission).1 _ _ contAt
  have contReached := (site.branch_reached rawTerm).1
  obtain ⟨contId, _, _, _, contIds, contRank, _⟩ := retained _ _ contOriginalAt contReached
  have inside := (List.getElem?_eq_some_iff.mp site.originalAt).1
  have denseEq : dense.val = site.dense.val := by
    rw [rank, site.rank]
    apply reachable_rank_congr (by rw [width]; omega) (by rw [site.visitedWidth]; omega)
    intro i
    exact (reachable i).trans (site.visitedRows i).symm
  rw [denseEq, site.rowAt] at finalAt
  obtain rfl := Option.some.inj finalAt
  have keepTerm := remap.2.2.2
  rw [rawTerm] at keepTerm
  obtain ⟨newYes, newNo, yesIds, noIds, remapped⟩ := LiftEdges.remap_branch keepTerm
  have yesNumber : newYes = contId := by
    rw [BeamcProofs.Ssa.deref_val] at yesIds
    exact Option.some.inj (yesIds.symm.trans contIds)
  have termEq : site.row.term = .Branch cond newYes (alloc.vec.Vec.new ssa.ValId) newNo failureArgs :=
    termAt.trans remapped
  obtain ⟨entry, tail, entryAt, loweredTail, fetchedTail, _⟩ :=
    LiftSsaExt.linked_rows_at projected site.lifted.installed located site.dense.val site.row site.rowAt
  rw [site.entryAt] at entryAt
  obtain rfl := Option.some.inj entryAt
  rw [termEq] at loweredTail
  simp [LiftSsaExt.termBlock, LiftSsaExt.term, CoreToFullSsa.term] at loweredTail
  obtain ⟨yes, yesEdge, rest⟩ := Option.bind_eq_some_iff.mp loweredTail
  obtain ⟨no, noEdge', tailEq⟩ := Option.bind_eq_some_iff.mp rest
  obtain rfl := Option.some.inj tailEq
  have offsetEq : site.offset + (row.instrs.val.length - site.prefixRow.instrs.val.length) + 1 =
      site.row.instrs.val.length := by
    have := site.offsetEq
    have lower := site.widthLower
    have upper := site.widthUpper
    rw [rawBody, List.length_append, List.length_singleton] at lower upper this
    omega
  have yesShape : yes = ⟨CoreToFullSsa.blockPc site.fn site.base newYes.val, []⟩ := by
    unfold CoreToFullSsa.edge at yesEdge
    obtain ⟨b, _, h⟩ := Option.bind_eq_some_iff.mp yesEdge
    split at h
    · obtain rfl := Option.some.inj h
      simp
    · cases h
  refine ⟨body, yes, no, rawBody, lowered, fetchedBody, ?_, rawTerm, ⟨newYes, ?_, yesShape⟩, newNo, ?_,
    by simpa using noEdge'⟩
  · rw [site.targetPc]
    simp only
    rw [Nat.add_assoc, Nat.add_assoc, ← Nat.add_assoc site.offset, offsetEq]
    exact fetchedTail
  · have contInside := (List.getElem?_eq_some_iff.mp contOriginalAt).1
    rw [yesNumber, contRank]
    apply reachable_rank_congr (by rw [width]; omega) (by rw [site.visitedWidth]; omega)
    intro i
    exact (reachable i).trans (site.visitedRows i).symm
  · intro r rAt rReached
    have failInside := (List.getElem?_eq_some_iff.mp rAt).1
    obtain ⟨failId, _, _, _, failIds, failRank, _⟩ := retained _ _ rAt rReached
    have noNumber : newNo = failId := by
      rw [BeamcProofs.Ssa.deref_val] at noIds
      exact Option.some.inj (noIds.symm.trans failIds)
    rw [noNumber, failRank]
    apply reachable_rank_congr (by rw [width]; omega) (by rw [site.visitedWidth]; omega)
    intro i
    exact (reachable i).trans (site.visitedRows i).symm

/-- Reading an X register succeeds only on a bound register and emits nothing. -/
theorem read_x {state readState : FnLift} {input : LiftInput} {index : Usize} {r : U32}
    {value : ssa.ValId}
    (run : FnLift.read state input (.XReg r) index = ok (.Ok value, readState)) :
    readState = state ∧ state.regs.val[r.val]? = some (some value) := by
  unfold FnLift.read at run
  simp only [FnLift.rid, bind_ok] at run
  obtain ⟨result, valued, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  exact ⟨rfl, LiftReadPrefix.reg_val_binding valued⟩

/-- **`is_map` (156) on an X register, the dispatch.** The lifter reads the register's id and
emits `test (TypeTest Map) [id]` against the fail label; nothing is skipped. -/
theorem is_map_dispatch {state after : FnLift} {input : LiftInput} {index block skip : Usize}
    {ins : beam.BeamInstr} {fail r : U32}
    (found : input.m.code.val[index.val]? = some ins) (opcode : ins.opcode = 156#u16)
    (args : ins.args.val = [.Label fail, .XReg r])
    (run : FnLift.lift_instr state input index block = ok (.Ok skip, after)) :
    skip = 0#usize ∧ ∃ value, state.regs.val[r.val]? = some (some value) ∧
      FnLift.test state input (.TypeTest .Map) (LiftGuard.singletonArgument value) fail index =
        ok (.Ok (), after) := by
  obtain ⟨skipEq, guard⟩ := unary_guard_dispatch_fields (kind := some .Map) found opcode run
  obtain ⟨arg, value, readState, op, label, argAt, read, chosen, labelAt, tested⟩ :=
    unary_guard_reads guard
  have argIs : Slice.index_usize (alloc.vec.Vec.deref ins.args) 1#usize = ok (.XReg r) := by
    simp [Slice.index_usize, alloc.vec.Vec.deref, args]
  obtain rfl := Result.ok_injective (argAt.symm.trans argIs)
  obtain ⟨rfl, binding⟩ := read_x read
  have opIs : op = .TypeTest .Map := by
    simp [guardPrimitive] at chosen
    exact chosen.symm
  subst opIs
  have labelIs : label = fail := by
    simp [Slice.index_usize, alloc.vec.Vec.deref, args, BeamcCore.Lift.ssa.lift.label_of] at labelAt
    exact labelAt.symm
  subst labelIs
  exact ⟨skipEq, value, binding, tested⟩

/-- The linked `is_map` test row: the `isMap` primitive on the subject, into the condition's slot. -/
theorem is_map_body {names : CoreToFullSsa.ExtCtx} {f : ssa.SsaFunction} {base : Nat}
    {entry : List ssa.ValId} {link : CoreToFullSsa.Link} {cond subject : ssa.ValId}
    {instruction : ssa.SsaInstr}
    (made : ssa.lift.result_primitive cond (.TypeTest .Map) (LiftGuard.singletonArgument subject) none =
      ok instruction) :
    LiftSsaExt.instr names f base entry instruction link =
      some (.primitive .isMap [CoreToFullSsa.operand entry subject] [CoreToFullSsa.slot entry cond] none) := by
  obtain ⟨dsts, rfl, outputs⟩ := LiftControl.result_primitive_spec made
  change some (LiftSsaExt.Block.primitive _
    ((LiftGuard.singletonArgument subject).val.map (CoreToFullSsa.operand entry))
    (dsts.val.map (CoreToFullSsa.slot entry)) none) = _
  rw [outputs]
  rfl

/-- **L5: `is_map` (156) on an X register, at a frame placement.** The source tests the register
and the target runs the linked `isMap` row and its branch; the chosen arm's edge arguments and
landing are the input `arms` (the pass arm enters the continuation row, the fail arm the fail
label's block). -/
theorem is_map_site {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {program : LiftSsaExt.Program} {core : ssa.SsaProgram} [ProgOf core] {s t : State World}
    (site : FramePlacement core s.frame t.frame) {external : Exports}
    (projected : LiftSsaExt.program core external = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {stop : Usize} (stopAt : site.state.bend.val[site.block.val]? = some stop)
    (within : site.bytecode < stop)
    {ins : beam.BeamInstr} {fail r : U32} {failure : Nat}
    (found : site.lifted.input.m.code.val[site.bytecode.val]? = some ins) (opcode : ins.opcode = 156#u16)
    (args : ins.args.val = [.Label fail, .XReg r]) (srcRange : r.val < site.state.lay.nx.val)
    (fetched : source.fetch s.frame.point =
      some (.reference (.exec .hasMapFields [.reg r.val] [] (some failure))))
    {value : FullVal} (read : s.frame.regs r.val = some value)
    (arms : ∀ (dst : Nat) (yes no : FullSsa.Edge),
      program.fetch t.advance.frame.point =
        some (.reference (.control (.condBr (.param (dst + 1)) yes no))) →
      ∃ (values : List (Nat × FullVal)) (landing : Frame) (count : Nat),
        (if isMapValue value then yes else no).arguments.mapM (fun (slot, operand) =>
          (operand.read (t.frame.regs.write dst (.bool (isMapValue value)))).map (slot, ·)) = some values ∧
        LandingPrefixAt program ((t.withRegs (values.foldl (fun rs (slot, v) => rs.write slot v)
          (t.frame.regs.write dst (.bool (isMapValue value))))).atPc
            (if isMapValue value then yes else no).target).frame landing count ∧
        (FrameSite core (s.atPc (if isMapValue value then s.frame.point.pc + 1 else failure)).frame landing ∨
          PendingBlockLabel core (s.atPc (if isMapValue value then s.frame.point.pc + 1 else failure)).frame
            landing)) :
    ∃ width, ContinuingSite runtime source program core s t width := by
  obtain ⟨skip, after, dispatch⟩ := site.lifted.emitsIn_dispatch site.emission site.active stopAt within
  obtain ⟨_, id, binding, tested⟩ := is_map_dispatch found opcode args dispatch
  obtain ⟨rowsFit, _, _, valuesFit⟩ := dispatch_bounds site fits stopAt within dispatch
  obtain ⟨cond, instruction, instrs, cont, fb, fargs, _, made, appended, _, _, contVal, moved, _, _,
    closedAt, _, contAt, _⟩ := test_shape tested valuesFit rowsFit site.active site.prefixAt
  have inside : site.current.val < site.state.blocks.val.length :=
    (List.getElem?_eq_some_iff.mp site.prefixAt).1
  have fresh : cont ≠ site.current := by
    intro same
    rw [same] at contVal
    omega
  have noEdge : ssa.verify.instr_edge instruction = ok none := by
    obtain ⟨_, rfl, _⟩ := LiftControl.result_primitive_spec made
    rfl
  obtain ⟨body, yes, no, _, lowered, testAt, branchAt, _⟩ :=
    guard_target site projected unique fits stopAt within dispatch moved fresh (List.prefix_refl _)
      closedAt appended noEdge contAt
  simp only [Nat.sub_self, Nat.add_zero] at testAt branchAt
  have bodyEq : body = .primitive .isMap [CoreToFullSsa.operand site.entry.params.val id]
      [CoreToFullSsa.slot site.entry.params.val cond] none := by
    cases program with
    | reference old =>
      exfalso
      obtain ⟨dsts, rfl, _⟩ := LiftControl.result_primitive_spec made
      simp [LiftSsaExt.Program.lowerInstr, CoreToFullSsa.instr, CoreToFullSsa.prim] at lowered
    | extended tables code =>
      simp only [LiftSsaExt.Program.lowerInstr] at lowered
      rw [is_map_body made] at lowered
      exact (Option.some.inj lowered).symm
  subst bodyEq
  have sourceStep := is_map_source_step runtime source s fetched (src := .reg r.val) read
  have targetRead : [CoreToFullSsa.operand site.entry.params.val id].mapM
      (FullSsa.Operand.read t.frame.regs) = some [value] := by
    have agree := site.registers.1 r.val srcRange id binding
    have : (CoreToFullSsa.operand site.entry.params.val id).read t.frame.regs = some value := by
      show t.frame.regs (CoreToFullSsa.slot site.entry.params.val id) = some value
      rw [← agree]
      exact read
    simp [this]
  have eval : LiftSsaExt.Primitive.eval runtime t.currentModule t.process .isMap [value] =
      .values [.bool (isMapValue value)] t.process [] := by
    cases value <;> rfl
  obtain ⟨values, landing, count, readEdge, path, destination⟩ :=
    arms (CoreToFullSsa.slot site.entry.params.val cond) yes no branchAt
  exact guard_site site (LiftBranchTrace.Prefix.refl runtime program t) sourceStep testAt
    (.extended _ _ _ _) branchAt targetRead eval readEdge path destination

/-- `ArgInRange` reads only the register layout. -/
theorem argInRange_of_lay {st st' : FnLift} (same : st'.lay = st.lay) {arg : beam.BeamArg}
    (inRange : LiftReadPrefix.ArgInRange st arg) : LiftReadPrefix.ArgInRange st' arg := by
  cases arg <;> simp only [LiftReadPrefix.ArgInRange, same] at inRange ⊢ <;> trivial

/-! ### L7: `has_map_fields` (157) -/

/-- `has_map_fields`' answer: the subject is a map holding every key. -/
def mapFieldsValue : FullVal → List FullVal → Bool
  | .map entries, keys => (keys.mapM (mapGet entries)).isSome
  | _, _ => false

/-- **`has_map_fields` (157), source side.** `hasMapFields (m :: keys)` returns no values when `m` is
a map holding every key and fails otherwise, so the step advances or jumps to the fail label. -/
theorem map_fields_source_step (runtime : Runtime World) (source : LiftGuard.SourceProgram)
    (s : State World) {src : FullBeam.Src} {keySrcs : List FullBeam.Src} {failure : Nat}
    {m : FullVal} {keys : List FullVal}
    (fetched : source.fetch s.frame.point =
      some (.reference (.exec .hasMapFields (src :: keySrcs) [] (some failure))))
    (readMap : src.read s.frame.regs = some m)
    (readKeys : keySrcs.mapM (FullBeam.Src.read s.frame.regs) = some keys) :
    LiftGuard.sourceStep runtime source s =
      if mapFieldsValue m keys then .next [] s.advance else jump runtime s failure := by
  have step := LiftGuard.source_fetch_reference runtime source s fetched
  have nilPrepend : ∀ x : TracedStep (State World), x.prepend [] = x := fun x => by cases x <;> rfl
  rw [step]
  cases m with
  | map entries =>
    cases found : keys.mapM (mapGet entries) <;>
      simp [FullBeam.exec, readMap, readKeys, Prim.eval, mapGetMany, mapFieldsValue, found,
        RegFile.writeMany, nilPrepend, State.withRegs, State.advance, State.atPc]
  | _ =>
    simp [FullBeam.exec, readMap, readKeys, Prim.eval, mapGetMany, mapFieldsValue,
      RegFile.writeMany, nilPrepend, State.withRegs, State.advance, State.atPc]

/-- The linked test evaluates to the same answer, as a raw Boolean. -/
theorem map_fields_eval (runtime : Runtime World) (caller : Nat) (process : Process World)
    (m : FullVal) (keys : List FullVal) :
    (LiftSsaExt.Primitive.test .hasMapFields false).eval runtime caller process (m :: keys) =
      .values [.bool (mapFieldsValue m keys)] process [] := by
  cases m with
  | map entries =>
    cases found : keys.mapM (mapGet entries) <;>
      simp [LiftSsaExt.Primitive.eval, FullSsa.ExtPrim.eval, Prim.eval, mapGetMany, mapFieldsValue, found]
  | _ => simp [LiftSsaExt.Primitive.eval, FullSsa.ExtPrim.eval, Prim.eval, mapGetMany, mapFieldsValue]

/-- **`has_map_fields` (157), the dispatch.** The lifter reads the subject, then the key list, and
emits `test HasMapFields (subject :: keys)` against the fail label; nothing is skipped. -/
theorem map_fields_dispatch {state after : FnLift} {input : LiftInput} {index block skip : Usize}
    {ins : beam.BeamInstr} (found : input.m.code.val[index.val]? = some ins) (opcode : ins.opcode = 157#u16)
    (run : FnLift.lift_instr state input index block = ok (.Ok skip, after)) :
    skip = 0#usize ∧ ∃ mapArg value mapState keysArg keyArgs keyIds keysState operands failArg label,
      Slice.index_usize (alloc.vec.Vec.deref ins.args) 1#usize = ok mapArg ∧
      FnLift.read state input mapArg index = ok (.Ok value, mapState) ∧
      Slice.index_usize (alloc.vec.Vec.deref ins.args) 2#usize = ok keysArg ∧
      BeamcCore.Lift.ssa.lift.list_of keysArg = ok keyArgs ∧
      FnLift.read_list mapState input keyArgs index = ok (.Ok keyIds, keysState) ∧
      operands.val = value :: keyIds.val ∧
      Slice.index_usize (alloc.vec.Vec.deref ins.args) 0#usize = ok failArg ∧
      BeamcCore.Lift.ssa.lift.label_of failArg = ok label ∧
      FnLift.test keysState input .HasMapFields operands label index = ok (.Ok (), after) := by
  obtain ⟨skipEq, guard⟩ := extended_guard_dispatch_fields (kind := .mapFields) found opcode run
  obtain ⟨value, mapState, readMap, rest⟩ := LiftLiteral.lift_continue_success guard
  obtain ⟨mapArg, mapAt, readMap⟩ := (bind_eq_ok _ _ _).mp readMap
  simp only [extendGuard] at rest
  obtain ⟨keyIds, keysState, readKeys, rest⟩ := LiftLiteral.lift_continue_success rest
  obtain ⟨keysArg, keysAt, readKeys⟩ := (bind_eq_ok _ _ _).mp readKeys
  obtain ⟨keyArgs, listed, readKeys⟩ := (bind_eq_ok _ _ _).mp readKeys
  obtain ⟨operands, extended, rest⟩ := (bind_eq_ok _ _ _).mp rest
  unfold LiftLiteral.finishGuard at rest
  obtain ⟨failArg, failAt, rest⟩ := (bind_eq_ok _ _ _).mp rest
  obtain ⟨label, labelAt, rest⟩ := (bind_eq_ok _ _ _).mp rest
  obtain ⟨⟨⟩, next, tested, done⟩ := LiftLiteral.lift_continue_success rest
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective done)
  have values : operands.val = value :: keyIds.val := extend_from_slice_valId_val extended
  exact ⟨skipEq, mapArg, value, mapState, keysArg, keyArgs, keyIds, keysState, operands, failArg, label,
    mapAt, readMap, keysAt, listed, readKeys, values, failAt, labelAt, tested⟩

/-- The linked `has_map_fields` test row: the raw-Boolean `hasMapFields` test on the operands. -/
theorem map_fields_body {names : CoreToFullSsa.ExtCtx} {f : ssa.SsaFunction} {base : Nat}
    {entry : List ssa.ValId} {link : CoreToFullSsa.Link} {cond : ssa.ValId}
    {operands : alloc.vec.Vec ssa.ValId} {instruction : ssa.SsaInstr}
    (made : ssa.lift.result_primitive cond .HasMapFields operands none = ok instruction)
    (condType : f.val_types.val[cond.val]? = some .Bool) :
    LiftSsaExt.instr names f base entry instruction link =
      some (.primitive (.test .hasMapFields false) (operands.val.map (CoreToFullSsa.operand entry))
        [CoreToFullSsa.slot entry cond] none) := by
  obtain ⟨dsts, rfl, outputs⟩ := LiftControl.result_primitive_spec made
  simp [LiftSsaExt.instr, LiftSsaExt.callEdge, primitiveBlock, CoreToFullSsa.instr, CoreToFullSsa.prim,
    LiftSsaExt.testPrim, LiftSsaExt.boolRep, outputs, condType, continuation_none]

/-- **L7: `has_map_fields` (157) on an X register, at a frame placement.** The lifter reads the
subject register (nothing emitted) and the key list (`read_prefix_list`: an immediate key is one
silent `move`), then emits the raw-Boolean `hasMapFields` test and its branch. The chosen arm's
edge arguments and landing are the input `arms`, at the read point `ready`. -/
theorem map_fields_site {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {program : LiftSsaExt.Program} {core : ssa.SsaProgram} [ProgOf core] {s t : State World}
    (site : FramePlacement core s.frame t.frame) {external : Exports}
    (projected : LiftSsaExt.program core external = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {stop : Usize} (stopAt : site.state.bend.val[site.block.val]? = some stop)
    (within : site.bytecode < stop)
    {ins : beam.BeamInstr} {failArg keysArg : beam.BeamArg} {r : U32} {keyArgs : Slice beam.BeamArg}
    {keySrcs : List FullBeam.Src} {m : FullVal} {keys : List FullVal} {failure : Nat}
    (found : site.lifted.input.m.code.val[site.bytecode.val]? = some ins) (opcode : ins.opcode = 157#u16)
    (args : ins.args.val = [failArg, .XReg r, keysArg])
    (listed : BeamcCore.Lift.ssa.lift.list_of keysArg = ok keyArgs)
    (srcRange : r.val < site.state.lay.nx.val)
    (linked : LiftReadPrefix.ImmediatesLinked core site.context site.lifted.input site.lifted.emitted)
    (keysRange : ∀ a ∈ keyArgs.val, LiftReadPrefix.ArgInRange site.state a)
    (keysDecoded : keyArgs.val.mapM site.context.src = some keySrcs)
    (read : s.frame.regs r.val = some m)
    (keyValues : keySrcs.mapM (FullBeam.Src.read s.frame.regs) = some keys)
    (fetched : source.fetch s.frame.point =
      some (.reference (.exec .hasMapFields (.reg r.val :: keySrcs) [] (some failure))))
    (arms : ∀ (ready : State World) (readState : FnLift) (readRow : ssa.SsaBlock) (dst : Nat)
        (yes no : FullSsa.Edge),
      LiftReadPrefix.ReadDone site readState readRow ready →
      program.fetch ready.advance.frame.point =
        some (.reference (.control (.condBr (.param (dst + 1)) yes no))) →
      ∃ (values : List (Nat × FullVal)) (landing : Frame) (count : Nat),
        (if mapFieldsValue m keys then yes else no).arguments.mapM (fun (slot, operand) =>
          (operand.read (ready.frame.regs.write dst (.bool (mapFieldsValue m keys)))).map (slot, ·)) =
            some values ∧
        LandingPrefixAt program ((ready.withRegs (values.foldl (fun rs (slot, v) => rs.write slot v)
          (ready.frame.regs.write dst (.bool (mapFieldsValue m keys))))).atPc
            (if mapFieldsValue m keys then yes else no).target).frame landing count ∧
        (FrameSite core (s.atPc (if mapFieldsValue m keys then s.frame.point.pc + 1 else failure)).frame
            landing ∨
          PendingBlockLabel core (s.atPc (if mapFieldsValue m keys then s.frame.point.pc + 1 else failure)).frame
            landing)) :
    ∃ width, ContinuingSite runtime source program core s t width := by
  obtain ⟨skip, after, dispatch⟩ := site.lifted.emitsIn_dispatch site.emission site.active stopAt within
  obtain ⟨rowsFit, typesKept, litsKept, valuesFit⟩ := dispatch_bounds site fits stopAt within dispatch
  obtain ⟨_, mapArg, mapId, mapState, keysArg', keyArgs', keyIds, keysState, operands, _, _,
    mapAt, readMap, keysAt, listedAt, readKeys, operandsVal, _, _, tested⟩ :=
    map_fields_dispatch found opcode dispatch
  have mapIs : Slice.index_usize (alloc.vec.Vec.deref ins.args) 1#usize = ok (.XReg r) := by
    simp [Slice.index_usize, alloc.vec.Vec.deref, args]
  have keysIs : Slice.index_usize (alloc.vec.Vec.deref ins.args) 2#usize = ok keysArg := by
    simp [Slice.index_usize, alloc.vec.Vec.deref, args]
  obtain rfl := Result.ok_injective (mapAt.symm.trans mapIs)
  obtain rfl := Result.ok_injective (keysAt.symm.trans keysIs)
  obtain rfl := Result.ok_injective (listedAt.symm.trans listed)
  obtain ⟨rfl, binding⟩ := read_x readMap
  -- the key reads keep the frame and only grow the active row
  have keysLoop := readKeys
  simp only [FnLift.read_list] at keysLoop
  have grown := LiftReadPrefix.read_list_loop_mono _ _ _ _ _ _ _ _ _ _ site.active keysLoop
  have keysActive : keysState.cur = some site.current := grown.fields.2.2.1.trans site.active
  obtain ⟨keysRow, keysRowAt, keysGrown⟩ := grown.row _ site.prefixAt
  -- the test and the branch
  obtain ⟨cond, instruction, instrs, cont, _, _, _, made, appended, condNum, _, contVal, moved,
    afterTypes, afterLits, closedAt, _, contAt, _⟩ := test_shape tested valuesFit rowsFit keysActive keysRowAt
  have freshRow : cont ≠ site.current := by
    intro same
    rw [same] at contVal
    have := (List.getElem?_eq_some_iff.mp keysRowAt).1
    omega
  have noEdge : ssa.verify.instr_edge instruction = ok none := by
    obtain ⟨_, rfl, _⟩ := LiftControl.result_primitive_spec made
    rfl
  obtain ⟨body, yes, no, rawBody, lowered, testAt, branchAt, _⟩ :=
    guard_target site projected unique fits stopAt within dispatch moved freshRow keysGrown closedAt
      appended noEdge contAt
  have keysTypes : keysState.val_types.val <+: site.fn.val_types.val := by
    rw [afterTypes] at typesKept
    exact (List.prefix_append _ _).trans typesKept
  have condType : site.fn.val_types.val[cond.val]? = some .Bool := by
    apply LiftMixed.types_kept_of_prefix typesKept
    rw [afterTypes, condNum]
    simp
  -- the key prefix
  obtain ⟨ready, events, keysRun, keysDone, keysRead⟩ :=
    LiftReadPrefix.read_prefix_list site projected unique fits readKeys keysDecoded keyValues keysRange linked
      (by rw [← afterLits]; exact litsKept) keysRowAt (by rw [rawBody]; exact List.prefix_append _ _)
      keysTypes
  have mapReady : (CoreToFullSsa.operand site.entry.params.val mapId).read ready.frame.regs = some m := by
    have bound : keysState.regs.val[r.val]? = some (some mapId) := by
      rw [keysDone.frame.2.1]; exact binding
    have agree := keysDone.registers.1 r.val (by rw [keysDone.frame.2.2.1]; exact srcRange) mapId bound
    show ready.frame.regs (CoreToFullSsa.slot site.entry.params.val mapId) = some m
    rw [← agree]
    exact read
  -- the linked test row
  have bodyEq : body = .primitive (.test .hasMapFields false)
      (operands.val.map (CoreToFullSsa.operand site.entry.params.val))
      [CoreToFullSsa.slot site.entry.params.val cond] none := by
    cases program with
    | reference old =>
      exfalso
      obtain ⟨_, rfl, _⟩ := LiftControl.result_primitive_spec made
      simp [LiftSsaExt.Program.lowerInstr, CoreToFullSsa.instr, CoreToFullSsa.prim] at lowered
    | extended tables code =>
      simp only [LiftSsaExt.Program.lowerInstr] at lowered
      rw [map_fields_body made condType] at lowered
      exact (Option.some.inj lowered).symm
  subst bodyEq
  have testReady : program.fetch ready.frame.point = some (.primitive (.test .hasMapFields false)
      (operands.val.map (CoreToFullSsa.operand site.entry.params.val))
      [CoreToFullSsa.slot site.entry.params.val cond] none) := by
    rw [keysDone.point]; exact testAt
  have branchReady : program.fetch ready.advance.frame.point = some (.reference (.control
      (.condBr (CoreToFullSsa.operand site.entry.params.val cond) yes no))) := by
    show program.fetch { ready.frame.point with pc := ready.frame.point.pc + 1 } = _
    rw [keysDone.point]; exact branchAt
  have targetRead : (operands.val.map (CoreToFullSsa.operand site.entry.params.val)).mapM
      (FullSsa.Operand.read ready.frame.regs) = some (m :: keys) := by
    rw [operandsVal, List.map_cons, List.mapM_cons, mapReady, keysRead]
    rfl
  have sourceStep := map_fields_source_step runtime source s fetched (src := .reg r.val) read keyValues
  obtain ⟨values, landing, count, readEdge, path, destination⟩ :=
    arms ready keysState keysRow (CoreToFullSsa.slot site.entry.params.val cond) yes no keysDone branchReady
  exact guard_site site keysRun sourceStep testReady (.extended _ _ _ _) branchReady targetRead
    (map_fields_eval runtime ready.currentModule ready.process m keys) readEdge path destination

end BeamcProofs.Top.LiftB0Test
