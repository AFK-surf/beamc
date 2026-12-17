import Batteries.Tactic.OpenPrivate
import BeamcProofs.Sim.EndToEnd.LiftExactSelectMachSelection
import BeamcProofs.Sim.EndToEnd.LiftSmallReturnEmission

set_option Elab.async false
set_option maxHeartbeats 2000000

namespace BeamcProofs.Sim.EndToEnd

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Mach BeamcCore.Opt beamc_core
open BeamcProofs.Mach.SelectRefinement
  (AlignedBlock FallsThrough FragmentFallsThrough fragmentState fallthrough_fragment frameEffect frameEffect_pc
    FunctionStep functionLTS local_function_trace sel_term_return_hot_suffix)
open BeamcProofs.Sim (MState LabelAt IsGpr machLTS)
open BeamcProofs.Spec FullMachine
open BeamcProofs.Spec.Mach (Star)
open BeamcProofs.Opt.Extracted
open BeamToSsa
open private linked_return_value from BeamcProofs.Sim.EndToEnd.LiftOptimizerCompactionSites
open private return_term_block from BeamcProofs.Sim.EndToEnd.LiftCanonicalCompaction
open private prepared_entry_lookup from BeamcProofs.Sim.BeamToSsa.LiftSourceNames
open private directIntegerArm_labels from BeamcProofs.Sim.EndToEnd.LiftExactSelectMach
open BeamcProofs.Ssa (bind_eq_ok sidx_ok cast_usize spec_iff_ok)

/-- A successful singleton ABI type check locates the tagged value
in the selected function's actual type table. -/
private theorem match_single_term {types : Slice ssa.ValType} {values : Slice ssa.ValId} {rets : Slice ssa.ValType}
    {id : ssa.ValId} (singleton : values.val = [id]) (signature : rets.val = [.Term])
    (checked : mach.types_match types values rets = ok true) : types.val[id.val]? = some .Term := by
  have count : Slice.len values = 1#usize := by
    apply UScalar.eq_of_val_eq
    simp [singleton]
  have countRets : Slice.len rets = 1#usize := by
    apply UScalar.eq_of_val_eq
    simp [signature]
  have first : Slice.index_usize values 0#usize = ok id := by simp [Slice.index_usize, singleton]
  have ty : Slice.index_usize rets 0#usize = ok .Term := by simp [Slice.index_usize, signature]
  have advance : (0#usize + 1#usize : Result Usize) = ok 1#usize := by
    obtain ⟨next, run, sum⟩ := (spec_iff_ok _ _).mp
      (UScalar.add_spec (x := 0#usize) (y := 1#usize) (by scalar_tac))
    have eq : next = 1#usize := by apply UScalar.eq_of_val_eq; simpa using sum
    rwa [eq] at run
  have within : 0#usize < 1#usize := by decide
  have equalCounts : (1#usize != 1#usize) = false := by decide
  simp only [mach.types_match, count, countRets, equalCounts, Bool.false_eq_true, ite_false,
    mach.types_match_loop] at checked
  rw [loop.eq_1] at checked
  obtain ⟨flow, checkedFirst, checked⟩ := (bind_eq_ok _ _ _).mp checked
  change mach.types_match_loop.body types values rets true 0#usize = ok flow at checkedFirst
  simp only [mach.types_match_loop.body, count, within, ite_true, first, lift, bind_ok] at checkedFirst
  obtain ⟨actual, readType, checkedFirst⟩ := (bind_eq_ok _ _ _).mp checkedFirst
  obtain ⟨inside, indexed⟩ := sidx_ok _ _ _ readType
  have found : types.val[id.val]? = some actual := by
    rw [← cast_usize id, List.getElem?_eq_getElem inside, indexed]
  by_cases isTerm : actual = .Term
  · simpa [isTerm] using found
  · have different : core.cmp.PartialEq.ne.trait_default ssa.ValType.Insts.CoreCmpPartialEqValType
        actual .Term = ok true := by
      cases actual <;> (first | contradiction |
        simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
          ssa.ValType.Insts.CoreCmpPartialEqValType.eq, ssa.ValType.read_discriminant])
    simp only [ty, bind_ok, different, ite_true, advance] at checkedFirst
    obtain rfl := (ok_injective checkedFirst).symm
    change loop (fun cursor => mach.types_match_loop.body types values rets cursor.1 cursor.2)
      (false, 1#usize) = ok true at checked
    have next : mach.types_match_loop.body types values rets false 1#usize = ok (.done false) := by
      simp [mach.types_match_loop.body, count]
    rw [loop.eq_1, next, bind_ok] at checked
    cases ok_injective checked

private theorem return_moves_of_selected {s out : mach.Sel}
    {values : alloc.vec.Vec ssa.ValId} (run : mach.sel_term s (.Return values) = ok (.Ok (), out)) :
    ∃ rets moved,
      mach.types_match s.f.val_types.deref values.deref s.f.ret_types.deref = ok true ∧
      mach.abi_locs s.target values.len true = ok (.Ok rets) ∧
      mach.move_vals s values.deref rets.deref = ok (.Ok (), moved) := by
  unfold mach.sel_term at run
  obtain ⟨checked, types, run⟩ := (bind_eq_ok _ _ _).mp run
  cases checked with
  | false =>
    change Std.bind (mach.require false (toStr "return count/type mismatch")) _ = _ at run
    obtain ⟨failure, denied, run⟩ := (bind_eq_ok _ _ _).mp run
    simp only [mach.require, Bool.false_eq_true, ite_false] at denied
    obtain ⟨error, _, denied⟩ := (bind_eq_ok _ _ _).mp denied
    have rejected := ok_injective denied
    subst failure
    change Std.bind (ok (core.ops.control_flow.ControlFlow.Break
      (core.result.Result.Err _))) _ = _ at run
    rw [bind_ok] at run
    change Std.bind (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      Unit (core.convert.FromSame BeamcCore.Opt.CompileError) (.Err _)) _ = _ at run
    rw [select_error_residual, bind_ok] at run
    cases ok_injective run
  | true =>
    change Std.bind (mach.require true (toStr "return count/type mismatch")) _ = _ at run
    have allowed : mach.require true (toStr "return count/type mismatch") = ok (.Ok ()) := rfl
    rw [allowed, bind_ok] at run
    change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue ())) _ = _ at run
    rw [bind_ok] at run
    obtain ⟨layout, abi, run⟩ := (bind_eq_ok _ _ _).mp run
    cases layout with
    | Err error =>
      change Std.bind (ok (core.ops.control_flow.ControlFlow.Break
        (core.result.Result.Err error))) _ = _ at run
      rw [bind_ok] at run
      change Std.bind (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        Unit (core.convert.FromSame BeamcCore.Opt.CompileError) (.Err error)) _ = _ at run
      rw [select_error_residual, bind_ok] at run
      cases ok_injective run
    | Ok rets =>
      change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue rets)) _ = _ at run
      rw [bind_ok] at run
      obtain ⟨⟨status, moved⟩, moves, run⟩ := (bind_eq_ok _ _ _).mp run
      cases status with
      | Err error =>
        change Std.bind (ok (core.ops.control_flow.ControlFlow.Break
          (core.result.Result.Err error))) _ = _ at run
        rw [bind_ok] at run
        change Std.bind (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          Unit (core.convert.FromSame BeamcCore.Opt.CompileError) (.Err error)) _ = _ at run
        rw [select_error_residual, bind_ok] at run
        cases ok_injective run
      | Ok success =>
        cases success
        exact ⟨rets, moved, types, abi, moves⟩

/-- The bodyOps and epilogue of a real selected return block, up to its
return instruction. The prefix includes the ABI return-value moves. -/
structure AlignedReturnBlock {f : ssa.SsaFunction} {code : List mach.MachOp} {index : Usize}
    (row : AlignedBlock f code index) where
  values : alloc.vec.Vec ssa.ValId
  control : row.selected.block.term = .Return values
  bodyOps : List mach.MachOp
  frame : U32
  bounded : frame ≤ mach.MAX_FRAME_BYTES
  emitted : row.selected.after.ops.val =
    row.selected.entry.ops.val ++ bodyOps ++ [.FrameExit frame, .Ret]

/-- Recover the actual ABI moves and epilogue and retain the supplied
body prefix and return operands. -/
theorem AlignedReturnBlock.of_aligned_block {f : ssa.SsaFunction} {code : List mach.MachOp}
    {index : Usize} {values : alloc.vec.Vec ssa.ValId} {bodyOps : List mach.MachOp}
    (row : AlignedBlock f code index)
    (control : row.selected.block.term = .Return values)
    (hotPrefix : ∀ (input : BlockTerminatorInput row.selected.entry index row.selected.block)
      (rets : alloc.vec.Vec mach.MLoc) (moved : mach.Sel),
      mach.abi_locs input.before.target values.len true = ok (.Ok rets) →
      mach.move_vals input.before values.deref rets.deref = ok (.Ok (), moved) →
      input.before.f = f ∧ moved.ops.val = row.selected.entry.ops.val ++ bodyOps ∧
        moved.in_cold = false ∧ moved.frame ≤ mach.MAX_FRAME_BYTES) :
    ∃ selected : AlignedReturnBlock row, selected.values = values ∧ selected.bodyOps = bodyOps ∧
      mach.types_match f.val_types.deref values.deref f.ret_types.deref = ok true := by
  obtain ⟨input, output, selected, stateAt⟩ := selected_block_terminator row.selected
  rw [control] at selected
  obtain ⟨rets, moved, types, abi, moves⟩ := return_moves_of_selected selected
  obtain ⟨function, prefixAt, hot, bounded⟩ := hotPrefix input rets moved abi moves
  have suffix := (sel_term_return_hot_suffix types abi moves hot selected).1
  have same := congrArg mach.SelectionState.ops (ok_injective stateAt)
  change output.ops = row.selected.after.ops at same
  refine ⟨⟨values, control, bodyOps, moved.frame, bounded, ?_⟩, rfl, rfl, ?_⟩
  · rw [← same, suffix, prefixAt]
  · rwa [function] at types

/-- The selected label advances through the actual prefix and frame
teardown to the emitted return opcode, in the production Mach semantics. -/
theorem AlignedReturnBlock.run_to_return {f : ssa.SsaFunction} {code : List mach.MachOp}
    {index : Usize} {row : AlignedBlock f code index} {state : MState}
    (selected : AlignedReturnBlock row) (target : Target) (sp : U8)
    (pc : state.pc = row.selected.before.ops.val.length)
    (valid : FragmentFallsThrough state.adv selected.bodyOps) :
    let atExit := fragmentState state.adv selected.bodyOps
    let atReturn := (frameEffect target sp false selected.frame atExit).adv
    Star (functionLTS target sp code) state [] atReturn ∧ code[atReturn.pc]? = some .Ret := by
  obtain ⟨rest, codeAt⟩ := row.prefixEq
  rw [selected.emitted, row.selected.label] at codeAt
  let label := UScalar.cast .U32 index
  have rows : code = row.selected.before.ops.val ++ (.Label label :: selected.bodyOps) ++
      (.FrameExit selected.frame :: .Ret :: rest) := by
    simpa [label, List.append_assoc] using codeAt
  obtain ⟨ran, atExit⟩ := fallthrough_fragment rows pc
    (show FragmentFallsThrough state (.Label label :: selected.bodyOps) from ⟨trivial, valid⟩)
  change (fragmentState state.adv selected.bodyOps).pc =
    row.selected.before.ops.val.length + (.Label label :: selected.bodyOps).length at atExit
  let exit := fragmentState state.adv selected.bodyOps
  let beforeExit := row.selected.before.ops.val ++ (.Label label :: selected.bodyOps)
  have codeBeforeExit : code = beforeExit ++ (.FrameExit selected.frame :: .Ret :: rest) := by
    simpa only [beforeExit, List.append_assoc] using rows
  have exitAt : exit.pc = beforeExit.length := by
    simpa only [beforeExit, List.length_append] using atExit
  have frameOp : code[exit.pc]? = some (.FrameExit selected.frame) := by
    rw [exitAt]
    refine (congrArg (fun ops : List mach.MachOp => ops[beforeExit.length]?) codeBeforeExit).trans ?_
    simp
  have exitStep : FunctionStep target sp code exit (frameEffect target sp false selected.frame exit).adv :=
    .exitFrame selected.bounded frameOp
  have nextPC : (frameEffect target sp false selected.frame exit).adv.pc = beforeExit.length + 1 := by
    simp only [MState.adv, frameEffect_pc, exitAt]
  have returnOp : code[(frameEffect target sp false selected.frame exit).adv.pc]? = some .Ret := by
    rw [nextPC]
    refine (congrArg (fun ops : List mach.MachOp => ops[beforeExit.length + 1]?) codeBeforeExit).trans ?_
    rw [List.getElem?_append_right (by omega)]
    simp
  exact ⟨(local_function_trace ran).trans (.single (e := none) ⟨rfl, exitStep⟩), returnOp⟩

private theorem return_register_after_exit (target : Target) {sp : U8}
    (different : sp.val ≠ 0) (frame : U32) (s : MState) :
    ((frameEffect target sp false frame s).adv).regs 0 = s.regs 0 := by
  by_cases empty : frame = 0#u32
  · simp [frameEffect, empty, MState.adv]
  · cases target <;> simp [frameEffect, empty, MState.adv, MState.set, MState.setFlags, Ne.symm different]

/-- Compose the exact dispatch with the real return block at its selected
label. The return word is determined by the emitted prefix; frame teardown
preserves the first ABI result register. -/
theorem LinearExactSelection.continue_to_return
    {f : ssa.SsaFunction} {row : Nat} {block : ssa.SsaBlock} {selector : ssa.ValId}
    {cases : alloc.vec.Vec ssa.SwitchCase} {fallback : U32} {args : alloc.vec.Vec ssa.ValId}
    (selection : LinearExactSelection f row block selector cases fallback args)
    {input : I64} {native : MState} {destination : Usize}
    (returnRow : AlignedBlock f selection.emitted.ops.val destination)
    (returns : AlignedReturnBlock returnRow)
    (label : exactBlockChoice input cases.val fallback = UScalar.cast .U32 destination)
    (unique : ∀ pc pc', LabelAt selection.emitted.ops.val (UScalar.cast .U32 destination) pc →
      LabelAt selection.emitted.ops.val (UScalar.cast .U32 destination) pc' → pc = pc')
    (arrived : ∃ state : MState, Star (machLTS selection.emitted.ops.val) native [] state ∧
      state.regs = native.regs ∧ state.mem = native.mem ∧
      LabelAt selection.emitted.ops.val (exactBlockChoice input cases.val fallback) state.pc)
    (valid : ∀ state : MState, state.pc = returnRow.selected.before.ops.val.length →
      state.regs = native.regs → state.mem = native.mem →
      FragmentFallsThrough state.adv returns.bodyOps)
    (stackRegister : selection.functionInput.ri.sp.val ≠ 0) :
    ∃ targetEntry finish : MState,
      targetEntry.regs = native.regs ∧ targetEntry.mem = native.mem ∧
      LabelAt selection.emitted.ops.val (exactBlockChoice input cases.val fallback) targetEntry.pc ∧
      Star (functionLTS selection.functionInput.target selection.functionInput.ri.sp
        selection.emitted.ops.val) native [] finish ∧
      selection.emitted.ops.val[finish.pc]? = some .Ret ∧
      finish.regs 0 = (fragmentState targetEntry.adv returns.bodyOps).regs 0 := by
  obtain ⟨targetEntry, bodyOps, regs, mem, atLabel⟩ := arrived
  have pc := unique _ _ (label ▸ atLabel) returnRow.entryAt
  obtain ⟨follow, returned⟩ := returns.run_to_return selection.functionInput.target
    selection.functionInput.ri.sp pc (valid targetEntry pc regs mem)
  exact ⟨targetEntry, _, regs, mem, atLabel, (local_function_trace bodyOps).trans follow, returned,
    return_register_after_exit _ stackRegister _ _⟩

/-- A block that materializes its result in the first ABI return register
has the same exact word at the return boundary, including after frame exit. -/
theorem immediate_return_word {entry finish : MState} {bodyOps : List mach.MachOp} {bits : U64}
    (emitted : bodyOps = [.MovRI 0#u8 bits])
    (returned : finish.regs 0 = (fragmentState entry.adv bodyOps).regs 0) :
    finish.regs 0 = bits.bv := by
  simpa [emitted, fragmentState, BeamcProofs.Sim.effOp, MState.adv, MState.set] using returned

/-- Read the real linked constant materialization and singleton return
from the selected successor. The SSA result is computed from these two rows. -/
theorem linked_small_integer_return {World : Type} (runtime : Runtime World)
    {core : ssa.SsaProgram} {external : Exports} {program : LiftSsaExt.Program}
    {f : ssa.SsaFunction} {base row : Nat} {block : ssa.SsaBlock}
    {dst : ssa.ValId} {result : I64} {values : alloc.vec.Vec ssa.ValId} {state : State World}
    (linked : LiftSsaExt.program (funIndex := none) core external = some program)
    (member : f ∈ core.functions.val) (placed : CoreToFullSsa.ModuleFunctionAt core f base)
    (atRow : f.blocks.val[row]? = some block)
    (body : block.instrs.val = [.ConstSmall dst result])
    (control : block.term = .Return values) (singleton : values.val = [dst])
    (typed : f.val_types.val[dst.val]? = some .Term)
    (point : state.frame.point = ⟨f.mod_atom.val, CoreToFullSsa.blockPc f base row⟩)
    (top : state.stack = []) :
    TracedStep.run (LiftSsaExt.step runtime program) 2 state =
      ([.evReturn (.int result.val)], some (.inl (.returned (.int result.val)))) := by
  obtain ⟨entry, tail, _, linkedTerm, readTerm, linkedInstr⟩ :=
    LiftSsaExt.linked_rows_at linked member placed row block atRow
  let slot := CoreToFullSsa.slot entry.params.val dst
  let operand := CoreToFullSsa.operand entry.params.val dst
  let value := FullVal.int result.val
  let prim : FullSsa.Block := .prim ⟨.move, [.constant value], [slot], none⟩
  let move : LiftSsaExt.Block := .reference prim
  obtain ⟨actual, lowered, readMove⟩ := linkedInstr 0 (.ConstSmall dst result) (by simp [body])
  have coreLowered : CoreToFullSsa.instr f base entry.params.val (.ConstSmall dst result)
      (CoreToFullSsa.programLink (funIndex := none) core) = some prim := CoreToFullSsa.instr_term_small typed
  have expected : program.lowerInstr (.ofProgram core) f base entry.params.val
      (.ConstSmall dst result) (CoreToFullSsa.programLink (funIndex := none) core) = some move := by
    exact LiftSsaExt.Program.lower_reference coreLowered rfl
  rw [expected] at lowered
  have actualEq := Option.some.inj lowered
  subst actual
  have atMove : program.fetch state.frame.point = some move := by
    rw [point]
    simpa only [Nat.add_zero] using readMove
  let next := state.advance.withRegs (state.frame.regs.write slot value)
  have moved : LiftSsaExt.step runtime program state = .next [] next := by
    rw [LiftSsaExt.step_of_fetch runtime program state atMove]
    simp [LiftSsaExt.exec, FullSsa.exec, FullSsa.execPrim, FullSsa.Operand.read,
      FullSsa.bindResults, Prim.eval, move, prim, next]
  rw [control, return_term_block f base entry.params.val singleton] at linkedTerm
  have tailEq := Option.some.inj linkedTerm
  have atReturn : program.fetch next.frame.point = some (.reference (.control (.retMany [operand]))) := by
    rw [← tailEq] at readTerm
    simpa [next, operand, State.advance, State.atPc, State.withRegs, point, body] using readTerm
  have valueAt : operand.read next.frame.regs = some value := by
    simp [operand, CoreToFullSsa.operand, FullSsa.Operand.read, next, slot, RegFile.write, State.withRegs]
  have finished := linked_return_value runtime (.singleton operand) atReturn valueAt (by
    simpa [next, State.advance, State.atPc, State.withRegs] using top)
  simp only [TracedStep.run, moved, finished, List.nil_append, value]

/-- The linked SSA return and the real emitted Mach return agree on the
same tagged small integer. The dispatch is the one certified from the
canonical BEAM switch and the compacted case table. -/
theorem LinearExactSelection.continue_to_small_integer_return {World : Type}
    (runtime : Runtime World)
    {core : ssa.SsaProgram} {external : Exports} {program : LiftSsaExt.Program}
    {f : ssa.SsaFunction} {row base : Nat} {block : ssa.SsaBlock} {selector : ssa.ValId}
    {cases : alloc.vec.Vec ssa.SwitchCase} {fallback : U32} {args : alloc.vec.Vec ssa.ValId}
    (selection : LinearExactSelection f row block selector cases fallback args)
    {input result : I64} {native : MState} {destination : Usize} {ssaEntry : State World}
    {dst : ssa.ValId} {word : U64}
    {returnRow : AlignedBlock f selection.emitted.ops.val destination}
    (returns : AlignedReturnBlock returnRow)
    (label : exactBlockChoice input cases.val fallback = UScalar.cast .U32 destination)
    (unique : ∀ pc pc', LabelAt selection.emitted.ops.val (UScalar.cast .U32 destination) pc →
      LabelAt selection.emitted.ops.val (UScalar.cast .U32 destination) pc' → pc = pc')
    (arrived : ∃ state : MState, Star (machLTS selection.emitted.ops.val) native [] state ∧
      state.regs = native.regs ∧ state.mem = native.mem ∧
      LabelAt selection.emitted.ops.val (exactBlockChoice input cases.val fallback) state.pc)
    (linked : LiftSsaExt.program (funIndex := none) core external = some program)
    (member : f ∈ core.functions.val) (placed : CoreToFullSsa.ModuleFunctionAt core f base)
    (body : returnRow.selected.block.instrs.val = [.ConstSmall dst result])
    (singleton : returns.values.val = [dst]) (typed : f.val_types.val[dst.val]? = some .Term)
    (point : ssaEntry.frame.point = ⟨f.mod_atom.val, CoreToFullSsa.blockPc f base destination.val⟩)
    (top : ssaEntry.stack = [])
    (nativePrefix : returns.bodyOps = [.MovRI 0#u8 word])
    (encode : beamc_core.abi.encode_small result = ok (some word))
    (stackRegister : selection.functionInput.ri.sp.val ≠ 0) :
    ∃ finish : MState,
      TracedStep.run (LiftSsaExt.step runtime program) 2 ssaEntry =
        ([.evReturn (.int result.val)], some (.inl (.returned (.int result.val)))) ∧
      Star (functionLTS selection.functionInput.target selection.functionInput.ri.sp
        selection.emitted.ops.val) native [] finish ∧
      selection.emitted.ops.val[finish.pc]? = some .Ret ∧
      beamc_core.abi.encode_small result = ok (some word) ∧ finish.regs 0 = word.bv := by
  have ranSSA := linked_small_integer_return runtime linked member placed returnRow.selected.blockAt
    body returns.control singleton typed point top
  have prefixValid : ∀ state : MState, FragmentFallsThrough state.adv returns.bodyOps := by
    intro state
    simp [nativePrefix, FragmentFallsThrough, FallsThrough, IsGpr]
  obtain ⟨entry, finish, _, _, _, ranNative, ret, wordAt⟩ :=
    selection.continue_to_return returnRow returns label unique arrived
      (fun state _ _ _ => prefixValid state) stackRegister
  exact ⟨finish, ranSSA, ranNative, ret, encode, immediate_return_word nativePrefix wordAt⟩

private theorem source_small_integer_return {World : Type} (runtime : Runtime World)
    (source : LiftGuard.SourceProgram) (state : State World) (result : I64)
    (atLabel : source.fetch state.frame.point =
      some (.reference (.jump (state.frame.point.pc + 1))))
    (atMove : source.fetch state.advance.frame.point =
      some (.reference (.exec .move [.lit (.int result.val)] [0])))
    (atReturn : source.fetch state.advance.advance.frame.point = some (.reference (.ret (.reg 0))))
    (top : state.stack = []) :
    TracedStep.run (LiftGuard.sourceStep runtime source) 3 state =
      ([.evReturn (.int result.val)], some (.inl (.returned (.int result.val)))) := by
  let next := state.advance.advance.withRegs (state.frame.regs.write 0 (.int result.val))
  have labelStep : LiftGuard.sourceStep runtime source state = .next [] state.advance := by
    rw [LiftGuard.source_fetch_reference runtime source state atLabel]
    simp [FullBeam.exec, jump, State.advance]
  have moveStep : LiftGuard.sourceStep runtime source state.advance = .next [] next := by
    rw [LiftGuard.source_fetch_reference runtime source state.advance atMove]
    rfl
  have returnStep : LiftGuard.sourceStep runtime source next =
      .done [.evReturn (.int result.val)] (.returned (.int result.val)) := by
    rw [LiftGuard.source_fetch_reference runtime source next atReturn]
    simp [FullBeam.exec, FullBeam.Src.read, next, State.advance, State.atPc, State.withRegs,
      RegFile.write, returnValue, returnValues, top]
  simp only [TracedStep.run, labelStep, moveStep, returnStep, List.nil_append]

/-- The canonical BEAM arm executes its label, literal move and return.
The relocated SSA arm returns the same integer, and the selected Mach
stream reaches its return opcode with the corresponding ABI word. -/
theorem ProductionCompaction.canonical_exact_select_returns {World : Type}
    (runtime : Runtime World) (build : ProductionCompaction) [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf build.original]
    {link : Frontend.Linkage} {literals : Nat → List (Option FullVal)}
    {raw sourceModule : LiftGuard.SourceProgram} {names : LiftSourceNames.ModuleNames}
    {moduleIndex : Nat} {moduleNames : LiftSourceNames.Names}
    {beamState liftedState : State World} {native : MState} {input : I64} {word : U64}
    {instruction : LiftGuard.SourceSelect} {sourceCases : List (FullVal × Nat)}
    {base afterBase row : Nat} {beforeBlock entry : ssa.SsaBlock} {selector : ssa.ValId}
    {cases : alloc.vec.Vec ssa.SwitchCase} {fallback : U32} {args : alloc.vec.Vec ssa.ValId}
    (site : CompactedExactSwitch build.source build.target row selector cases fallback args)
    {start emitted : mach.Sel} {live : lower_rt.Liveness} {offsets : Slice U32} {points switchIndex : Usize}
    (selectorRun : mach.select_function_blocks start live offsets points = ok (.Ok emitted))
    (function : start.f = build.target)
    (switchRow : AlignedBlock build.target emitted.ops.val switchIndex)
    (switchAt : switchIndex.val = site.rowAfter)
    (switchBlock : switchRow.selected.block = site.block)
    (operands : ∀ before : BlockTerminatorInput switchRow.selected.entry switchIndex switchRow.selected.block,
      ∃ path : LinearExactOperands before.before build.target switchIndex selector site.casesAfter
        site.fallbackAfter args,
        native.pc = before.before.ops.val.length ∧ native.regs path.key.val = word.bv)
    (labels : ∀ label, label = site.fallbackAfter ∨ label ∈ site.casesAfter.val.map ssa.SwitchCase.target →
      ∃ pc, LabelAt emitted.ops.val label pc)
    (projected : LiftSourceNames.projectModules link build.plan literals = some (raw, names))
    (moduleRange : moduleIndex < build.plan.prog.modules.val.length)
    (moduleRun : LiftSourceNames.preparedModule link build.plan literals moduleIndex =
      some (beamState.frame.point.modAtom, sourceModule, moduleNames))
    (sourceAt : sourceModule.fetch beamState.frame.point = some (.select instruction))
    (kind : instruction.kind = .Exact)
    (sourceRead : instruction.operand.read beamState.frame.regs = some (.int input.val))
    (sourceKeys : instruction.readCases beamState.frame.regs = some sourceCases)
    (agreement : LiftMixed.StatesAgree build.original build.lifted beamState liftedState)
    (sourceTable : List.Forall₂ (fun a b => a.1 = LiftSsaExt.switchKey b.key ∧
      ExactSelectSuccessor build.original build.source base beamState liftedState a.2 b.target)
      sourceCases cases.val)
    (sourceDefault : ExactSelectSuccessor build.original build.source base beamState liftedState
      instruction.fallback fallback)
    (sourceForward : ∀ pc, pc = instruction.fallback ∨ pc ∈ sourceCases.map Prod.snd →
      beamState.frame.point.pc < pc)
    (beforePlaced : CoreToFullSsa.ModuleFunctionAt build.original build.source base)
    (afterPlaced : CoreToFullSsa.ModuleFunctionAt build.optimized build.target afterBase)
    (entryAt : build.source.blocks.val.head? = some entry)
    (beforeAt : build.source.blocks.val[row]? = some beforeBlock)
    (beforeTerm : beforeBlock.term = .Switch selector .Exact cases fallback args)
    (atLeastTwo : 2 ≤ cases.val.length)
    (beforePC : liftedState.frame.point = ⟨build.source.mod_atom.val,
      CoreToFullSsa.blockPc build.source base row + beforeBlock.instrs.val.length⟩)
    (selectorRead : (CoreToFullSsa.operand entry.params.val selector).read liftedState.frame.regs =
      some (.int input.val))
    (emptyArgs : ∀ arm ∈ cases.val, arm.args.val = []) (emptyDefault : args.val = [])
    (forwardBefore : ∀ label, label = fallback ∨ label ∈ cases.val.map ssa.SwitchCase.target →
      liftedState.frame.point.pc < CoreToFullSsa.blockPc build.source base label.val)
    (forwardAfter : ∀ label, label = site.fallbackAfter ∨ label ∈ site.casesAfter.val.map ssa.SwitchCase.target →
      CoreToFullSsa.blockPc build.target afterBase site.rowAfter + site.block.instrs.val.length <
        CoreToFullSsa.blockPc build.target afterBase label.val)
    (encoded : beamc_core.abi.encode_small input = ok (some word))
    {destination : Usize} {result : I64} {resultWord : U64}
    (returnRow : AlignedBlock build.target emitted.ops.val destination)
    (label : exactBlockChoice input site.casesAfter.val site.fallbackAfter = UScalar.cast .U32 destination)
    (labelIndex : (UScalar.cast .U32 destination).val = destination.val)
    (unique : ∀ pc pc', LabelAt emitted.ops.val (UScalar.cast .U32 destination) pc →
      LabelAt emitted.ops.val (UScalar.cast .U32 destination) pc' → pc = pc')
    (returnPlacement :
      let sourcePc := LiftSsaExt.selectDestination .Exact (.int input.val) sourceCases instruction.fallback
      let oldLabel := exactBlockChoice input cases.val fallback
      LiftMixed.FramePlacement build.original (beamState.atPc (sourcePc + 1)).frame
        (liftedState.atPc (CoreToFullSsa.blockPc build.source base oldLabel.val)).frame)
    (returnCode : SmallReturnBytecode returnPlacement result)
    (returnFunction : returnPlacement.fn = build.source)
    (returnBase : returnPlacement.base = base)
    (returnLabel : returnPlacement.dense.val = (exactBlockChoice input cases.val fallback).val)
    (sourceReturn :
      let sourcePc := LiftSsaExt.selectDestination .Exact (.int input.val) sourceCases instruction.fallback
      let moduleAtom := beamState.frame.point.modAtom
      sourceModule.fetch ⟨moduleAtom, sourcePc⟩ = some (.reference (.jump (sourcePc + 1))) ∧
      sourceModule.fetch ⟨moduleAtom, sourcePc + 1⟩ =
        some (.reference (.exec .move [.lit (.int result.val)] [0])) ∧
      sourceModule.fetch ⟨moduleAtom, sourcePc + 1 + 1⟩ = some (.reference (.ret (.reg 0))))
    (returnSignature : build.target.ret_types.val = [.Term])
    (returnPrefix : ∀ values, returnRow.selected.block.term = .Return values →
      ∀ (before : BlockTerminatorInput returnRow.selected.entry destination returnRow.selected.block)
        (rets : alloc.vec.Vec mach.MLoc) (moved : mach.Sel),
        mach.abi_locs before.before.target values.len true = ok (.Ok rets) →
        mach.move_vals before.before values.deref rets.deref = ok (.Ok (), moved) →
        before.before.f = build.target ∧
          moved.ops.val = returnRow.selected.entry.ops.val ++ [.MovRI 0#u8 resultWord] ∧
          moved.in_cold = false ∧ moved.frame ≤ mach.MAX_FRAME_BYTES)
    (top : liftedState.stack = [])
    (resultEncoded : beamc_core.abi.encode_small result = ok (some resultWord))
    (stackRegister : start.ri.sp.val ≠ 0) :
    let sourcePc := LiftSsaExt.selectDestination .Exact (.int input.val) sourceCases instruction.fallback
    let oldLabel := exactBlockChoice input cases.val fallback
    let newLabel := exactBlockChoice input site.casesAfter.val site.fallbackAfter
    let optimized := liftedState.atPc
      (CoreToFullSsa.blockPc build.target afterBase site.rowAfter + site.block.instrs.val.length)
    (¬ LiftVertical.Representable build.lifted) ∧ (¬ LiftVertical.Representable build.compacted) ∧
    LiftMixed.StatesAgree build.original build.lifted (beamState.atPc sourcePc)
      (liftedState.atPc (CoreToFullSsa.blockPc build.source base oldLabel.val)) ∧
    CompactedLabel site.layout oldLabel newLabel ∧
    LiftGuard.sourceStep runtime (LiftSourceNames.canonicalModules names raw) beamState =
      .next [] (beamState.atPc sourcePc) ∧
    TracedStep.run (LiftGuard.sourceStep runtime (LiftSourceNames.canonicalModules names raw)) 4 beamState =
      ([.evReturn (.int result.val)], some (.inl (.returned (.int result.val)))) ∧
    TracedStep.run (LiftSsaExt.step runtime build.compacted) 3 optimized =
      ([.evReturn (.int result.val)], some (.inl (.returned (.int result.val)))) ∧
    ∃ finish : MState,
      Star (functionLTS start.target start.ri.sp emitted.ops.val)
        native [] finish ∧ emitted.ops.val[finish.pc]? = some .Ret ∧ finish.regs 0 = resultWord.bv := by
  have emptyMoves : args.deref.len = 0#usize := by
    apply UScalar.eq_of_val_eq
    simp [emptyDefault, BeamcProofs.Ssa.deref_val]
  obtain ⟨_, _, mach, actual, inputEq, _, _, nativePC, nativeInput⟩ :=
    LinearExactSelection.of_aligned_block (checked := fun before key =>
      native.pc = before.ops.val.length ∧ native.regs key.val = word.bv)
      selectorRun function switchRow switchAt switchBlock ((congrArg ssa.SsaBlock.term switchBlock).trans site.control)
      emptyMoves operands labels
  subst emitted
  let optimized := liftedState.atPc
    (CoreToFullSsa.blockPc build.target afterBase site.rowAfter + site.block.instrs.val.length)
  let destinationPc := CoreToFullSsa.blockPc build.target afterBase destination.val
  let sourcePc := LiftSsaExt.selectDestination .Exact (.int input.val) sourceCases instruction.fallback
  let oldLabel := exactBlockChoice input cases.val fallback
  let canonical := LiftSourceNames.canonicalModules names raw
  obtain ⟨_, outsideBefore, outsideAfter, coupled, relocated, beam, _, dispatch, arrived⟩ :=
    build.canonical_exact_select_to_mach runtime site mach projected moduleRange moduleRun sourceAt
      kind sourceRead sourceKeys agreement sourceTable sourceDefault sourceForward beforePlaced
      afterPlaced entryAt beforeAt beforeTerm atLeastTwo beforePC selectorRead emptyArgs emptyDefault
      forwardBefore (by rw [← directIntegerArm_labels mach.ordered]; exact forwardAfter) nativePC nativeInput encoded
  have zeroOffset : returnPlacement.offset = 0 := by
    have pc := congrArg Point.pc returnPlacement.targetPc
    change CoreToFullSsa.blockPc build.source base oldLabel.val =
      CoreToFullSsa.blockPc returnPlacement.fn returnPlacement.base returnPlacement.dense.val +
        returnPlacement.offset at pc
    rw [returnFunction, returnBase, returnLabel] at pc
    change _ = CoreToFullSsa.blockPc build.source base oldLabel.val + _ at pc
    omega
  obtain ⟨oldBound, dst, values, liftedBody, liftedReturn, singleton⟩ :=
    returnCode.lifted_row resultEncoded zeroOffset
  have originalRow : build.source.blocks.val[oldLabel.val]? = some returnPlacement.row := by
    have placement := returnPlacement.rowAt
    rw [returnFunction, returnLabel] at placement
    exact placement
  have newRow : build.target.blocks.val[(exactBlockChoice input site.casesAfter.val site.fallbackAfter).val]? =
      some returnRow.selected.block := by rw [label, labelIndex]; exact returnRow.selected.blockAt
  have reachable : ∀ layout, site.layout = some layout → Reaches layout.graph oldLabel.val := by
    intro layout chosen
    apply layout.edge_reachable beforeAt (site.sourceReachable layout chosen)
    · have inside := (List.getElem?_eq_some_iff.mp originalRow).1
      rw [returnFunction] at oldBound
      change oldLabel.val < (UScalar.cast .U32 build.source.blocks.len).val
      rw [UScalar.cast_val_eq]
      rw [Nat.mod_eq_of_lt (by simp; scalar_tac)]
      simpa using inside
    · have member := exactBlockChoice_mem input cases.val fallback
      change oldLabel = fallback ∨ oldLabel ∈ cases.val.map ssa.SwitchCase.target at member
      rw [beforeTerm]
      exact .inr (by simpa only [BeamcProofs.Ssa.termTargets, List.mem_append, List.mem_singleton]
        using member.symm)
  obtain ⟨body, control⟩ := site.retained_small_return relocated originalRow newRow reachable liftedBody liftedReturn
  obtain ⟨returns, valuesEq, nativePrefix, types⟩ :=
    AlignedReturnBlock.of_aligned_block returnRow control (returnPrefix values control)
  have checkedType := match_single_term (types := build.target.val_types.deref)
    (values := values.deref) (rets := build.target.ret_types.deref) (id := dst)
    (by simpa only [BeamcProofs.Ssa.deref_val] using singleton)
    (by simpa only [BeamcProofs.Ssa.deref_val] using returnSignature) types
  have typed : build.target.val_types.val[dst.val]? = some .Term := by
    simpa only [BeamcProofs.Ssa.deref_val] using checkedType
  obtain ⟨atLabel, atMove, atReturn⟩ := sourceReturn
  have sourceFetch := (prepared_entry_lookup projected moduleRange moduleRun).2.2.2
  have sourceTop : beamState.stack = [] := by
    simpa [top] using agreement.saved.length_eq
  have selectedReturns := source_small_integer_return runtime canonical (beamState.atPc sourcePc) result
    (by
      change canonical.fetch ⟨beamState.frame.point.modAtom, sourcePc⟩ = _
      rw [LiftSourceNames.canonical_fetch, sourceFetch, atLabel]
      rfl)
    (by
      change canonical.fetch ⟨beamState.frame.point.modAtom, sourcePc + 1⟩ = _
      rw [LiftSourceNames.canonical_fetch, sourceFetch, atMove]
      rfl)
    (by
      change canonical.fetch ⟨beamState.frame.point.modAtom, sourcePc + 1 + 1⟩ = _
      rw [LiftSourceNames.canonical_fetch, sourceFetch, atReturn]
      rfl)
    sourceTop
  have beamReturns : TracedStep.run (LiftGuard.sourceStep runtime canonical) 4 beamState =
      ([.evReturn (.int result.val)], some (.inl (.returned (.int result.val)))) := by
    rw [TracedStep.run, beam]
    exact selectedReturns
  have entry : (optimized.atPc destinationPc).frame.point =
      ⟨build.target.mod_atom.val, destinationPc⟩ := by
    simp [optimized, State.atPc, beforePC, site.same_module]
  have emptyStack : (optimized.atPc destinationPc).stack = [] := top
  obtain ⟨finish, returned, ran, atRet, _, bits⟩ :=
    mach.continue_to_small_integer_return runtime returns label unique arrived build.linkedOptimized
      build.optimized_member afterPlaced body (by rwa [valuesEq])
      typed entry emptyStack nativePrefix
      resultEncoded (by rwa [inputEq])
  have atDestination : LiftSsaExt.step runtime build.compacted optimized =
      .next [] (optimized.atPc destinationPc) := by
    simpa only [destinationPc, label, labelIndex] using dispatch
  refine ⟨outsideBefore, outsideAfter, coupled, relocated, beam, beamReturns, ?_, finish,
    ?_, atRet, bits⟩
  · change TracedStep.run (LiftSsaExt.step runtime build.compacted) 3 optimized = _
    rw [TracedStep.run, atDestination]
    exact returned
  · rw [← inputEq]
    exact ran

end BeamcProofs.Sim.EndToEnd
