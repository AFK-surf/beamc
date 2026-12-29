import BeamcProofs.Mach.SelectWitness.Fixtures
import BeamcProofs.Mach.SelectChecks
import BeamcProofs.Mach.SelectTuple
import BeamcProofs.Mach.SelectPostprocess

namespace BeamcProofs.Mach.SelectRefinement

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Mach BeamcCore.Opt beamc_core

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000
set_option cbv.maxSteps 2000000

open WitnessFixture
open scoped BeamcProofs.Mach.SelectRefinement.SelectorEvaluation BeamcProofs.Mach.SelectRefinement.WitnessFixture

open BeamcProofs.Sim (MState MachStep LabelAt machLTS cmpCond aluVal aluFlags effOp)
open BeamcProofs.Spec.Mach (Star)
open BeamcProofs.Sim.SsaToMach.MachLowerMoveEffects (applyMoveOps MoveExecutable)

private def heapTupleElems : alloc.vec.Vec ssa.ValId := fixtureVec [0#u32]

private def heapTupleOp : ssa.SsaInstr := .MakeTuple 1#u32 heapTupleElems false

private def heapTupleFunc : ssa.SsaFunction :=
  { func with
    arity := 1#u16
    param_types := fixtureVec [.Term]
    val_types := fixtureVec [.Term, .Term]
    blocks := fixtureVec [{ block with
      params := fixtureVec [0#u32]
      instrs := fixtureVec [.HeapCheck 2#u32, heapTupleOp]
      term := .Return (fixtureVec [1#u32]) }] }

private def heapTupleSites : alloc.vec.Vec lower_rt.Safepoint :=
  fixtureVec [⟨0#u32, 0#u32, 0#u32, fixtureVec [(0#u32, .TaggedTerm)]⟩]

private def heapTupleProgram : lower_rt.LowProgram :=
  { answerProgram with functions := fixtureVec [⟨heapTupleFunc, heapTupleSites⟩] }

private def heapTupleAssignment : witness.FuncRegAllocWitness :=
  ⟨0#u32, 0#u32, fixtureVec [(0#u32, .Reg 0#u8), (1#u32, .Reg 0#u8)]⟩

private def heapTupleWitnesses : Slice witness.FuncRegAllocWitness :=
  Slice.from [heapTupleAssignment] (by scalar_tac)

private def heapTupleLocs : alloc.vec.Vec (Option witness.PhysLoc) :=
  fixtureVec [some (.Reg 0#u8), some (.Reg 0#u8)]

private def heapTupleEmptyLocs : alloc.vec.Vec (Option witness.PhysLoc) :=
  fixtureVec [none, none]

private def heapTupleNothrow : Slice Bool := Slice.from [true] (by scalar_tac)

private theorem heapTupleDefs :
    mach.validate_regalloc_w_loop1 heapTupleFunc.blocks heapTupleLocs true 0#usize = ok true := by
  rcases System.Platform.numBits_eq with h | h <;> (conv_lhs => cbv)

private theorem heapTupleInterference : mach.validate_regalloc_w_loop2 heapTupleFunc.id heapTupleFunc.mod_atom heapTupleFunc.fun_atom
    heapTupleFunc.arity heapTupleFunc.conv heapTupleFunc.param_types heapTupleFunc.ret_types heapTupleFunc.blocks heapTupleFunc.val_types
    live webs Target.LinuxX86_64 heapTupleLocs true 0#usize ⟨regMarks 0#u32 0#u32 0#u32, 0#u32⟩ = ok true := by
  rcases System.Platform.numBits_eq with h | h <;> (conv_lhs => cbv)

private theorem heapTupleValidation :
    mach.validate_regalloc_w heapTupleFunc live webs .LinuxX86_64 heapTupleAssignment = ok (.Ok heapTupleLocs) := by
  have hfunc : core.cmp.PartialEq.ne.trait_default ssa.FuncId.Insts.CoreCmpPartialEqFuncId
      heapTupleAssignment.func heapTupleFunc.id = ok false := by
    conv_lhs => cbv
  have hframe : heapTupleAssignment.frame_size % 8#u32 = ok 0#u32 := by rfl
  have hsize : ¬ heapTupleAssignment.frame_size > mach.MAX_SPILL_BYTES := by
    unfold heapTupleAssignment mach.MAX_SPILL_BYTES
    scalar_tac
  have hloc : alloc.vec.Vec.resize (core.option.Option.Insts.CoreCloneClone
      BeamcCore.Mach.witness.PhysLoc.Insts.CoreCloneClone) (alloc.vec.Vec.new (Option witness.PhysLoc))
      heapTupleFunc.val_types.len none = ok heapTupleEmptyLocs := by
    fixture_run
  have div : (UScalar.cast .Usize mach.MAX_SPILL_BYTES) / 8#usize = ok 2048#usize := by
    fixture_run
  have add0 : (64#usize : Usize) + 2048#usize = ok 2112#usize := by
    fixture_run
  have add1 : (2112#usize : Usize) + 1#usize = ok 2113#usize := by
    fixture_run
  have same : ((0#u32 : U32) != 0#u32) = false := by decide
  have tupleLocs : mach.validate_regalloc_w_loop0 heapTupleFunc.val_types heapTupleAssignment.frame_size
      heapTupleAssignment.assignments mach.X86_REGS.alloc mach.X86_REGS.falloc heapTupleFunc.val_types.len
      heapTupleEmptyLocs (-1)#i64 true false 0#usize = ok (heapTupleLocs, true, false) := by
    fixture_run
  simp only [mach.validate_regalloc_w, mach.reg_info, hfunc, hframe, same, hsize, bind_ok,
    Bool.false_eq_true, ite_false, hloc, tupleLocs, lift, div, add0, add1,
    resizeMarks]
  change Std.bind (mach.validate_regalloc_w_loop1 heapTupleFunc.blocks heapTupleLocs true 0#usize) _ = _
  rw [heapTupleDefs, bind_ok]
  change Std.bind (mach.validate_regalloc_w_loop2 heapTupleFunc.id heapTupleFunc.mod_atom heapTupleFunc.fun_atom
    heapTupleFunc.arity heapTupleFunc.conv heapTupleFunc.param_types heapTupleFunc.ret_types heapTupleFunc.blocks heapTupleFunc.val_types
    live webs Target.LinuxX86_64 heapTupleLocs true 0#usize ⟨zeroMarks, 0#u32⟩) _ = _
  rw [clearRegMarks, heapTupleInterference, bind_ok]
  rfl

private theorem heapTupleAllocation :
    mach.select_regalloc heapTupleFunc live webs .LinuxX86_64 heapTupleWitnesses =
      ok (.Ok (heapTupleAssignment, heapTupleLocs, .Witness)) := by
  have found : mach.find_witness heapTupleWitnesses heapTupleFunc.id = ok (some 0#usize) := by
    fixture_run
  have atZero : Slice.index_usize heapTupleWitnesses 0#usize = ok heapTupleAssignment :=
    BeamcProofs.Sim.slice_index_ok' _ _ _ rfl
  have compact :
      mach.compact_witness_spills heapTupleFunc live webs .LinuxX86_64 heapTupleAssignment heapTupleLocs =
        ok (heapTupleAssignment, heapTupleLocs) := by
    fixture_run
  simp only [mach.select_regalloc, found, bind_ok, atZero, heapTupleValidation, compact]
  rfl

private theorem heapTupleLive : lower_rt.compute_liveness heapTupleFunc = ok live := by fixture_run

private theorem heapTupleWebs : lower_rt.bs_webs_lv heapTupleFunc live = ok webs := by fixture_run

private theorem heapTupleLow :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice lower_rt.LowFunction)
      heapTupleProgram.functions 0#usize =
      ok ⟨heapTupleFunc, heapTupleSites⟩ :=
  BeamcProofs.Sim.vec_index_at _ _ _ rfl

private def heapTuplePlan : mach.Plan :=
  let flags := fixtureVec [false, false]
  let noRaw := core.num.U32.MAX
  let noBlock := core.num.Usize.MAX
  { consts := fixtureVec [none, none]
    lit_idx := fixtureVec [none, none]
    skip_def := flags
    small := flags
    bs_raw_into := fixtureVec [noRaw, noRaw]
    unbox_noop := flags
    raw_pos := flags
    fused := fixtureVec [noBlock]
    npred := fixtureVec [0#u32]
    last_pred := fixtureVec [noBlock]
    box_skip := flags
    box_zero_alloc := flags
    box_src := fixtureVec [noRaw, noRaw] }

private theorem heapTuplePlanRun :
    mach.make_plan heapTupleFunc webs heapTupleLocs .LinuxX86_64 heapTupleProgram.literals.deref false =
      ok heapTuplePlan := by fixture_run

private def heapTupleSelect :=
  mach.select_function heapTupleProgram 0#usize .LinuxX86_64 heapTupleWitnesses heapTupleNothrow false

private def heapTupleInit :=
  selectFunctionInit heapTupleProgram 0#usize .LinuxX86_64 heapTupleWitnesses heapTupleNothrow false

private structure HeapTupleStages where
  regs : mach.RegInfo
  prepared : Result (U32 × alloc.vec.Vec mach.MachOp)
  propagate : Bool
  skipped : List U32
  rejoin : alloc.vec.Vec (U32 × U64)
  labels : U32
  tables : alloc.vec.Vec mach.JumpTable
  rows : List mach.MachOp

private def heapTupleStagesOf (s selected : mach.Sel) (ops : alloc.vec.Vec mach.MachOp) :
    HeapTupleStages :=
  ⟨s.ri, finishSelectedFrame s 0#u8 ops, selected.propagate_used,
    selected.skipped_safepoints.val, selected.rejoin, selected.next_label, selected.jump_tables, ops.val⟩

private def heapTupleRowsFrom
    (init : Result (mach.Sel × lower_rt.Liveness × Slice U32 × alloc.vec.Vec mach.MachSafepoint)) :
    Result HeapTupleStages := do
  let state ← init
  let prologue ← mach.emit_function_prologue state.1
  match prologue.1 with
  | .Err _ => fail .panic
  | .Ok grow =>
    let result ← mach.select_function_blocks prologue.2 state.2.1 state.2.2.1 state.2.2.2.len
    match result with
    | .Err _ => fail .panic
    | .Ok selected =>
      let raw ← mach.merge_function_ops state.1.frame grow selected.ops selected.cold
      ok (heapTupleStagesOf state.1 selected raw)

private theorem heapTupleRowsFrom_success {init s live offsets points prologue grow selected merged count}
    (startup : init = ok (s, live, offsets, points))
    (prologueRun : mach.emit_function_prologue s = ok (.Ok grow, prologue))
    (pointsCount : points.len = count)
    (blocksRun : mach.select_function_blocks prologue live offsets count = ok (.Ok selected))
    (mergeRun : mach.merge_function_ops s.frame grow selected.ops selected.cold = ok merged) :
    heapTupleRowsFrom init = ok (heapTupleStagesOf s selected merged) := by
  simp only [heapTupleRowsFrom, startup, bind_ok, prologueRun, pointsCount, blocksRun, mergeRun]

private def heapTupleStages := heapTupleRowsFrom heapTupleInit

private def heapTupleStart : mach.Sel :=
  { answerBlockSel with
    prog := heapTupleProgram, f := heapTupleFunc, locs := heapTupleLocs
    ops := fixtureVec [.FrameEnter 8#u32, .MovRR 0#u8 7#u8, .Label 0#u32]
    plan := { answerBlockSel.plan with
      consts := fixtureVec [none, none]
      lit_idx := fixtureVec [none, none]
      skip_def := fixtureVec [false, false] }
    det := ⟨2#usize, fixtureVec [0#u32, 1#u32, 2#u32, 3#u32],
      fixtureVec [1#u32, 0#u32, 0#u32], fixtureVec [0#u32, 1#u32, 2#u32],
      fixtureVec [1#u32, 0#u32], fixtureVec [0#u32, 0#u32, 0#u32], fixtureVec []⟩
    save_off := fixtureVec [0#i32], next_label := 4#u32 }

private def heapTupleOps : List mach.MachOp :=
  [.Store 0#u8 13#u8 8#i32, .MovRI 10#u8 64#u64, .Store 10#u8 13#u8 0#i32,
    .Lea 0#u8 13#u8 2#i32, .AluRI .Add 13#u8 16#i32]

private def heapTupleReturns : List mach.MachOp := [.FrameExit 8#u32, .Ret]

private def heapTupleRawLiteral : List mach.MachOp :=
  [.FrameEnter 8#u32, .MovRR 0#u8 7#u8, .Label 0#u32,
    .Lea 10#u8 13#u8 16#i32, .Load 11#u8 15#u8 abi.CTX_OFF_HEAP_LIMIT,
    .CmpRR 10#u8 11#u8, .Jcc .Ugt 4#u32, .Label 5#u32] ++ heapTupleOps ++
  [.FrameExit 8#u32, .Ret, .Label 4#u32, .Store 0#u8 4#u8 0#i32, .MovRR 7#u8 15#u8,
    .MovRI 6#u8 2#u64, .CallRt .GcAlloc 0#u32, .Load 0#u8 4#u8 0#i32, .Jmp 5#u32]

private def heapTupleAfterCheck : mach.Sel :=
  { heapTupleStart with
    ops := fixtureVec (heapTupleRawLiteral.take 8) (by change 8 ≤ Usize.max; scalar_tac)
    cold := fixtureVec (heapTupleRawLiteral.drop 15) (by change 7 ≤ Usize.max; scalar_tac)
    next_label := 6#u32
    sp_next := 1#u32
    rejoin := fixtureVec [(5#u32, 1#u64)] }

private def heapTupleBuilt : mach.Sel × mach.Sel :=
  (heapTupleAfterCheck, fixtureRows heapTupleAfterCheck (heapTupleRawLiteral.take 13)
    (by change 13 ≤ Usize.max; scalar_tac))

private theorem heapTupleCheck :
    mach.sel_instr heapTupleStart (.HeapCheck 2#u32) = ok (.Ok (), heapTupleBuilt.1) := by
  fixture_run

private def heapTupleRaw : List mach.MachOp :=
  heapTupleBuilt.2.ops.val ++ (heapTupleReturns ++ heapTupleBuilt.2.cold.val)

private theorem heapTupleLocalRows : heapTupleRaw = heapTupleRawLiteral := rfl

private def heapTupleField : mach.MachOp := .Store 0#u8 13#u8 8#i32

private def heapTupleGuardedRows (suffix : List mach.MachOp)
    (bound : (heapTupleRawLiteral.take 8 ++ suffix).length ≤ Usize.max) : mach.Sel :=
  fixtureRows heapTupleBuilt.1 (heapTupleRawLiteral.take 8 ++ suffix) bound

private theorem heapTupleConstructor :
    mach.sel_instr heapTupleBuilt.1 heapTupleOp = ok (.Ok (), heapTupleBuilt.2) ∧
      heapTupleBuilt.2.ops.val = heapTupleBuilt.1.ops.val ++ heapTupleOps ∧
      heapTupleBuilt.2.in_cold = false := by
  let elements := heapTupleGuardedRows [heapTupleField]
    (by simp [heapTupleRawLiteral, heapTupleOps]; scalar_tac)
  let loaded := heapTupleGuardedRows [heapTupleField, .MovRI 10#u8 64#u64]
    (by simp [heapTupleRawLiteral, heapTupleOps]; scalar_tac)
  let stored := heapTupleGuardedRows [heapTupleField, .MovRI 10#u8 64#u64, .Store 10#u8 13#u8 0#i32]
    (by simp [heapTupleRawLiteral, heapTupleOps]; scalar_tac)
  let tagged := heapTupleGuardedRows
    [heapTupleField, .MovRI 10#u8 64#u64, .Store 10#u8 13#u8 0#i32, .Lea 0#u8 13#u8 2#i32]
    (by simp [heapTupleRawLiteral, heapTupleOps]; scalar_tac)
  have field : mach.emit_tuple_elements heapTupleBuilt.1 heapTupleElems.deref
      heapTupleBuilt.1.ri.heap 0#i32 heapTupleBuilt.1.ri.s0 = ok (.Ok (), elements) := by
    dsimp only [elements]
    fixture_run
  have elementRows : elements.ops.val = heapTupleBuilt.1.ops.val ++ [heapTupleField] := by
    dsimp only [elements]
    fixture_run
  have hot : elements.in_cold = false := by
    dsimp only [elements]
    fixture_run
  obtain ⟨chosen, rows, mode, _⟩ := sel_instr_make_tuple_heap (s := heapTupleBuilt.1) (dst := 1#u32)
    (elems := heapTupleElems) (elements := elements) (headerReg := loaded) (headerStored := stored)
    (tagged := tagged) (bumped := heapTupleBuilt.2) (out := heapTupleBuilt.2)
    (elementOps := [heapTupleField]) (headerKind := 0#u64) (header := 64#u64)
    (words := 2#i32) (bytes := 16#i32) (result := 0#u8) (place := .Reg 0#u8)
    (by fixture_run) (by fixture_run) field elementRows hot
    (by fixture_run) (by fixture_run) (by dsimp only [elements, loaded]; fixture_run)
    (by dsimp only [loaded, stored]; fixture_run) (by dsimp only [stored]; fixture_run)
    (by dsimp only [stored, tagged]; fixture_run) (by fixture_run) (by fixture_run)
    (by dsimp only [tagged]; fixture_run) (by fixture_run) (by fixture_run)
  have payload :
      ([heapTupleField] ++ [.MovRI heapTupleBuilt.1.ri.s0 64#u64,
        .Store heapTupleBuilt.1.ri.s0 heapTupleBuilt.1.ri.heap 0#i32,
        .Lea 0#u8 heapTupleBuilt.1.ri.heap 2#i32,
        .AluRI .Add heapTupleBuilt.1.ri.heap 16#i32]) ++
        putOps (.Reg 0#u8) heapTupleBuilt.2.ri.sp 0#u8 = heapTupleOps := by fixture_run
  rw [payload] at rows
  exact ⟨chosen, rows, mode⟩

private theorem heapTupleRawEntry {m : MState} (entry : m.pc = 0)
    (enough : heapCheckExceeds mach.X86_REGS 16#i32 m = false) :
    ∃ finish, Star (functionLTS .LinuxX86_64 4#u8 heapTupleRaw) m [] finish ∧
      heapTupleRaw[finish.pc]? = some (.FrameExit 8#u32) ∧
      heapTupleRaw[finish.pc + 1]? = some .Ret ∧
      finish.regs 0 = m.regs 13 + 2#64 ∧ finish.regs 13 = m.regs 13 + 16#64 ∧
      finish.mem = (m.mem.write64 (m.regs 13 + 8#64) (m.regs 7)).write64 (m.regs 13) 64#64 := by
  obtain ⟨choose, rows, mode⟩ := heapTupleConstructor
  let framed := (frameEffect .LinuxX86_64 4#u8 true 8#u32 m).adv
  let copied := (framed.set 0 (framed.regs 7)).adv
  let entered := copied.adv
  have frameAt : heapTupleRaw[m.pc]? = some (.FrameEnter 8#u32) := by
    rw [entry]
    rw [heapTupleLocalRows]
    rfl
  have frame : FunctionStep .LinuxX86_64 4#u8 heapTupleRaw m framed :=
    .enterFrame (by rw [mach.MAX_FRAME_BYTES]; decide) frameAt
  have framePC : framed.pc = 1 := by simp [framed, MState.adv, frameEffect_pc, entry]
  have copy : MachStep heapTupleRaw framed copied := by
    apply MachStep.movRR (d := 0#u8) (s := 7#u8)
    · rw [framePC, heapTupleLocalRows]
      rfl
    · change (0 : Nat) < 32; decide
    · change (7 : Nat) < 32; decide
  have copyPC : copied.pc = 2 := by simp [copied, MState.adv, MState.set, framePC]
  have label : MachStep heapTupleRaw copied entered := by
    apply MachStep.label (l := 0#u32)
    rw [copyPC]
    rw [heapTupleLocalRows]
    rfl
  have placed : entered.pc = heapTupleStart.ops.val.length := by
    simp [entered, copyPC, MState.adv, heapTupleStart, fixtureVec]
  have frameHeap : entered.regs 13 = m.regs 13 := by
    simp [entered, copied, framed, frameEffect, MState.adv, MState.set, MState.setFlags]
  have frameMem : entered.mem = m.mem := by
    simp [entered, copied, framed, frameEffect, MState.adv, MState.set, MState.setFlags]
  have frameArg : entered.regs 0 = m.regs 7 := by
    simp [entered, copied, framed, frameEffect, MState.adv, MState.set, MState.setFlags]
  have room : heapCheckExceeds mach.X86_REGS 16#i32 entered = false := by
    simpa [heapCheckExceeds, mach.X86_REGS, entered, copied, framed, frameEffect, MState.adv,
      MState.addr, MState.set, MState.setFlags] using enough
  have amount : 8#i32 * UScalar.hcast .I32 (2#u32 : U32) = ok 16#i32 := by fixture_run
  obtain ⟨heap, ctx, s0, s1, distinct, ctxPreserved⟩ := guarded_x86_registers
  have retained : RetainedHeapCheck heapTupleStart 2#u32 := ⟨by fixture_run, by decide⟩
  obtain ⟨_, _, finish, trace, pc, effect⟩ := heap_check_then_instruction
    (tail := heapTupleReturns ++ heapTupleBuilt.2.cold.val)
    (Q := fun last => last.regs 0 = m.regs 13 + 2#64 ∧ last.regs 13 = m.regs 13 + 16#64 ∧
      last.mem = (m.mem.write64 (m.regs 13 + 8#64) (m.regs 7)).write64 (m.regs 13) 64#64)
    rfl retained heapTupleCheck amount placed heap ctx s0 s1 distinct ctxPreserved room choose rows mode (by
      intro mid mem regs
      have cursor := regs 13 (by unfold heapTupleStart answerBlockSel mach.X86_REGS; decide)
        (by unfold heapTupleStart answerBlockSel mach.X86_REGS; decide)
      have base : mid.regs 13 = m.regs 13 := cursor.trans frameHeap
      have memAt : mid.mem = m.mem := mem.trans frameMem
      have arg := regs 0 (by unfold heapTupleStart answerBlockSel mach.X86_REGS; decide)
        (by unfold heapTupleStart answerBlockSel mach.X86_REGS; decide)
      have value : mid.regs 0 = m.regs 7 := arg.trans frameArg
      refine ⟨by simp [heapTupleOps, FragmentFallsThrough, FallsThrough, Sim.IsGpr], ?_⟩
      simp [heapTupleOps, fragmentState, effOp, Sim.effAluRI, Sim.effAluRI3, Sim.aluVal,
        MState.adv, MState.set, MState.setFlags, MState.addr, MState.store64, base, value, memAt])
  have body : Star (functionLTS .LinuxX86_64 4#u8 heapTupleRaw) entered [] finish :=
    local_function_trace trace
  refine ⟨finish, .step (e := none) ⟨rfl, frame⟩
    (.step (e := none) ⟨rfl, .localStep copy⟩
      (.step (e := none) ⟨rfl, .localStep label⟩ body)), ?_, ?_, effect⟩
  · rw [pc]
    simp [heapTupleRaw, heapTupleReturns]
  · rw [pc]
    simp [heapTupleRaw, heapTupleReturns]

private def heapTupleFinalCode : List mach.MachOp :=
  [.FrameEnter 8#u32, .MovRR 0#u8 7#u8,
    .Lea 10#u8 13#u8 16#i32, .Load 11#u8 15#u8 abi.CTX_OFF_HEAP_LIMIT,
    .CmpRR 10#u8 11#u8, .Jcc .Ugt 4#u32, .Label 5#u32] ++ heapTupleOps ++
  [.FrameExit 8#u32, .Ret, .Trap, .Label 4#u32, .Store 0#u8 4#u8 0#i32, .MovRR 7#u8 15#u8,
    .MovRI 6#u8 2#u64, .CallRt .GcAlloc 0#u32, .Load 0#u8 4#u8 0#i32, .Jmp 5#u32]

private def heapTupleMach : mach.PhysMachFunction :=
  { answerMach with
    arity := 1#u16
    nparams := 1#u32
    frame_size := 8#u32
    regalloc := heapTupleAssignment
    num_labels := 6#u32
    ops := fixtureVec heapTupleFinalCode (by simp [heapTupleFinalCode, heapTupleOps]; scalar_tac)
    safepoints := fixtureVec [⟨0#u32, fixtureVec [⟨.StackSlot, .TaggedTerm, 0#i16⟩]⟩] }

private def heapTupleRejoin : alloc.vec.Vec (U32 × U64) := fixtureVec [(5#u32, 1#u64)]

private def heapTupleTables : alloc.vec.Vec mach.JumpTable := fixtureVec []

private def heapTupleClean : alloc.vec.Vec mach.MachOp :=
  fixtureVec (heapTupleFinalCode.take 14 ++ heapTupleFinalCode.drop 15) (by
    simp [heapTupleFinalCode, heapTupleOps]
    scalar_tac)

private def heapTupleRawVec : alloc.vec.Vec mach.MachOp :=
  fixtureVec heapTupleRawLiteral (by change 22 ≤ Usize.max; scalar_tac)

private theorem heapTuplePeephole :
    mach.peephole.run heapTupleRawVec.deref heapTupleTables.deref 6#u32 mach.X86_REGS .LinuxX86_64 =
      ok (heapTupleClean, heapTupleTables.deref, 6#u32) := by fixture_run

section

attribute [local cbv_opaque] mach.peephole.run

private theorem heapTupleSelected : heapTupleSelect = ok (.Ok heapTupleMach) := by
  simp only [heapTupleSelect, mach.select_function, mach.select_function_with_match_ctx, mach.select_function_mode,
    heapTupleLow, bind_ok, heapTupleLive,
    heapTupleWebs, heapTupleAllocation, core.result.Result.Insts.CoreOpsTry.branch]
  change Std.bind (mach.make_plan heapTupleFunc webs heapTupleLocs
    .LinuxX86_64 heapTupleProgram.literals.deref false) _ = _
  rw [heapTuplePlanRun, bind_ok]
  rcases System.Platform.numBits_eq with h | h
  all_goals
    have cleanup := heapTuplePeephole
    conv_lhs at cleanup => cbv
    conv_lhs => cbv
    simp only [cleanup, bind_ok]
    (conv_lhs => cbv) <;> (first | rfl | (conv_rhs => cbv))

end

private def heapTupleExpected : HeapTupleStages :=
  ⟨mach.X86_REGS, ok (8#u32, fixtureVec heapTupleRawLiteral
      (by simp [heapTupleRawLiteral, heapTupleOps]; scalar_tac)),
    false, [], heapTupleRejoin, 6#u32, heapTupleTables, heapTupleRawLiteral⟩

private theorem heapTupleProductionRows : heapTupleStages = ok heapTupleExpected := by
  simp only [heapTupleStages, heapTupleRowsFrom, heapTupleInit, selectFunctionInit, heapTupleLow, bind_ok,
    heapTupleLive, heapTupleWebs, heapTupleAllocation]
  conv_lhs =>
    arg 1
    arg 1
    change ok (heapTupleAssignment, heapTupleLocs, mach.RegAllocSource.Witness)
  rw [bind_ok, heapTuplePlanRun, bind_ok]
  fixture_run

private theorem heapTupleLayout {s selected : mach.Sel} {merged : alloc.vec.Vec mach.MachOp}
    {points : alloc.vec.Vec mach.MachSafepoint}
    (post : FunctionPostprocess s selected merged points heapTupleMach)
    (target : s.target = .LinuxX86_64)
    (stages : heapTupleStagesOf s selected merged = heapTupleExpected) :
    ∃ map, FinalLayout merged.val heapTupleMach.ops.val map := by
  let remove := fun label : U32 => decide (label = 0#u32)
  let input := fixtureVec heapTupleRawLiteral (by simp [heapTupleRawLiteral, heapTupleOps]; scalar_tac)
  have regs : s.ri = mach.X86_REGS := congrArg HeapTupleStages.regs stages
  have noPropagation : selected.propagate_used = false := congrArg HeapTupleStages.propagate stages
  have noSkipped : selected.skipped_safepoints.val = [] := congrArg HeapTupleStages.skipped stages
  have rejoin : selected.rejoin = heapTupleRejoin := congrArg HeapTupleStages.rejoin stages
  have labels : selected.next_label = 6#u32 := congrArg HeapTupleStages.labels stages
  have tables : selected.jump_tables = heapTupleTables := congrArg HeapTupleStages.tables stages
  have raw : merged = input := by
    apply alloc.vec.Vec.ext
    exact congrArg HeapTupleStages.rows stages
  have frame : finishSelectedFrame s heapTupleMach.saved_csr_mask merged =
      ok (heapTupleMach.frame_size, input) := congrArg HeapTupleStages.prepared stages
  rw [raw] at post frame ⊢
  have elision : mach.peephole.elide_fallthrough_jmps input.deref = ok input := by
    dsimp only [input]
    fixture_run
  have forwarding : mach.forward_spill_loads input.deref s.ri selected.rejoin.deref
      selected.next_label selected.jump_tables.deref = ok input := by
    rw [regs, rejoin, labels, tables]
    dsimp only [input]
    fixture_run
  have cleanup : mach.peephole.run input.deref selected.jump_tables.deref_mut.1 selected.next_label
      s.ri s.target = ok (heapTupleClean, heapTupleTables.deref, 6#u32) := by
    rw [regs, target, labels, tables]
    exact heapTuplePeephole
  apply post.layout_of_label_cleanup (remove := remove) noPropagation noSkipped frame
    (elision := elision) (forwarding := forwarding) (spill := rfl) (peephole := cleanup)
  · intro label i j first second
    have left := BeamcProofs.Sim.getSome_lt first
    have right := BeamcProofs.Sim.getSome_lt second
    change i < 22 at left
    change j < 22 at right
    interval_cases i <;> simp [LabelAt, input, heapTupleRawLiteral, heapTupleOps, fixtureVec] at first
    all_goals subst label
    all_goals interval_cases j <;> simp [LabelAt, input, heapTupleRawLiteral, heapTupleOps, fixtureVec] at second ⊢
  · dsimp only [remove, input]
    fixture_run
  · intro label removed pc
    have isZero : label = 0#u32 := of_decide_eq_true removed
    subst label
    constructor
    · intro read
      have bound := BeamcProofs.Sim.getSome_lt read
      change pc < 22 at bound
      interval_cases pc <;> simp [input, heapTupleRawLiteral, heapTupleOps, fixtureVec] at read
    · intro cc read
      have bound := BeamcProofs.Sim.getSome_lt read
      change pc < 22 at bound
      interval_cases pc <;> simp [input, heapTupleRawLiteral, heapTupleOps, fixtureVec] at read

/-- The real selector emits this function with a GC safepoint. A caller with
    two free heap words reaches the final return with a tagged one-field tuple.
    The parameter and arity header are present in the final memory. -/
theorem select_heap_tuple_from_entry (m : MState) (entry : m.pc = 0)
    (enough : heapCheckExceeds mach.X86_REGS 16#i32 m = false) :
    heapTupleSelect = ok (.Ok heapTupleMach) ∧
    ∃ finish, Star (functionLTS .LinuxX86_64 4#u8 heapTupleMach.ops.val) m [] finish ∧
      heapTupleMach.ops.val[finish.pc]? = some (.FrameExit 8#u32) ∧
      heapTupleMach.ops.val[finish.pc + 1]? = some .Ret ∧
      finish.regs 0 = m.regs 13 + 2#64 ∧ finish.regs 13 = m.regs 13 + 16#64 ∧
      finish.mem = (m.mem.write64 (m.regs 13 + 8#64) (m.regs 7)).write64 (m.regs 13) 64#64 := by
  refine ⟨heapTupleSelected, ?_⟩
  have sp : mach.X86_REGS.sp = 4#u8 := by unfold mach.X86_REGS; rfl
  have frameSize : heapTupleMach.frame_size = 8#u32 := rfl
  rw [← sp, ← frameSize]
  apply select_function_final_refines entry heapTupleSelected (ri := mach.X86_REGS) rfl
    (Q := fun regs mem => regs 0 = m.regs 13 + 2#64 ∧ regs 13 = m.regs 13 + 16#64 ∧
      mem = (m.mem.write64 (m.regs 13 + 8#64) (m.regs 7)).write64 (m.regs 13) 64#64)
  intro s prologue selected grow count lv offsets merged points init _ targetAt _ _ _
    _ prologueRun blocksRun mergeRun pointsCount post
  have pipeline : heapTupleStages = ok (heapTupleStagesOf s selected merged) :=
    heapTupleRowsFrom_success init prologueRun pointsCount blocksRun mergeRun
  have equations := Result.ok_injective (pipeline.symm.trans heapTupleProductionRows)
  have regs : s.ri = mach.X86_REGS := congrArg HeapTupleStages.regs equations
  have stack : s.ri.sp = 4#u8 := congrArg mach.RegInfo.sp regs |>.trans sp
  have raw : merged.val = heapTupleRawLiteral := congrArg HeapTupleStages.rows equations
  obtain ⟨finish, trace, atExit, atRet, tagged, bumped, stored⟩ := heapTupleRawEntry entry enough
  obtain ⟨map, layout⟩ := heapTupleLayout post targetAt equations
  refine ⟨map, finish, layout, ?_, ?_, ?_, tagged, bumped, stored⟩
  · rw [raw, ← heapTupleLocalRows, targetAt, stack]
    exact trace
  · rw [raw, ← heapTupleLocalRows]
    exact atExit
  · rwa [raw, ← heapTupleLocalRows]

end BeamcProofs.Mach.SelectRefinement
