import BeamcProofs.Mach.SelectWitness.Fixtures
import BeamcProofs.Mach.SelectEdges
import BeamcProofs.Mach.SelectCalls
import BeamcProofs.Mach.SelectCompare
import BeamcProofs.Mach.SelectTuple

namespace BeamcProofs.Mach.SelectRefinement

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Mach BeamcCore.Opt beamc_core

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000
set_option cbv.maxSteps 2000000

open WitnessFixture
open scoped BeamcProofs.Mach.SelectRefinement.SelectorEvaluation

open BeamcProofs.Sim (MState MachStep LabelAt machLTS cmpCond aluVal aluFlags effOp)
open BeamcProofs.Spec.Mach (Star)
open BeamcProofs.Sim.SsaToMach.MachLowerMoveEffects (applyMoveOps MoveExecutable)

open scoped BeamcProofs.Mach.SelectRefinement.WitnessFixture

private def cmpFixture :=
  fixtureState [.I64, .I64, .Bool] [.Bool] (.CmpEq 2#u32 0#u32 1#u32) (by scalar_tac) (by scalar_tac)

private def cmpFixtureOps : List mach.MachOp :=
  [.CmpRR 6#u8 2#u8, .SetCC .Eq 10#u8, .MovRR 0#u8 10#u8]

/-- A selected scalar equality writes the Boolean of its two input words. -/
theorem select_cmp_fixture (m : MState) (entry : m.pc = 0) :
    ∃ out, mach.sel_instr cmpFixture (.CmpEq 2#u32 0#u32 1#u32) = ok (.Ok (), out) ∧
      out.ops.val = cmpFixtureOps ∧ out.in_cold = false ∧
      Star (machLTS out.ops.val) m [] (fragmentState m cmpFixtureOps) ∧
      (fragmentState m cmpFixtureOps).pc = 3 ∧
      (fragmentState m cmpFixtureOps).regs 0 = Sim.boolWord (decide (m.regs 6 = m.regs 2)) := by
  let flags := fixtureRows cmpFixture [.CmpRR 6#u8 2#u8]
  let tested := fixtureRows cmpFixture [.CmpRR 6#u8 2#u8, .SetCC .Eq 10#u8]
  let out := fixtureRows cmpFixture cmpFixtureOps (by unfold cmpFixtureOps; scalar_tac)
  have selected := sel_instr_cmp_eq_i64 (s := cmpFixture) (leftRead := cmpFixture) (read := cmpFixture)
    (flags := flags) (tested := tested) (out := out) (dst := 2#u32) (lhs := 0#u32) (rhs := 1#u32)
    (a := 6#u8) (b := 2#u8) (place := .Reg 0#u8)
    (by fixture_run) (by fixture_run) (by fixture_run) (by fixture_run)
    (by fixture_run) (by fixture_run) (by dsimp only [flags]; fixture_run) (by dsimp only [flags, tested]; fixture_run)
    (by fixture_run) (by fixture_run) (by dsimp only [tested, out]; fixture_run) rfl
  change mach.sel_instr cmpFixture (.CmpEq 2#u32 0#u32 1#u32) = ok (.Ok (), out) ∧ _ at selected
  obtain ⟨run, _, mode, execute⟩ := selected
  have putRows : [.CmpRR 6#u8 2#u8, .SetCC .Eq cmpFixture.ri.s0] ++
      putOps (.Reg 0#u8) tested.ri.sp cmpFixture.ri.s0 = cmpFixtureOps := by
    simp [cmpFixture, fixtureState, answerBlockSel, mach.X86_REGS, cmpFixtureOps, putOps, registerCopyOps]
  rw [putRows] at execute
  have valid : FragmentFallsThrough m cmpFixtureOps := by
    simp [cmpFixtureOps, FragmentFallsThrough, FallsThrough, Sim.IsGpr, effOp,
      Sim.effCmp, MState.adv, MState.setFlags, MState.condition, cmpCond]
  obtain ⟨trace, pc⟩ := execute m entry valid
  refine ⟨out, run, rfl, mode, trace, pc, ?_⟩
  simp [cmpFixtureOps, fragmentState, effOp, Sim.effCmp, MState.adv, MState.setFlags,
    MState.set, MState.condition, cmpCond]

private def tupleElems : alloc.vec.Vec ssa.ValId := fixtureVec [0#u32, 1#u32]

private def tupleFixture :=
  fixtureState [.Term, .Term, .Term] [.Term] (.MakeTuple 2#u32 tupleElems false)
    (by scalar_tac) (by scalar_tac)

private def tupleElementOps : List mach.MachOp := [.Store 6#u8 13#u8 8#i32, .Store 2#u8 13#u8 16#i32]

private def tupleFixtureOps : List mach.MachOp :=
  tupleElementOps ++ [.MovRI 10#u8 128#u64, .Store 10#u8 13#u8 0#i32, .Lea 0#u8 13#u8 2#i32,
    .AluRI .Add 13#u8 24#i32]

/-- A two-element tuple stores the header and both words at the old cursor,
    returns its boxed address, and moves the cursor over the allocation. -/
theorem select_tuple_fixture (m : MState) (entry : m.pc = 0) :
    ∃ out, mach.sel_instr tupleFixture (.MakeTuple 2#u32 tupleElems false) = ok (.Ok (), out) ∧
      out.ops.val = tupleFixtureOps ∧ out.in_cold = false ∧
      Star (machLTS out.ops.val) m [] (fragmentState m tupleFixtureOps) ∧
      (fragmentState m tupleFixtureOps).pc = 6 ∧
      (fragmentState m tupleFixtureOps).regs 0 = m.regs 13 + 2#64 ∧
      (fragmentState m tupleFixtureOps).regs 13 = m.regs 13 + 24#64 ∧
      (fragmentState m tupleFixtureOps).mem =
        ((m.mem.write64 (m.regs 13 + 8#64) (m.regs 6)).write64 (m.regs 13 + 16#64) (m.regs 2)).write64
          (m.regs 13) 128#64 := by
  let elements := fixtureRows tupleFixture tupleElementOps (by unfold tupleElementOps; scalar_tac)
  let loaded := fixtureRows tupleFixture (tupleElementOps ++ [.MovRI 10#u8 128#u64])
    (by simp [tupleElementOps]; scalar_tac)
  let stored := fixtureRows tupleFixture
    (tupleElementOps ++ [.MovRI 10#u8 128#u64, .Store 10#u8 13#u8 0#i32])
    (by simp [tupleElementOps]; scalar_tac)
  let tagged := fixtureRows tupleFixture
    (tupleElementOps ++ [.MovRI 10#u8 128#u64, .Store 10#u8 13#u8 0#i32, .Lea 0#u8 13#u8 2#i32])
    (by simp [tupleElementOps]; scalar_tac)
  let out := fixtureRows tupleFixture tupleFixtureOps (by simp [tupleFixtureOps, tupleElementOps]; scalar_tac)
  obtain ⟨run, _, mode, execute⟩ := sel_instr_make_tuple_heap (s := tupleFixture) (dst := 2#u32)
    (elems := tupleElems) (elements := elements) (headerReg := loaded) (headerStored := stored)
    (tagged := tagged) (bumped := out) (out := out) (elementOps := tupleElementOps)
    (headerKind := 0#u64) (header := 128#u64) (words := 3#i32) (bytes := 24#i32) (result := 0#u8)
    (place := .Reg 0#u8)
    (by fixture_run) (by fixture_run) (by dsimp only [elements]; fixture_run) rfl rfl
    (by fixture_run) (by fixture_run) (by dsimp only [elements, loaded]; fixture_run)
    (by dsimp only [loaded, stored]; fixture_run) (by fixture_run)
    (by dsimp only [stored, tagged]; fixture_run) (by fixture_run) (by fixture_run)
    (by dsimp only [tagged, out]; fixture_run) (by fixture_run) (by dsimp only [out]; fixture_run)
  have move : putOps (.Reg 0#u8) out.ri.sp 0#u8 = [] := by simp [putOps, registerCopyOps]
  rw [move, List.append_nil] at execute
  simp only [tupleFixture, fixtureState, answerBlockSel, mach.X86_REGS] at execute
  have valid : FragmentFallsThrough m tupleFixtureOps := by
    simp [tupleFixtureOps, tupleElementOps, FragmentFallsThrough, FallsThrough, Sim.IsGpr]
  obtain ⟨trace, pc⟩ := execute m (by exact entry) valid
  refine ⟨out, run, rfl, mode, trace, pc, ?_⟩
  simp [tupleFixtureOps, tupleElementOps, fragmentState, effOp, Sim.effAluRI, Sim.effAluRI3, Sim.aluVal,
    MState.adv, MState.set, MState.setFlags, MState.addr, MState.store64]

private def fixtureArg : alloc.vec.Vec ssa.ValId := fixtureVec [0#u32]

private def jumpFixture : mach.Sel :=
  let before := { block with params := fixtureArg, instrs := fixtureVec [], term := .Jump 1#u32 fixtureArg }
  let after := { block with
    id := 1#u32
    params := fixtureVec [2#u32]
    instrs := fixtureVec []
    term := .Return (fixtureVec [2#u32]) }
  { cmpFixture with f := { cmpFixture.f with
      arity := 1#u16
      param_types := fixtureVec [.I64]
      blocks := fixtureVec [before, after]
      val_types := fixtureVec [.I64, .I64, .I64]
      ret_types := fixtureVec [.I64] } }

private def jumpMoved := fixtureRows jumpFixture [.MovRR 0#u8 6#u8]

private def jumpSelected := fixtureRows jumpFixture [.MovRR 0#u8 6#u8, .Jmp 1#u32]

private def jumpCode : Slice mach.MachOp :=
  Slice.from [.MovRR 0#u8 6#u8, .Jmp 1#u32, .Label 1#u32] (by scalar_tac)

/-- The next physical label allows a real selected jump to disappear while
    the selected edge-parameter move remains in the output buffer. -/
theorem select_jump_fixture :
    mach.sel_term jumpFixture (.Jump 1#u32 fixtureArg) = ok (.Ok (), jumpSelected) ∧
      mach.peephole.elide_fallthrough_jmps_loop.body jumpCode jumpMoved.ops 1#usize =
        ok (.cont (jumpMoved.ops, 2#usize)) := by
  have moves : mach.edge_moves jumpFixture 1#u32 fixtureArg.deref = ok (.Ok (), jumpMoved) := by
    fixture_run
  have selected : mach.sel_term jumpFixture (.Jump 1#u32 fixtureArg) = ok (.Ok (), jumpSelected) := by
    rw [sel_term_jump moves]
    fixture_run
  exact ⟨selected, selected_jump_elision (tail := []) moves selected rfl rfl rfl (by fixture_run)⟩

private def callResults : alloc.vec.Vec ssa.ValId := fixtureVec [1#u32]

private def callInstr : ssa.SsaInstr := .CallDirect callResults 1#u32 fixtureArg none

private def callCallee : lower_rt.LowFunction :=
  let body := { block with
    params := fixtureArg
    instrs := fixtureVec [.RedsCheck 1#u32]
    term := .Return fixtureArg }
  ⟨{ func with
      id := 1#u32
      fun_atom := 2#u32
      arity := 1#u16
      conv := .UnboxedWorker
      param_types := fixtureVec [.I64]
      ret_types := fixtureVec [.I64]
      val_types := fixtureVec [.I64]
      blocks := fixtureVec [body] }, fixtureVec []⟩

private def callFixture : mach.Sel :=
  let start := fixtureState [.I64, .I64, .I64] [.I64] callInstr (by scalar_tac) (by scalar_tac)
  let body := { block with
    params := fixtureArg
    instrs := fixtureVec [callInstr]
    term := .Return callResults }
  let caller := { start.f with
    arity := 1#u16
    conv := .UnboxedWorker
    param_types := fixtureVec [.I64]
    blocks := fixtureVec [body] }
  { start with
    prog := { answerProgram with
      atom_table := fixtureVec ["m", "caller", "callee"]
      functions := fixtureVec [⟨caller, fixtureVec []⟩, callCallee] }
    f := caller
    nothrow := Slice.from [true, true] (by scalar_tac) }

private def calledFixture :=
  { fixtureRows callFixture [.MovRR 7#u8 6#u8, .CallFunc 1#u32 0#u32] with sp_next := 1#u32 }

private def callFixtureOps : List mach.MachOp :=
  [.MovRR 7#u8 6#u8, .CallFunc 1#u32 0#u32, .MovRR 2#u8 0#u8]

private def callFixtureOut :=
  { fixtureRows callFixture callFixtureOps (by unfold callFixtureOps; scalar_tac) with sp_next := 1#u32 }

open Sim.SsaToMach.MachLowerMoveEffects
open Sim.SsaToMach.MachLowerMoveValues (BatchLayout)

private def fixtureMoveRegs : mach.MoveRegs := ⟨4#u8, 15#u8, 10#u8, 11#u8⟩

private def fixtureBases (m : MState) : MoveBases :=
  ⟨m.regs 4, m.regs 15, m.mem.read64 (m.regs 15 + 232#64)⟩

private theorem fixtureRegisterLayout (base : MoveBases) (src dst : U8)
    (source : src.val ≠ 10 ∧ src.val ≠ 11) (destination : dst.val ≠ 10 ∧ dst.val ≠ 11)
    (reserved : 4 ≠ dst.val ∧ 15 ≠ dst.val) (distinct : src.val ≠ dst.val) :
    BatchLayout fixtureMoveRegs base [.Reg src] [.Reg dst] := by
  constructor
  · rfl
  · simp
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · intro loc member
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact source
    · exact destination
  · intro loc member
    simp only [fixtureMoveRegs, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false] at member
    rcases member with rfl | rfl
    · exact ⟨reserved.1, reserved.2, trivial⟩
    · simp [CellsDisjoint, cellOf, fixtureMoveRegs]
  · intro loc member target dest different
    simp only [fixtureMoveRegs, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false] at member dest
    rcases member with rfl | rfl | rfl <;> rcases dest with rfl | rfl
    · exact distinct
    · exact source.2
    · exact (different rfl).elim
    · exact destination.2
    · exact Ne.symm destination.2
    · exact (different rfl).elim
  · simp [IsExtra]

private def fixtureArgABI : alloc.vec.Vec mach.MLoc := fixtureVec [.Reg 7#u8]
private def fixtureArgSrc : alloc.vec.Vec mach.MLoc := fixtureVec [.Reg 6#u8]
private def fixtureResultABI : alloc.vec.Vec mach.MLoc := fixtureVec [.Reg 0#u8]
private def fixtureResultDest : alloc.vec.Vec mach.MLoc := fixtureVec [.Reg 2#u8]

private theorem fixtureCallArgs :
    MaterializedMoves callFixture fixtureArg.deref fixtureArgABI.deref fixtureMoveRegs
      fixtureArgSrc fixtureArgABI := by
  constructor <;> fixture_run

private def callMoved := fixtureRows callFixture [.MovRR 7#u8 6#u8]
private def callNumbered := { callMoved with sp_next := 1#u32 }

private theorem fixtureArgExecutable {op : mach.MachOp}
    (member : op ∈ ([.MovRR 7#u8 6#u8] : List mach.MachOp)) : MoveExecutable op := by
  obtain rfl := List.mem_singleton.mp member
  simp [MoveExecutable, Sim.IsGpr]

/-- The selected call puts the argument in r7 and, after the call boundary,
    copies the ABI result from r0 into the caller's destination r2. -/
theorem select_call_fixture (m resumed : MState) (atEntry : m.pc = 0) (atResume : resumed.pc = 2) :
    mach.sel_instr callFixture callInstr = ok (.Ok (), callFixtureOut) ∧
      callFixtureOut.ops.val = callFixtureOps ∧
      let dispatch := (m.set 7 (m.regs 6)).adv
      Star (machLTS callFixtureOut.ops.val) m [] dispatch ∧ dispatch.regs 7 = m.regs 6 ∧
      callFixtureOut.ops.val[dispatch.pc]? = some (.CallFunc 1#u32 0#u32) ∧
      ∃ last, Star (machLTS callFixtureOut.ops.val) resumed [] last ∧ last.pc = 3 ∧
        last.regs 2 = resumed.regs 0 := by
  obtain ⟨argOps, resultOps, chosen, rows, _, _, executed⟩ :=
    sel_instr_call_direct_scalar (s := callFixture) (m := m) (target := 1#u32)
      (args := fixtureArg) (dsts := callResults) (exc := none) (callee := callCallee)
      (incoming := fixtureArgABI) (resultABI := fixtureResultABI) (destinations := fixtureResultDest)
      (point := 0#u32) (moved := callMoved) (numbered := callNumbered) (called := calledFixture)
      (out := callFixtureOut) (regs := fixtureMoveRegs) (returnRegs := fixtureMoveRegs)
      (base := fixtureBases m) (returnBase := fixtureBases resumed)
      (by decide) (by fixture_run) (by fixture_run) (by fixture_run) (by fixture_run)
      (by fixture_run) (by fixture_run) fixtureCallArgs rfl
      (fixtureRegisterLayout _ 6#u8 7#u8 (by decide) (by decide) (by decide) (by decide))
      ⟨rfl, rfl, rfl⟩ (by fixture_run) (by fixture_run) (by fixture_run)
      ⟨0#u8, by fixture_run⟩ (by fixture_run) (by fixture_run) (by fixture_run) (by fixture_run)
      (fixtureRegisterLayout _ 0#u8 2#u8 (by decide) (by decide) (by decide) (by decide))
      atEntry (fun _ => fixtureArgExecutable)
  obtain ⟨trace, atCall, returned⟩ := executed
  simp only [MState.goto, show callFixture.ops.val = [] from rfl,
    show callFixtureOut.ops.val = callFixtureOps from rfl, List.length_nil, Nat.zero_add] at atCall
  have size : argOps.length < 3 := BeamcProofs.Sim.getSome_lt atCall
  have lenOne : argOps.length = 1 := by
    generalize argOps.length = n at atCall size ⊢
    interval_cases n <;> simp [callFixtureOps] at atCall ⊢
  obtain ⟨arg, rfl⟩ := List.length_eq_one_iff.mp lenOne
  change callFixtureOps = [arg] ++ [.CallFunc 1#u32 0#u32] ++ resultOps at rows
  have parts : mach.MachOp.MovRR 7#u8 6#u8 = arg ∧ [mach.MachOp.MovRR 2#u8 0#u8] = resultOps := by
    simpa [callFixtureOps] using rows
  obtain ⟨rfl, rfl⟩ := parts
  obtain ⟨after, pc, assigned⟩ := returned resumed atResume ⟨rfl, rfl, rfl⟩ (by
    intro op member
    obtain rfl := List.mem_singleton.mp member
    simp [MoveExecutable, Sim.IsGpr])
  let last := (applyMoveOps resumed [.MovRR 2#u8 0#u8]).goto 3
  have dispatchEq : (applyMoveOps m [.MovRR 7#u8 6#u8]).goto 1 =
      (m.set 7 (m.regs 6)).adv := by
    simp [applyMoveOps, effOp, MState.goto, MState.adv, MState.set, atEntry]
  have traceAt : Star (machLTS callFixtureOut.ops.val) m []
      ((applyMoveOps m [.MovRR 7#u8 6#u8]).goto 1) := trace
  have dispatchTrace : Star (machLTS callFixtureOut.ops.val) m [] ((m.set 7 (m.regs 6)).adv) :=
    dispatchEq ▸ traceAt
  refine ⟨chosen, rfl, dispatchTrace, by simp [MState.adv, MState.set], ?_,
    last, after, pc, assigned 0 (.Reg 0#u8) (.Reg 2#u8) rfl rfl⟩
  change callFixtureOps[m.pc + 1]? = _
  rw [atEntry]
  exact atCall


private def tailFirst : ssa.SsaBlock :=
  { block with
    params := fixtureArg
    instrs := fixtureVec [.RedsCheck 1#u32]
    term := .TailCallDirect 1#u32 fixtureArg }

private def tailFixture : mach.Sel :=
  let caller := { callFixture.f with blocks := fixtureVec [tailFirst] }
  { callFixture with
    f := caller
    prog := { callFixture.prog with functions := fixtureVec [⟨caller, fixtureVec []⟩, callCallee] } }

/-- The non-self tail call lowers even though its own entry starts with a
    reductions check. The selected transfer follows the frame exit. -/
theorem select_tail_call_fixture :
    let rows : List mach.MachOp :=
      [.MovRR 7#u8 6#u8, .FrameExit 8#u32, .TailJmpFunc 1#u32]
    ∃ out, mach.sel_term tailFixture (.TailCallDirect 1#u32 fixtureArg) = ok (.Ok (), out) ∧
      out.ops.val = rows ∧ out.in_cold = false := by
  let start : MState := ⟨0, fun _ => 0, none, fun _ => 0, none, none, {}⟩
  let moved := fixtureRows tailFixture [.MovRR 7#u8 6#u8]
  let departed := fixtureRows tailFixture [.MovRR 7#u8 6#u8, .FrameExit 8#u32]
  let out := fixtureRows tailFixture [.MovRR 7#u8 6#u8, .FrameExit 8#u32, .TailJmpFunc 1#u32]
  have tailMoves : MaterializedMoves tailFixture fixtureArg.deref fixtureArgABI.deref
      fixtureMoveRegs fixtureArgSrc fixtureArgABI := by
    constructor <;> fixture_run
  obtain ⟨_, selected, _, mode, _, _⟩ := sel_term_tail_call_direct
    (s := tailFixture) (target := 1#u32) (args := fixtureArg) (first := tailFirst)
    (callee := callCallee) (incoming := fixtureArgABI) (srcs := fixtureArgSrc) (placed := fixtureArgABI)
    (regs := fixtureMoveRegs) (m := start) (base := fixtureBases start)
    (moved := moved) (departed := departed) (out := out)
    (by decide) (by decide) (by fixture_run) (by fixture_run) (by fixture_run) (by fixture_run)
    (by fixture_run) tailMoves rfl
    (fixtureRegisterLayout _ 6#u8 7#u8 (by decide) (by decide) (by decide) (by decide))
    ⟨rfl, rfl, rfl⟩ (by dsimp only [moved]; fixture_run)
    (by dsimp only [moved, departed]; fixture_run) (by dsimp only [departed, out]; fixture_run)
    (by rw [mach.MAX_FRAME_BYTES]; decide) rfl (fun _ => fixtureArgExecutable)
  exact ⟨out, selected, rfl, mode⟩

end BeamcProofs.Mach.SelectRefinement
