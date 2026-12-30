import BeamcProofs.Mach.SelectFunction
import BeamcProofs.Mach.SafepointOwners

namespace BeamcProofs.Mach.SelectRefinement

open Aeneas Aeneas.Std Result
open BeamcCore.Mach BeamcCore.Opt beamc_core
open BeamcProofs.Sim (MState machLTS)
open BeamcProofs.Spec.Mach (Star)
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.Sim.SsaToMach.MachLowerMoves
open BeamcProofs.Sim.SsaToMach.MachLowerMoveEffects
open BeamcProofs.Sim.SsaToMach.MachLowerMoveValues (BatchLayout)
open BeamcProofs.Sim.SsaToMach.MachLowerParallel (SimultaneousMove)

private theorem safepoint_keeps_code {s out : mach.Sel} {point : U32}
    (run : mach.next_safepoint s = ok (point, out)) :
    out.ops = s.ops ∧ out.in_cold = s.in_cold := by
  unfold mach.next_safepoint at run
  obtain ⟨s1, recorded, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, finish⟩ := (bind_eq_ok _ _ _).mp run
  cases Result.ok_injective finish
  obtain ⟨_, rfl⟩ := BeamcProofs.Mach.record_safepoint_owner_shape recorded
  exact ⟨rfl, rfl⟩

/-- A nonthrowing scalar direct call uses the production ABI argument and
    result moves and emits the concrete callee and safepoint between them.
    The call's execution is a boundary for the local machine relation. -/
theorem sel_instr_call_direct_scalar
    {s moved numbered called out : mach.Sel} {target : ssa.FuncId}
    {args dsts : alloc.vec.Vec ssa.ValId} {exc : Option ssa.BlockId}
    {callee : lower_rt.LowFunction} {incoming resultABI destinations : alloc.vec.Vec mach.MLoc}
    {point : U32} {regs returnRegs : mach.MoveRegs} {srcs placed : alloc.vec.Vec mach.MLoc}
    {base returnBase : MoveBases} {m : MState}
    (known : target.val < s.prog.functions.val.length)
    (lookup : s.prog.functions.index_usize (UScalar.cast .Usize target) = ok callee)
    (argTypes : mach.types_match s.f.val_types.deref args.deref callee.ssa.param_types.deref = ok true)
    (retTypes : mach.types_match s.f.val_types.deref dsts.deref callee.ssa.ret_types.deref = ok true)
    (scalar : mach.first_return_is_term callee.ssa.ret_types.deref = ok false)
    (nothrow : mach.callee_proven_nothrow s.nothrow (UScalar.cast .Usize target) = ok true)
    (abiArgs : mach.abi_locs s.target args.deref.len false = ok (.Ok incoming))
    (scan : MaterializedMoves s args.deref incoming.deref regs srcs placed)
    (hot : s.in_cold = false) (layout : BatchLayout regs base srcs.val placed.val)
    (bases : MoveBaseAgreement regs base m)
    (argsRun : mach.move_vals s args.deref incoming.deref = ok (.Ok (), moved))
    (number : mach.next_safepoint moved = ok (point, numbered))
    (call : mach.emit numbered (.CallFunc target point) = ok called)
    (retReg : ∃ r, Slice.index_usize called.ri.rets 0#usize = ok r)
    (abiReturn : mach.abi_locs called.target dsts.deref.len true = ok (.Ok resultABI))
    (dstLocs : mach.vals_locs called.locs.deref dsts.deref = ok (.Ok destinations))
    (resultRun : mach.parallel_move called resultABI.deref destinations.deref = ok out)
    (resultRegs : mach.MoveRegs.new called.ri = ok returnRegs)
    (resultLayout : BatchLayout returnRegs returnBase resultABI.val destinations.val)
    (atArgs : m.pc = s.ops.val.length)
    (executable : ∀ op ∈ moved.ops.val.drop s.ops.val.length, MoveExecutable op) :
    ∃ argOps resultOps,
      mach.sel_instr s (.CallDirect dsts target args exc) = ok (.Ok (), out) ∧
      out.ops.val = s.ops.val ++ argOps ++ [mach.MachOp.CallFunc target point] ++ resultOps ∧
      out.in_cold = false ∧ SimultaneousMove regs base srcs.val placed.val m s.ops moved.ops ∧
      (let dispatch := (applyMoveOps m argOps).goto (s.ops.val.length + argOps.length)
       Star (machLTS out.ops.val) m [] dispatch ∧
        out.ops.val[dispatch.pc]? = some (.CallFunc target point) ∧
        ∀ resumed : MState, resumed.pc = dispatch.pc + 1 →
          MoveBaseAgreement returnRegs returnBase resumed →
          (∀ op ∈ resultOps, MoveExecutable op) →
          let last := (applyMoveOps resumed resultOps).goto out.ops.val.length
          Star (machLTS out.ops.val) resumed [] last ∧ last.pc = out.ops.val.length ∧
          ∀ (i : Nat) src dst, resultABI.val[i]? = some src → destinations.val[i]? = some dst →
            readMoveLoc returnBase last dst = readMoveLoc returnBase resumed src) := by
  obtain ⟨parallel, movedFields⟩ := move_vals_hot_parallel scan hot layout bases argsRun
  obtain ⟨argOps, argRows, _⟩ := parallel.suffix
  obtain ⟨rows, mode⟩ := safepoint_keeps_code number
  have movedHot : moved.in_cold = false := (congrArg mach.Sel.in_cold movedFields).trans hot
  obtain ⟨callRows, callHot, _⟩ := emit_hot_append (mode.trans movedHot) call
  have ret := parallel_move_extension resultRun
  rw [callHot] at ret
  obtain ⟨outFields, resultOps, resultRows, _⟩ := ret
  have outHot : out.in_cold = false := congrArg mach.Sel.in_cold outFields
  have code : out.ops.val = s.ops.val ++ argOps ++ [mach.MachOp.CallFunc target point] ++ resultOps := by
    rw [resultRows, callRows, rows, argRows]
  have argDrop : moved.ops.val.drop s.ops.val.length = argOps := by rw [argRows, List.drop_left]
  refine ⟨argOps, resultOps, ?_, code, outHot, parallel, ?_⟩
  · obtain ⟨r, resultAt⟩ := retReg
    simp [mach.sel_instr, mach.sel_direct_call, lift, mach.require, known, lookup,
      argTypes, retTypes, scalar, nothrow, mach.clear_call_exception_class, abiArgs,
      argsRun, number, call, mach.check_direct_call_exception, resultAt, abiReturn,
      dstLocs, resultRun, bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
  · have argTrace := move_trace s.ops.val argOps ([mach.MachOp.CallFunc target point] ++ resultOps)
      m atArgs (by simpa only [argDrop] using executable)
    refine ⟨?_, ?_, ?_⟩
    · rw [code]
      exact (by simp only [List.append_assoc] :
        s.ops.val ++ argOps ++ ([mach.MachOp.CallFunc target point] ++ resultOps) =
          s.ops.val ++ argOps ++ [mach.MachOp.CallFunc target point] ++ resultOps) ▸ argTrace
    · rw [code]
      change ((s.ops.val ++ argOps) ++ [mach.MachOp.CallFunc target point] ++ resultOps)[s.ops.val.length + argOps.length]? = _
      rw [List.append_assoc (s.ops.val ++ argOps), ← List.length_append,
        List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
      rfl
    · intro resumed atResult resultBases executable
      have atMoves : resumed.pc = (s.ops.val ++ argOps ++ [mach.MachOp.CallFunc target point]).length := by
        simpa only [MState.goto, List.length_append, List.length_singleton] using atResult
      have retTrace := move_trace (s.ops.val ++ argOps ++ [mach.MachOp.CallFunc target point]) resultOps [] resumed
        atMoves executable
      have returned := prologue_parallel_move (src := resultABI.deref) (dst := destinations.deref)
        callHot resultRegs (by simpa only [BeamcProofs.Ssa.deref_val] using resultLayout)
        resultBases resultRun
      have resultSuffix : out.ops.val.drop called.ops.val.length = resultOps := by
        rw [resultRows, List.drop_left]
      rw [code]
      rw [List.append_nil] at retTrace
      refine ⟨by simpa only [List.length_append] using retTrace, rfl, ?_⟩
      intro i src dst srcAt dstAt
      have assigned := returned.assigned i src dst
        (by simpa only [BeamcProofs.Ssa.deref_val] using srcAt)
        (by simpa only [BeamcProofs.Ssa.deref_val] using dstAt)
      rw [resultSuffix] at assigned
      cases dst <;> exact assigned

/-- A non-self tail call performs the production argument moves, leaves its
    current frame, and stops at the direct tail transfer. -/
theorem sel_term_tail_call_direct
    {s moved departed out : mach.Sel} {target : ssa.FuncId}
    {args : alloc.vec.Vec ssa.ValId} {first : ssa.SsaBlock}
    {callee : lower_rt.LowFunction} {incoming : alloc.vec.Vec mach.MLoc}
    {regs : mach.MoveRegs} {srcs placed : alloc.vec.Vec mach.MLoc} {base : MoveBases} {m : MState}
    (known : target.val < s.prog.functions.val.length) (other : target ≠ s.f.id)
    (atFirst : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SsaBlock)
      s.f.blocks 0#usize = ok first)
    (lookup : s.prog.functions.index_usize (UScalar.cast .Usize target) = ok callee)
    (argTypes : mach.types_match s.f.val_types.deref args.deref callee.ssa.param_types.deref = ok true)
    (retTypes : alloc.vec.partial_eq.PartialEqVec.eq
      ssa.ValType.Insts.CoreCmpPartialEqValType callee.ssa.ret_types s.f.ret_types = ok true)
    (abiArgs : mach.abi_locs s.target args.len false = ok (.Ok incoming))
    (scan : MaterializedMoves s args.deref incoming.deref regs srcs placed)
    (hot : s.in_cold = false) (layout : BatchLayout regs base srcs.val placed.val)
    (bases : MoveBaseAgreement regs base m)
    (argsRun : mach.move_vals s args.deref incoming.deref = ok (.Ok (), moved))
    (exitRun : mach.emit moved (.FrameExit moved.frame) = ok departed)
    (jump : mach.emit departed (.TailJmpFunc target) = ok out)
    (frameBound : s.frame ≤ mach.MAX_FRAME_BYTES)
    (atArgs : m.pc = s.ops.val.length)
    (executable : ∀ op ∈ moved.ops.val.drop s.ops.val.length, MoveExecutable op) :
    ∃ argOps,
      mach.sel_term s (.TailCallDirect target args) = ok (.Ok (), out) ∧
      out.ops.val = s.ops.val ++ argOps ++ [.FrameExit moved.frame, .TailJmpFunc target] ∧
      out.in_cold = false ∧ SimultaneousMove regs base srcs.val placed.val m s.ops moved.ops ∧
      (let argsState := (applyMoveOps m argOps).goto (s.ops.val.length + argOps.length)
       let dispatch := (frameEffect s.target s.ri.sp false moved.frame argsState).adv
       Star (functionLTS s.target s.ri.sp out.ops.val) m [] dispatch ∧
        out.ops.val[dispatch.pc]? = some (.TailJmpFunc target) ∧
        dispatch.pc + 1 = out.ops.val.length) := by
  obtain ⟨parallel, movedFields⟩ := move_vals_hot_parallel scan hot layout bases argsRun
  obtain ⟨argOps, argRows, _⟩ := parallel.suffix
  have movedHot : moved.in_cold = false := (congrArg mach.Sel.in_cold movedFields).trans hot
  obtain ⟨exitRows, exitHot, _⟩ := emit_hot_append movedHot exitRun
  obtain ⟨jumpRows, outHot, _⟩ := emit_hot_append exitHot jump
  have code : out.ops.val = s.ops.val ++ argOps ++ [.FrameExit moved.frame, .TailJmpFunc target] := by
    rw [jumpRows, exitRows, argRows]
    simp [List.append_assoc]
  have argDrop : moved.ops.val.drop s.ops.val.length = argOps := by rw [argRows, List.drop_left]
  refine ⟨argOps, ?_, code, outHot, parallel, ?_⟩
  · cases firstCode : first.instrs.val with
    | nil =>
      have empty : first.instrs.is_empty = ok true := by
        change ok (decide (first.instrs.val.length = 0)) = _
        simp [firstCode]
      simp [mach.sel_term, lift, mach.require, known, atFirst, empty, other, lookup,
        argTypes, retTypes, abiArgs, argsRun, exitRun, jump, bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
    | cons instr tail =>
      have nonempty : first.instrs.is_empty = ok false := by
        change ok (decide (first.instrs.val.length = 0)) = _
        simp [firstCode]
      have firstAt : first.instrs.index_usize 0#usize = ok instr :=
        BeamcProofs.Sim.vec_index_at first.instrs 0#usize instr (by rw [firstCode]; rfl)
      simp [mach.sel_term, lift, mach.require, known, atFirst, nonempty, firstAt, other, lookup,
        argTypes, retTypes, abiArgs, argsRun, exitRun, jump, bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
      cases instr <;> simp only [bind_ok]
  · let argsState := (applyMoveOps m argOps).goto (s.ops.val.length + argOps.length)
    have copied : Star (machLTS out.ops.val) m [] argsState := by
      rw [code]
      exact move_trace s.ops.val argOps _ m atArgs (by simpa only [argDrop] using executable)
    have atExit : out.ops.val[argsState.pc]? = some (.FrameExit moved.frame) := by
      rw [code]
      rw [show argsState.pc = (s.ops.val ++ argOps).length from List.length_append.symm,
        List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
      rfl
    have modePC := frameEffect_pc s.target s.ri.sp false moved.frame argsState
    have movedFrame : moved.frame = s.frame := by have eq := congrArg mach.Sel.frame movedFields; exact eq
    have allowed : moved.frame ≤ mach.MAX_FRAME_BYTES := by rw [movedFrame]; exact frameBound
    refine ⟨(local_function_trace copied).trans
      (Spec.Mach.Star.single (e := none) ⟨rfl, .exitFrame allowed atExit⟩), ?_, ?_⟩
    · change out.ops.val[(frameEffect s.target s.ri.sp false moved.frame argsState).adv.pc]? = _
      rw [code]
      simp only [MState.adv, modePC]
      rw [show argsState.pc = (s.ops.val ++ argOps).length from List.length_append.symm,
        List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
      rfl
    · change (frameEffect s.target s.ri.sp false moved.frame argsState).adv.pc + 1 = _
      rw [code]
      change (frameEffect s.target s.ri.sp false moved.frame argsState).pc + 1 + 1 = _
      rw [modePC]
      simp only [argsState, MState.goto, List.length_append, List.length_cons, List.length_nil]

end BeamcProofs.Mach.SelectRefinement
