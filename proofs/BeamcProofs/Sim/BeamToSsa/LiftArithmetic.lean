import BeamcProofs.Sim.BeamToSsa.LiftCfgSim

namespace BeamcProofs.Sim.BeamToSsa.LiftArithmetic

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Opt.Extracted

/-- The production GC-BIF2 dispatcher uses the two operands between the
import and destination. The stack-map operand is outside that slice. -/
theorem gc_bif2_dispatch (state after : FnLift) (input : LiftInput) (index block : Usize)
    {ins : beam.BeamInstr} {failure imported destination : beam.BeamArg}
    {operands : Slice beam.BeamArg}
    (atIndex : input.m.code.val[index.val]? = some ins)
    (opcode : ins.opcode = 125#u16) (arity : ins.args.val.length = 6)
    (failureArg : ins.args.val[0]? = some failure) (importArg : ins.args.val[2]? = some imported)
    (destinationArg : ins.args.val[5]? = some destination)
    (slice : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice beam.BeamArg)
      (alloc.vec.Vec.deref ins.args) ⟨3#usize, 5#usize⟩ = ok operands)
    (call : FnLift.lift_bif state input failure imported operands destination index = ok (.Ok (), after)) :
    FnLift.lift_instr state input index block = ok (.Ok 0#usize, after) := by
  have indexed : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice beam.BeamInstr)
      input.m.code index = ok ins := by
    simp [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize, atIndex]
  let args := alloc.vec.Vec.deref ins.args
  have width : Slice.len args = 6#usize := UScalar.eq_of_val_eq (by simp [args, arity])
  have get (i : Usize) (arg : beam.BeamArg) (found : ins.args.val[i.val]? = some arg) :
      Slice.index_usize args i = ok arg := by
    simp [args, Slice.index_usize, found]
  have named : FnLift.lift_named_call state input args 125#u16 index = ok (.Ok (), after) := by
    change (do
      let n ← Slice.len args - 4#usize
      let failure ← Slice.index_usize args 0#usize
      let imported ← Slice.index_usize args 2#usize
      let stop ← 3#usize + n
      let operands ← core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeUsizeSlice beam.BeamArg) args ⟨3#usize, stop⟩
      let last ← Slice.len args - 1#usize
      let destination ← Slice.index_usize args last
      let (result, next) ← FnLift.lift_bif state input failure imported operands destination index
      let flow ← core.result.Result.Insts.CoreOpsTry.branch result
      match flow with
      | .Continue _ => ok (core.result.Result.Ok (), next)
      | .Break residual =>
        let err ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          Unit (core.convert.FromSame CompileError) residual
        ok (err, next)) = _
    have sub4 : 6#usize - 4#usize = ok 2#usize := by
      obtain ⟨n, run, value⟩ := BeamcProofs.usub_ok 6#usize 4#usize (by decide)
      have same : n = 2#usize := UScalar.eq_of_val_eq (by simpa using value)
      rwa [same] at run
    have sum : 3#usize + 2#usize = ok 5#usize := by
      obtain ⟨n, run, value⟩ := BeamcProofs.uadd_ok 3#usize 2#usize (by
        have bound := BeamcProofs.usize_max_ge
        change 5 ≤ UScalar.max .Usize
        omega)
      have same : n = 5#usize := UScalar.eq_of_val_eq (by simpa using value)
      rwa [same] at run
    have sub1 : 6#usize - 1#usize = ok 5#usize := by
      obtain ⟨n, run, value⟩ := BeamcProofs.usub_ok 6#usize 1#usize (by decide)
      have same : n = 5#usize := UScalar.eq_of_val_eq (by simpa using value)
      rwa [same] at run
    have operandSlice : core.slice.index.SliceIndexRangeUsizeSlice.index
        (T := beam.BeamArg) ⟨3#usize, 5#usize⟩ args = ok operands := by simpa using slice
    simp [width, sub4, sum, sub1, get 0#usize _ failureArg, get 2#usize _ importArg,
      get 5#usize _ destinationArg, operandSlice, call, core.result.Result.Insts.CoreOpsTry.branch]
  unfold FnLift.lift_instr
  rw [indexed, bind_ok, opcode]
  change (do
    let (result, next) ← FnLift.lift_named_call state input args 125#u16 index
    let flow ← core.result.Result.Insts.CoreOpsTry.branch result
    match flow with
    | .Continue _ => ok (core.result.Result.Ok 0#usize, next)
    | .Break residual =>
      let err ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        Usize (core.convert.FromSame CompileError) residual
      ok (err, next)) = _
  rw [named]
  change Std.bind (ok (core.result.Result.Ok (), after)) _ = _
  rw [bind_ok]
  change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue ())) _ = _
  rw [bind_ok]

/-- For the real two-argument erlang arithmetic BIF path, the compiler
selects the operator by name and emits it when no exceptional edge is needed. -/
theorem arithmetic_bif_dispatch (state readState ready allocated emitted after : FnLift)
    (input : LiftInput) (index : Usize) (failure imported destination : beam.BeamArg)
    (operands : Slice beam.BeamArg) (kind : ssa.lift.ArithmeticOp)
    {m n : U32} {args : alloc.vec.Vec ssa.ValId} {effects : BeamcCore.Lift.ssa.lift.Eff}
    {dst : ssa.ValId} {instruction : ssa.SsaInstr}
    (mfa : FnLift.bif_mfa state input imported index = ok (.Ok (m, n)))
    (read : FnLift.read_list state input operands index = ok (.Ok args, readState))
    (analyzed : FnLift.eff readState index = ok effects)
    (readyState :
      (effects.bif_total = true ∧ ready = readState) ∨
      (effects.bif_total = false ∧ FnLift.fail_edge readState input failure index = ok (.Ok none, ready)))
    (arity : alloc.vec.Vec.len args = 2#usize)
    (erlang : Array.index_usize input.extra BeamcCore.Lift.ssa.program.XA_ERLANG = ok m)
    {nameValue : String} {spelling : Str}
    (nameAt : Slice.index_usize input.atoms (UScalar.cast .Usize n) = ok nameValue)
    (nameDeref : alloc.string.String.Insts.CoreOpsDerefDerefStr.deref nameValue = ok spelling)
    (isPlus : Str.Insts.CoreCmpPartialEqStr.eq spelling (toStr "+") = ok (match kind with
      | .Add => true | _ => false))
    (isMinus : Str.Insts.CoreCmpPartialEqStr.eq spelling (toStr "-") = ok (match kind with
      | .Sub => true | _ => false))
    (isMul : Str.Insts.CoreCmpPartialEqStr.eq spelling (toStr "*") = ok (match kind with
      | .Mul => true | _ => false))
    (allocate : FnLift.new_val ready .Term = ok (dst, allocated))
    (operation : ssa.lift.bif_instr dst m n args none (some kind) = ok instruction)
    (emit : FnLift.emit allocated instruction = ok emitted)
    (write : FnLift.write emitted input destination dst index = ok (.Ok (), after)) :
    FnLift.lift_bif state input failure imported operands destination index = ok (.Ok (), after) := by
  rcases readyState with ⟨total, rfl⟩ | ⟨total, noFailure⟩
  all_goals
    cases kind <;>
      simp [FnLift.lift_bif, core.option.Option.is_none,
        core.result.Result.Insts.CoreOpsTry.branch, lift, *]

end BeamcProofs.Sim.BeamToSsa.LiftArithmetic
