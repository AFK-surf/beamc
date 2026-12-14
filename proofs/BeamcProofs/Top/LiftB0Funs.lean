import Batteries.Tactic.OpenPrivate
import BeamcProofs.Top.LiftB0Frame
import BeamcProofs.Top.LiftPrimDispatchSites

/-! # funs/apply widening: the production dispatch of the dynamic-call opcodes (G4-try, item A)

The lifter's dispatch for `apply` (112), `apply_last` (113) and `make_fun3` (171) goes through
`FnLift.lift_apply_or_make_fun`:

* `apply` reads the `n` argument registers and the module / function registers `x[n]`, `x[n+1]`,
  takes the exception edge, allocates the result value, appends `CallApply`, clobbers the x
  registers and binds `x0` to the result (`apply_parts`);
* `apply_last` reads the same registers and closes the block with `TailCallApply`
  (`apply_last_parts`);
* `make_fun3` looks the FunT entry up, resolves its label to the local callee, reads the
  environment, checks its size against the entry's `num_free`, allocates the closure value,
  appends `MakeFun` and writes the destination (`make_fun3_parts`).

No bytecode is skipped (`skip = 0`). The sites follow in the later items.
-/

namespace BeamcProofs.Top.LiftB0Funs

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt Result Spec FullMachine
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)

/-- **The `lift_apply_or_make_fun` opcodes' dispatch**: a successful `lift_instr` at an `apply`,
`apply_last` or `make_fun3` is a successful `lift_apply_or_make_fun`, no bytecode skipped. -/
theorem apply_or_make_fun_dispatch {state after : FnLift} {input : LiftInput} {ins : beam.BeamInstr}
    {index block skip : Usize}
    (found : input.m.code.val[index.val]? = some ins)
    (opcode : ins.opcode = 112#u16 ∨ ins.opcode = 113#u16 ∨ ins.opcode = 171#u16)
    (run : FnLift.lift_instr state input index block = ok (.Ok skip, after)) :
    skip = 0#usize ∧
      FnLift.lift_apply_or_make_fun state input (alloc.vec.Vec.deref ins.args) ins.opcode index =
        ok (.Ok (), after) := by
  have indexed := LiftRegisters.indexed_of_getElem? input.m.code index ins found
  have common : (do
      let (r, self1) ← FnLift.lift_apply_or_make_fun state input (alloc.vec.Vec.deref ins.args)
        ins.opcode index
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        ok (core.result.Result.Ok 0#usize, self1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ←
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            Std.Usize (core.convert.FromSame CompileError) residual
        ok (r1, self1)) = ok (.Ok skip, after) := by
    rw [FnLift.lift_instr, indexed, bind_ok] at run
    rcases opcode with h | h | h <;> rw [h] at run ⊢ <;> exact run
  obtain ⟨⟨r, mid⟩, call, rest⟩ := (bind_eq_ok _ _ _).mp common
  cases r with
  | Err err =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at rest
  | Ok u =>
    cases u
    simp [core.result.Result.Insts.CoreOpsTry.branch] at rest
    obtain ⟨skipEq, rfl⟩ := rest
    exact ⟨skipEq.symm, call⟩

set_option maxHeartbeats 800000 in
/-- **A successful `make_fun3` (171).** The FunT entry, its local callee, the environment values,
the size check, one fresh term value, its `MakeFun` row and the destination write. -/
theorem make_fun3_parts {state after : FnLift} {input : LiftInput} {args : Slice beam.BeamArg}
    {index : Usize}
    (run : FnLift.lift_apply_or_make_fun state input args 171#u16 index = ok (.Ok (), after)) :
    ∃ (entryArg envArg dstArg : beam.BeamArg) (i : U64) (fe : beam.FunEntry)
      (callee : ssa.FuncId) (elems : Slice beam.BeamArg) (vs : alloc.vec.Vec ssa.ValId)
      (readState allocated emitted : FnLift) (d : ssa.ValId) (row : ssa.SsaInstr),
      Slice.index_usize args 0#usize = ok entryArg ∧
      BeamcCore.Lift.ssa.lift.uval entryArg = ok i ∧
      input.m.funs.val[i.val]? = some fe ∧
      FnLift.local_callee state input fe.label index = ok (.Ok callee) ∧
      Slice.index_usize args 2#usize = ok envArg ∧
      BeamcCore.Lift.ssa.lift.list_of envArg = ok elems ∧
      FnLift.read_list state input elems index = ok (.Ok vs, readState) ∧
      vs.val.length = fe.num_free.val ∧
      FnLift.new_val readState ssa.ValType.Term = ok (d, allocated) ∧
      ssa.lift.make_fun_instr d callee vs = ok row ∧
      FnLift.emit allocated row = ok emitted ∧
      Slice.index_usize args 1#usize = ok dstArg ∧
      FnLift.write emitted input dstArg d index = ok (.Ok (), after) := by
  unfold FnLift.lift_apply_or_make_fun at run
  obtain ⟨entryArg, hentry, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨i, hi, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨i1, hi1, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨fe, hfe, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨rc, hrc, run⟩ := (bind_eq_ok _ _ _).mp run
  cases rc with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok callee =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
    obtain ⟨envArg, henv, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨elems, helems, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨rr, readState⟩, hread, run⟩ := (bind_eq_ok _ _ _).mp run
    cases rr with
    | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    | Ok vs =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
      obtain ⟨n32, hn32, run⟩ := (bind_eq_ok _ _ _).mp run
      split at run
      · obtain ⟨_, -, run⟩ := (bind_eq_ok _ _ _).mp run
        cases Prod.mk.inj (Result.ok_injective run) |>.1
      · rename_i hsize
        obtain ⟨⟨d, allocated⟩, hnew, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨row, hrow, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨emitted, hemit, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨dstArg, hdst, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨⟨rw, wrote⟩, hwrite, run⟩ := (bind_eq_ok _ _ _).mp run
        cases rw with
        | Err e =>
          simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
        | Ok u =>
          cases u
          simp [core.result.Result.Insts.CoreOpsTry.branch] at run
          subst run
          have hfe' : input.m.funs.val[i.val]? = some fe := by
            have := hfe
            unfold alloc.vec.Vec.index at this
            simp only [core.slice.index.SliceIndexUsizeSlice, Slice.index_usize] at this
            have e : i1.val = i.val := by
              have := hi1
              simp [lift, UScalar.cast] at this
              rw [← this]
              simp [UScalar.cast_val_eq]
              scalar_tac
            split at this
            · rename_i h; rw [← e]; rw [← Result.ok_injective this]; exact h
            · cases this
          have hlen : vs.val.length = fe.num_free.val := by
            simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hsize
            have := hn32
            simp [lift, UScalar.cast] at this
            rw [← hsize, ← this]
            simp [UScalar.cast_val_eq, alloc.vec.Vec.len]
            scalar_tac
          exact ⟨entryArg, envArg, dstArg, i, fe, callee, elems, vs, readState, allocated, emitted,
            d, row, hentry, hi, hfe', hrc, henv, helems, hread, hlen, hnew, hrow, hemit, hdst,
            hwrite⟩


set_option maxHeartbeats 800000 in
/-- **A successful `apply` (112).** The `n` argument registers, the module and function registers
`x[n]`, `x[n+1]`, the exception edge, one fresh term value, its `CallApply` row, the x registers
clobbered and `x0` bound to the result. -/
theorem apply_parts {state after : FnLift} {input : LiftInput} {args : Slice beam.BeamArg}
    {index : Usize}
    (run : FnLift.lift_apply_or_make_fun state input args 112#u16 index = ok (.Ok (), after)) :
    ∃ (arityArg : beam.BeamArg) (i : U64) (n n1 : U32) (vals : alloc.vec.Vec ssa.ValId)
      (modV funV d : ssa.ValId) (handler : Option ssa.BlockId)
      (exceptional allocated emitted clobbered : FnLift),
      Slice.index_usize args 0#usize = ok arityArg ∧
      BeamcCore.Lift.ssa.lift.uval arityArg = ok i ∧
      UScalar.cast .U32 i = n ∧
      FnLift.x_args state input n index = ok (.Ok vals) ∧
      FnLift.reg_val state input n index = ok (.Ok modV) ∧
      n + 1#u32 = ok n1 ∧
      FnLift.reg_val state input n1 index = ok (.Ok funV) ∧
      FnLift.exc_edge state input index = ok (.Ok handler, exceptional) ∧
      FnLift.new_val exceptional ssa.ValType.Term = ok (d, allocated) ∧
      FnLift.emit allocated (ssa.SsaInstr.CallApply d modV funV vals handler) = ok emitted ∧
      FnLift.clobber_x emitted = ok clobbered ∧
      0 < clobbered.regs.val.length ∧
      after = { clobbered with regs := clobbered.regs.set 0#usize (some d) } := by
  unfold FnLift.lift_apply_or_make_fun at run
  obtain ⟨arityArg, harg, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨i, hi, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨n, hn, run⟩ := (bind_eq_ok _ _ _).mp run
  have hn' : UScalar.cast .U32 i = n := by simpa [lift] using hn
  obtain ⟨rx, hx, run⟩ := (bind_eq_ok _ _ _).mp run
  cases rx with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok vals =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
    obtain ⟨rm, hm, run⟩ := (bind_eq_ok _ _ _).mp run
    cases rm with
    | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    | Ok modV =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
      obtain ⟨n1, hn1, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨rf, hf, run⟩ := (bind_eq_ok _ _ _).mp run
      cases rf with
      | Err e =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
      | Ok funV =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
        obtain ⟨⟨re, exceptional⟩, he, run⟩ := (bind_eq_ok _ _ _).mp run
        cases re with
        | Err e =>
          simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
        | Ok handler =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
          obtain ⟨⟨d, allocated⟩, hnew, run⟩ := (bind_eq_ok _ _ _).mp run
          obtain ⟨emitted, hemit, run⟩ := (bind_eq_ok _ _ _).mp run
          obtain ⟨clobbered, hclob, run⟩ := (bind_eq_ok _ _ _).mp run
          obtain ⟨⟨_, put⟩, stored, run⟩ := (bind_eq_ok _ _ _).mp run
          obtain ⟨width, _, rfl⟩ := BeamcProofs.Opt.Escape.vidx_mut_ok _ _ _ _ stored
          exact ⟨arityArg, i, n, n1, vals, modV, funV, d, handler, exceptional, allocated, emitted,
            clobbered, harg, hi, hn', hx, hm, hn1, hf, he, hnew, hemit, hclob, width,
            ((Prod.mk.inj (Result.ok_injective run)).2).symm⟩

set_option maxHeartbeats 800000 in
/-- **A successful `apply_last` (113).** The same registers, the block closed by
`TailCallApply`. -/
theorem apply_last_parts {state after : FnLift} {input : LiftInput} {args : Slice beam.BeamArg}
    {index : Usize}
    (run : FnLift.lift_apply_or_make_fun state input args 113#u16 index = ok (.Ok (), after)) :
    ∃ (arityArg : beam.BeamArg) (i : U64) (n n1 : U32) (vals : alloc.vec.Vec ssa.ValId)
      (modV funV : ssa.ValId),
      Slice.index_usize args 0#usize = ok arityArg ∧
      BeamcCore.Lift.ssa.lift.uval arityArg = ok i ∧
      UScalar.cast .U32 i = n ∧
      FnLift.x_args state input n index = ok (.Ok vals) ∧
      FnLift.reg_val state input n index = ok (.Ok modV) ∧
      n + 1#u32 = ok n1 ∧
      FnLift.reg_val state input n1 index = ok (.Ok funV) ∧
      FnLift.terminate state (ssa.SsaTerm.TailCallApply modV funV vals) = ok after := by
  unfold FnLift.lift_apply_or_make_fun at run
  obtain ⟨arityArg, harg, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨i, hi, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨n, hn, run⟩ := (bind_eq_ok _ _ _).mp run
  have hn' : UScalar.cast .U32 i = n := by simpa [lift] using hn
  obtain ⟨rx, hx, run⟩ := (bind_eq_ok _ _ _).mp run
  cases rx with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok vals =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
    obtain ⟨rm, hm, run⟩ := (bind_eq_ok _ _ _).mp run
    cases rm with
    | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    | Ok modV =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
      obtain ⟨n1, hn1, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨rf, hf, run⟩ := (bind_eq_ok _ _ _).mp run
      cases rf with
      | Err e =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
      | Ok funV =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
        obtain ⟨term, hterm, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
        exact ⟨arityArg, i, n, n1, vals, modV, funV, harg, hi, hn', hx, hm, hn1, hf, hterm⟩


/-- What a successful closure call emits once the closure value and the arguments are read: a tail
call that closes the block (`tail_after` positive, that many bytecodes skipped), or the exception
edge, one fresh term value, its call row, the x registers clobbered and `x0` bound to the result. -/
def ClosureCallTail (ready after : FnLift) (input : LiftInput) (index block skip : Usize)
    (closure : ssa.ValId) (vals : alloc.vec.Vec ssa.ValId) : Prop :=
  ∃ tail, FnLift.tail_after ready input index block = ok tail ∧
    ((0#usize < tail ∧ skip = tail ∧ ∃ blocks cur,
        ssa.lift.finish_tail_call (alloc.vec.Vec.deref ready.blocks) ready.cur
          (.Closure closure) vals = ok (blocks, cur) ∧
        after = { ready with blocks := (alloc.vec.Vec.deref_mut ready.blocks).2 blocks, cur := cur }) ∨
     (¬ 0#usize < tail ∧ skip = 0#usize ∧
      ∃ (handler : Option ssa.BlockId) (exceptional allocated emitted clobbered : FnLift)
        (d : ssa.ValId) (row : ssa.SsaInstr),
        FnLift.exc_edge ready input index = ok (.Ok handler, exceptional) ∧
        FnLift.new_val exceptional ssa.ValType.Term = ok (d, allocated) ∧
        ssa.lift.call_instr d (.Closure closure) vals handler = ok row ∧
        FnLift.emit allocated row = ok emitted ∧
        FnLift.clobber_x emitted = ok clobbered ∧
        0 < clobbered.regs.val.length ∧
        after = { clobbered with regs := clobbered.regs.set 0#usize (some d) }))

set_option maxHeartbeats 1600000 in
/-- **A successful `call_fun` (75) / `call_fun2` (178).** The closure value (`call_fun`: the
register `x[n]`; `call_fun2`: the operand after the tag), the `n` argument registers, then the
closure call (`ClosureCallTail`). -/
theorem fun_call_parts {state after : FnLift} {input : LiftInput} {args : Slice beam.BeamArg}
    {op : U16} {index block skip : Usize}
    (run : FnLift.lift_fun_call state input args op index block = ok (.Ok skip, after)) :
    ∃ (arityArg : beam.BeamArg) (i : U64) (n : U32) (closure : ssa.ValId) (ready : FnLift)
      (vals : alloc.vec.Vec ssa.ValId),
      ((op = 75#u16 ∧ Slice.index_usize args 0#usize = ok arityArg ∧
          FnLift.reg_val state input n index = ok (.Ok closure) ∧ ready = state) ∨
       (op = 178#u16 ∧ Slice.index_usize args 1#usize = ok arityArg ∧
          ∃ closureArg, Slice.index_usize args 2#usize = ok closureArg ∧
            FnLift.read state input closureArg index = ok (.Ok closure, ready))) ∧
      BeamcCore.Lift.ssa.lift.uval arityArg = ok i ∧
      UScalar.cast .U32 i = n ∧
      FnLift.x_args ready input n index = ok (.Ok vals) ∧
      ClosureCallTail ready after input index block skip closure vals := by
  unfold FnLift.lift_fun_call at run
  have hop : op = 75#u16 ∨ op = 178#u16 := by
    by_contra c
    push_neg at c
    obtain ⟨c1, c2⟩ := c
    have : (match op with | 75#uscalar => ok () | 178#uscalar => ok () | _ => fail panic :
        Result Unit) = fail panic := by split <;> simp_all
    rw [this] at run
    cases run
  -- the tail of either branch, once the closure and `ready` are fixed
  have finish : ∀ (ready : FnLift) (closure : ssa.ValId) (n : U32),
      (do
        let r1 ← FnLift.x_args ready input n index
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let tail ← FnLift.tail_after ready input index block
          if tail > 0#usize
          then
            let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut ready.blocks)
            let (s1, o) ← ssa.lift.finish_tail_call s ready.cur (ssa.lift.CallTarget.Closure closure) val1
            let v := deref_mut_back s1
            ok (core.result.Result.Ok tail, { ready with blocks := v, cur := o })
          else
            let (r2, self1) ← FnLift.exc_edge ready input index
            let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
            match cf2 with
            | core.ops.control_flow.ControlFlow.Continue val2 =>
              let (d, self2) ← FnLift.new_val self1 ssa.ValType.Term
              let si ← ssa.lift.call_instr d (ssa.lift.CallTarget.Closure closure) val1 val2
              let self3 ← FnLift.emit self2 si
              let self4 ← FnLift.clobber_x self3
              let (_, index_mut_back) ←
                alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Option ssa.ValId))
                  self4.regs 0#usize
              let v := index_mut_back (some d)
              ok (core.result.Result.Ok 0#usize, { self4 with regs := v })
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r3 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                Std.Usize (core.convert.FromSame CompileError) residual
              ok (r3, self1)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r2 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            Std.Usize (core.convert.FromSame CompileError) residual
          ok (r2, ready)) = ok (.Ok skip, after) →
      ∃ vals, FnLift.x_args ready input n index = ok (.Ok vals) ∧
        ClosureCallTail ready after input index block skip closure vals := by
    intro ready closure n h
    obtain ⟨rx, hx, h⟩ := (bind_eq_ok _ _ _).mp h
    cases rx with
    | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
    | Ok vals =>
      refine ⟨vals, hx, ?_⟩
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
      obtain ⟨tail, htail, h⟩ := (bind_eq_ok _ _ _).mp h
      refine ⟨tail, htail, ?_⟩
      split at h
      · rename_i hpos
        simp only [lift, alloc.vec.Vec.deref_mut, bind_ok] at h
        obtain ⟨⟨blocks, cur⟩, hfin, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨hs, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact .inl ⟨hpos, (Result.Ok.inj hs).symm, blocks, cur, hfin, rfl⟩
      · rename_i hpos
        obtain ⟨⟨re, exceptional⟩, he, h⟩ := (bind_eq_ok _ _ _).mp h
        cases re with
        | Err e =>
          simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
        | Ok handler =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
          obtain ⟨⟨d, allocated⟩, hnew, h⟩ := (bind_eq_ok _ _ _).mp h
          obtain ⟨row, hrow, h⟩ := (bind_eq_ok _ _ _).mp h
          obtain ⟨emitted, hemit, h⟩ := (bind_eq_ok _ _ _).mp h
          obtain ⟨clobbered, hclob, h⟩ := (bind_eq_ok _ _ _).mp h
          obtain ⟨⟨_, put⟩, stored, h⟩ := (bind_eq_ok _ _ _).mp h
          obtain ⟨width, _, rfl⟩ := BeamcProofs.Opt.Escape.vidx_mut_ok _ _ _ _ stored
          obtain ⟨hs, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          exact .inr ⟨hpos, (Result.Ok.inj hs).symm, handler, exceptional, allocated, emitted,
            clobbered, d, row, he, hnew, hrow, hemit, hclob, width, rfl⟩
  rcases hop with rfl | rfl
  · simp only [bind_ok, beam.opcodes.OP_CALL_FUN, ite_true] at run
    obtain ⟨arityArg, harg, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨i, hi, run⟩ := (bind_eq_ok _ _ _).mp run
    simp only [lift, bind_ok] at run
    obtain ⟨rc, hc, run⟩ := (bind_eq_ok _ _ _).mp run
    cases rc with
    | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    | Ok closure =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
      obtain ⟨vals, hx, call⟩ := finish state closure _ run
      exact ⟨arityArg, i, _, closure, state, vals, .inl ⟨rfl, harg, hc, rfl⟩, hi, rfl, hx, call⟩
  · simp only [bind_ok, beam.opcodes.OP_CALL_FUN,
      ite_eq_right (by decide : (178#u16) ≠ 75#u16), if_neg (by decide : (178#u16) ≠ 75#u16)] at run
    obtain ⟨arityArg, harg, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨i, hi, run⟩ := (bind_eq_ok _ _ _).mp run
    simp only [lift, bind_ok] at run
    obtain ⟨closureArg, hca, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨rc, ready⟩, hc, run⟩ := (bind_eq_ok _ _ _).mp run
    cases rc with
    | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    | Ok closure =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
      obtain ⟨vals, hx, call⟩ := finish ready closure _ run
      exact ⟨arityArg, i, _, closure, ready, vals, .inr ⟨rfl, harg, closureArg, hca, hc⟩, hi, rfl,
        hx, call⟩

end BeamcProofs.Top.LiftB0Funs
