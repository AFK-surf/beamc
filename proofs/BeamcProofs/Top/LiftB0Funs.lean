import Batteries.Tactic.OpenPrivate
import BeamcProofs.Top.LiftB0Frame
import BeamcProofs.Top.LiftPrimDispatchSites
import BeamcProofs.Top.LiftB0Tuple
import BeamcProofs.Top.LiftDstNames
import BeamcProofs.Sim.BeamToSsa.LiftF0Emit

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

/-- Close a branch where an extracted step returned `Err`: the dispatch then returns an `Err`, not
the `Ok` the hypothesis `h` says. -/
syntax "close_err " ident : tactic
macro_rules
  | `(tactic| close_err $h:ident) => `(tactic| first
    | (simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at $h:ident; done)
    | (simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at $h:ident
       simp at $h:ident)
    | (obtain ⟨_, -, h'⟩ := (bind_eq_ok _ _ _).mp $h:ident
       simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h'))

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
            Std.Usize (core.convert.FromSame _) residual
        ok (r1, self1)) = ok (.Ok skip, after) := by
    rw [FnLift.lift_instr, indexed, bind_ok] at run
    rcases opcode with h | h | h <;> rw [h] at run ⊢ <;> exact run
  obtain ⟨⟨r, mid⟩, call, rest⟩ := (bind_eq_ok _ _ _).mp common
  cases r with
  | Err err =>
    close_err rest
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
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice beam.FunEntry) input.m.funs
        (UScalar.cast .Usize i) = ok fe ∧
      FnLift.local_callee state input fe.label index = ok (.Ok callee) ∧
      Slice.index_usize args 2#usize = ok envArg ∧
      BeamcCore.Lift.ssa.lift.list_of envArg = ok elems ∧
      FnLift.read_list state input elems index = ok (.Ok vs, readState) ∧
      vs.val.length % 4294967296 = fe.num_free.val ∧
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
    close_err run
  | Ok callee =>
    try simp only [uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
    obtain ⟨envArg, henv, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨elems, helems, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨rr, readState⟩, hread, run⟩ := (bind_eq_ok _ _ _).mp run
    cases rr with
    | Err e =>
      close_err run
    | Ok vs =>
      try simp only [uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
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
          close_err run
        | Ok u =>
          cases u
          simp [core.result.Result.Insts.CoreOpsTry.branch] at run
          subst run
          have hcast : i1 = UScalar.cast .Usize i := by
            simp only [lift] at hi1
            exact (Result.ok_injective hi1).symm
          subst hcast
          have hlen : vs.val.length % 4294967296 = fe.num_free.val := by
            simp only [lift] at hn32
            obtain rfl := Result.ok_injective hn32
            simpa using hsize
          exact ⟨entryArg, envArg, dstArg, i, fe, callee, elems, vs, readState, allocated, emitted,
            d, row, hentry, hi, hfe, hrc, henv, helems, hread, hlen, hnew, hrow, hemit, hdst,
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
    close_err run
  | Ok vals =>
    try simp only [uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
    obtain ⟨rm, hm, run⟩ := (bind_eq_ok _ _ _).mp run
    cases rm with
    | Err e =>
      close_err run
    | Ok modV =>
      try simp only [uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
      obtain ⟨n1, hn1, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨rf, hf, run⟩ := (bind_eq_ok _ _ _).mp run
      cases rf with
      | Err e =>
        close_err run
      | Ok funV =>
        try simp only [uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
        obtain ⟨⟨re, exceptional⟩, he, run⟩ := (bind_eq_ok _ _ _).mp run
        cases re with
        | Err e =>
          close_err run
        | Ok handler =>
          try simp only [uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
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
  have flag := LiftTailDispatch.no_handler (LiftTailDispatch.apply_last_empty run)
  unfold FnLift.lift_apply_or_make_fun at run
  obtain ⟨empty, inspected, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain rfl := Result.ok_injective (flag.symm.trans inspected)
  simp only [↓reduceIte] at run
  obtain ⟨arityArg, harg, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨i, hi, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨n, hn, run⟩ := (bind_eq_ok _ _ _).mp run
  have hn' : UScalar.cast .U32 i = n := by simpa [lift] using hn
  obtain ⟨rx, hx, run⟩ := (bind_eq_ok _ _ _).mp run
  cases rx with
  | Err e =>
    close_err run
  | Ok vals =>
    try simp only [uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
    obtain ⟨rm, hm, run⟩ := (bind_eq_ok _ _ _).mp run
    cases rm with
    | Err e =>
      close_err run
    | Ok modV =>
      try simp only [uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
      obtain ⟨n1, hn1, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨rf, hf, run⟩ := (bind_eq_ok _ _ _).mp run
      cases rf with
      | Err e =>
        close_err run
      | Ok funV =>
        try simp only [uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
        obtain ⟨term, hterm, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
        exact ⟨arityArg, i, n, n1, vals, modV, funV, harg, hi, hn', hx, hm, hn1, hf, hterm⟩


/-- What a successful closure call emits once the closure value and the arguments are read: a tail
call that closes the block (`tail_after` positive, that many bytecodes skipped), or the exception
edge, one fresh term value, its call row, the x registers clobbered and `x0` bound to the result. -/
def ClosureCallTail (ready after : FnLift) (input : LiftInput) (index block skip : Usize)
    (closure : ssa.ValId) (vals : alloc.vec.Vec ssa.ValId) : Prop :=
  ∃ tail, FnLift.tail_after ready input index block = ok tail ∧
    ((0#usize < tail ∧ skip = tail ∧ ∃ blocks cur,
        ssa.lift.finish_tail_call ready.blocks.slice ready.cur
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
    have run0 := run
    obtain ⟨u, hu, -⟩ := (bind_eq_ok _ _ _).mp run0
    split at hu
    all_goals first
      | exact .inl rfl
      | exact .inr rfl
      | (rename_i h; exact .inl h)
      | (rename_i h; exact .inr h)
      | (simp at hu)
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
                Std.Usize (core.convert.FromSame _) residual
              ok (r3, self1)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r2 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            Std.Usize (core.convert.FromSame _) residual
          ok (r2, ready)) = ok (.Ok skip, after) →
      ∃ vals, FnLift.x_args ready input n index = ok (.Ok vals) ∧
        ClosureCallTail ready after input index block skip closure vals := by
    intro ready closure n h
    obtain ⟨rx, hx, h⟩ := (bind_eq_ok _ _ _).mp h
    cases rx with
    | Err e =>
      close_err h
    | Ok vals =>
      refine ⟨vals, hx, ?_⟩
      try simp only [uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
      obtain ⟨tail, htail, h⟩ := (bind_eq_ok _ _ _).mp h
      refine ⟨tail, htail, ?_⟩
      split at h
      · rename_i hpos
        simp only [lift, alloc.vec.Vec.deref_mut, bind_ok] at h
        obtain ⟨⟨blocks, cur⟩, hfin, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨hs, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact .inl ⟨hpos, (core.result.Result.Ok.inj hs).symm, blocks, cur, hfin, rfl⟩
      · rename_i hpos
        obtain ⟨⟨re, exceptional⟩, he, h⟩ := (bind_eq_ok _ _ _).mp h
        cases re with
        | Err e =>
          close_err h
        | Ok handler =>
          try simp only [uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
          obtain ⟨⟨d, allocated⟩, hnew, h⟩ := (bind_eq_ok _ _ _).mp h
          obtain ⟨row, hrow, h⟩ := (bind_eq_ok _ _ _).mp h
          obtain ⟨emitted, hemit, h⟩ := (bind_eq_ok _ _ _).mp h
          obtain ⟨clobbered, hclob, h⟩ := (bind_eq_ok _ _ _).mp h
          obtain ⟨⟨_, put⟩, stored, h⟩ := (bind_eq_ok _ _ _).mp h
          obtain ⟨width, _, rfl⟩ := BeamcProofs.Opt.Escape.vidx_mut_ok _ _ _ _ stored
          obtain ⟨hs, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          exact .inr ⟨hpos, (core.result.Result.Ok.inj hs).symm, handler, exceptional, allocated, emitted,
            clobbered, d, row, he, hnew, hrow, hemit, hclob, width, rfl⟩
  rcases hop with rfl | rfl
  · obtain ⟨_, -, run⟩ := (bind_eq_ok _ _ _).mp run
    rw [if_pos (show (75#u16 : U16) = beam.opcodes.OP_CALL_FUN by unfold beam.opcodes.OP_CALL_FUN; rfl)] at run
    obtain ⟨arityArg, harg, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨i, hi, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨n, hn, run⟩ := (bind_eq_ok _ _ _).mp run
    have hn' : UScalar.cast .U32 i = n := by simpa [lift] using hn
    obtain ⟨rc, hc, run⟩ := (bind_eq_ok _ _ _).mp run
    cases rc with
    | Err e =>
      close_err run
    | Ok closure =>
      try simp only [uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
      obtain ⟨vals, hx, call⟩ := finish state closure _ run
      exact ⟨arityArg, i, n, closure, state, vals, .inl ⟨rfl, harg, hc, rfl⟩, hi, hn', hx, call⟩
  · obtain ⟨_, -, run⟩ := (bind_eq_ok _ _ _).mp run
    rw [if_neg (show (178#u16 : U16) ≠ beam.opcodes.OP_CALL_FUN by unfold beam.opcodes.OP_CALL_FUN; decide)] at run
    obtain ⟨arityArg, harg, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨i, hi, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨n, hn, run⟩ := (bind_eq_ok _ _ _).mp run
    have hn' : UScalar.cast .U32 i = n := by simpa [lift] using hn
    obtain ⟨closureArg, hca, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨rc, ready⟩, hc, run⟩ := (bind_eq_ok _ _ _).mp run
    cases rc with
    | Err e =>
      close_err run
    | Ok closure =>
      try simp only [uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
      obtain ⟨vals, hx, call⟩ := finish ready closure _ run
      exact ⟨arityArg, i, n, closure, ready, vals, .inr ⟨rfl, harg, closureArg, hca, hc⟩, hi, hn',
        hx, call⟩

/-! ### B: the `make_fun3` site -/

open BeamcProofs.Opt.Extracted
open BeamcProofs.Sim.BeamToSsa.LiftMixed
open BeamcProofs.Sim.BeamToSsa.LiftFrame (Register RegistersSized)
open BeamcProofs.Top.LiftReadPrefix (ImmediatesLinked ArgInRange ReadDone)

variable {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable}

variable {World : Type}

set_option maxHeartbeats 1600000 in
/-- **The placed `make_fun3` (171) site.** The environment reads run as the silent operand prefix
(`read_prefix_list`), the appended `MakeFun` row builds the same closure as the source, and the
destination register is bound to its fresh value (`LocalStepSite.fallibleValues`), as L2's
`put_tuple2_site`. The linked row of the lifter's `MakeFun` for the FunT entry's local callee is the
input `funLinked` (the programExt `MakeFun` row with the FunT agreement: `MAKE-FUN-LINK`). -/
theorem make_fun3_site {runtime : Runtime World} {folded : LiftGuard.SourceProgram}
    {program : LiftSsaExt.Program} {core : ssa.SsaProgram} [ProgOf core] {external : Exports}
    {s t s' : State World} {events : Trace}
    (site : FramePlacement core s.frame t.frame)
    (projected : LiftSsaExt.program core external funIndex = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (rowsFit : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    (agree : StatesAgree core program s t)
    (moves : LiftGuard.sourceStep runtime folded s = .next events s')
    {ins : beam.BeamInstr} {entryIdx : U64} {items : alloc.vec.Vec beam.BeamArg} {dst : Register}
    {dstOperand : beam.BeamArg} (names : LiftDstNames.Names dstOperand dst)
    {srcs : List FullBeam.Src} {funRef : FunRef} {stop : Usize}
    (code : site.lifted.input.m.code.val[site.bytecode.val]? = some ins) (opcode : ins.opcode.val = 171)
    (operands : ins.args.val = [.Unsigned entryIdx, dstOperand, .List items])
    (decoded : items.val.mapM site.context.src = some srcs)
    (fetched : folded.fetch s.frame.point = some (.reference (.exec (.makeFun funRef) srcs [dst.beamSlot] none)))
    (inRange : ∀ a ∈ items.val, ArgInRange site.state a)
    (linked : ImmediatesLinked core site.context site.lifted.input site.lifted.emitted)
    (dstRange : dst.inRange site.state) (dstSmall : LiftB0Frame.Small dst)
    (xNarrow : ∀ j, dst = .y j → site.state.lay.nx.val ≤ 1024)
    (stopAt : site.state.bend.val[site.block.val]? = some stop) (within : site.bytecode < stop)
    (offset : site.context.offsets[site.bytecode.val + 1]? = some (s.frame.point.pc + 1))
    (funLinked : ∀ (fe : beam.FunEntry) (callee : ssa.FuncId) (d : ssa.ValId) (vs : alloc.vec.Vec ssa.ValId),
      site.lifted.input.m.funs.val[(UScalar.cast .Usize entryIdx).val]? = some fe →
      FnLift.local_callee site.state site.lifted.input fe.label site.bytecode = ok (.Ok callee) →
      vs.val.length = items.val.length →
      CoreToFullSsa.instr site.fn site.base site.entry.params.val (.MakeFun d callee vs)
        (CoreToFullSsa.programLink core funIndex) = some (.prim ⟨.makeFun funRef,
          vs.val.map (CoreToFullSsa.operand site.entry.params.val),
          [CoreToFullSsa.slot site.entry.params.val d], none⟩)) :
    LocalStepSite runtime folded program s t site := by
  have opcode16 : ins.opcode = 171#u16 := UScalar.eq_of_val_eq (by simpa using opcode)
  obtain ⟨skip, after, dispatch⟩ := site.lifted.emitsIn_dispatch site.emission site.active stopAt within
  obtain ⟨skipZero, call⟩ := apply_or_make_fun_dispatch code (.inr (.inr opcode16)) dispatch
  rw [opcode16] at call
  obtain ⟨entryArg, listArg, dstArg, i, fe, callee, elems, vs, readState, allocated, emitted, d, row,
    entryAt, uvalRun, feAt, calleeRun, listAt, elemsAt, read, _, allocRun, rowRun, emitRun, dstAt, write⟩ :=
    make_fun3_parts call
  have entryEq : entryArg = .Unsigned entryIdx := Result.ok_injective
    (entryAt.symm.trans (LiftB0Tuple.index_usize_of_getElem _ 0#usize _ (by rw [LiftB0Tuple.deref_val]; simp [operands])))
  have listEq : listArg = .List items := Result.ok_injective
    (listAt.symm.trans (LiftB0Tuple.index_usize_of_getElem _ 2#usize _ (by rw [LiftB0Tuple.deref_val]; simp [operands])))
  have dstEq : dstArg = dstOperand := Result.ok_injective
    (dstAt.symm.trans (LiftB0Tuple.index_usize_of_getElem _ 1#usize _ (by rw [LiftB0Tuple.deref_val]; simp [operands])))
  subst entryEq listEq dstEq
  have iEq : i = entryIdx := by
    simp [BeamcCore.Lift.ssa.lift.uval] at uvalRun
    exact uvalRun.symm
  subst i
  rw [LiftB0Tuple.list_of_list] at elemsAt
  obtain rfl := (Result.ok_injective elemsAt).symm
  -- the read keeps the frame fields and grows the active row
  have mono : LiftReadPrefix.Mono site.current site.state readState := by
    simp only [FnLift.read_list] at read
    exact LiftReadPrefix.read_list_loop_mono _ _ _ _ _ _ _ _ _ _ site.active read
  obtain ⟨readRow, rowAt, _⟩ := mono.row _ site.prefixAt
  obtain ⟨sameRegs, sameLay, sameCur, _, sameStack, _⟩ := mono.fields
  -- allocation, emission and write shapes
  have allocatedTypes := LiftB0Tuple.new_val_types allocRun
  obtain ⟨emittedEq, blocks⟩ := LiftLiteral.emit_fields emitRun
  have allocatedShape := LiftRegisters.value_allocation_shape allocRun
  have allocCur : allocated.cur = readState.cur := by rw [allocatedShape]
  have allocatedCur : allocated.cur = some site.current := allocCur.trans (sameCur.trans site.active)
  rw [allocatedCur] at blocks
  obtain ⟨original, instrs, found, updated, appendedRow⟩ := blocks
  have allocatedBlocks : allocated.blocks = readState.blocks := by rw [allocatedShape]
  rw [allocatedBlocks, rowAt] at found
  obtain rfl := Option.some.inj found
  have eRegs : emitted.regs = allocated.regs := by rw [emittedEq]
  have aRegs : allocated.regs = readState.regs := by rw [allocatedShape]
  have eLay : emitted.lay = allocated.lay := by rw [emittedEq]
  have aLay : allocated.lay = readState.lay := by rw [allocatedShape]
  have emittedRegs : emitted.regs = site.state.regs := eRegs.trans (aRegs.trans sameRegs)
  have emittedLay : emitted.lay = site.state.lay := eLay.trans (aLay.trans sameLay)
  rw [names.write] at write
  have dstRangeE : dst.inRange emitted := by
    cases dst <;> simpa only [LiftFrame.Register.inRange, emittedLay] using dstRange
  have sizedE : RegistersSized emitted := by
    obtain ⟨exact, small⟩ := site.registerWidth
    exact ⟨by rw [emittedRegs, emittedLay]; exact exact, by rw [emittedRegs]; exact small⟩
  obtain ⟨afterShape, written⟩ := LiftF0Sites.write_register dstRangeE sizedE write
  have fTypes : after.val_types = emitted.val_types := by rw [afterShape]
  have eTypes : emitted.val_types = allocated.val_types := by rw [emittedEq]
  have afterTypes : after.val_types.val = readState.val_types.val ++ [.Term] := by
    rw [fTypes, eTypes]; exact allocatedTypes
  have fLits : after.new_lits = emitted.new_lits := by rw [afterShape]
  have eLits : emitted.new_lits = allocated.new_lits := by rw [emittedEq]
  have aLits : allocated.new_lits = readState.new_lits := by rw [allocatedShape]
  have afterLits : after.new_lits = readState.new_lits := fLits.trans (eLits.trans aLits)
  have fCur : after.cur = emitted.cur := by rw [afterShape]
  have eCur : emitted.cur = allocated.cur := by rw [emittedEq]
  have afterCur : after.cur = some site.current := fCur.trans (eCur.trans allocatedCur)
  have fLay : after.lay = emitted.lay := by rw [afterShape]
  have afterLay : after.lay = site.state.lay := fLay.trans emittedLay
  have fStack : after.hstack = emitted.hstack := by rw [afterShape]
  have eStack : emitted.hstack = allocated.hstack := by rw [emittedEq]
  have aStack : allocated.hstack = readState.hstack := by rw [allocatedShape]
  have afterStack : after.hstack = site.state.hstack := fStack.trans (eStack.trans (aStack.trans sameStack))
  have inside := (List.getElem?_eq_some_iff.mp rowAt).1
  have fBlocks : after.blocks = emitted.blocks := by rw [afterShape]
  have nextAt : after.blocks.val[site.current.val]? = some { readRow with instrs } := by
    rw [fBlocks, updated]
    simp [allocatedBlocks, inside]
  -- the successor emission bounds the read state's types and literals
  obtain ⟨next, width, emission⟩ := site.lifted.emitsIn_successor site.emission site.active stopAt within dispatch
  obtain ⟨keptTypes, keptLits⟩ := site.lifted.emitsIn_kept emission
  have readTypes : readState.val_types.val <+: after.val_types.val := by
    rw [afterTypes]; exact List.prefix_append _ _
  have typesPrefix : readState.val_types.val <+: site.fn.val_types.val := by
    rw [site.lifted.types]; exact readTypes.trans keptTypes
  have litsKept : readState.new_lits.val <+: site.lifted.emitted.new_lits.val := by
    rw [← afterLits]; exact keptLits
  obtain ⟨final, atFinal, _, finalPrefix⟩ := (site.lifted.emitsIn_retained emission).1 _ _ nextAt
  obtain rfl := Option.some.inj (site.originalAt.symm.trans atFinal)
  have later : readRow.instrs.val <+: site.original.instrs.val := by
    refine List.IsPrefix.trans ?_ finalPrefix
    show readRow.instrs.val <+: instrs.val
    rw [appendedRow]; exact List.prefix_append _ _
  -- the source reads every environment value
  obtain ⟨xs, values⟩ := LiftB0Tuple.exec_reads fetched moves
  let prefixEvents : Trace := []
  obtain ⟨ready, pre, done, operandsRead, -⟩ := LiftReadPrefix.read_prefix_list site projected unique
    rowsFit read (by rw [LiftB0Tuple.deref_val]; exact decoded) values
    (fun a member => inRange a (by rwa [LiftB0Tuple.deref_val] at member)) linked litsKept rowAt later typesPrefix
  -- the appended `MakeFun` row
  have rowEq : row = .MakeFun d callee vs := by
    unfold ssa.lift.make_fun_instr at rowRun
    exact (Result.ok_injective rowRun).symm
  subst rowEq
  have noEdge : ssa.verify.instr_edge (.MakeFun d callee vs) = ok none := rfl
  have feList : site.lifted.input.m.funs.val[(UScalar.cast .Usize entryIdx).val]? = some fe := by
    obtain ⟨inside, feVal⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ feAt
    rw [List.getElem?_eq_getElem inside, feVal]
  have vsLen : vs.val.length = items.val.length := by
    have := BeamcProofs.Sim.BeamToSsa.LiftF0Rows.read_list_length _ _ _ _ _ read vs rfl
    simpa only [LiftB0Tuple.deref_val] using this
  have lowered := funLinked fe callee d vs feList calleeRun vsLen
  have bodyAt := LiftB0Tuple.fetch_after_read site projected unique rowsFit stopAt within dispatch nextAt done.grows
    appendedRow noEdge lowered
  rw [← done.point] at bodyAt
  -- the successor placement
  have dVal : d.val = readState.val_types.val.length := by
    have fits : readState.val_types.val.length < 2 ^ 32 := site.lifted.values_fit typesPrefix
    exact (LiftReadPrefix.new_val_shape allocRun fits).2.2
  have liftSame : dst.liftSlot emitted = dst.liftSlot site.state := by
    cases dst <;> simp only [LiftFrame.Register.liftSlot, emittedLay]
  have writtenRead : after.regs.val = readState.regs.val.set (dst.liftSlot site.state) (some d) := by
    rw [written, emittedRegs, liftSame, sameRegs]
  have aliasFree : dst.unaliased site.state := by
    cases dst with
    | x i => simp only [LiftFrame.Register.unaliased, LiftB0Frame.Small] at dstSmall ⊢; omega
    | y i =>
      have := xNarrow i rfl
      simp only [LiftFrame.Register.unaliased, LiftB0Frame.Small] at dstSmall ⊢; omega
  have sourcePc : site.context.offsets[next.val]? = some (s.frame.point.pc + 1) := by
    rw [width, skipZero]; simpa using offset
  have targetPc : ready.advance.frame.point = { t.frame.point with pc := t.frame.point.pc +
      ({ readRow with instrs }.instrs.val.length - site.prefixRow.instrs.val.length) } := by
    have longer := done.grows.length_le
    have len : ({ readRow with instrs } : ssa.SsaBlock).instrs.val.length = readRow.instrs.val.length + 1 := by
      show instrs.val.length = _
      rw [appendedRow, List.length_append, List.length_singleton]
    rw [len]
    show ({ ready.frame.point with pc := ready.frame.point.pc + 1 } : Point) = _
    rw [done.point]
    simp only [Point.mk.injEq, true_and]
    omega
  have successor := LiftPrimDispatchSites.FramePlacement.prim_write_successor site done stopAt within dispatch
    width afterCur nextAt sourcePc targetPc dstRange aliasFree afterLay writtenRead afterStack (le_of_eq dVal.symm)
    (LiftB0Tuple.handlers_retarget site.handlers done.handlersTarget.1 done.handlersTarget.2)
    (value := .fn funRef xs)
  have process : { s.process with reds := 0 } = { ready.process with reds := 0 } := by
    rw [pre.process]; exact agree.process
  exact .fallibleValues fetched values rfl rfl pre bodyAt (.inl ⟨_, .reference _ _ _ _⟩) operandsRead rfl rfl process
    rfl successor

end BeamcProofs.Top.LiftB0Funs
