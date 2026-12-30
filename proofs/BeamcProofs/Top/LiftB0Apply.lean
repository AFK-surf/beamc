import Batteries.Tactic.OpenPrivate
import BeamcProofs.Sim.BeamToSsa.LiftDirectCallSites
import BeamcProofs.Top.LiftF0Import
import BeamcProofs.Top.LiftReadPrefix

/-! # The `apply` call site (G4-try, batch 3a)

An external call `m:f/n` whose import the lifter cannot link (`Callee::Apply`: no closed-world
export, the per-module build of `erl_signal_handler`'s cross-module calls) is lowered to an `apply`:
the lifter materializes `m` and `f` (`const_atom_g`, two `ConstAtom` rows, linked as `move`s of the
atoms) and calls through `CallApply` (non-tail `call_ext`, 7) or closes the row with `TailCallApply`
(`call_ext_only` 78 / `call_ext_last` 8). This file proves, independent of where the external call
goes (the named row `APPLY-CALLEE-AGREE`, `LiftMixed.ApplyCallee`):

* `apply_call_run`: the dispatch inversion of a non-tail `call_ext` to an `apply`;
* `ApplyCallRun.effects`: the three appended rows, X cleared but x0 := d, Y and handlers kept.
-/

set_option maxHeartbeats 800000

namespace BeamcProofs.Top.LiftB0Apply

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt Spec FullMachine
open BeamcProofs.Opt.Extracted
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftMixed
open BeamcProofs.Sim.BeamToSsa.LiftReachableFrames
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok)

variable {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable}

variable {World : Type}

open private exception_edge_fields new_value_id from BeamcProofs.Sim.BeamToSsa.LiftDirectCallSites
open private tailTerm from BeamcProofs.Sim.BeamToSsa.LiftCall

/-- `const_atom_g` allocates a fresh value and appends its `ConstAtom` row. -/
theorem const_atom_shape {s out : FnLift} {g : U32} {v : ssa.ValId}
    (run : FnLift.const_atom_g s g = ok (v, out)) :
    ∃ s1, FnLift.new_val s .Term = ok (v, s1) ∧ FnLift.emit s1 (.ConstAtom v g) = ok out := by
  unfold FnLift.const_atom_g FnLift.emit_constant at run
  obtain ⟨⟨d, s1⟩, fresh, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨si, built, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨s2, emitted, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  have : si = .ConstAtom d g := by
    simpa [ssa.lift.constant_instr] using (Result.ok_injective built).symm
  subst this
  exact ⟨s1, fresh, emitted⟩

/-- `call_target` of an `apply` materializes the module and the function atoms. -/
theorem call_target_apply_shape {s out : FnLift} {m f : U32} {target : ssa.lift.CallTarget}
    (run : FnLift.call_target s (.Apply m f) = ok (target, out)) :
    ∃ mv fv s1 s2 s3, target = .Apply mv fv ∧
      FnLift.new_val s .Term = ok (mv, s1) ∧ FnLift.emit s1 (.ConstAtom mv m) = ok s2 ∧
      FnLift.new_val s2 .Term = ok (fv, s3) ∧ FnLift.emit s3 (.ConstAtom fv f) = ok out := by
  simp only [FnLift.call_target] at run
  obtain ⟨⟨mv, s2⟩, first, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨fv, out'⟩, second, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  obtain ⟨s1, fresh1, emit1⟩ := const_atom_shape first
  obtain ⟨s3, fresh2, emit2⟩ := const_atom_shape second
  exact ⟨mv, fv, s1, s2, s3, rfl, fresh1, emit1, fresh2, emit2⟩

/-- What one successful production `call_ext` (7) dispatch to an `apply` emitted. -/
structure ApplyCallRun (state after : FnLift) (input : LiftInput) (arity : U64) (m f : U32) where
  args : alloc.vec.Vec ssa.ValId
  handler : Option ssa.BlockId
  dst : ssa.ValId
  mv : ssa.ValId
  fv : ssa.ValId
  exceptional : FnLift
  allocated : FnLift
  s1 : FnLift
  s2 : FnLift
  s3 : FnLift
  targeted : FnLift
  emitted : FnLift
  clobbered : FnLift
  collected : ssa.lift.collect_call_args (alloc.vec.Vec.deref state.regs) (UScalar.cast .U32 arity) = ok (.Ok args)
  edge : ∃ index, FnLift.exc_edge state input index = ok (.Ok handler, exceptional)
  fresh : FnLift.new_val exceptional .Term = ok (dst, allocated)
  freshMod : FnLift.new_val allocated .Term = ok (mv, s1)
  emitMod : FnLift.emit s1 (.ConstAtom mv m) = ok s2
  freshFun : FnLift.new_val s2 .Term = ok (fv, s3)
  emitFun : FnLift.emit s3 (.ConstAtom fv f) = ok targeted
  emit : FnLift.emit targeted (.CallApply dst mv fv args handler) = ok emitted
  clobber : FnLift.clobber_x emitted = ok clobbered
  width : 0 < clobbered.regs.val.length
  finish : after = { clobbered with regs := clobbered.regs.set 0#usize (some dst) }

/-- **Invert the dispatcher for `call_ext` (7)** to an import the lifter resolves to `apply`. -/
theorem apply_call_run {state after : FnLift} {input : LiftInput} {index block skip : Usize}
    {ins : beam.BeamInstr} {arity i : U64} {m f : U32}
    (found : input.m.code.val[index.val]? = some ins) (opcode : ins.opcode = 7#u16)
    (shape : ins.args.val = [.Unsigned arity, .Unsigned i])
    (imported : FnLift.import state input (.Unsigned i) = ok (.Apply m f))
    (run : FnLift.lift_instr state input index block = ok (.Ok skip, after)) :
    skip = 0#usize ∧ Nonempty (ApplyCallRun state after input arity m f) := by
  have count : Slice.index_usize (alloc.vec.Vec.deref ins.args) 0#usize = ok (.Unsigned arity) := by
    simp [Slice.index_usize, shape]
  have target : Slice.index_usize (alloc.vec.Vec.deref ins.args) 1#usize = ok (.Unsigned i) := by
    simp [Slice.index_usize, shape]
  have dispatched : FnLift.lift_instr state input index block = (do
      let (r, next) ← FnLift.lift_named_call state input (alloc.vec.Vec.deref ins.args) 7#u16 index
      let flow ← core.result.Result.Insts.CoreOpsTry.branch r
      match flow with
      | .Continue _ => ok (core.result.Result.Ok 0#usize, next)
      | .Break residual =>
        let err ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          Usize (core.convert.FromSame beamc_core.CompileError) residual
        ok (err, next)) := by
    rw [FnLift.lift_instr, LiftRegisters.indexed_of_getElem? input.m.code index ins found, bind_ok, opcode]
    rfl
  rw [dispatched] at run
  obtain ⟨⟨outcome, next⟩, call, run⟩ := (bind_eq_ok _ _ _).mp run
  cases outcome with
  | Err _ =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok value =>
    simp [core.result.Result.Insts.CoreOpsTry.branch] at run
    obtain ⟨rfl, rfl⟩ := run
    refine ⟨rfl, ?_⟩
    unfold FnLift.lift_named_call at call
    change Std.bind (Slice.index_usize (alloc.vec.Vec.deref ins.args) 0#usize) _ = _ at call
    rw [count, bind_ok] at call
    simp only [BeamcCore.Lift.ssa.lift.uval, lift, bind_ok] at call
    obtain ⟨reads, arguments, call⟩ := (bind_eq_ok _ _ _).mp call
    cases reads with
    | Err _ =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at call
    | Ok args =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at call
      obtain ⟨⟨protection, exceptional⟩, edge, call⟩ := (bind_eq_ok _ _ _).mp call
      cases protection with
      | Err _ => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at call
      | Ok handler =>
        change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue handler)) _ = _ at call
        rw [bind_ok] at call
        obtain ⟨⟨dst, allocated⟩, fresh, call⟩ := (bind_eq_ok _ _ _).mp call
        have importedHere : FnLift.import allocated input (.Unsigned i) = ok (.Apply m f) := by
          simpa only [FnLift.import] using imported
        simp only [bind_ok, target] at call
        obtain ⟨c, importRun, call⟩ := (bind_eq_ok _ _ _).mp call
        rw [importedHere] at importRun
        obtain rfl := Result.ok_injective importRun
        obtain ⟨⟨tgt, targeted⟩, targetRun, call⟩ := (bind_eq_ok _ _ _).mp call
        obtain ⟨mv, fv, s1, s2, s3, rfl, freshMod, emitMod, freshFun, emitFun⟩ :=
          call_target_apply_shape targetRun
        obtain ⟨instruction, built, call⟩ := (bind_eq_ok _ _ _).mp call
        have : instruction = .CallApply dst mv fv args handler := by
          simpa [ssa.lift.call_instr] using (Result.ok_injective built).symm
        subst this
        obtain ⟨emitted, emit, call⟩ := (bind_eq_ok _ _ _).mp call
        obtain ⟨clobbered, clobber, call⟩ := (bind_eq_ok _ _ _).mp call
        obtain ⟨⟨_, put⟩, stored, call⟩ := (bind_eq_ok _ _ _).mp call
        obtain ⟨width, _, rfl⟩ := BeamcProofs.Opt.Escape.vidx_mut_ok _ _ _ _ stored
        exact ⟨⟨args, handler, dst, mv, fv, exceptional, allocated, s1, s2, s3, targeted, emitted,
          clobbered, collected_args arguments, ⟨index, edge⟩, fresh, freshMod, emitMod, freshFun,
          emitFun, emit, clobber, width, ((Prod.mk.inj (Result.ok_injective call)).2).symm⟩⟩

/-- `new_val` keeps everything but the value types, and the new value is the next number. -/
theorem fresh_value {before after : FnLift} {id : ssa.ValId}
    (fresh : FnLift.new_val before .Term = ok (id, after)) (fits : before.val_types.val.length < 2 ^ 32) :
    after = { before with val_types := after.val_types } ∧
      after.val_types.val.length = before.val_types.val.length + 1 ∧
      id.val = before.val_types.val.length :=
  ⟨LiftRegisters.value_allocation_shape fresh, (new_value_id fresh).1, (new_value_id fresh).2 fits⟩

/-- **An `apply` dispatch appends exactly its three rows** (`ConstAtom mv m`, `ConstAtom fv f`,
`CallApply dst mv fv args handler`) to the current row. It keeps the Y bindings, clears the X bank
and names X0 with the fresh result `dst`; `dst < mv < fv` are the next three value numbers. -/
theorem ApplyCallRun.effects {state after : FnLift} {input : LiftInput} {arity : U64} {m f : U32}
    (run : ApplyCallRun state after input arity m f)
    (fits : state.blocks.val.length < 2 ^ 32) (valuesFit : state.val_types.val.length + 3 < 2 ^ 32)
    {current : U32} {row : ssa.SsaBlock} (active : state.cur = some current)
    (atRow : state.blocks.val[current.val]? = some row) :
    after.cur = some current ∧ after.hstack = state.hstack ∧ after.lay = state.lay ∧
    after.regs.val.length = state.regs.val.length ∧
    (∃ next, after.blocks.val[current.val]? = some next ∧
      next.instrs.val = row.instrs.val ++
        [.ConstAtom run.mv m, .ConstAtom run.fv f, .CallApply run.dst run.mv run.fv run.args run.handler]) ∧
    (∀ i < state.lay.nx.val, ∀ id, after.regs.val[i]? = some (some id) → i = 0 ∧ id = run.dst) ∧
    (∀ i, 0 < i → state.lay.nx.val ≤ i → after.regs.val[i]? = state.regs.val[i]?) ∧
    state.val_types.val.length ≤ run.dst.val ∧ run.mv.val = run.dst.val + 1 ∧
    run.fv.val = run.dst.val + 2 ∧ (run.handler = none ↔ state.hstack.val = []) := by
  obtain ⟨_, edge⟩ := run.edge
  obtain ⟨same, lower, upper, rowsKept, protection⟩ := exception_edge_fields edge fits
  obtain ⟨allocated, aLen, dstNum⟩ := fresh_value run.fresh (by omega)
  obtain ⟨s1Shape, s1Len, mvNum⟩ := fresh_value run.freshMod (by omega)
  obtain ⟨f2, b2⟩ := LiftLiteral.emit_fields run.emitMod
  have s2Types : run.s2.val_types = run.s1.val_types := by rw [f2]
  obtain ⟨s3Shape, s3Len, fvNum⟩ := fresh_value run.freshFun (by rw [s2Types]; omega)
  obtain ⟨f4, b4⟩ := LiftLiteral.emit_fields run.emitFun
  obtain ⟨f5, b5⟩ := LiftLiteral.emit_fields run.emit
  -- every intermediate state keeps the current block, registers, layout and handler stack
  have K : ∀ {a b : FnLift}, b = { a with blocks := b.blocks } →
      b.cur = a.cur ∧ b.regs = a.regs ∧ b.lay = a.lay ∧ b.hstack = a.hstack := by
    intro a b h; rw [h]; exact ⟨rfl, rfl, rfl, rfl⟩
  have KV : ∀ {a b : FnLift}, b = { a with val_types := b.val_types } →
      b.cur = a.cur ∧ b.regs = a.regs ∧ b.lay = a.lay ∧ b.hstack = a.hstack ∧ b.blocks = a.blocks := by
    intro a b h; rw [h]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have KE : run.exceptional.cur = state.cur ∧ run.exceptional.regs = state.regs ∧
      run.exceptional.lay = state.lay ∧ run.exceptional.hstack = state.hstack := by
    rw [same]; exact ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨a0, a1, a2, a3, a4⟩ := KV allocated
  obtain ⟨s10, s11, s12, s13, s14⟩ := KV s1Shape
  obtain ⟨s20, s21, s22, s23⟩ := K f2
  obtain ⟨s30, s31, s32, s33, s34⟩ := KV s3Shape
  obtain ⟨s40, s41, s42, s43⟩ := K f4
  obtain ⟨s50, s51, s52, s53⟩ := K f5
  have c1 : run.s1.cur = some current := by rw [s10, a0, KE.1]; exact active
  have c2 : run.s2.cur = some current := by rw [s20]; exact c1
  have c3 : run.s3.cur = some current := by rw [s30]; exact c2
  have c4 : run.targeted.cur = some current := by rw [s40]; exact c3
  rw [c1] at b2; rw [c3] at b4; rw [c4] at b5
  obtain ⟨o2, i2, found2, upd2, app2⟩ := b2
  obtain ⟨o4, i4, found4, upd4, app4⟩ := b4
  obtain ⟨o5, i5, found5, upd5, app5⟩ := b5
  have rows1 : run.s1.blocks = run.exceptional.blocks := s14.trans a4
  rw [rows1] at found2 upd2
  obtain rfl := Option.some.inj ((rowsKept _ _ atRow).symm.trans found2)
  have inside := (List.getElem?_eq_some_iff.mp found2).1
  have rows3 : run.s3.blocks = run.s2.blocks := s34
  rw [rows3, upd2, List.getElem?_set_self inside] at found4
  obtain rfl := Option.some.inj found4
  have rows4 : run.targeted.blocks.val = (run.exceptional.blocks.val.set current.val
      { row with instrs := i4 }) := by
    rw [upd4, rows3, upd2, List.set_set]
  rw [rows4, List.getElem?_set_self inside] at found5
  obtain rfl := Option.some.inj found5
  obtain ⟨shape, width, high, low⟩ := LiftFrame.clobber_x_fields run.clobber
  have emittedRegs : run.emitted.regs = state.regs := by
    rw [s51, s41, s31, s21, s11, a1, KE.2.1]
  have emittedLay : run.emitted.lay = state.lay := by
    rw [s52, s42, s32, s22, s12, a2, KE.2.2.1]
  rw [emittedRegs] at width high
  rw [emittedLay] at high low
  have regs : after.regs.val = run.clobbered.regs.val.set 0 (some run.dst) :=
    (congrArg (fun next : FnLift => next.regs.val) run.finish).trans (alloc.vec.Vec.set_val_eq ..)
  refine ⟨?_, ?_, ?_, ?_, ⟨{ row with instrs := i5 }, ?_, ?_⟩, ?_, ?_, by omega, ?_, ?_, protection⟩
  · rw [run.finish, shape]; exact s50.trans c4
  · rw [run.finish, shape]; exact s53.trans (s43.trans (s33.trans (s23.trans (s13.trans (a3.trans KE.2.2.2)))))
  · rw [run.finish, shape]; exact emittedLay
  · rw [regs, List.length_set, width]
  · rw [run.finish, shape, upd5, rows4, List.set_set, List.getElem?_set_self inside]
  · rw [app5, app4, app2]; simp
  · intro i within id bound
    rw [regs] at bound
    by_cases first : i = 0
    · subst i
      rw [List.getElem?_set_self run.width] at bound
      exact ⟨rfl, (Option.some.inj (Option.some.inj bound)).symm⟩
    · rw [List.getElem?_set_ne (Ne.symm first), low i within] at bound
      cases Option.some.inj bound
  · intro i positive above
    rw [regs, List.getElem?_set_ne (by omega), high i above]
  · rw [mvNum, aLen, dstNum]
  · rw [fvNum, s2Types, s1Len, aLen, dstNum]

/-- The dispatch allocates its result and the two atoms: the value count grows by at least three. -/
theorem ApplyCallRun.values_grow {state after : FnLift} {input : LiftInput} {arity : U64} {m f : U32}
    (run : ApplyCallRun state after input arity m f) (fits : state.blocks.val.length < 2 ^ 32) :
    state.val_types.val.length + 3 ≤ after.val_types.val.length := by
  obtain ⟨_, edge⟩ := run.edge
  obtain ⟨_, lower, _⟩ := exception_edge_fields edge fits
  have c1 := (new_value_id run.fresh).1
  have c2 := (new_value_id run.freshMod).1
  have c3 := (new_value_id run.freshFun).1
  have e2 : run.s2.val_types = run.s1.val_types := by rw [(LiftLiteral.emit_fields run.emitMod).1]
  have e4 : run.targeted.val_types = run.s3.val_types := by rw [(LiftLiteral.emit_fields run.emitFun).1]
  have e5 : run.emitted.val_types = run.targeted.val_types := by rw [(LiftLiteral.emit_fields run.emit).1]
  have types : after.val_types = run.emitted.val_types := by
    have finished := congrArg FnLift.val_types run.finish
    have clobbered := congrArg FnLift.val_types (LiftFrame.clobber_x_fields run.clobber).1
    exact finished.trans clobbered
  rw [types, e5, e4]
  rw [e2] at c3
  omega

/-- After its edge, the dispatch only grows the lifter's state. -/
theorem ApplyCallRun.grows {state after : FnLift} {input : LiftInput} {arity : U64} {m f : U32}
    (run : ApplyCallRun state after input arity m f) : LiftEmissionGrowth.Grows run.exceptional after := by
  refine LiftEmissionGrowth.grows_of_keeps fun floor held => ?_
  have a := LiftEmissionGrowth.Worker.new_val _ _ held _ run.fresh
  have b := LiftEmissionGrowth.Worker.new_val _ _ a.2.1 _ run.freshMod
  have c := LiftEmissionGrowth.Worker.emit _ _ b.2.1 _ run.emitMod
  have d := LiftEmissionGrowth.Worker.new_val _ _ c.1 _ run.freshFun
  have e := LiftEmissionGrowth.Worker.emit _ _ d.2.1 _ run.emitFun
  have g := LiftEmissionGrowth.Worker.emit _ _ e.1 _ run.emit
  have x := LiftEmissionGrowth.Worker.clobber_x _ g.1 _ run.clobber
  have named : run.dst.val < max floor (LiftEmissionGrowth.count run.clobbered) :=
    lt_of_lt_of_le a.1 (max_le_max (le_refl _) (le_trans b.2.2.1 (le_trans c.2.1 (le_trans d.2.2.1
      (le_trans e.2.1 (le_trans g.2.1 x.2.1))))))
  refine Eq.mpr (congrArg (LiftEmissionGrowth.Keeps floor run.exceptional) run.finish) ?_
  refine LiftEmissionGrowth.keeps_regs x.1 (by simp) fun i id bound => ?_
  rw [alloc.vec.Vec.set_val_eq, List.getElem?_set] at bound
  split at bound
  · split at bound
    · obtain rfl := Option.some.inj (Option.some.inj bound)
      exact named
    · cases bound
  · exact x.1.names i id bound

/-! ## The placed `apply` call -/

theorem mapM_congr' {α β : Type} {f g : α → Option β} :
    ∀ (l : List α), (∀ a ∈ l, f a = g a) → l.mapM f = l.mapM g
  | [], _ => rfl
  | a :: l, h => by
    rw [List.mapM_cons, List.mapM_cons, h a (List.mem_cons_self ..),
      mapM_congr' l (fun b hb => h b (List.mem_cons_of_mem _ hb))]

/-- A live paired frame at a non-tail `call_ext` (7) of a lifted program whose import the lifter
lowers to `apply` (`Callee::Apply m f`), with no active handler. -/
structure ApplyCallCursor (source : LiftGuard.SourceProgram) (program : LiftSsaExt.Program)
    {core : ssa.SsaProgram} [ProgOf core] {s t : State World} (site : FramePlacement core s.frame t.frame) where
  external : Exports
  funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable
  projected : LiftSsaExt.program core external funIndex = some program
  uniqueFunctionIds : (core.functions.val.map (fun f => f.id.val)).Nodup
  fits : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val
  valuesFit : site.state.val_types.val.length + 4 < 2 ^ 32
  ins : beam.BeamInstr
  arity : U64
  importIndex : U64
  m : U32
  f : U32
  bytecode : site.lifted.input.m.code.val[site.bytecode.val]? = some ins
  opcode : ins.opcode = 7#u16
  shape : ins.args.val = [.Unsigned arity, .Unsigned importIndex]
  imported : FnLift.import site.state site.lifted.input (.Unsigned importIndex) = ok (.Apply m f)
  byte : arity.val ≤ 255
  sourceAt : source.fetch s.frame.point =
    some (.reference (.callExt m.val f.val ((List.range arity.val).map .reg) (.keep 0)))
  stop : Usize
  stopAt : site.state.bend.val[site.block.val]? = some stop
  within : site.bytecode < stop
  xBank : 0 < site.state.lay.nx.val ∧ arity.val ≤ site.state.lay.nx.val
  noHandler : s.frame.handlers = []
  uncaught : s.frame.caught = none

theorem constAtom_lowered {fn : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {link : CoreToFullSsa.Link} {v : ssa.ValId} {a : U32} :
    CoreToFullSsa.instr fn base entry (.ConstAtom v a) link =
      some (.prim ⟨.move, [.constant (.atom a.val)], [CoreToFullSsa.slot entry v], none⟩) := rfl

theorem callApply_lowered {fn : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {link : CoreToFullSsa.Link} {d mv fv : ssa.ValId} {args : alloc.vec.Vec ssa.ValId} :
    CoreToFullSsa.instr fn base entry (.CallApply d mv fv args none) link =
      some (.control (.callApply (CoreToFullSsa.operand entry mv) (CoreToFullSsa.operand entry fv)
        (args.val.map (CoreToFullSsa.operand entry)) (.keep (CoreToFullSsa.slot entry d)))) := rfl

/-- **The target side of a placed `apply` call**: the two atom moves run silently from `t` to
`ready`, where the `callApply` row reads the materialized atoms and the same argument values as the
source's X prefix. -/
theorem ApplyCallCursor.placed {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {program : LiftSsaExt.Program} {core : ssa.SsaProgram} [ProgOf core] {s t s' : State World}
    {trace : Trace} {site : FramePlacement core s.frame t.frame}
    (cursor : ApplyCallCursor source program site)
    (ran : LiftGuard.sourceStep runtime source s = .next trace s') :
    ∃ (ready : State World) (modOp funOp : FullSsa.Operand) (operands : List FullSsa.Operand)
      (dst : Nat) (values : List FullVal),
      LiftBranchTrace.Prefix runtime program t ready [] ∧
      program.fetch ready.frame.point =
        some (.reference (.control (.callApply modOp funOp operands (.keep dst)))) ∧
      ((List.range cursor.arity.val).map FullBeam.Src.reg).mapM (FullBeam.Src.read s.frame.regs) = some values ∧
      operands.mapM (FullSsa.Operand.read ready.frame.regs) = some values ∧
      modOp.read ready.frame.regs = some (.atom cursor.m.val) ∧
      funOp.read ready.frame.regs = some (.atom cursor.f.val) ∧
      ready.currentModule = t.currentModule := by
  have retained := site.lifted.emitsIn_retained site.emission
  have rowsFit : site.state.blocks.val.length < 2 ^ 32 := by
    have bound : ssa.verify.NONE.val < 2 ^ 32 := by scalar_tac
    have fits := cursor.fits
    by_contra large
    have last : site.lifted.emitted.blocks.val.length < site.state.blocks.val.length := by omega
    obtain ⟨_, beyond, _⟩ := retained.1 _ _ (List.getElem?_eq_getElem last)
    exact Nat.lt_irrefl _ (List.getElem?_eq_some_iff.mp beyond).1
  obtain ⟨skip, after, dispatch⟩ :=
    site.lifted.emitsIn_dispatch site.emission site.active cursor.stopAt cursor.within
  obtain ⟨rfl, ⟨run⟩⟩ := apply_call_run cursor.bytecode cursor.opcode cursor.shape cursor.imported dispatch
  obtain ⟨active, hstack, layout, width, ⟨nextRow, nextAt, nextBody⟩, xRegs, yRegs, newer, mvNum, fvNum,
    protection⟩ := run.effects rowsFit (by have := cursor.valuesFit; omega) site.active site.prefixAt
  obtain ⟨next, step, emission⟩ := site.lifted.emitsIn_successor site.emission site.active cursor.stopAt
    cursor.within dispatch
  have kept : nextRow.instrs.val <+: site.original.instrs.val := by
    obtain ⟨final, atFinal, _, body⟩ := (site.lifted.emitsIn_retained emission).1 _ _ nextAt
    obtain rfl := Option.some.inj (site.originalAt.symm.trans atFinal)
    exact body
  have at_k (k : Nat) (ins : ssa.SsaInstr)
      (hk : [ssa.SsaInstr.ConstAtom run.mv cursor.m, .ConstAtom run.fv cursor.f,
        .CallApply run.dst run.mv run.fv run.args run.handler][k]? = some ins) :
      site.original.instrs.val[site.prefixRow.instrs.val.length + k]? = some ins := by
    obtain ⟨rest, complete⟩ := kept
    rw [← complete, nextBody, List.append_assoc, List.getElem?_append_right (by omega),
      Nat.add_sub_cancel_left, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hk).1, hk]
  -- no active handler: the call row has no edge
  have activeHandlers := site.handlers.1
  rw [cursor.uncaught, cursor.noHandler] at activeHandlers
  have emptyStack : site.state.hstack.val = [] :=
    List.reverse_eq_nil_iff.mp (List.forall₂_nil_left_iff.mp activeHandlers)
  have noEdge : run.handler = none := protection.mpr emptyStack
  have located := LiftSsaExt.module_function_at_of_callee cursor.uniqueFunctionIds site.linked
  let entry := site.entry.params.val
  let mvSlot := CoreToFullSsa.slot entry run.mv
  let fvSlot := CoreToFullSsa.slot entry run.fv
  -- the three fetched rows
  obtain ⟨b0, l0, f0⟩ := site.fetch_data_instruction cursor.projected located cursor.fits
    (i := 0) (at_k 0 _ rfl) rfl
  obtain ⟨b1, l1, f1⟩ := site.fetch_data_instruction cursor.projected located cursor.fits
    (i := 1) (at_k 1 _ rfl) rfl
  obtain ⟨b2, l2, f2⟩ := site.fetch_data_instruction cursor.projected located cursor.fits
    (i := 2) (at_k 2 (.CallApply run.dst run.mv run.fv run.args none) (by rw [noEdge]; rfl)) rfl
  rw [LiftSsaExt.Program.lower_reference constAtom_lowered rfl] at l0
  rw [LiftSsaExt.Program.lower_reference constAtom_lowered rfl] at l1
  rw [LiftSsaExt.Program.lower_reference callApply_lowered rfl] at l2
  obtain rfl := Option.some.inj l0
  obtain rfl := Option.some.inj l1
  obtain rfl := Option.some.inj l2
  -- run the two moves
  let u1 := t.advance.withRegs (t.frame.regs.write mvSlot (.atom cursor.m.val))
  let u2 := u1.advance.withRegs (u1.frame.regs.write fvSlot (.atom cursor.f.val))
  have p1 : LiftBranchTrace.Prefix runtime program t u1 [] :=
    LiftBranchTrace.Prefix.primitive (values := [.atom cursor.m.val]) (results := [.atom cursor.m.val])
      (by simpa using f0) (.reference _ _ _ _) (by simp [FullSsa.Operand.read]) rfl
      (by simp [FullSsa.bindResults] <;> rfl)
  have p2 : LiftBranchTrace.Prefix runtime program u1 u2 [] :=
    LiftBranchTrace.Prefix.primitive (values := [.atom cursor.f.val]) (results := [.atom cursor.f.val])
      (by simpa [u1, State.advance, State.atPc, State.withRegs] using f1) (.reference _ _ _ _)
      (by simp [FullSsa.Operand.read]) rfl (by simp [FullSsa.bindResults] <;> rfl)
  have fresh : ∀ id : ssa.ValId, id.val < site.state.val_types.val.length →
      CoreToFullSsa.slot entry id ≠ mvSlot ∧ CoreToFullSsa.slot entry id ≠ fvSlot := by
    intro id small
    constructor
    · intro same
      have equal : id.val = run.mv.val := congrArg (fun x : ssa.ValId => x.val) (CoreToFullSsa.slot_injective _ same)
      omega
    · intro same
      have equal : id.val = run.fv.val := congrArg (fun x : ssa.ValId => x.val) (CoreToFullSsa.slot_injective _ same)
      omega
  have mvfv : mvSlot ≠ fvSlot := by
    intro same
    have equal : run.mv.val = run.fv.val :=
      congrArg (fun x : ssa.ValId => x.val) (CoreToFullSsa.slot_injective _ same)
    omega
  have u2regs : ∀ id : ssa.ValId, id.val < site.state.val_types.val.length →
      u2.frame.regs (CoreToFullSsa.slot entry id) = t.frame.regs (CoreToFullSsa.slot entry id) := by
    intro id small
    obtain ⟨n1, n2⟩ := fresh id small
    simp [u2, u1, State.advance, State.atPc, State.withRegs, RegFile.write, n1.symm, n2.symm]
  have reads := collected_reads run.collected site.registers cursor.byte cursor.xBank.2
  obtain ⟨values, sourceRead⟩ : ∃ values, ((List.range cursor.arity.val).map FullBeam.Src.reg).mapM
      (FullBeam.Src.read s.frame.regs) = some values := by
    rw [LiftGuard.source_fetch_reference runtime source s cursor.sourceAt] at ran
    cases read : ((List.range cursor.arity.val).map FullBeam.Src.reg).mapM (FullBeam.Src.read s.frame.regs) with
    | some values => exact ⟨values, rfl⟩
    | none => simp only [FullBeam.exec, read] at ran; cases ran
  have argsBelow : ∀ id ∈ run.args.val, id.val < site.state.val_types.val.length := by
    obtain ⟨_, bound⟩ := collected_bindings run.collected
    rw [BeamcProofs.Ssa.deref_val] at bound
    intro id mem
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem mem
    exact site.lifted.emitsIn_names site.emission _ _ (bound i _ (List.getElem?_eq_getElem hi))
  have readsReady : (run.args.val.map (CoreToFullSsa.operand entry)).mapM
      (FullSsa.Operand.read u2.frame.regs) =
      (run.args.val.map (CoreToFullSsa.operand entry)).mapM (FullSsa.Operand.read t.frame.regs) := by
    apply mapM_congr'
    intro o mem
    obtain ⟨id, idMem, rfl⟩ := List.mem_map.mp mem
    simp only [CoreToFullSsa.operand, FullSsa.Operand.read, u2regs id (argsBelow id idMem)]
  refine ⟨u2, CoreToFullSsa.operand entry run.mv, CoreToFullSsa.operand entry run.fv,
    run.args.val.map (CoreToFullSsa.operand entry), CoreToFullSsa.slot entry run.dst, values,
    p1.append p2, ?_, sourceRead, by rw [readsReady, reads, sourceRead], ?_, ?_, rfl⟩
  · simpa [u2, u1, State.advance, State.atPc, State.withRegs] using f2
  · have h1 : ¬ fvSlot = CoreToFullSsa.slot entry run.mv := fun h => mvfv h.symm
    have h2 : mvSlot = CoreToFullSsa.slot entry run.mv := rfl
    simp [u2, u1, CoreToFullSsa.operand, FullSsa.Operand.read, State.advance, State.atPc, State.withRegs,
      RegFile.write, h1, h2]
  · have h3 : fvSlot = CoreToFullSsa.slot entry run.fv := rfl
    simp [u2, u1, CoreToFullSsa.operand, FullSsa.Operand.read, State.advance, State.atPc, State.withRegs,
      RegFile.write, h3]

/-- **A placed non-tail `apply` call is a local step site** (`LocalStepSite.applyCall`), given the
paired states at the placement, where the call goes (`APPLY-CALLEE-AGREE`, `ApplyCallee`) and the
saved frames of the kept call (`continuation`) at the target's `apply` state. -/
theorem apply_call_site {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {program : LiftSsaExt.Program} {core : ssa.SsaProgram} [ProgOf core] {s t s' : State World}
    {trace : Trace} {site : FramePlacement core s.frame t.frame}
    (cursor : ApplyCallCursor source program site)
    (ran : LiftGuard.sourceStep runtime source s = .next trace s')
    (agreement : StatesAgree core program s t)
    (continuation : ∀ ready dst modOp funOp operands, LiftBranchTrace.Prefix runtime program t ready [] →
      program.fetch ready.frame.point =
        some (.reference (.control (.callApply modOp funOp operands (.keep dst)))) →
      ApplyContinuation core program s ready (.keep 0) (.keep dst))
    (callee : ∀ ready values, LiftBranchTrace.Prefix runtime program t ready [] →
      ready.currentModule = t.currentModule →
      ((List.range cursor.arity.val).map FullBeam.Src.reg).mapM (FullBeam.Src.read s.frame.regs) = some values →
      ApplyCallee runtime core source program s ready cursor.m.val cursor.f.val values) :
    LocalStepSite runtime source program s t site := by
  obtain ⟨ready, modOp, funOp, operands, dst, values, pre, targetAt, sourceRead, targetRead, mRead, fRead,
    module⟩ := cursor.placed ran
  exact .applyCall cursor.sourceAt pre targetAt sourceRead targetRead mRead fRead agreement
    (continuation ready dst modOp funOp operands pre targetAt) (callee ready values pre module sourceRead)

/-! ## The tail form (`call_ext_last` 8, `call_ext_only` 78) -/

/-- **Invert the external tail dispatcher** (`call_ext_last` 8, `call_ext_only` 78): it read the X
arguments, resolved the import and selected the call target. -/
theorem tail_ext_run {state after : FnLift} {input : LiftInput} {index block skip : Usize}
    {ins : beam.BeamInstr} {n i : U64}
    (found : input.m.code.val[index.val]? = some ins) (opcode : ins.opcode = 8#u16 ∨ ins.opcode = 78#u16)
    (a0 : ins.args.val[0]? = some (.Unsigned n)) (a1 : ins.args.val[1]? = some (.Unsigned i))
    (run : FnLift.lift_instr state input index block = ok (.Ok skip, after)) :
    ∃ ids callee out, FnLift.x_args state input (UScalar.cast .U32 n) index = ok (.Ok ids) ∧
      FnLift.import state input (.Unsigned i) = ok callee ∧ FnLift.call_target state callee = ok out := by
  have indexed : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice beam.BeamInstr)
      input.m.code index = ok ins := by
    simp [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize, found]
  have readArity : Slice.index_usize (alloc.vec.Vec.deref ins.args) 0#usize = ok (.Unsigned n) := by
    simp [Slice.index_usize, a0]
  have readImport : Slice.index_usize (alloc.vec.Vec.deref ins.args) 1#usize = ok (.Unsigned i) := by
    simp [Slice.index_usize, a1]
  have flag := LiftTailDispatch.no_handler (LiftTailDispatch.tail_dispatch_empty found (opcode.elim (.inr ∘ .inr ∘ .inl) (.inr ∘ .inr ∘ .inr ∘ .inl)) run)
  rcases opcode with h | h
  · have h' : ins.opcode = 8#u16 := h
    unfold FnLift.lift_instr at run
    rw [indexed, bind_ok, h'] at run
    change (do
      let (r, next) ← FnLift.lift_named_call state input (alloc.vec.Vec.deref ins.args) 8#u16 index
      let flow ← core.result.Result.Insts.CoreOpsTry.branch r
      match flow with
      | .Continue _ => ok (core.result.Result.Ok 0#usize, next)
      | .Break residual =>
        let err ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          Usize (core.convert.FromSame _) residual
        ok (err, next)) = _ at run
    obtain ⟨⟨r, next⟩, named, run⟩ := (bind_eq_ok _ _ _).mp run
    unfold FnLift.lift_named_call at named
    simp only [flag, ↓reduceIte, readArity, BeamcCore.Lift.ssa.lift.uval, bind_ok, lift] at named
    obtain ⟨result, xr, named⟩ := (bind_eq_ok _ _ _).mp named
    cases result with
    | Ok ids =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, readImport] at named
      obtain ⟨callee, imported, named⟩ := (bind_eq_ok _ _ _).mp named
      obtain ⟨out, selected, _⟩ := (bind_eq_ok _ _ _).mp named
      exact ⟨ids, callee, out, xr, imported, selected⟩
    | Err err =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at named
      obtain ⟨rfl, rfl⟩ := named
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  · have h' : ins.opcode = 78#u16 := h
    unfold FnLift.lift_instr at run
    rw [indexed, bind_ok, h'] at run
    change (do
      let (r, next) ← FnLift.lift_named_call state input (alloc.vec.Vec.deref ins.args) 78#u16 index
      let flow ← core.result.Result.Insts.CoreOpsTry.branch r
      match flow with
      | .Continue _ => ok (core.result.Result.Ok 0#usize, next)
      | .Break residual =>
        let err ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          Usize (core.convert.FromSame _) residual
        ok (err, next)) = _ at run
    obtain ⟨⟨r, next⟩, named, run⟩ := (bind_eq_ok _ _ _).mp run
    unfold FnLift.lift_named_call at named
    simp only [flag, ↓reduceIte, readArity, BeamcCore.Lift.ssa.lift.uval, bind_ok, lift] at named
    obtain ⟨result, xr, named⟩ := (bind_eq_ok _ _ _).mp named
    cases result with
    | Ok ids =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, readImport] at named
      obtain ⟨callee, imported, named⟩ := (bind_eq_ok _ _ _).mp named
      obtain ⟨out, selected, _⟩ := (bind_eq_ok _ _ _).mp named
      exact ⟨ids, callee, out, xr, imported, selected⟩
    | Err err =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at named
      obtain ⟨rfl, rfl⟩ := named
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run


/-- A live paired frame at a `call_ext_last` (8) or `call_ext_only` (78) whose import the lifter
lowers to `apply`. -/
structure ApplyTailCursor (source : LiftGuard.SourceProgram) (program : LiftSsaExt.Program)
    {core : ssa.SsaProgram} [ProgOf core] {s t : State World} (site : FramePlacement core s.frame t.frame) where
  external : Exports
  funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable
  projected : LiftSsaExt.program core external funIndex = some program
  uniqueFunctionIds : (core.functions.val.map (fun f => f.id.val)).Nodup
  fits : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val
  valuesFit : site.state.val_types.val.length + 1 < 2 ^ 32
  ins : beam.BeamInstr
  arity : U64
  importIndex : U64
  m : U32
  f : U32
  bytecode : site.lifted.input.m.code.val[site.bytecode.val]? = some ins
  opcode : ins.opcode = 8#u16 ∨ ins.opcode = 78#u16
  arityArg : ins.args.val[0]? = some (.Unsigned arity)
  importArg : ins.args.val[1]? = some (.Unsigned importIndex)
  imported : FnLift.import site.state site.lifted.input (.Unsigned importIndex) = ok (.Apply m f)
  byte : arity.val ≤ 255
  sourceAt : source.fetch s.frame.point =
    some (.reference (.callExt m.val f.val ((List.range arity.val).map .reg) .tail))
  stop : Usize
  stopAt : site.state.bend.val[site.block.val]? = some stop
  within : site.bytecode < stop
  xBank : arity.val ≤ site.state.lay.nx.val

theorem tailCallApply_lowered {fn : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {link : CoreToFullSsa.Link} {mv fv : ssa.ValId} {args : alloc.vec.Vec ssa.ValId} :
    LiftSsaExt.termBlock fn base entry (.TailCallApply mv fv args) link =
      some (.reference (.control (.callApply (CoreToFullSsa.operand entry mv)
        (CoreToFullSsa.operand entry fv) (args.val.map (CoreToFullSsa.operand entry)) .tail))) := rfl

/-- **The target side of a placed tail `apply`**: the two atom moves run silently from `t` to
`ready`, where the row's terminator `callApply … .tail` reads the atoms and the source's
argument values. -/
theorem ApplyTailCursor.placed {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {program : LiftSsaExt.Program} {core : ssa.SsaProgram} [ProgOf core] {s t : State World}
    {site : FramePlacement core s.frame t.frame} (cursor : ApplyTailCursor source program site)
    (ran : LiftGuard.sourceStep runtime source s ≠ .stuck) :
    ∃ (ready : State World) (modOp funOp : FullSsa.Operand) (operands : List FullSsa.Operand)
      (values : List FullVal),
      LiftBranchTrace.Prefix runtime program t ready [] ∧
      program.fetch ready.frame.point =
        some (.reference (.control (.callApply modOp funOp operands .tail))) ∧
      ((List.range cursor.arity.val).map FullBeam.Src.reg).mapM (FullBeam.Src.read s.frame.regs) = some values ∧
      operands.mapM (FullSsa.Operand.read ready.frame.regs) = some values ∧
      modOp.read ready.frame.regs = some (.atom cursor.m.val) ∧
      funOp.read ready.frame.regs = some (.atom cursor.f.val) ∧
      ready.currentModule = t.currentModule := by
  have retained := site.lifted.emitsIn_retained site.emission
  have bounded : site.lifted.emitted.blocks.val.length < 2 ^ 32 := by
    have := cursor.fits
    rw [BeamcProofs.Ssa.none_val] at this
    simp [U32.max, U32.numBits] at this
    omega
  obtain ⟨skip, after, dispatch⟩ :=
    site.lifted.emitsIn_dispatch site.emission site.active cursor.stopAt cursor.within
  obtain ⟨ids, callee, ⟨target, resolved⟩, readArgs, imported', selected⟩ :=
    tail_ext_run cursor.bytecode cursor.opcode cursor.arityArg cursor.importArg dispatch
  rw [cursor.imported] at imported'
  obtain rfl := Result.ok_injective imported'
  obtain ⟨mv, fv, s1, s2, s3, rfl, freshMod, emitMod, freshFun, emitFun⟩ := call_target_apply_shape selected
  -- the two emits append the atom rows to the placement's row
  obtain ⟨s1Shape, s1Len, mvNum⟩ := fresh_value freshMod (by have := cursor.valuesFit; omega)
  obtain ⟨f2, b2⟩ := LiftLiteral.emit_fields emitMod
  have s2Types : s2.val_types = s1.val_types := by rw [f2]
  obtain ⟨s3Shape, s3Len, fvNum⟩ := fresh_value freshFun (by rw [s2Types]; have := cursor.valuesFit; omega)
  obtain ⟨f4, b4⟩ := LiftLiteral.emit_fields emitFun
  have c1 : s1.cur = some site.current := by rw [s1Shape]; exact site.active
  have c2 : s2.cur = some site.current := by rw [f2]; exact c1
  have c3 : s3.cur = some site.current := by rw [s3Shape]; exact c2
  have c4 : resolved.cur = some site.current := by rw [f4]; exact c3
  rw [c1] at b2; rw [c3] at b4
  obtain ⟨o2, i2, found2, upd2, app2⟩ := b2
  obtain ⟨o4, i4, found4, upd4, app4⟩ := b4
  have rows1 : s1.blocks = site.state.blocks := by rw [s1Shape]
  rw [rows1] at found2 upd2
  obtain rfl := Option.some.inj (site.prefixAt.symm.trans found2)
  have inside := (List.getElem?_eq_some_iff.mp site.prefixAt).1
  have rows3 : s3.blocks = s2.blocks := by rw [s3Shape]
  rw [rows3, upd2, List.getElem?_set_self inside] at found4
  obtain rfl := Option.some.inj found4
  have rowAt : resolved.blocks.val[site.current.val]? = some { site.prefixRow with instrs := i4 } := by
    rw [upd4, rows3, upd2, List.set_set, List.getElem?_set_self inside]
  obtain ⟨after', ran', closed, closedAt, -⟩ := LiftCall.external_tail_dispatch site.state resolved
    site.lifted.input site.bytecode site.block cursor.bytecode cursor.opcode
    (LiftTailDispatch.tail_dispatch_empty cursor.bytecode
      (cursor.opcode.elim (.inr ∘ .inr ∘ .inl) (.inr ∘ .inr ∘ .inr ∘ .inl)) dispatch)
    cursor.arityArg cursor.importArg readArgs cursor.imported selected c4 rowAt
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective (dispatch.symm.trans ran'))
  -- the placement's original row is the closed row
  have final := LiftClosedRows.closed_row_final site.lifted site.emission site.active cursor.stopAt
    cursor.within dispatch (by rw [closed]; nofun) (List.getElem?_eq_some_iff.mp closedAt).1 bounded
  rw [closedAt, site.originalAt] at final
  have originalEq := Option.some.inj final
  have origInstrs : site.original.instrs.val = site.prefixRow.instrs.val ++
      [.ConstAtom mv cursor.m, .ConstAtom fv cursor.f] := by
    rw [originalEq]; simp only; rw [app4, app2]; simp
  have rowTerm := LiftF0Import.row_term_of_closed site cursor.fits cursor.stopAt cursor.within dispatch
    closed closedAt (fun _ => rfl)
  have at_k (k : Nat) (ins : ssa.SsaInstr)
      (hk : [ssa.SsaInstr.ConstAtom mv cursor.m, .ConstAtom fv cursor.f][k]? = some ins) :
      site.original.instrs.val[site.prefixRow.instrs.val.length + k]? = some ins := by
    rw [origInstrs, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]; exact hk
  have located := LiftSsaExt.module_function_at_of_callee cursor.uniqueFunctionIds site.linked
  let entry := site.entry.params.val
  let mvSlot := CoreToFullSsa.slot entry mv
  let fvSlot := CoreToFullSsa.slot entry fv
  obtain ⟨b0, l0, f0⟩ := site.fetch_data_instruction cursor.projected located cursor.fits
    (i := 0) (at_k 0 _ rfl) rfl
  obtain ⟨b1, l1, f1⟩ := site.fetch_data_instruction cursor.projected located cursor.fits
    (i := 1) (at_k 1 _ rfl) rfl
  rw [LiftSsaExt.Program.lower_reference constAtom_lowered rfl] at l0
  rw [LiftSsaExt.Program.lower_reference constAtom_lowered rfl] at l1
  obtain rfl := Option.some.inj l0
  obtain rfl := Option.some.inj l1
  -- the terminator, two rows past the placement
  obtain ⟨entryRow, tail, entryHead, termLowered, termFetched, _⟩ :=
    LiftSsaExt.linked_rows_at cursor.projected site.lifted.installed located site.dense.val site.row site.rowAt
  rw [site.entryAt] at entryHead
  obtain rfl := Option.some.inj entryHead
  rw [rowTerm] at termLowered
  simp only [tailTerm] at termLowered
  rw [tailCallApply_lowered] at termLowered
  obtain rfl := Option.some.inj termLowered
  have widths : site.row.instrs.val.length = site.offset + 2 := by
    have lower := site.widthLower
    rw [site.offsetEq, origInstrs] at *
    simp only [List.length_append, List.length_cons, List.length_nil] at lower ⊢
    omega
  let u1 := t.advance.withRegs (t.frame.regs.write mvSlot (.atom cursor.m.val))
  let u2 := u1.advance.withRegs (u1.frame.regs.write fvSlot (.atom cursor.f.val))
  have p1 : LiftBranchTrace.Prefix runtime program t u1 [] :=
    LiftBranchTrace.Prefix.primitive (values := [.atom cursor.m.val]) (results := [.atom cursor.m.val])
      (by simpa using f0) (.reference _ _ _ _) (by simp [FullSsa.Operand.read]) rfl
      (by simp [FullSsa.bindResults] <;> rfl)
  have p2 : LiftBranchTrace.Prefix runtime program u1 u2 [] :=
    LiftBranchTrace.Prefix.primitive (values := [.atom cursor.f.val]) (results := [.atom cursor.f.val])
      (by simpa [u1, State.advance, State.atPc, State.withRegs] using f1) (.reference _ _ _ _)
      (by simp [FullSsa.Operand.read]) rfl (by simp [FullSsa.bindResults] <;> rfl)
  have mvGe : site.state.val_types.val.length ≤ mv.val := by omega
  have fvEq : fv.val = mv.val + 1 := by rw [fvNum, s2Types, s1Len, mvNum]
  have fresh : ∀ id : ssa.ValId, id.val < site.state.val_types.val.length →
      CoreToFullSsa.slot entry id ≠ mvSlot ∧ CoreToFullSsa.slot entry id ≠ fvSlot := by
    intro id small
    constructor
    · intro same
      have equal : id.val = mv.val := congrArg (fun x : ssa.ValId => x.val) (CoreToFullSsa.slot_injective _ same)
      omega
    · intro same
      have equal : id.val = fv.val := congrArg (fun x : ssa.ValId => x.val) (CoreToFullSsa.slot_injective _ same)
      omega
  have mvfv : mvSlot ≠ fvSlot := by
    intro same
    have equal : mv.val = fv.val := congrArg (fun x : ssa.ValId => x.val) (CoreToFullSsa.slot_injective _ same)
    omega
  have u2regs : ∀ id : ssa.ValId, id.val < site.state.val_types.val.length →
      u2.frame.regs (CoreToFullSsa.slot entry id) = t.frame.regs (CoreToFullSsa.slot entry id) := by
    intro id small
    obtain ⟨n1, n2⟩ := fresh id small
    simp [u2, u1, State.advance, State.atPc, State.withRegs, RegFile.write, n1.symm, n2.symm]
  have collected := collected_args readArgs
  have reads := collected_reads collected site.registers cursor.byte cursor.xBank
  obtain ⟨values, sourceRead⟩ : ∃ values, ((List.range cursor.arity.val).map FullBeam.Src.reg).mapM
      (FullBeam.Src.read s.frame.regs) = some values := by
    rw [LiftGuard.source_fetch_reference runtime source s cursor.sourceAt] at ran
    cases read : ((List.range cursor.arity.val).map FullBeam.Src.reg).mapM (FullBeam.Src.read s.frame.regs) with
    | some values => exact ⟨values, rfl⟩
    | none => exact (ran (by simp only [FullBeam.exec, read])).elim
  have argsBelow : ∀ id ∈ ids.val, id.val < site.state.val_types.val.length := by
    obtain ⟨_, bound⟩ := collected_bindings collected
    rw [BeamcProofs.Ssa.deref_val] at bound
    intro id mem
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem mem
    exact site.lifted.emitsIn_names site.emission _ _ (bound i _ (List.getElem?_eq_getElem hi))
  have readsReady : (ids.val.map (CoreToFullSsa.operand entry)).mapM (FullSsa.Operand.read u2.frame.regs) =
      (ids.val.map (CoreToFullSsa.operand entry)).mapM (FullSsa.Operand.read t.frame.regs) := by
    apply mapM_congr'
    intro o mem
    obtain ⟨id, idMem, rfl⟩ := List.mem_map.mp mem
    simp only [CoreToFullSsa.operand, FullSsa.Operand.read, u2regs id (argsBelow id idMem)]
  refine ⟨u2, CoreToFullSsa.operand entry mv, CoreToFullSsa.operand entry fv,
    ids.val.map (CoreToFullSsa.operand entry), values, p1.append p2, ?_, sourceRead,
    by rw [readsReady, reads, sourceRead], ?_, ?_, rfl⟩
  · have point : u2.frame.point =
        ⟨site.fn.mod_atom.val, CoreToFullSsa.blockPc site.fn site.base site.dense.val +
          site.row.instrs.val.length⟩ := by
      simp only [u2, u1, State.advance, State.atPc, State.withRegs, site.targetPc, widths] <;>
        first | omega | (congr 1 <;> omega)
    rw [point]; exact termFetched
  · have h1 : ¬ fvSlot = CoreToFullSsa.slot entry mv := fun h => mvfv h.symm
    have h2 : mvSlot = CoreToFullSsa.slot entry mv := rfl
    simp [u2, u1, CoreToFullSsa.operand, FullSsa.Operand.read, State.advance, State.atPc, State.withRegs,
      RegFile.write, h1, h2]
  · have h3 : fvSlot = CoreToFullSsa.slot entry fv := rfl
    simp [u2, u1, CoreToFullSsa.operand, FullSsa.Operand.read, State.advance, State.atPc, State.withRegs,
      RegFile.write, h3]

/-- **A placed tail `apply` (`call_ext_last` / `call_ext_only` to `Callee::Apply`) is a local step site.** -/
theorem apply_tail_site {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {program : LiftSsaExt.Program} {core : ssa.SsaProgram} [ProgOf core] {s t s' : State World}
    {trace : Trace} {site : FramePlacement core s.frame t.frame}
    (cursor : ApplyTailCursor source program site)
    (ran : LiftGuard.sourceStep runtime source s = .next trace s')
    (agreement : StatesAgree core program s t)
    (callee : ∀ ready values, LiftBranchTrace.Prefix runtime program t ready [] →
      ready.currentModule = t.currentModule →
      ((List.range cursor.arity.val).map FullBeam.Src.reg).mapM (FullBeam.Src.read s.frame.regs) = some values →
      ApplyCallee runtime core source program s ready cursor.m.val cursor.f.val values) :
    LocalStepSite runtime source program s t site := by
  obtain ⟨ready, modOp, funOp, operands, values, pre, targetAt, sourceRead, targetRead, mRead, fRead, module⟩ :=
    cursor.placed (by rw [ran]; nofun)
  exact .applyCall cursor.sourceAt pre targetAt sourceRead targetRead mRead fRead agreement .tail
    (callee ready values pre module sourceRead)

end BeamcProofs.Top.LiftB0Apply
