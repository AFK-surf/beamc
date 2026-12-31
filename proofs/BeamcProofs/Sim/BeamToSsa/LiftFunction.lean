import BeamcCore.Lift.Funs
import BeamcProofs.Opt.Extracted.CoreToFullSsa
import BeamcProofs.Sim.BeamToSsa.LiftScan
import BeamcProofs.Ssa.VerifyCommon
import BeamcProofs.Opt.EscapeLoop

namespace BeamcProofs.Sim.BeamToSsa.LiftFunction

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok cast_usize spec_iff_ok vidx_ok)
open BeamcProofs.Opt.Extracted
open Spec FullMachine

private abbrev ProgramContext := BeamcCore.Lift.ssa.program.ProgCtx
open BeamcCore.Lift.ssa.lift (FnLift LiftInput lift_function)

def initialState (input : LiftInput) (info : ssa.program.FuncInfo)
    (labels : alloc.vec.Vec U32) : FnLift :=
  { new_lits := alloc.vec.Vec.new _, lit_base := UScalar.cast .U32 (Slice.len input.lits), fi := info,
    lay := ⟨0#u32, 0#u32, 0#u32⟩, bstart := alloc.vec.Vec.new _, bend := alloc.vec.Vec.new _,
    label_block := labels, effs := alloc.vec.Vec.new _, entry_state := alloc.vec.Vec.new _,
    live := alloc.vec.Vec.new _, blocks := alloc.vec.Vec.new _, val_types := alloc.vec.Vec.new _,
    ssa_of := alloc.vec.Vec.new _, param_regs := alloc.vec.Vec.new _, regs := alloc.vec.Vec.new _,
    cur := none, hstack := alloc.vec.Vec.new _ }

/-- The source of the initial emitter state in a successful production
function lift, from the first label table allocation through liveness. -/
def Prepared (input : LiftInput) (info : ssa.program.FuncInfo) (ready : FnLift) : Prop :=
  ∃ (labels : alloc.vec.Vec U32) (split layout effects pruned handlers : FnLift),
    alloc.vec.Vec.resize core.clone.CloneU32 (alloc.vec.Vec.new U32)
      (UScalar.cast .Usize input.m.label_count) BeamcCore.Lift.ssa.program.NONE = ok labels ∧
    FnLift.split_blocks (initialState input info labels) input = ok (.Ok (), split) ∧
    FnLift.compute_layout split input = ok layout ∧
    FnLift.compute_effects layout input = ok (.Ok (), effects) ∧
    FnLift.prune_guard_failures effects input = ok (.Ok (), pruned) ∧
    FnLift.handler_analysis pruned input = ok (.Ok (), handlers) ∧
    FnLift.liveness handlers = ok ready

/-- `ids_fit_u32` holds when the value and literal counts are below `2^32` and the block count
is below `2^32 - 1` (block ids stay below the sentinel `NONE = u32::MAX`). -/
theorem ids_fit_of_lengths {pool : Usize} {l : FnLift}
    (values : l.val_types.val.length < 2 ^ 32) (blocks : l.blocks.val.length < 2 ^ 32 - 1)
    (literals : pool.val + l.new_lits.val.length < 2 ^ 32) :
    BeamcCore.Lift.ssa.lift.ids_fit_u32 pool l = ok true := by
  have maxVal : (UScalar.cast .Usize core.num.U32.MAX).val = 2 ^ 32 - 1 := by
    rw [UScalar.cast_val_eq]
    have m : core.num.U32.MAX.val = 2 ^ 32 - 1 := by
      (simp [core.num.U32.MAX]) <;> first | rfl | decide | simp [U32.rMax, U32.numBits]
    rw [m]
    cases System.Platform.numBits_eq <;> simp [UScalarTy.numBits, *]
  have lv := alloc.vec.Vec.len_val l.val_types
  have lb := alloc.vec.Vec.len_val l.blocks
  have ln := alloc.vec.Vec.len_val l.new_lits
  unfold BeamcCore.Lift.ssa.lift.ids_fit_u32
  simp only [lift, bind_ok]
  have a : alloc.vec.Vec.len l.val_types ≤ UScalar.cast .Usize core.num.U32.MAX := by scalar_tac
  have b : alloc.vec.Vec.len l.blocks < UScalar.cast .Usize core.num.U32.MAX := by scalar_tac
  have c : pool ≤ UScalar.cast .Usize core.num.U32.MAX := by scalar_tac
  simp only [a, b, c, ↓reduceIte]
  obtain ⟨d, hd, dv⟩ := (spec_iff_ok _ _).mp
    (UScalar.sub_spec (x := UScalar.cast .Usize core.num.U32.MAX) (y := pool) (by scalar_tac))
  rw [hd, bind_ok]
  have e : alloc.vec.Vec.len l.new_lits ≤ d := by scalar_tac
  simp [e]

/-- The converse of `ids_fit_of_lengths`: a passing `ids_fit_u32` bounds the value and literal
counts below `2^32` and the block count below `2^32 - 1`. -/
theorem lengths_of_ids_fit {pool : Usize} {l : FnLift}
    (h : BeamcCore.Lift.ssa.lift.ids_fit_u32 pool l = ok true) :
    l.val_types.val.length < 2 ^ 32 ∧ l.blocks.val.length < 2 ^ 32 - 1 ∧
      pool.val + l.new_lits.val.length < 2 ^ 32 := by
  have maxVal : (UScalar.cast .Usize core.num.U32.MAX).val = 2 ^ 32 - 1 := by
    rw [UScalar.cast_val_eq]
    have m : core.num.U32.MAX.val = 2 ^ 32 - 1 := by
      (simp [core.num.U32.MAX]) <;> first | rfl | decide | simp [U32.rMax, U32.numBits]
    rw [m]
    cases System.Platform.numBits_eq <;> simp [UScalarTy.numBits, *]
  have lv := alloc.vec.Vec.len_val l.val_types
  have lb := alloc.vec.Vec.len_val l.blocks
  have ln := alloc.vec.Vec.len_val l.new_lits
  unfold BeamcCore.Lift.ssa.lift.ids_fit_u32 at h
  simp only [lift, bind_ok] at h
  by_cases a : alloc.vec.Vec.len l.val_types ≤ UScalar.cast .Usize core.num.U32.MAX
  · by_cases b : alloc.vec.Vec.len l.blocks < UScalar.cast .Usize core.num.U32.MAX
    · by_cases c : pool ≤ UScalar.cast .Usize core.num.U32.MAX
      · simp only [a, b, c, ↓reduceIte] at h
        obtain ⟨d, hd, dv⟩ := (spec_iff_ok _ _).mp
          (UScalar.sub_spec (x := UScalar.cast .Usize core.num.U32.MAX) (y := pool) (by scalar_tac))
        rw [hd, bind_ok] at h
        have e : alloc.vec.Vec.len l.new_lits ≤ d := of_decide_eq_true (Result.ok_injective h)
        refine ⟨by scalar_tac, by scalar_tac, by scalar_tac⟩
      · simp only [a, b, c, ↓reduceIte] at h
        cases Result.ok_injective h
    · simp only [a, b, ↓reduceIte] at h
      cases Result.ok_injective h
  · simp only [a, ↓reduceIte] at h
    cases Result.ok_injective h

/-- `instructions_fit_u32` accepts blocks with fewer than `u32::MAX` instructions. -/
theorem instructions_fit_of_small {blocks : Slice ssa.SsaBlock}
    (small : (blocks.val.map fun b => b.instrs.val.length).sum < 2 ^ 32 - 1) :
    BeamcCore.Lift.ssa.lift.instructions_fit_u32 blocks = ok true := by
  unfold BeamcCore.Lift.ssa.lift.instructions_fit_u32
  simp only [lift, bind_ok]
  generalize hmax : UScalar.cast .Usize core.num.U32.MAX = max
  have maxVal : max.val = 2 ^ 32 - 1 := by
    rw [← hmax, cast_usize]
    first | rfl | simp [core.num.U32.MAX] | decide
  let sumTo (k : Nat) : Nat := ((blocks.val.take k).map fun b => b.instrs.val.length).sum
  have sumLe : ∀ k, sumTo k ≤ (blocks.val.map fun b => b.instrs.val.length).sum := by
    intro k
    have split := congrArg List.sum (List.take_append_drop k (blocks.val.map fun b => b.instrs.val.length))
    rw [List.sum_append] at split
    simp only [sumTo, List.map_take]
    omega
  suffices run : ∀ k (b total : Std.Usize), blocks.val.length - b.val = k → b.val ≤ blocks.val.length →
      total.val = sumTo b.val →
      BeamcCore.Lift.ssa.lift.instructions_fit_u32_loop blocks max total b = ok (Slice.len blocks) by
    rw [run _ 0#usize 0#usize rfl (by simp) (by simp [sumTo])]
    simp
  intro k
  induction k with
  | zero =>
    intro b total gap le totalEq
    have atEnd : b = Slice.len blocks := UScalar.eq_of_val_eq (by simp [Slice.len]; omega)
    unfold BeamcCore.Lift.ssa.lift.instructions_fit_u32_loop
    rw [loop.eq_1]
    simp [BeamcCore.Lift.ssa.lift.instructions_fit_u32_loop.body, atEnd]
  | succ k ih =>
    intro b total gap le totalEq
    have inside : b.val < blocks.val.length := by omega
    have read : Slice.index_usize blocks b = ok blocks.val[b.val] := by
      simp [Slice.index_usize, List.getElem?_eq_getElem inside]
    have taken : sumTo (b.val + 1) = sumTo b.val + blocks.val[b.val].instrs.val.length := by
      simp [sumTo, List.take_add_one, List.getElem?_eq_getElem inside]
    have bound := sumLe (b.val + 1)
    obtain ⟨room, roomOk, roomVal⟩ :=
      (BeamcProofs.Ssa.spec_iff_ok _ _).1 (Usize.sub_spec (x := max) (y := total) (by scalar_tac))
    obtain ⟨total1, addOk, addVal⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).1
      (Usize.add_spec (x := total) (y := alloc.vec.Vec.len blocks.val[b.val].instrs) (by
        simp [alloc.vec.Vec.len]; scalar_tac))
    obtain ⟨b1, incOk, incVal⟩ :=
      (BeamcProofs.Ssa.spec_iff_ok _ _).1 (Usize.add_spec (x := b) (y := 1#usize) (by scalar_tac))
    have fitsRoom : alloc.vec.Vec.len blocks.val[b.val].instrs < room := by
      simp [alloc.vec.Vec.len]; scalar_tac
    unfold BeamcCore.Lift.ssa.lift.instructions_fit_u32_loop
    rw [loop.eq_1]
    have inRange : b < Slice.len blocks := by simp [Slice.len]; scalar_tac
    simp only [BeamcCore.Lift.ssa.lift.instructions_fit_u32_loop.body, inRange, ↓reduceIte, read, bind_ok,
      roomOk, fitsRoom, addOk, incOk]
    exact ih b1 total1 (by simp at incVal; omega) (by simp at incVal; omega)
      (by simp [alloc.vec.Vec.len] at addVal incVal; rw [incVal, taken, ← totalEq]; omega)

/-- Assemble the production function result from its checked phases.
Keeping the analysis and emission runs separate also lets a closed fixture
check each compiler cursor without reducing the complete driver again. -/
theorem lift_function_of_emission
    {prog : BeamcCore.Lift.beam.BeamProgram} {ctx : ProgramContext} {lits : Slice ssa.LitNode}
    {id : ssa.FuncId} {info : ssa.program.FuncInfo} {m : beam.BeamModule}
    {mc : ssa.program.ModCtx} {ready emitted : FnLift} {blocks : alloc.vec.Vec ssa.SsaBlock}
    {params : alloc.vec.Vec ssa.ValType}
    (readInfo : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _) ctx.funcs
      (UScalar.cast .Usize id) = ok info)
    (readModule : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _) prog.modules
      (UScalar.cast .Usize info.module) = ok m)
    (readContext : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _) ctx.mods
      (UScalar.cast .Usize info.module) = ok mc)
    (prepared : Prepared ⟨alloc.vec.Vec.deref ctx.atoms.names, ctx.extra, m, mc, lits⟩ info ready)
    (emission : FnLift.lift_all ready ⟨alloc.vec.Vec.deref ctx.atoms.names, ctx.extra, m, mc, lits⟩ =
      ok (.Ok (), emitted))
    (compacted : ssa.verify.compact_and_mark_loops_core emitted.blocks = ok (.Ok blocks))
    (parameters : alloc.vec.from_elem_global ssa.ValType.Insts.CoreCloneClone .Term
      (UScalar.cast .Usize info.arity) = ok params)
    (fits : BeamcCore.Lift.ssa.lift.ids_fit_u32 (Slice.len lits) emitted = ok true := by
      apply BeamcProofs.Sim.BeamToSsa.LiftFunction.ids_fit_of_lengths <;>
        exact Nat.le_of_ble_eq_true (by with_unfolding_all rfl))
    (instructions : BeamcCore.Lift.ssa.lift.instructions_fit_u32 (alloc.vec.Vec.deref blocks) = ok true := by
      apply BeamcProofs.Sim.BeamToSsa.LiftFunction.instructions_fit_of_small
      exact Nat.le_of_ble_eq_true (by with_unfolding_all rfl)) :
    lift_function prog ctx lits id = ok (.Ok
      (⟨id, mc.mod_atom, info.fun_atom, UScalar.cast .U16 info.arity, .Boxed, params,
        alloc.vec.Vec.from [.Term] (by scalar_tac), blocks, emitted.val_types⟩, emitted.new_lits)) := by
  obtain ⟨labels, split, layout, effects, pruned, handled, labelTable, splitRun, layoutRun,
    effectRun, pruneRun, handlerRun, liveness⟩ := prepared
  simp only [lift_function, lift, bind_ok, readInfo, readModule, readContext]
  rw [labelTable]
  simp only [bind_ok]
  change (do
    let (r, l) ← FnLift.split_blocks
      (initialState ⟨alloc.vec.Vec.deref ctx.atoms.names, ctx.extra, m, mc, lits⟩ info labels)
      ⟨alloc.vec.Vec.deref ctx.atoms.names, ctx.extra, m, mc, lits⟩
    _) = _
  simp [splitRun, layoutRun, effectRun, pruneRun, handlerRun, liveness, emission, parameters, fits,
    BeamcCore.Lift.ssa.verify.compact_and_mark_loops, compacted, core.result.Result.Insts.CoreOpsTry.branch,
    bind_ok, instructions]
  rfl

/-- Recover the successful emission state and the exact compactor input
from the real function entry point, along with the selected function rows. -/
private theorem lift_function_emission_fit {prog : BeamcCore.Lift.beam.BeamProgram} {ctx : ProgramContext} {lits : Slice ssa.LitNode}
    {id : ssa.FuncId} {f : ssa.SsaFunction} {newLits : alloc.vec.Vec ssa.LitNode}
    (run : lift_function prog ctx lits id = ok (.Ok (f, newLits))) :
    ∃ (info : ssa.program.FuncInfo) (m : beam.BeamModule) (mc : ssa.program.ModCtx),
      ctx.funcs.val[id.val]? = some info ∧
      prog.modules.val[info.module.val]? = some m ∧
      ctx.mods.val[info.module.val]? = some mc ∧
      f.id = id ∧ f.mod_atom = mc.mod_atom ∧ f.fun_atom = info.fun_atom ∧
      f.arity = UScalar.cast .U16 info.arity ∧ f.conv = .Boxed ∧
      f.param_types.val = List.replicate info.arity.val .Term ∧ f.ret_types.val = [.Term] ∧
      ∃ ready emitted : FnLift,
        Prepared { atoms := alloc.vec.Vec.deref ctx.atoms.names, extra := ctx.extra, m, mc, lits } info ready ∧
        FnLift.lift_all ready
          { atoms := alloc.vec.Vec.deref ctx.atoms.names, extra := ctx.extra, m, mc, lits } =
          ok (.Ok (), emitted) ∧
        ssa.verify.compact_and_mark_loops_core emitted.blocks = ok (.Ok f.blocks) ∧
        f.val_types = emitted.val_types ∧ newLits = emitted.new_lits ∧
        BeamcCore.Lift.ssa.lift.instructions_fit_u32 (alloc.vec.Vec.deref f.blocks) = ok true := by
  unfold lift_function at run
  simp only [lift, bind_ok] at run
  obtain ⟨info, readInfo, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨m, readModule, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨mc, readContext, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨labels, labelRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨splitResult, splitState⟩, splitRun, run⟩ := (bind_eq_ok _ _ _).mp run
  cases splitResult with
  | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok] at run
  | Ok splitOk =>
    cases splitOk
    simp [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
    obtain ⟨layoutState, layoutRun, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨effectsResult, effectsState⟩, effectRun, run⟩ := (bind_eq_ok _ _ _).mp run
    cases effectsResult with
    | Err _ =>
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok] at run
    | Ok effectsOk =>
      cases effectsOk
      simp [bind_ok] at run
      obtain ⟨⟨pruneResult, pruneState⟩, pruneRun, run⟩ := (bind_eq_ok _ _ _).mp run
      cases pruneResult with
      | Err _ =>
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok] at run
      | Ok pruneOk =>
        cases pruneOk
        simp [bind_ok] at run
        obtain ⟨⟨handlersResult, handlerState⟩, handlerRun, run⟩ := (bind_eq_ok _ _ _).mp run
        cases handlersResult with
        | Err _ =>
          simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok] at run
        | Ok handlersOk =>
          cases handlersOk
          simp [bind_ok] at run
          obtain ⟨liveState, liveRun, run⟩ := (bind_eq_ok _ _ _).mp run
          obtain ⟨⟨bodyResult, lowered⟩, emitted, run⟩ := (bind_eq_ok _ _ _).mp run
          cases bodyResult with
          | Err _ =>
            simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok] at run
          | Ok value =>
            cases value
            simp [bind_ok] at run
            obtain ⟨fit, _, run⟩ := (bind_eq_ok _ _ _).mp run
            cases fit
            · simp only [Bool.false_eq_true, ↓reduceIte] at run
              obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
              obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
              cases Result.ok_injective run
            simp only [↓reduceIte] at run
            obtain ⟨compacted, compactRun, run⟩ := (bind_eq_ok _ _ _).mp run
            cases compacted with
            | Err _ =>
              simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok] at run
            | Ok blocks =>
              simp [bind_ok] at run
              obtain ⟨counted, countRun, run⟩ := (bind_eq_ok _ _ _).mp run
              cases counted
              · simp only [Bool.false_eq_true, ↓reduceIte] at run
                obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
                obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
                cases Result.ok_injective run
              simp only [↓reduceIte] at run
              obtain ⟨params, madeParams, run⟩ := (bind_eq_ok _ _ _).mp run
              simp at run
              obtain ⟨rfl, rfl⟩ := run
              have shape := alloc.vec.from_elem_global_spec
                ssa.ValType.Insts.CoreCloneClone ssa.ValType.Term
                (UScalar.cast .Usize info.arity) (by rfl)
              obtain ⟨replica, replicated, values, _⟩ := (spec_iff_ok _ _).mp shape
              have same := Result.ok_injective (madeParams.symm.trans replicated)
              subst replica
              obtain ⟨infoBound, infoEq⟩ := vidx_ok _ _ _ readInfo
              obtain ⟨moduleBound, moduleEq⟩ := vidx_ok _ _ _ readModule
              obtain ⟨contextBound, contextEq⟩ := vidx_ok _ _ _ readContext
              refine ⟨info, m, mc, ?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl, ?_, rfl, ?_⟩
              · rw [← cast_usize id, List.getElem?_eq_getElem infoBound, ← infoEq]
              · rw [← cast_usize info.module, List.getElem?_eq_getElem moduleBound, ← moduleEq]
              · rw [← cast_usize info.module, List.getElem?_eq_getElem contextBound, ← contextEq]
              · simpa only [cast_usize] using values
              · refine ⟨liveState, lowered, ?_, emitted, ?_, rfl, rfl, countRun⟩
                · exact ⟨labels, splitState, layoutState, effectsState, pruneState, handlerState,
                    labelRun, splitRun, layoutRun, effectRun, pruneRun, handlerRun, liveRun⟩
                · unfold BeamcCore.Lift.ssa.verify.compact_and_mark_loops at compactRun
                  obtain ⟨coreResult, coreRun, reported⟩ := (bind_eq_ok _ _ _).mp compactRun
                  cases coreResult <;> simp [bind_eq_ok] at reported
                  simpa [reported] using coreRun

/-- Recover the successful emission state and the exact compactor input
from the real function entry point, along with the selected function rows. -/
theorem lift_function_emission {prog : BeamcCore.Lift.beam.BeamProgram} {ctx : ProgramContext} {lits : Slice ssa.LitNode}
    {id : ssa.FuncId} {f : ssa.SsaFunction} {newLits : alloc.vec.Vec ssa.LitNode}
    (run : lift_function prog ctx lits id = ok (.Ok (f, newLits))) :
    ∃ (info : ssa.program.FuncInfo) (m : beam.BeamModule) (mc : ssa.program.ModCtx),
      ctx.funcs.val[id.val]? = some info ∧
      prog.modules.val[info.module.val]? = some m ∧
      ctx.mods.val[info.module.val]? = some mc ∧
      f.id = id ∧ f.mod_atom = mc.mod_atom ∧ f.fun_atom = info.fun_atom ∧
      f.arity = UScalar.cast .U16 info.arity ∧ f.conv = .Boxed ∧
      f.param_types.val = List.replicate info.arity.val .Term ∧ f.ret_types.val = [.Term] ∧
      ∃ ready emitted : FnLift,
        Prepared { atoms := alloc.vec.Vec.deref ctx.atoms.names, extra := ctx.extra, m, mc, lits } info ready ∧
        FnLift.lift_all ready
          { atoms := alloc.vec.Vec.deref ctx.atoms.names, extra := ctx.extra, m, mc, lits } =
          ok (.Ok (), emitted) ∧
        ssa.verify.compact_and_mark_loops_core emitted.blocks = ok (.Ok f.blocks) ∧
        f.val_types = emitted.val_types ∧ newLits = emitted.new_lits := by
  obtain ⟨info, m, mc, a, b, c, d, e, g, h, i, j, k, ready, emitted, l, n, o, p, q, -⟩ :=
    lift_function_emission_fit run
  exact ⟨info, m, mc, a, b, c, d, e, g, h, i, j, k, ready, emitted, l, n, o, p, q⟩

/-- `instructions_fit_u32` accepts only blocks whose instruction count is below `u32::MAX`. -/
theorem instructions_fit_count {blocks : Slice ssa.SsaBlock}
    (fits : BeamcCore.Lift.ssa.lift.instructions_fit_u32 blocks = ok true) :
    (blocks.val.map fun b => b.instrs.val.length).sum < 2 ^ 32 := by
  unfold BeamcCore.Lift.ssa.lift.instructions_fit_u32 at fits
  obtain ⟨max, maxRun, fits⟩ := (bind_eq_ok _ _ _).mp fits
  have maxVal : max.val = 2 ^ 32 - 1 := by
    simp only [lift] at maxRun
    rw [← Result.ok_injective maxRun, cast_usize]
    first | rfl | simp [core.num.U32.MAX] | decide
  obtain ⟨stop, loopRun, fits⟩ := (bind_eq_ok _ _ _).mp fits
  have atEnd : stop.val = blocks.val.length := by
    have := Result.ok_injective fits
    simp only [decide_eq_true_eq] at this
    rw [this]; simp [Slice.len]
  let sumTo (k : Nat) : Nat := ((blocks.val.take k).map fun b => b.instrs.val.length).sum
  unfold BeamcCore.Lift.ssa.lift.instructions_fit_u32_loop at loopRun
  have post := BeamcProofs.Opt.Escape.loop_success _
    (fun (st : Std.Usize × Std.Usize) =>
      st.2.val ≤ blocks.val.length ∧ st.1.val = sumTo st.2.val ∧ st.1.val < max.val)
    (fun (y : Std.Usize) => y.val = blocks.val.length → sumTo blocks.val.length < max.val)
    ?_ ?_ _ _ ⟨by simp, by simp [sumTo], by rw [maxVal]; simp⟩ loopRun
  · have whole := post atEnd
    simp only [sumTo, List.take_length] at whole
    omega
  · rintro ⟨total, b⟩ ⟨total', b'⟩ ⟨bLe, totalEq, totalLt⟩ step
    simp only [BeamcCore.Lift.ssa.lift.instructions_fit_u32_loop.body] at step
    split at step
    · rename_i inRange
      obtain ⟨sb, readB, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨room, roomRun, step⟩ := (bind_eq_ok _ _ _).mp step
      split at step
      · rename_i fitsRoom
        obtain ⟨total1, addRun, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨b1, incRun, step⟩ := (bind_eq_ok _ _ _).mp step
        have same := Result.ok_injective step
        simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at same
        obtain ⟨rfl, rfl⟩ := same
        have inside : b.val < blocks.val.length := by simpa [Slice.len] using inRange
        have readEq : sb = blocks.val[b.val] := (BeamcProofs.Ssa.sidx_ok _ _ _ readB).2
        have roomVal : room.val = max.val - total.val := by
          have := Aeneas.Std.UScalar.sub_equiv max total; rw [roomRun] at this; simp at this; omega
        have lenLt : sb.instrs.val.length < room.val := by simpa [alloc.vec.Vec.len] using fitsRoom
        have addVal : total1.val = total.val + sb.instrs.val.length := by
          have := Aeneas.Std.UScalar.add_equiv total (alloc.vec.Vec.len sb.instrs); rw [addRun] at this
          simp [alloc.vec.Vec.len] at this; omega
        have incVal : b1.val = b.val + 1 := by
          have := Aeneas.Std.UScalar.add_equiv b 1#usize; rw [incRun] at this; simp at this; omega
        show b1.val ≤ blocks.val.length ∧ total1.val = sumTo b1.val ∧ total1.val < max.val
        refine ⟨by omega, ?_, by omega⟩
        rw [addVal, incVal, totalEq]
        simp only [sumTo, List.take_add_one, List.getElem?_eq_getElem inside, Option.toList_some,
          List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          readEq]
        omega
      · cases Result.ok_injective step
    · cases Result.ok_injective step
  · rintro ⟨total, b⟩ y ⟨bLe, totalEq, totalLt⟩ step atLen
    simp only [BeamcCore.Lift.ssa.lift.instructions_fit_u32_loop.body] at step
    split at step
    · rename_i inRange
      obtain ⟨sb, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨room, _, step⟩ := (bind_eq_ok _ _ _).mp step
      split at step
      · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
      · have same := Result.ok_injective step
        simp only [ControlFlow.done.injEq] at same
        subst same
        have : b.val < blocks.val.length := by simpa [Slice.len] using inRange
        omega
    · rename_i past
      have same := Result.ok_injective step
      simp only [ControlFlow.done.injEq] at same
      subst same
      rw [← atLen, ← totalEq]
      exact totalLt

/-- **The installed function's instruction count is below `u32::MAX`** (`instructions_fit_u32`,
checked fail-closed after compaction): the verifier's `u32` instruction numbering does not wrap. -/
theorem instructions_fit_of_lift_function {prog : BeamcCore.Lift.beam.BeamProgram} {ctx : ProgramContext}
    {lits : Slice ssa.LitNode} {id : ssa.FuncId} {f : ssa.SsaFunction} {newLits : alloc.vec.Vec ssa.LitNode}
    (run : lift_function prog ctx lits id = ok (.Ok (f, newLits))) :
    (f.blocks.val.map fun b => b.instrs.val.length).sum < 2 ^ 32 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, fits⟩ := lift_function_emission_fit run
  simpa [BeamcProofs.Ssa.deref_val] using instructions_fit_count fits

private theorem lift_function_fits {prog : BeamcCore.Lift.beam.BeamProgram} {ctx : ProgramContext} {lits : Slice ssa.LitNode}
    {id : ssa.FuncId} {f : ssa.SsaFunction} {newLits : alloc.vec.Vec ssa.LitNode}
    (run : lift_function prog ctx lits id = ok (.Ok (f, newLits))) :
    ∃ (info : ssa.program.FuncInfo) (m : beam.BeamModule) (mc : ssa.program.ModCtx),
      ctx.funcs.val[id.val]? = some info ∧
      prog.modules.val[info.module.val]? = some m ∧
      ctx.mods.val[info.module.val]? = some mc ∧
      ∃ ready emitted : FnLift,
        Prepared { atoms := alloc.vec.Vec.deref ctx.atoms.names, extra := ctx.extra, m, mc, lits } info ready ∧
        FnLift.lift_all ready
          { atoms := alloc.vec.Vec.deref ctx.atoms.names, extra := ctx.extra, m, mc, lits } =
          ok (.Ok (), emitted) ∧
        BeamcCore.Lift.ssa.lift.ids_fit_u32 (Slice.len lits) emitted = ok true := by
  unfold lift_function at run
  simp only [lift, bind_ok] at run
  obtain ⟨info, readInfo, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨m, readModule, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨mc, readContext, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨labels, labelRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨splitResult, splitState⟩, splitRun, run⟩ := (bind_eq_ok _ _ _).mp run
  cases splitResult with
  | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok] at run
  | Ok splitOk =>
    cases splitOk
    simp [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
    obtain ⟨layoutState, layoutRun, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨effectsResult, effectsState⟩, effectRun, run⟩ := (bind_eq_ok _ _ _).mp run
    cases effectsResult with
    | Err _ =>
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok] at run
    | Ok effectsOk =>
      cases effectsOk
      simp [bind_ok] at run
      obtain ⟨⟨pruneResult, pruneState⟩, pruneRun, run⟩ := (bind_eq_ok _ _ _).mp run
      cases pruneResult with
      | Err _ =>
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok] at run
      | Ok pruneOk =>
        cases pruneOk
        simp [bind_ok] at run
        obtain ⟨⟨handlersResult, handlerState⟩, handlerRun, run⟩ := (bind_eq_ok _ _ _).mp run
        cases handlersResult with
        | Err _ =>
          simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok] at run
        | Ok handlersOk =>
          cases handlersOk
          simp [bind_ok] at run
          obtain ⟨liveState, liveRun, run⟩ := (bind_eq_ok _ _ _).mp run
          obtain ⟨⟨bodyResult, lowered⟩, emitted, run⟩ := (bind_eq_ok _ _ _).mp run
          cases bodyResult with
          | Err _ =>
            simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok] at run
          | Ok value =>
            cases value
            simp [bind_ok] at run
            obtain ⟨fit, fitRun, run⟩ := (bind_eq_ok _ _ _).mp run
            cases fit
            · simp only [Bool.false_eq_true, ↓reduceIte] at run
              obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
              obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
              cases Result.ok_injective run
            obtain ⟨infoBound, infoEq⟩ := vidx_ok _ _ _ readInfo
            obtain ⟨moduleBound, moduleEq⟩ := vidx_ok _ _ _ readModule
            obtain ⟨contextBound, contextEq⟩ := vidx_ok _ _ _ readContext
            refine ⟨info, m, mc, ?_, ?_, ?_, liveState, lowered, ⟨labels, splitState, layoutState,
              effectsState, pruneState, handlerState, labelRun, splitRun, layoutRun, effectRun, pruneRun,
              handlerRun, liveRun⟩, emitted, fitRun⟩
            · rw [← cast_usize id, List.getElem?_eq_getElem infoBound, ← infoEq]
            · rw [← cast_usize info.module, List.getElem?_eq_getElem moduleBound, ← moduleEq]
            · rw [← cast_usize info.module, List.getElem?_eq_getElem contextBound, ← contextEq]

/-- `Prepared` determines the emitter state. -/
theorem prepared_unique {input : LiftInput} {info : ssa.program.FuncInfo} {one other : FnLift}
    (first : Prepared input info one) (second : Prepared input info other) : other = one := by
  obtain ⟨labels, split, layout, effects, pruned, handlers, l1, s1, y1, e1, p1, h1, v1⟩ := first
  obtain ⟨labels', split', layout', effects', pruned', handlers', l2, s2, y2, e2, p2, h2, v2⟩ := second
  cases Result.ok_injective (l2.symm.trans l1)
  cases (Prod.mk.inj (Result.ok_injective (s2.symm.trans s1))).2
  cases Result.ok_injective (y2.symm.trans y1)
  cases (Prod.mk.inj (Result.ok_injective (e2.symm.trans e1))).2
  cases (Prod.mk.inj (Result.ok_injective (p2.symm.trans p1))).2
  cases (Prod.mk.inj (Result.ok_injective (h2.symm.trans h1))).2
  exact Result.ok_injective (v2.symm.trans v1)

/-- **The counts a successful lift emits fit `u32`** (G4-try `valuesFit`): for the emitter state
`lift_function_emission` recovers, the value count is below `2^32`, the block count is below the
CFG sentinel `NONE = u32::MAX` (so no block id reads as `NONE`), and the literal pool plus the
function's new literals is below `2^32`. The lift checks this fail-closed (`ids_fit_u32`,
#1286); this is the forward inversion of `ids_fit_of_lengths`. -/
theorem lengths_fit_of_lift_function {prog : BeamcCore.Lift.beam.BeamProgram} {ctx : ProgramContext}
    {lits : Slice ssa.LitNode} {id : ssa.FuncId} {f : ssa.SsaFunction}
    {newLits : alloc.vec.Vec ssa.LitNode}
    (run : lift_function prog ctx lits id = ok (.Ok (f, newLits)))
    {info : ssa.program.FuncInfo} {m : beam.BeamModule} {mc : ssa.program.ModCtx} {ready emitted : FnLift}
    (readInfo : ctx.funcs.val[id.val]? = some info)
    (readModule : prog.modules.val[info.module.val]? = some m)
    (readContext : ctx.mods.val[info.module.val]? = some mc)
    (prepared : Prepared { atoms := alloc.vec.Vec.deref ctx.atoms.names, extra := ctx.extra, m, mc, lits }
      info ready)
    (emission : FnLift.lift_all ready
      { atoms := alloc.vec.Vec.deref ctx.atoms.names, extra := ctx.extra, m, mc, lits } =
      ok (.Ok (), emitted)) :
    emitted.val_types.val.length < 2 ^ 32 ∧ emitted.blocks.val.length < ssa.verify.NONE.val ∧
      lits.val.length + emitted.new_lits.val.length < 2 ^ 32 := by
  obtain ⟨info', m', mc', i', m'', c', ready', emitted', prepared', emission', fits⟩ := lift_function_fits run
  cases Option.some.inj (i'.symm.trans readInfo)
  cases Option.some.inj (m''.symm.trans readModule)
  cases Option.some.inj (c'.symm.trans readContext)
  cases prepared_unique prepared prepared'
  cases (Prod.mk.inj (Result.ok_injective (emission'.symm.trans emission))).2
  have none : ssa.verify.NONE.val = 2 ^ 32 - 1 := by simp [ssa.verify.NONE, U32.rMax]
  rw [none]
  simpa only [Slice.len_val, Slice.length] using lengths_of_ids_fit fits

/-- A successful production lift checked that the literal pool it ran against fits `u32`
(`ids_fit_u32`). -/
theorem pool_fits_of_lift_function {prog : BeamcCore.Lift.beam.BeamProgram} {ctx : ProgramContext}
    {lits : Slice ssa.LitNode} {id : ssa.FuncId} {f : ssa.SsaFunction}
    {newLits : alloc.vec.Vec ssa.LitNode}
    (run : lift_function prog ctx lits id = ok (.Ok (f, newLits))) :
    lits.val.length < 2 ^ 32 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, fits⟩ := lift_function_fits run
  have bound := (lengths_of_ids_fit fits).2.2
  simp only [Slice.len_val, Slice.length] at bound
  omega

/-- A successful production lift uses its selected function and module rows.
It builds the boxed calling convention and one term parameter per argument. -/
theorem lift_function_metadata {prog : BeamcCore.Lift.beam.BeamProgram} {ctx : ProgramContext}
    {lits : Slice ssa.LitNode} {id : ssa.FuncId} {f : ssa.SsaFunction}
    {newLits : alloc.vec.Vec ssa.LitNode}
    (run : lift_function prog ctx lits id = ok (.Ok (f, newLits))) :
    ∃ (info : ssa.program.FuncInfo) (m : beam.BeamModule) (mc : ssa.program.ModCtx),
      ctx.funcs.val[id.val]? = some info ∧
      prog.modules.val[info.module.val]? = some m ∧
      ctx.mods.val[info.module.val]? = some mc ∧
      f.id = id ∧ f.mod_atom = mc.mod_atom ∧ f.fun_atom = info.fun_atom ∧
      f.arity = UScalar.cast .U16 info.arity ∧ f.conv = .Boxed ∧
      f.param_types.val = List.replicate info.arity.val .Term ∧
      ∃ emitted, ssa.verify.compact_and_mark_loops_core emitted = ok (.Ok f.blocks) := by
  obtain ⟨info, m, mc, infoAt, moduleAt, contextAt, sameId, moduleAtom, functionAtom,
    arity, convention, params, _, _, emitted, _, _, compacted, _, _⟩ := lift_function_emission run
  exact ⟨info, m, mc, infoAt, moduleAt, contextAt, sameId, moduleAtom, functionAtom,
    arity, convention, params, emitted.blocks, compacted⟩

/-- If a lifted function is installed at its production table index, the
program projection resolves that same function and uses its module identity. -/
theorem projected_lifted_function {prog : BeamcCore.Lift.beam.BeamProgram} {ctx : ProgramContext} {lits : Slice ssa.LitNode}
    {id : ssa.FuncId} {f : ssa.SsaFunction} {newLits : alloc.vec.Vec ssa.LitNode}
    {p : ssa.SsaProgram} {external : Exports} {code : FullSsa.Program}
    (run : lift_function prog ctx lits id = ok (.Ok (f, newLits)))
    (row : p.functions.val[id.val]? = some f)
    (projected : CoreToFullSsa.program (funIndex := none) p external = some code) :
    (∃ pc, (CoreToFullSsa.programLink (funIndex := none) p).callee id = some (f, pc)) ∧
      code.atomTable = p.atom_table.val ∧ code.funs = (CoreToFullSsa.programLink (funIndex := none) p).funs := by
  obtain ⟨_, _, _, _, _, _, idEq, _⟩ := lift_function_metadata run
  exact ⟨CoreToFullSsa.programLink_callee_of_function row idEq,
    CoreToFullSsa.program_tables projected⟩

/-- Compose production decoding, scanning, function lifting and the program
projection across the prepared function-table interface. The table hypotheses
state which decoded module, scanned row and lifted function occupy the indices
used by the separately prepared closed-world context. -/
theorem decoded_function_projected {bytes : Slice U8} {m : beam.BeamModule}
    {rows : alloc.vec.Vec (Usize × Usize)} {prog : BeamcCore.Lift.beam.BeamProgram} {ctx : ProgramContext}
    {info : ssa.program.FuncInfo} {id : ssa.FuncId} {lits : Slice ssa.LitNode}
    {f : ssa.SsaFunction} {newLits : alloc.vec.Vec ssa.LitNode}
    {p : ssa.SsaProgram} {external : Exports} {code : FullSsa.Program}
    (decoded : beam.decode_module bytes = ok (.Ok m))
    (scanned : BeamcCore.Lift.ssa.program.scan_functions m = ok (.Ok rows))
    (infoRow : ctx.funcs.val[id.val]? = some info)
    (moduleRow : prog.modules.val[info.module.val]? = some m)
    (scannedRow : (info.start, info.info_idx) ∈ rows.val)
    (lifted : lift_function prog ctx lits id = ok (.Ok (f, newLits)))
    (programRow : p.functions.val[id.val]? = some f)
    (projected : CoreToFullSsa.program (funIndex := none) p external = some code) :
    LiftScan.decodeAndScan bytes = ok (.Ok rows) ∧
      LiftScan.opcodeAt m.code info.start.val = some beam.opcodes.OP_LABEL ∧
      LiftScan.opcodeAt m.code info.info_idx.val = some beam.opcodes.OP_FUNC_INFO ∧
      f.fun_atom = info.fun_atom ∧ f.arity = UScalar.cast .U16 info.arity ∧
      (∃ pc, (CoreToFullSsa.programLink (funIndex := none) p).callee id = some (f, pc)) := by
  obtain ⟨actual, source, _, actualRow, moduleUsed, _, _, _, fnAtom, arity, _⟩ :=
    lift_function_metadata lifted
  have sameInfo := Option.some.inj (actualRow.symm.trans infoRow)
  subst actual
  have sameModule := Option.some.inj (moduleUsed.symm.trans moduleRow)
  subst source
  refine ⟨?_, ((LiftScan.scan_functions_sound scanned).2 _ scannedRow).2,
    LiftScan.scanned_function_marker scanned scannedRow, fnAtom, arity,
    (projected_lifted_function lifted programRow projected).1⟩
  simp [LiftScan.decodeAndScan, decoded, scanned, bind_ok]

end BeamcProofs.Sim.BeamToSsa.LiftFunction
