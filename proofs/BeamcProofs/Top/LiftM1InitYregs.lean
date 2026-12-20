import BeamcProofs.Top.LiftM1Frames
import BeamcProofs.Top.LiftPrimDispatchSites
import BeamcProofs.Sim.BeamToSsa.LiftFrameAdvance
import BeamcProofs.Sim.BeamToSsa.LiftEmissionKept

/-! # M1 widening, frames package, lift side (F-A): `init_yregs` (172)

`lift_init_yregs` walks the listed Y registers; for each it allocates a fresh term value, appends
one `ConstNil` row binding it and binds the register to it. The linker lowers each row to a
`move` of the constant `[]`, so the target runs one silent step per register; the source fills all
the registers with `[]` in one step (`nilFill`). The pair is `LocalStepSite.nilFill`, to the next
placement on the next row position (`FramePlacement.advance`).

Each register keeps the agreement by `LiftPrimDispatchSites.registers_write_fresh` (the id is
allocated after every live binding, `LinkedLift.emitsIn_names`); the ids fit the lifter's `u32`
names by `LinkedLift.fits` and `LinkedLift.emitsIn_kept`. -/

namespace BeamcProofs.Top.LiftM1InitYregs

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt Result Spec FullMachine
open BeamcProofs.Opt.Extracted
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftMixed
open BeamcProofs.Sim.BeamToSsa.LiftFrame (Register RegistersAgree RegistersSized)
open BeamcProofs.Top.LiftReadPrefix (RegistersBelow)
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)

variable {World : Type}
variable {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable}

/-- `new_val` on a value count below `2 ^ 32 - 1` returns the count as the fresh id. -/
theorem new_val_id {before after : FnLift} {ty : ssa.ValType} {id : ssa.ValId}
    (fresh : FnLift.new_val before ty = ok (id, after)) (fits : before.val_types.val.length + 1 < 2 ^ 32) :
    after = { before with val_types := after.val_types } ∧
      after.val_types.val.length = before.val_types.val.length + 1 ∧ id.val = before.val_types.val.length := by
  obtain ⟨shape, size, _⟩ := LiftStartParams.new_val_shape fresh
  refine ⟨shape, size, ?_⟩
  unfold FnLift.new_val at fresh
  obtain ⟨types, pushed, fresh⟩ := (bind_eq_ok _ _ _).mp fresh
  obtain ⟨last, minusOne, fresh⟩ := (bind_eq_ok _ _ _).mp fresh
  simp only [lift, bind_ok] at fresh
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fresh)
  have typesLen := congrArg List.length (BeamcProofs.Ssa.push_ok _ _ _ pushed)
  rw [List.length_append, List.length_singleton] at typesLen
  have offset := UScalar.sub_equiv (alloc.vec.Vec.len types) 1#usize
  rw [minusOne] at offset
  have total := offset.2.1
  change types.val.length = last.val + 1 at total
  rw [UScalar.cast_val_eq]
  have small : last.val < 2 ^ UScalarTy.U32.numBits := by
    simp only [UScalarTy.numBits]; omega
  rw [Nat.mod_eq_of_lt small]
  omega

set_option maxHeartbeats 800000 in
/-- **A successful `init_yregs` (172) dispatch**: the register-list loop from cursor 0. -/
theorem init_yregs_parts {state after : FnLift} {input : LiftInput} {ins : beam.BeamInstr}
    {index block skip : Usize}
    (found : input.m.code.val[index.val]? = some ins) (opcode : ins.opcode = 172#u16)
    (run : FnLift.lift_instr state input index block = ok (.Ok skip, after)) :
    skip = 0#usize ∧ ∃ (ba : beam.BeamArg) (l : Slice beam.BeamArg),
      Slice.index_usize (alloc.vec.Vec.deref ins.args) 0#usize = ok ba ∧
      BeamcCore.Lift.ssa.lift.list_of ba = ok l ∧
      FnLift.lift_init_yregs_loop state input.atoms input.extra input.m input.mc input.lits index l 0#usize =
        ok (.Ok (), after) := by
  have indexed := LiftRegisters.indexed_of_getElem? input.m.code index ins found
  rw [FnLift.lift_instr, indexed, bind_ok, opcode] at run
  change (do
    let (r, self1) ← FnLift.lift_stack state input (alloc.vec.Vec.deref ins.args) 172#u16 index
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      ok (core.result.Result.Ok 0#usize, self1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          Std.Usize (core.convert.FromSame _) residual
      ok (r1, self1)) = _ at run
  obtain ⟨⟨stackResult, stackState⟩, stack, run⟩ := (bind_eq_ok _ _ _).mp run
  cases stackResult with
  | Err err =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok u =>
    cases u
    simp [core.result.Result.Insts.CoreOpsTry.branch] at run
    obtain ⟨skipEq, rfl⟩ := run
    refine ⟨skipEq.symm, ?_⟩
    unfold FnLift.lift_stack at stack
    change (do
      let (r, self1) ← FnLift.lift_init_yregs state input (alloc.vec.Vec.deref ins.args) index
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        ok (core.result.Result.Ok (), self1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ←
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            Unit (core.convert.FromSame _) residual
        ok (r1, self1)) = _ at stack
    obtain ⟨⟨r, initState⟩, initRun, stack⟩ := (bind_eq_ok _ _ _).mp stack
    cases r with
    | Err err =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at stack
    | Ok u =>
      cases u
      simp [core.result.Result.Insts.CoreOpsTry.branch] at stack
      subst stack
      unfold FnLift.lift_init_yregs at initRun
      obtain ⟨ba, baAt, initRun⟩ := (bind_eq_ok _ _ _).mp initRun
      obtain ⟨l, lAt, initRun⟩ := (bind_eq_ok _ _ _).mp initRun
      exact ⟨ba, l, baAt, lAt, initRun⟩

/-- The target register file after the `ConstNil` rows of `ids`: each id's slot holds `[]`. -/
def nilTarget (entry : List ssa.ValId) (target : RegFile) (ids : List ssa.ValId) : RegFile :=
  ids.foldl (fun regs id => regs.write (CoreToFullSsa.slot entry id) .nil) target

/-- The source register file after filling the Y registers `ys` with `[]`. -/
def nilSource (source : RegFile) (ys : List U32) : RegFile :=
  ys.foldl (fun regs y => regs.write (1024 + y.val) .nil) source

theorem nilSource_writeMany (source : RegFile) (ys : List U32) :
    source.writeMany (ys.map (fun y => 1024 + y.val)) (List.replicate (ys.map (fun y => 1024 + y.val)).length .nil) =
      some (nilSource source ys) := by
  induction ys generalizing source with
  | nil => rfl
  | cons y rest ih =>
    simp only [List.map_cons, List.length_cons, List.replicate_succ, RegFile.writeMany, nilSource,
      List.foldl_cons]
    exact ih _

/-- What the `init_yregs` loop keeps after the first `k` registers: the compiler state differs
from the start only in its registers, value types and rows; `k` fresh ids, one per register in
order, each the value count at its allocation, bound to its register with a `ConstNil` row
appended to the live row; the bindings below the count; and the register agreement for the source
filled and the target written on those ids. -/
structure LoopState (state0 : FnLift) (current : U32) (row0 : ssa.SsaBlock) (entry : List ssa.ValId)
    (source target : RegFile) (ys : List U32) (k : Nat) (state : FnLift) : Prop where
  shape : state = { state0 with regs := state.regs, val_types := state.val_types, blocks := state.blocks }
  bound : k ≤ ys.length
  count : state.val_types.val.length = state0.val_types.val.length + k
  ids : ∃ ids : List ssa.ValId, ids.length = k ∧
    (∀ j (d : ssa.ValId), ids[j]? = some d → d.val = state0.val_types.val.length + j) ∧
    (∃ row : ssa.SsaBlock, state.blocks.val[current.val]? = some row ∧
      row = { row0 with instrs := row.instrs } ∧
      row.instrs.val = row0.instrs.val ++ ids.map ssa.SsaInstr.ConstNil) ∧
    RegistersAgree state entry (nilSource source (ys.take k)) (nilTarget entry target ids)
  regsLen : state.regs.val.length = state0.regs.val.length
  below : RegistersBelow state

theorem write_shape {input : LiftInput} {index : Usize} {before after : FnLift}
    {dst : beam.BeamArg} {value : ssa.ValId}
    (run : FnLift.write before input dst value index = ok (.Ok (), after)) :
    after = { before with regs := after.regs } := by
  unfold FnLift.write at run
  obtain ⟨slot, _, run⟩ := (bind_eq_ok _ _ _).mp run
  cases slot with
  | none =>
    obtain ⟨_, _, failed⟩ := (bind_eq_ok _ _ _).mp run
    cases (Prod.mk.inj (Result.ok_injective failed)).1
  | some slot =>
    simp only [lift, alloc.vec.Vec.deref_mut, bind_ok] at run
    obtain ⟨_, _, done⟩ := (bind_eq_ok _ _ _).mp run
    cases Result.ok_injective done
    rfl

private theorem nilSource_snoc (source : RegFile) (ys : List U32) {k : Nat} {y : U32}
    (at_k : ys[k]? = some y) :
    nilSource source (ys.take (k + 1)) = (nilSource source (ys.take k)).write (1024 + y.val) .nil := by
  rw [List.take_succ, at_k]
  simp [nilSource, List.foldl_append]

private theorem nilTarget_snoc (entry : List ssa.ValId) (target : RegFile) (ids : List ssa.ValId)
    (d : ssa.ValId) :
    nilTarget entry target (ids ++ [d]) = (nilTarget entry target ids).write (CoreToFullSsa.slot entry d) .nil := by
  simp [nilTarget, List.foldl_append]

/-- The value count grows by one per listed register. -/
theorem init_loop_count {input : LiftInput} {index : Usize} {l : Slice beam.BeamArg}
    {state0 after : FnLift}
    (run : FnLift.lift_init_yregs_loop state0 input.atoms input.extra input.m input.mc input.lits index l
      0#usize = ok (.Ok (), after)) :
    after.val_types.val.length = state0.val_types.val.length + l.val.length := by
  let Inv (c : FnLift × Usize) := c.2.val ≤ l.val.length ∧
    c.1.val_types.val.length = state0.val_types.val.length + c.2.val
  let Post (out : core.result.Result Unit beamc_core.CompileError × FnLift) :=
    out.1 = .Ok () → out.2.val_types.val.length = state0.val_types.val.length + l.val.length
  unfold FnLift.lift_init_yregs_loop at run
  refine BeamcProofs.Opt.Escape.loop_success
    (fun (c : FnLift × Usize) => FnLift.lift_init_yregs_loop.body input.atoms input.extra input.m input.mc
      input.lits index l c.1 c.2) Inv Post ?_ ?_ (state0, 0#usize) _ ?_ run rfl
  · rintro ⟨st, k⟩ next ⟨within, count⟩ step
    change k.val ≤ l.val.length at within
    change st.val_types.val.length = state0.val_types.val.length + k.val at count
    simp only [FnLift.lift_init_yregs_loop.body] at step
    split at step
    · rename_i lt
      obtain ⟨⟨d, s1⟩, nv, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨s2, em, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨ba, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨r, s3⟩, wr, step⟩ := (bind_eq_ok _ _ _).mp step
      cases r with
      | Err e =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at step
      | Ok u =>
        obtain ⟨cf, cfEq, step⟩ := (bind_eq_ok _ _ _).mp step
        have cfIs : cf = .Continue u := Result.ok_injective (cfEq.symm.trans
          (rfl : core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Ok (E := beamc_core.CompileError) u) =
            ok (core.ops.control_flow.ControlFlow.Continue u)))
        subst cfIs
        try dsimp only at step
        obtain ⟨k1, k1Eq, step⟩ := (bind_eq_ok _ _ _).mp step
        have nextEq := Result.ok_injective step
        simp only [ControlFlow.cont.injEq] at nextEq
        subst nextEq
        obtain ⟨_, size, _⟩ := LiftStartParams.new_val_shape nv
        have s2Types : s2.val_types = s1.val_types := by rw [(LiftLiteral.emit_fields em).1]
        have s3Types : s3.val_types = s2.val_types := by rw [write_shape wr]
        have k1v := BeamcProofs.Ssa.add1_ok _ _ k1Eq
        have ltv : k.val < l.val.length := by simpa [Slice.len] using lt
        refine ⟨by (try dsimp only); omega, ?_⟩
        try dsimp only
        rw [s3Types, s2Types, size, count, k1v]
        omega
    · simp at step
  · rintro ⟨st, k⟩ out ⟨within, count⟩ step success
    change k.val ≤ l.val.length at within
    change st.val_types.val.length = state0.val_types.val.length + k.val at count
    simp only [FnLift.lift_init_yregs_loop.body] at step
    split at step
    · rename_i lt
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨r, s3⟩, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases r with
      | Err e =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at step
        subst step
        cases success
      | Ok u =>
        obtain ⟨cf, cfEq, step⟩ := (bind_eq_ok _ _ _).mp step
        have cfIs : cf = .Continue u := Result.ok_injective (cfEq.symm.trans
          (rfl : core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Ok (E := beamc_core.CompileError) u) =
            ok (core.ops.control_flow.ControlFlow.Continue u)))
        subst cfIs
        try dsimp only at step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
    · rename_i ge
      have outEq := Result.ok_injective step
      simp only [ControlFlow.done.injEq] at outEq
      subst outEq
      have : k.val = l.val.length := by
        have : ¬ k.val < l.val.length := by simpa [Slice.len] using ge
        omega
      rw [count, this]
  · exact ⟨by simp, by simp⟩

set_option maxHeartbeats 1600000 in
/-- **The `init_yregs` loop** keeps `LoopState` register by register, from the start to the end of
the list `ys` of plain Y registers (each below `ny`, the X area below the Y window, the value
count far enough below `2 ^ 32`). -/
theorem init_loop {input : LiftInput} {index : Usize} {l : Slice beam.BeamArg} {ys : List U32}
    {state0 after : FnLift} {current : U32} {row0 : ssa.SsaBlock} {entry : List ssa.ValId}
    {source target : RegFile}
    (listed : l.val = ys.map beam.BeamArg.YReg)
    (active : state0.cur = some current) (rowAt : state0.blocks.val[current.val]? = some row0)
    (ranges : ∀ y ∈ ys, y.val < state0.lay.ny.val) (xNarrow : state0.lay.nx.val ≤ 1024)
    (nyNarrow : state0.lay.ny.val ≤ 1024)
    (sized : RegistersSized state0) (below0 : RegistersBelow state0)
    (agree0 : RegistersAgree state0 entry source target)
    (fits : state0.val_types.val.length + ys.length < 2 ^ 32)
    (run : FnLift.lift_init_yregs_loop state0 input.atoms input.extra input.m input.mc input.lits index l
      0#usize = ok (.Ok (), after)) :
    LoopState state0 current row0 entry source target ys ys.length after := by
  have lenL : l.val.length = ys.length := by rw [listed, List.length_map]
  let Inv (c : FnLift × Usize) := LoopState state0 current row0 entry source target ys c.2.val c.1
  let Post (out : core.result.Result Unit beamc_core.CompileError × FnLift) :=
    out.1 = .Ok () → LoopState state0 current row0 entry source target ys ys.length out.2
  unfold FnLift.lift_init_yregs_loop at run
  refine BeamcProofs.Opt.Escape.loop_success
    (fun (c : FnLift × Usize) => FnLift.lift_init_yregs_loop.body input.atoms input.extra input.m input.mc
      input.lits index l c.1 c.2) Inv Post ?_ ?_ (state0, 0#usize) _ ?_ run rfl
  · rintro ⟨st, k⟩ next inv step
    change LoopState state0 current row0 entry source target ys k.val st at inv
    obtain ⟨shapeK, boundK, countK, ⟨ids, idsLen, idsVal, ⟨rowK, rowKAt, rowKShape, rowKInstrs⟩, agreeK⟩,
      regsLenK, belowK⟩ := inv
    have layK : st.lay = state0.lay := by rw [shapeK]
    have curK : st.cur = state0.cur := by rw [shapeK]
    simp only [FnLift.lift_init_yregs_loop.body] at step
    split at step
    · rename_i lt
      have ltv : k.val < ys.length := by rw [← lenL]; simpa [Slice.len] using lt
      obtain ⟨y, yAt⟩ : ∃ y, ys[k.val]? = some y := ⟨ys[k.val], List.getElem?_eq_getElem ltv⟩
      have yMem : y ∈ ys := List.mem_of_getElem? yAt
      obtain ⟨⟨d, s1⟩, nv, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨s2, em, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨ba, baAt, step⟩ := (bind_eq_ok _ _ _).mp step
      have baEq : ba = .YReg y := by
        obtain ⟨inside, e⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ baAt
        have at_l : l.val[k.val]? = some (.YReg y) := by rw [listed, List.getElem?_map, yAt]; rfl
        rw [List.getElem?_eq_getElem inside] at at_l
        rw [e]; exact Option.some.inj at_l
      subst baEq
      obtain ⟨⟨r, s3⟩, wr, step⟩ := (bind_eq_ok _ _ _).mp step
      cases r with
      | Err e =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at step
      | Ok u =>
        obtain ⟨cf, cfEq, step⟩ := (bind_eq_ok _ _ _).mp step
        have cfIs : cf = .Continue u := Result.ok_injective (cfEq.symm.trans
          (rfl : core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Ok (E := beamc_core.CompileError) u) =
            ok (core.ops.control_flow.ControlFlow.Continue u)))
        subst cfIs
        try dsimp only at step
        obtain ⟨k1, k1Eq, step⟩ := (bind_eq_ok _ _ _).mp step
        have nextEq := Result.ok_injective step
        simp only [ControlFlow.cont.injEq] at nextEq
        subst nextEq
        have k1v := BeamcProofs.Ssa.add1_ok _ _ k1Eq
        -- new_val
        obtain ⟨s1Shape, s1Count, dVal⟩ := new_val_id nv (by rw [countK]; omega)
        -- emit
        obtain ⟨s2Shape, s2Blocks⟩ := LiftLiteral.emit_fields em
        have s1Cur : s1.cur = some current := by
          rw [s1Shape]; exact curK.trans active
        rw [s1Cur] at s2Blocks
        obtain ⟨original, instrs, originalAt, blocksSet, instrsVal⟩ := s2Blocks
        have s1Blocks : s1.blocks = st.blocks := by rw [s1Shape]
        rw [s1Blocks, rowKAt] at originalAt
        obtain rfl := Option.some.inj originalAt
        -- write
        have s3Shape := write_shape wr
        have lay2 : s2.lay = state0.lay := by
          rw [s2Shape, s1Shape]; exact layK
        have regs2 : s2.regs = st.regs := by rw [s2Shape, s1Shape]
        have yRange : (Register.y y).inRange st := by
          show y.val < st.lay.ny.val
          rw [layK]; exact ranges y yMem
        have stSized : RegistersSized st := by
          obtain ⟨exact, small⟩ := sized
          refine ⟨?_, ?_⟩
          · rw [regsLenK, exact, layK]
          · rw [regsLenK]; exact small
        have slotFits : st.lay.nx.val + y.val ≤ U32.max := by
          have := stSized.slot_inside yRange
          have := stSized.2
          simp only [Register.liftSlot] at *
          omega
        have nx2 : s2.lay.nx = st.lay.nx := by rw [lay2, layK]
        obtain ⟨slot, slotAdd, slotVal⟩ := BeamcProofs.uadd_ok s2.lay.nx y (by
          rw [nx2]; simpa [UScalar.max_UScalarTy_U32_eq] using slotFits)
        have slotInside : slot.val < s2.regs.val.length := by
          rw [slotVal, regs2, nx2]
          exact stSized.slot_inside yRange
        obtain ⟨regs3, wr', regs3Val⟩ := LiftFrame.write_y_register s2 input index d slotAdd slotInside
        have s3Eq : s3 = { s2 with regs := regs3 } := by
          have := wr.symm.trans wr'
          exact (Prod.mk.inj (Result.ok_injective this)).2
        -- the agreement
        have written : s3.regs.val = st.regs.val.set ((Register.y y).liftSlot st) (some d) := by
          rw [s3Eq]
          change regs3.val = _
          rw [regs3Val, regs2, slotVal, nx2]
          rfl
        have layout3 : s3.lay = st.lay := by rw [s3Eq]; exact lay2.trans layK.symm
        have freshD : st.val_types.val.length ≤ d.val := by rw [dVal]
        have agree3 := LiftPrimDispatchSites.registers_write_fresh (value := FullVal.nil) yRange
          (LiftM1Frames.unaliased_of_small (r := .y y) (by
            show y.val < 1024
            have := ranges y yMem
            omega) (by rw [layK]; exact xNarrow)) layout3 written stSized belowK freshD agreeK
        have types3 : s3.val_types = s1.val_types := by rw [s3Eq, s2Shape]
        refine ⟨?_, by (try dsimp only); omega, ?_, ⟨ids ++ [d], ?_, ?_,
          ⟨{ rowK with instrs := instrs }, ?_, ?_, ?_⟩, ?_⟩, ?_, ?_⟩
        · try dsimp only
          rw [s3Eq, s2Shape, s1Shape]
          conv_lhs => rw [shapeK]
        · try dsimp only
          rw [types3, s1Count, countK, k1v]
          omega
        · try dsimp only
          rw [List.length_append, idsLen, k1v]; rfl
        · intro j e at_j
          rw [List.getElem?_append] at at_j
          split at at_j
          · exact idsVal j e at_j
          · rename_i notLt
            have jEq : j = ids.length := by
              have := (List.getElem?_eq_some_iff.mp at_j).1
              simp at this
              omega
            subst jEq
            simp at at_j
            subst at_j
            rw [dVal, countK, idsLen]
        · try dsimp only
          rw [s3Eq]
          change s2.blocks.val[current.val]? = _
          rw [blocksSet]
          have inside := (List.getElem?_eq_some_iff.mp rowKAt).1
          rw [List.getElem?_set_self (by rw [s1Blocks]; exact inside)]
        · show ({ rowK with instrs := instrs } : ssa.SsaBlock) = { row0 with instrs := instrs }
          rw [rowKShape]
        · show instrs.val = _
          rw [instrsVal, rowKInstrs, List.map_append, List.append_assoc]
          rfl
        · try dsimp only
          rw [k1v, nilSource_snoc _ _ yAt, nilTarget_snoc]
          simpa [Register.beamSlot] using agree3
        · try dsimp only
          rw [s3Eq]
          change regs3.val.length = _
          rw [regs3Val, List.length_set, regs2, regsLenK]
        · try dsimp only
          exact LiftPrimDispatchSites.registers_below_write belowK written
            (by rw [types3, s1Count]; omega) (by rw [types3, s1Count, dVal]; omega)
    · simp at step
  · rintro ⟨st, k⟩ out inv step success
    change LoopState state0 current row0 entry source target ys k.val st at inv
    simp only [FnLift.lift_init_yregs_loop.body] at step
    split at step
    · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨r, s3⟩, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases r with
      | Err e =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at step
        subst step
        cases success
      | Ok u =>
        obtain ⟨cf, cfEq, step⟩ := (bind_eq_ok _ _ _).mp step
        have cfIs : cf = .Continue u := Result.ok_injective (cfEq.symm.trans
          (rfl : core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Ok (E := beamc_core.CompileError) u) =
            ok (core.ops.control_flow.ControlFlow.Continue u)))
        subst cfIs
        try dsimp only at step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
    · rename_i ge
      have outEq := Result.ok_injective step
      simp only [ControlFlow.done.injEq] at outEq
      subst outEq
      have kEq : k.val = ys.length := by
        have : ¬ k.val < l.val.length := by simpa [Slice.len] using ge
        have := inv.bound
        omega
      rw [← kEq]
      exact inv
  · refine ⟨by cases state0; rfl, by simp, by simp, ⟨[], rfl, fun j d h => by simp at h,
      ⟨row0, rowAt, by cases row0; rfl, by simp⟩, by simpa [nilSource, nilTarget] using agree0⟩, rfl, below0⟩

/-- The target after the `ConstNil` moves of `ids`, one step each. -/
def nilRun (entry : List ssa.ValId) (t : State World) : List ssa.ValId → State World
  | [] => t
  | id :: rest => nilRun entry (t.advance.withRegs (t.frame.regs.write (CoreToFullSsa.slot entry id) .nil)) rest

theorem nilRun_frame (entry : List ssa.ValId) (t : State World) (ids : List ssa.ValId) :
    (nilRun entry t ids).frame =
      { t.frame with point := { t.frame.point with pc := t.frame.point.pc + ids.length },
                     regs := nilTarget entry t.frame.regs ids } ∧
    (nilRun entry t ids).stack = t.stack ∧ (nilRun entry t ids).process = t.process := by
  induction ids generalizing t with
  | nil => simp [nilRun, nilTarget]
  | cons id rest ih =>
    obtain ⟨frame, stack, process⟩ := ih (t.advance.withRegs (t.frame.regs.write (CoreToFullSsa.slot entry id) .nil))
    refine ⟨?_, ?_, ?_⟩
    · rw [nilRun, frame]
      simp [State.advance, State.atPc, State.withRegs, nilTarget, List.foldl_cons, Nat.add_assoc,
        Nat.add_comm 1]
    · rw [nilRun, stack]; rfl
    · rw [nilRun, process]; rfl

/-- The `ConstNil` moves of `ids`, fetched one after another from `t`'s position, run silently to
`nilRun`. -/
theorem nil_prefix (runtime : Runtime World) (program : LiftSsaExt.Program) (entry : List ssa.ValId)
    (t : State World) (ids : List ssa.ValId)
    (fetchAt : ∀ j (id : ssa.ValId), ids[j]? = some id →
      program.fetch { t.frame.point with pc := t.frame.point.pc + j } =
        some (.reference (.prim ⟨.move, [.constant .nil], [CoreToFullSsa.slot entry id], none⟩))) :
    LiftBranchTrace.Prefix runtime program t (nilRun entry t ids) [] := by
  induction ids generalizing t with
  | nil => exact LiftBranchTrace.Prefix.refl runtime program t
  | cons id rest ih =>
    let t1 := t.advance.withRegs (t.frame.regs.write (CoreToFullSsa.slot entry id) .nil)
    have atTarget : program.fetch t.frame.point =
        some (.reference (.prim ⟨.move, [.constant .nil], [CoreToFullSsa.slot entry id], none⟩)) := by
      simpa using fetchAt 0 id rfl
    have run : LiftSsaExt.step runtime program t = .next [] t1 :=
      (LiftSsaExt.step_of_fetch runtime program t atTarget).trans rfl
    have restPrefix := ih t1 (fun j id' at_j => by
      have := fetchAt (j + 1) id' (by simpa using at_j)
      simpa [t1, State.advance, State.atPc, State.withRegs, Nat.add_assoc, Nat.add_comm 1] using this)
    obtain ⟨steps, silent, stack, process, handlers, caught⟩ := restPrefix
    refine ⟨?_, silent, ?_, ?_, ?_, ?_⟩
    · have := ProgramSimulation.Steps.next run steps
      simpa [nilRun] using this
    · simp only [nilRun]; rw [stack]; rfl
    · simp only [nilRun]; rw [process]; rfl
    · simp only [nilRun]; rw [handlers]; rfl
    · simp only [nilRun]; rw [caught]; rfl

set_option maxHeartbeats 1600000 in
/-- **The placed `init_yregs` site.** At a placement strictly inside its block whose bytecode is
`init_yregs` (172) over the plain Y registers `ys` (each below `ny`), with the source filling them
with `[]`, the pair is a continuing site (`LocalStepSite.nilFill`). -/
theorem init_yregs_site {runtime : Runtime World} {folded : LiftGuard.SourceProgram}
    {lifted : LiftSsaExt.Program} {core : ssa.SsaProgram} [ProgOf core] {s t : State World}
    (site : FramePlacement core s.frame t.frame)
    {external : Exports} (projected : LiftSsaExt.program (funIndex := funIndex) core external = some lifted)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {ins : beam.BeamInstr} {lst : alloc.vec.Vec beam.BeamArg} {ys : List U32} {stop : Usize}
    (code : site.lifted.input.m.code.val[site.bytecode.val]? = some ins) (opcode : ins.opcode.val = 172)
    (operands : ins.args.val = [.List lst]) (listed : lst.val = ys.map beam.BeamArg.YReg)
    (fetched : folded.fetch s.frame.point = some (.reference
      (.exec (.nilFill (ys.map (fun y => 1024 + y.val)).length) [] (ys.map (fun y => 1024 + y.val)))))
    (ranges : ∀ y ∈ ys, y.val < site.state.lay.ny.val)
    (nyNarrow : site.state.lay.ny.val ≤ 1024) (xNarrow : site.state.lay.nx.val ≤ 1024)
    (stopAt : site.state.bend.val[site.block.val]? = some stop) (within : site.bytecode < stop)
    (offset : site.context.offsets[site.bytecode.val + 1]? = some (s.frame.point.pc + 1)) :
    ∃ width, ContinuingSite runtime folded lifted core s t width := by
  have opcode16 : ins.opcode = 172#u16 := UScalar.eq_of_val_eq (by simpa using opcode)
  obtain ⟨skip, after, dispatch⟩ := site.lifted.emitsIn_dispatch site.emission site.active stopAt within
  obtain ⟨skipZero, ba, l, baAt, lAt, loopRun⟩ := init_yregs_parts code opcode16 dispatch
  subst skipZero
  have baIs : Slice.index_usize (alloc.vec.Vec.deref ins.args) 0#usize = ok (.List lst) := by
    simp [Slice.index_usize, operands]
  obtain rfl := Result.ok_injective (baAt.symm.trans baIs)
  have lIs : l = alloc.vec.Vec.deref lst := by
    simp only [BeamcCore.Lift.ssa.lift.list_of] at lAt
    exact (Result.ok_injective lAt).symm
  subst lIs
  have lListed : (alloc.vec.Vec.deref lst).val = ys.map beam.BeamArg.YReg := by
    rw [BeamcProofs.Ssa.deref_val]; exact listed
  obtain ⟨next, width, emission⟩ :=
    site.lifted.emitsIn_successor site.emission site.active stopAt within dispatch
  have countAfter := init_loop_count loopRun
  have kept := (site.lifted.emitsIn_kept emission).1.length_le
  have typesFit : site.state.val_types.val.length + ys.length < 2 ^ 32 := by
    have := site.lifted.fits.1
    rw [lListed, List.length_map] at countAfter
    omega
  have below0 : RegistersBelow site.state := site.lifted.emitsIn_names site.emission
  have loop := init_loop lListed site.active site.prefixAt ranges xNarrow nyNarrow site.registerWidth below0
    site.registers typesFit loopRun
  obtain ⟨shape, _, _, ⟨ids, idsLen, _, ⟨row, rowAt, _, rowInstrs⟩, agreeAfter⟩, regsLen, _⟩ := loop
  -- the target's ConstNil moves
  obtain ⟨final, atFinal, _, ⟨rest, complete⟩⟩ := (site.lifted.emitsIn_retained emission).1 _ _ rowAt
  obtain rfl := Option.some.inj (site.originalAt.symm.trans atFinal)
  have fetchAt : ∀ j (id : ssa.ValId), ids[j]? = some id →
      lifted.fetch { t.frame.point with pc := t.frame.point.pc + j } =
        some (.reference (.prim ⟨.move, [.constant .nil], [CoreToFullSsa.slot site.entry.params.val id], none⟩)) := by
    intro j id at_j
    have inOriginal : site.original.instrs.val[site.prefixRow.instrs.val.length + j]? = some (.ConstNil id) := by
      rw [← complete, rowInstrs, List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
        List.getElem?_append_left (by simp; exact (List.getElem?_eq_some_iff.mp at_j).1), List.getElem?_map, at_j]
      rfl
    obtain ⟨actual, translated, fetchedBody⟩ := site.fetch_data_instruction projected
      (LiftSsaExt.module_function_at_of_callee unique site.linked) fits inOriginal rfl
    have lowered : CoreToFullSsa.instr site.fn site.base site.entry.params.val (.ConstNil id)
        (CoreToFullSsa.programLink (funIndex := funIndex) core) = some (.prim ⟨.move, [.constant .nil], [CoreToFullSsa.slot site.entry.params.val id], none⟩) := rfl
    rw [LiftSsaExt.Program.lower_reference lowered rfl] at translated
    rw [← Option.some.inj translated] at fetchedBody
    exact fetchedBody
  have prefixRun := nil_prefix runtime lifted site.entry.params.val t ids fetchAt
  obtain ⟨readyFrame, readyStack, readyProcess⟩ := nilRun_frame site.entry.params.val t ids
  -- the successor placement
  have afterLay : after.lay = site.state.lay := by rw [shape]
  have afterCur : after.cur = some site.current := by rw [shape]; exact site.active
  have afterStack : after.hstack = site.state.hstack := by rw [shape]
  have sourcePc : site.context.offsets[next.val]? = some (s.advance.withRegs (nilSource s.frame.regs ys)).frame.point.pc := by
    rw [width]
    simpa [State.advance, State.atPc, State.withRegs] using offset
  have targetPc : (nilRun site.entry.params.val t ids).frame.point =
      { t.frame.point with pc := t.frame.point.pc + (row.instrs.val.length - site.prefixRow.instrs.val.length) } := by
    rw [readyFrame, rowInstrs, List.length_append, List.length_map]
    simp
  have registers : RegistersAgree after site.entry.params.val
      (s.advance.withRegs (nilSource s.frame.regs ys)).frame.regs (nilRun site.entry.params.val t ids).frame.regs := by
    rw [readyFrame]
    simpa [State.advance, State.atPc, State.withRegs, List.take_length] using agreeAfter
  have handlers : FrameHandlersAgree site.context after (s.advance.withRegs (nilSource s.frame.regs ys)).frame
      (nilRun site.entry.params.val t ids).frame := by
    obtain ⟨rows, targetHandlers, payload⟩ := site.handlers
    refine ⟨?_, ?_, ?_⟩
    · rw [afterStack]
      simpa [State.advance, State.atPc, State.withRegs] using rows
    · rw [readyFrame]; exact targetHandlers
    · rw [readyFrame]; exact payload
  have frameSite : FrameSite core (s.advance.withRegs (nilSource s.frame.regs ys)).frame
      (nilRun site.entry.params.val t ids).frame :=
    ⟨site.advance stopAt within dispatch (by rw [width]) afterCur rowAt sourcePc rfl targetPc registers
      (LiftPrimDispatchSites.registers_sized_write site.registerWidth afterLay regsLen) handlers⟩
  exact ⟨_, .placed site (.nilFill fetched (nilSource_writeMany s.frame.regs ys) prefixRun frameSite)⟩

/-- **The listed Y registers are in the frame (was `M1-INIT-YREGS-RANGE`).** `compute_layout`'s
`max_reg_in` scans the items of an operand list, so G3b's `RegistersBelow` (proved,
`LiftHopGeneric.registersBelow`) covers `init_yregs`'s listed registers: each is below the layout's
`ny`. -/
theorem init_yregs_ranges (below : LiftHopGeneric.RegistersBelow)
    {runtime : Runtime World} {core : ssa.SsaProgram} [ProgOf core] {real : LiftHopGeneric.RealLift core}
    {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram} {s t : State World}
    (setting : LiftHopGeneric.Setting runtime core real lifted folded)
    (site : FramePlacement core s.frame t.frame)
    {ins : beam.BeamInstr} {lst : alloc.vec.Vec beam.BeamArg} {ys : List U32} {stop : Usize}
    (code : site.lifted.input.m.code.val[site.bytecode.val]? = some ins)
    (operands : ins.args.val = [.List lst]) (listed : lst.val = ys.map beam.BeamArg.YReg)
    (stopAt : site.state.bend.val[site.block.val]? = some stop) (within : site.bytecode < stop) :
    ∀ y ∈ ys, y.val < site.state.lay.ny.val := by
  have items := below runtime core real lifted folded s t ins setting site stop stopAt within code
    (.List lst) (by simp [operands])
  intro y member
  exact items (.YReg y) (by rw [listed]; exact List.mem_map_of_mem member)

/-- **The placed `init_yregs` site in a real lifter output.** `init_yregs_site` with the listed
registers' range from `RegistersBelow` (`init_yregs_ranges`). -/
theorem init_yregs_b1 (below : LiftHopGeneric.RegistersBelow)
    {runtime : Runtime World} {core : ssa.SsaProgram} [ProgOf core] {real : LiftHopGeneric.RealLift core}
    {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram} {s t : State World}
    (setting : LiftHopGeneric.Setting runtime core real lifted folded)
    (site : FramePlacement core s.frame t.frame)
    {external : Exports} (projected : LiftSsaExt.program (funIndex := funIndex) core external = some lifted)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {ins : beam.BeamInstr} {lst : alloc.vec.Vec beam.BeamArg} {ys : List U32} {stop : Usize}
    (code : site.lifted.input.m.code.val[site.bytecode.val]? = some ins) (opcode : ins.opcode.val = 172)
    (operands : ins.args.val = [.List lst]) (listed : lst.val = ys.map beam.BeamArg.YReg)
    (fetched : folded.fetch s.frame.point = some (.reference
      (.exec (.nilFill (ys.map (fun y => 1024 + y.val)).length) [] (ys.map (fun y => 1024 + y.val)))))
    (narrow : BeamcCore.Lift.ssa.program.check_narrow real.beam core true = ok (.Ok ()))
    (xNarrow : site.state.lay.nx.val ≤ 1024)
    (stopAt : site.state.bend.val[site.block.val]? = some stop) (within : site.bytecode < stop)
    (offset : site.context.offsets[site.bytecode.val + 1]? = some (s.frame.point.pc + 1)) :
    ∃ width, ContinuingSite runtime folded lifted core s t width :=
  init_yregs_site site projected unique fits code opcode operands listed fetched
    (init_yregs_ranges below setting site code operands listed stopAt within)
    (BeamcProofs.Top.NarrowStackY.nyNarrow_of_narrow setting narrow site) xNarrow stopAt within offset

end BeamcProofs.Top.LiftM1InitYregs
