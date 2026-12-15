import BeamcProofs.Sim.BeamToSsa.LiftFrame
import BeamcProofs.Sim.BeamToSsa.LiftGuard
import BeamcProofs.Opt.EscapeCommon

/-! # Frame register operations: `swap`, `trim`, `init_yregs` (F-A, M1 frames package)

The production dispatch of the three register-only frame opcodes, and the register agreement it
keeps with the reference machine (`LiftGuard.SourceData` `swap`, `LiftGuard.SourceTrim`,
`FullBeam` `nilFill`). The sites themselves are `LiftMixed.RegisterStepSite` cases. -/

namespace BeamcProofs.Sim.BeamToSsa.LiftFrame

open Aeneas Aeneas.Std Result ControlFlow beamc_core BeamcCore.Opt Spec FullMachine
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok cast_usize)
open BeamcProofs.Opt.Extracted

/-! ## `swap` (169) -/

/-- The production SWAP dispatch: read both operands, then write the second's name to the first and
the first's name to the second. -/
theorem swap_dispatch (state first second third after : FnLift) (input : LiftInput)
    (index block : Usize) {ins : beam.BeamInstr} {a b : beam.BeamArg} {x y : ssa.ValId}
    (atIndex : input.m.code.val[index.val]? = some ins) (opcode : ins.opcode = 169#u16)
    (arguments : ins.args.val = [a, b])
    (readA : FnLift.read state input a index = ok (.Ok x, first))
    (readB : FnLift.read first input b index = ok (.Ok y, second))
    (writeA : FnLift.write second input a y index = ok (.Ok (), third))
    (writeB : FnLift.write third input b x index = ok (.Ok (), after)) :
    FnLift.lift_instr state input index block = ok (.Ok 0#usize, after) := by
  have instruction := LiftRegisters.indexed_of_getElem? input.m.code index ins atIndex
  have at0 : Slice.index_usize (alloc.vec.Vec.deref ins.args) 0#usize = ok a := by
    simp [Slice.index_usize, arguments]
  have at1 : Slice.index_usize (alloc.vec.Vec.deref ins.args) 1#usize = ok b := by
    simp [Slice.index_usize, arguments]
  have data : FnLift.lift_data state input (alloc.vec.Vec.deref ins.args) 169#u16 index =
      ok (.Ok (), after) := by
    unfold FnLift.lift_data
    simp [at0, at1, readA, readB, writeA, writeB, core.result.Result.Insts.CoreOpsTry.branch]
    rfl
  rw [FnLift.lift_instr, instruction, bind_ok, opcode]
  change (do
    let (r, self1) ← FnLift.lift_data state input (alloc.vec.Vec.deref ins.args) 169#u16 index
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      ok (core.result.Result.Ok 0#usize, self1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          Std.Usize (core.convert.FromSame _) residual
      ok (r1, self1)) = _
  simp [data, core.result.Result.Insts.CoreOpsTry.branch]

/-- Reading a bound X or Y register keeps the lowering state. -/
theorem read_bound_register (state : FnLift) (input : LiftInput) (index : Usize)
    {r : Register} {slot : U32} {id : ssa.ValId}
    (mapped : FnLift.rid state r.operand = ok (some slot))
    (binding : state.regs.val[slot.val]? = some (some id)) :
    FnLift.read state input r.operand index = ok (.Ok id, state) := by
  cases r <;> simp only [Register.operand] at mapped ⊢
  · simp only [FnLift.read, mapped, bind_ok, LiftRegisters.read_register state input index binding]
  · simp only [FnLift.read, mapped, bind_ok, LiftRegisters.read_register state input index binding]

/-- Writing an X or Y register sets its compiler slot. -/
theorem write_bound_register (state : FnLift) (input : LiftInput) (index : Usize)
    {r : Register} {slot : U32} (id : ssa.ValId)
    (mapped : FnLift.rid state r.operand = ok (some slot))
    (inside : slot.val < state.regs.val.length) :
    ∃ regs : alloc.vec.Vec (Option ssa.ValId),
      FnLift.write state input r.operand id index = ok (.Ok (), { state with regs }) ∧
      regs.val = state.regs.val.set slot.val (some id) := by
  cases r with
  | x register =>
    have same : register = slot := Option.some.inj (Result.ok_injective mapped)
    subst slot
    exact LiftRegisters.write_x_register state input index register id inside
  | y register =>
    simp only [Register.operand, FnLift.rid] at mapped
    obtain ⟨address, computed, resolved⟩ := (bind_eq_ok _ _ _).mp mapped
    have same : address = slot := Option.some.inj (Result.ok_injective resolved)
    subst address
    exact write_y_register state input index id computed inside

private theorem rid_slot' {state : FnLift} {r : Register} {slot : U32}
    (run : FnLift.rid state r.operand = ok (some slot)) : slot.val = r.liftSlot state := by
  cases r with
  | x index =>
    simp [Register.operand, FnLift.rid] at run
    simp [Register.liftSlot, run]
  | y index =>
    simp only [Register.operand, FnLift.rid] at run
    obtain ⟨address, computed, resolved⟩ := (bind_eq_ok _ _ _).mp run
    have same : address = slot := Option.some.inj (Result.ok_injective resolved)
    subst address
    have shape := UScalar.add_equiv state.lay.nx index
    rw [computed] at shape
    exact shape.2.1

private theorem slot_injective' {state : FnLift} {a b : Register}
    (aRange : a.inRange state) (bRange : b.inRange state) (bSafe : b.unaliased state) :
    (a.liftSlot state = b.liftSlot state → a = b) ∧ (a.beamSlot = b.beamSlot → a = b) := by
  cases a <;> cases b <;>
    simp only [Register.liftSlot, Register.beamSlot, Register.inRange, Register.unaliased] at *
  all_goals constructor <;> intro equal
  all_goals first
    | congr
      exact UScalar.eq_of_val_eq (by omega)
    | omega

/-- The F-bank half of `RegistersAgree`. -/
private def FloatAgree (state : FnLift) (entry : List ssa.ValId) (source target : RegFile) : Prop :=
  (∀ i < state.lay.nf.val, ∀ id,
    state.regs.val[state.lay.nx.val + state.lay.ny.val + i]? = some (some id) →
    source (2049 + i) = target (CoreToFullSsa.slot entry id)) ∧
  (∀ i < state.lay.nf.val, ∀ id,
    state.regs.val[state.lay.nx.val + state.lay.ny.val + i]? = some (some id) →
    (source (2049 + i)).isSome)

private theorem registers_agree_iff' {state : FnLift} {entry : List ssa.ValId}
    {source target : RegFile} :
    RegistersAgree state entry source target ↔
      (∀ r : Register, r.inRange state → ∀ id,
        state.regs.val[r.liftSlot state]? = some (some id) →
        source r.beamSlot = target (CoreToFullSsa.slot entry id) ∧ (source r.beamSlot).isSome) ∧
      FloatAgree state entry source target := by
  constructor
  · intro agree
    refine ⟨fun r h id read => ?_, agree.f_agree, agree.f_defined⟩
    cases r with
    | x index => exact ⟨agree.x_agree index.val h id read, agree.x_defined index.val h id read⟩
    | y index => exact ⟨agree.y_agree index.val h id read, agree.y_defined index.val h id read⟩
  · rintro ⟨agree, fs, dfs⟩
    have xAt : ∀ i < state.lay.nx.val, ∀ id, state.regs.val[i]? = some (some id) →
        source i = target (CoreToFullSsa.slot entry id) ∧ (source i).isSome := by
      intro i inside id read
      let index := UScalar.ofNatCore (ty := .U32) i (by
        have bound := state.lay.nx.bv.isLt
        exact Nat.lt_trans inside bound)
      exact agree (.x index) inside id read
    have yAt : ∀ i < state.lay.ny.val, ∀ id, state.regs.val[state.lay.nx.val + i]? = some (some id) →
        source (1024 + i) = target (CoreToFullSsa.slot entry id) ∧ (source (1024 + i)).isSome := by
      intro i inside id read
      let index := UScalar.ofNatCore (ty := .U32) i (by
        have bound := state.lay.ny.bv.isLt
        exact Nat.lt_trans inside bound)
      exact agree (.y index) inside id read
    exact ⟨fun i inside id read => (xAt i inside id read).1, fun i inside id read => (yAt i inside id read).1,
      fun i inside id read => (xAt i inside id read).2, fun i inside id read => (yAt i inside id read).2, fs, dfs⟩

/-- **SWAP across either register bank**: the dispatch exchanges the two compiler bindings, and
the agreement holds for the reference machine's ordered writes (the first operand gets the
second's value, then the second gets the first's). -/
theorem frame_swap_registers (source target : RegFile)
    (state : FnLift) (input : LiftInput) (index block : Usize) (entry : List ssa.ValId)
    {ins : beam.BeamInstr} {a b : Register} {aSlot bSlot : U32}
    {ida idb : ssa.ValId} {va vb : FullVal}
    (atIndex : input.m.code.val[index.val]? = some ins) (opcode : ins.opcode = 169#u16)
    (arguments : ins.args.val = [a.operand, b.operand])
    (aRange : a.inRange state) (bRange : b.inRange state)
    (aSafe : a.unaliased state) (bSafe : b.unaliased state)
    (aMapped : FnLift.rid state a.operand = ok (some aSlot))
    (bMapped : FnLift.rid state b.operand = ok (some bSlot))
    (aBinding : state.regs.val[aSlot.val]? = some (some ida))
    (bBinding : state.regs.val[bSlot.val]? = some (some idb))
    (aInside : aSlot.val < state.regs.val.length) (bInside : bSlot.val < state.regs.val.length)
    (aRead : source a.beamSlot = some va) (bRead : source b.beamSlot = some vb)
    (agree : RegistersAgree state entry source target) :
    ∃ after,
      FnLift.lift_instr state input index block = ok (.Ok 0#usize, after) ∧
      after = { state with regs := after.regs } ∧
      after.regs.val.length = state.regs.val.length ∧
      RegistersAgree after entry ((source.write a.beamSlot vb).write b.beamSlot va) target := by
  have readA := read_bound_register state input index aMapped aBinding
  have readB := read_bound_register state input index bMapped bBinding
  obtain ⟨regs1, writeA, contents1⟩ := write_bound_register state input index idb aMapped aInside
  have bMapped1 : FnLift.rid { state with regs := regs1 } b.operand = ok (some bSlot) := by
    cases b <;> simpa [Register.operand, FnLift.rid] using bMapped
  have bInside1 : bSlot.val < ({ state with regs := regs1 } : FnLift).regs.val.length := by
    simpa [contents1] using bInside
  obtain ⟨regs2, writeB, contents2⟩ :=
    write_bound_register { state with regs := regs1 } input index ida bMapped1 bInside1
  refine ⟨{ state with regs := regs2 },
    swap_dispatch state state state { state with regs := regs1 } _ input index block atIndex opcode
      arguments readA readB writeA writeB, rfl, by simp [contents2, contents1], ?_⟩
  have aIndex := rid_slot' aMapped
  have bIndex := rid_slot' bMapped
  have related := (registers_agree_iff'.mp agree).1
  have floatBefore := (registers_agree_iff'.mp agree).2
  have aData : target (CoreToFullSsa.slot entry ida) = some va := by
    rw [aIndex] at aBinding
    exact (related a aRange ida aBinding).1.symm.trans aRead
  have bData : target (CoreToFullSsa.slot entry idb) = some vb := by
    rw [bIndex] at bBinding
    exact (related b bRange idb bBinding).1.symm.trans bRead
  apply registers_agree_iff'.mpr
  refine ⟨?_, ?_⟩
  rotate_left
  · -- The F bank: both operands are X or Y registers, below both F ranges.
    have liftBelow : ∀ r : Register, r.inRange state → r.liftSlot state < state.lay.nx.val + state.lay.ny.val := by
      intro r range
      cases r <;> simp only [Register.liftSlot, Register.inRange] at range ⊢ <;> omega
    have aBelow := liftBelow a aRange
    have bBelow := liftBelow b bRange
    have aBeam := Register.unaliased_below_float aSafe
    have bBeam := Register.unaliased_below_float bSafe
    refine ⟨fun i bounded valueId nextBinding => ?_, fun i bounded valueId nextBinding => ?_⟩ <;>
    · change regs2.val[state.lay.nx.val + state.lay.ny.val + i]? = some (some valueId) at nextBinding
      rw [contents2] at nextBinding
      change (List.set regs1.val bSlot.val (some ida))[_]? = _ at nextBinding
      rw [contents1, bIndex, aIndex, List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
        at nextBinding
      simp only [RegFile.write, ite_eq_right (show b.beamSlot ≠ 2049 + i by omega),
        ite_eq_right (show a.beamSlot ≠ 2049 + i by omega)]
      first
        | exact floatBefore.1 i bounded valueId nextBinding
        | exact floatBefore.2 i bounded valueId nextBinding
  intro register bounded valueId nextBinding
  have inRange : register.inRange state := by cases register <;> exact bounded
  have sameSlot : register.liftSlot { state with regs := regs2 } = register.liftSlot state := by
    cases register <;> rfl
  change regs2.val[register.liftSlot { state with regs := regs2 }]? = some (some valueId) at nextBinding
  rw [sameSlot, contents2] at nextBinding
  change (List.set regs1.val bSlot.val (some ida))[register.liftSlot state]? = _ at nextBinding
  rw [contents1, bIndex, aIndex] at nextBinding
  rw [aIndex] at aInside
  rw [bIndex] at bInside
  by_cases isB : register = b
  · subst register
    rw [List.getElem?_set_self (by simpa using bInside)] at nextBinding
    have same := Option.some.inj (Option.some.inj nextBinding)
    subst valueId
    simp [RegFile.write, aData]
  · have bInj := slot_injective' inRange bRange bSafe
    rw [List.getElem?_set_ne (fun h => isB (bInj.1 h.symm))] at nextBinding
    have otherB : b.beamSlot ≠ register.beamSlot := fun h => isB (bInj.2 h.symm)
    simp only [RegFile.write, ite_eq_right otherB]
    by_cases isA : register = a
    · subst register
      rw [List.getElem?_set_self aInside] at nextBinding
      have same := Option.some.inj (Option.some.inj nextBinding)
      subst valueId
      simp [bData]
    · have aInj := slot_injective' inRange aRange aSafe
      rw [List.getElem?_set_ne (fun h => isA (aInj.1 h.symm))] at nextBinding
      have otherA : a.beamSlot ≠ register.beamSlot := fun h => isA (aInj.2 h.symm)
      simp only [ite_eq_right otherA]
      exact related register inRange valueId nextBinding

set_option maxHeartbeats 800000 in
/-- **A successful SWAP dispatch reads both operands** (in order, from the dispatch state). -/
theorem swap_parts {state after : FnLift} {input : LiftInput} {ins : beam.BeamInstr}
    {index block skip : Usize}
    (found : input.m.code.val[index.val]? = some ins) (opcode : ins.opcode = 169#u16)
    (run : FnLift.lift_instr state input index block = ok (.Ok skip, after)) :
    ∃ (a b : beam.BeamArg) (x y : ssa.ValId) (first second : FnLift),
      Slice.index_usize (alloc.vec.Vec.deref ins.args) 0#usize = ok a ∧
      Slice.index_usize (alloc.vec.Vec.deref ins.args) 1#usize = ok b ∧
      FnLift.read state input a index = ok (.Ok x, first) ∧
      FnLift.read first input b index = ok (.Ok y, second) := by
  have indexed := LiftRegisters.indexed_of_getElem? input.m.code index ins found
  rw [FnLift.lift_instr, indexed, bind_ok, opcode] at run
  change (do
    let (r, self1) ← FnLift.lift_data state input (alloc.vec.Vec.deref ins.args) 169#u16 index
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      ok (core.result.Result.Ok 0#usize, self1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          Std.Usize (core.convert.FromSame _) residual
      ok (r1, self1)) = _ at run
  obtain ⟨⟨dataResult, dataState⟩, data, run⟩ := (bind_eq_ok _ _ _).mp run
  cases dataResult with
  | Err err =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok u =>
    unfold FnLift.lift_data at data
    change (do
      let ba ← Slice.index_usize (alloc.vec.Vec.deref ins.args) 0#usize
      let (r, self1) ← FnLift.read state input ba index
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let ba1 ← Slice.index_usize (alloc.vec.Vec.deref ins.args) 1#usize
        let (r1, self2) ← FnLift.read self1 input ba1 index
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let (r2, self3) ← FnLift.write self2 input ba val1 index
          let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
          match cf2 with
          | core.ops.control_flow.ControlFlow.Continue _ =>
            let (r3, self4) ← FnLift.write self3 input ba1 val index
            let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
            match cf3 with
            | core.ops.control_flow.ControlFlow.Continue _ =>
              ok (core.result.Result.Ok (), self4)
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r4 ←
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                  Unit (core.convert.FromSame _) residual
              ok (r4, self4)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r3 ←
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                Unit (core.convert.FromSame _) residual
            ok (r3, self3)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r2 ←
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              Unit (core.convert.FromSame _) residual
          ok (r2, self2)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ←
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            Unit (core.convert.FromSame _) residual
        ok (r1, self1)) = _ at data
    obtain ⟨a, aAt, data⟩ := (bind_eq_ok _ _ _).mp data
    obtain ⟨⟨r, first⟩, readA, data⟩ := (bind_eq_ok _ _ _).mp data
    cases r with
    | Err err =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at data
    | Ok x =>
      change Std.bind (core.result.Result.Insts.CoreOpsTry.branch
        (core.result.Result.Ok (E := beamc_core.CompileError) x)) _ = _ at data
      rw [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at data
      obtain ⟨b, bAt, data⟩ := (bind_eq_ok _ _ _).mp data
      obtain ⟨⟨r, second⟩, readB, data⟩ := (bind_eq_ok _ _ _).mp data
      cases r with
      | Err err =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at data
      | Ok y => exact ⟨a, b, x, y, first, second, aAt, bAt, readA, readB⟩

/-! ## `trim` (136) -/

theorem saturating_add_val (x y : U32) :
    (core.num.U32.saturating_add x y).val = min U32.max (x.val + y.val) := by
  have hm : UScalar.max UScalarTy.U32 = U32.max := by
    first | exact UScalar.max_UScalarTy_U32_eq | rfl | simp [U32.max]
  have bound : min U32.max (x.val + y.val) < 2 ^ 32 := by rw [U32.max_eq]; omega
  simp only [core.num.U32.saturating_add, UScalar.saturating_add, UScalar.val, BitVec.toNat_ofNat, hm]
  rw [Nat.mod_eq_of_lt (by simpa [UScalarTy.numBits] using bound)]

/-- The production Y shift of `trim N`: Y slot `i` gets the old Y slot `i + N` when that is still
below `ny`, nothing otherwise; every other slot is unchanged. -/
theorem trim_shift (regs : alloc.vec.Vec (Option ssa.ValId)) (nx ny n : U32)
    {v : alloc.vec.Vec (Option ssa.ValId)}
    (size : nx.val + ny.val ≤ regs.val.length) (fits : nx.val + ny.val ≤ U32.max)
    (run : FnLift.lift_stack_loop nx regs n ny 0#u32 = ok v) :
    v.val.length = regs.val.length ∧
    (∀ i, i < nx.val ∨ nx.val + ny.val ≤ i → v.val[i]? = regs.val[i]?) ∧
    (∀ y < ny.val, v.val[nx.val + y]? =
      if y + n.val < ny.val then regs.val[nx.val + (y + n.val)]? else some none) := by
  let Invariant (cursor : alloc.vec.Vec (Option ssa.ValId) × U32) :=
    let current := cursor.1
    let y := cursor.2.val
    y ≤ ny.val ∧ current.val.length = regs.val.length ∧
      (∀ i, i < nx.val ∨ nx.val + y ≤ i → current.val[i]? = regs.val[i]?) ∧
      (∀ j < y, current.val[nx.val + j]? =
        if j + n.val < ny.val then regs.val[nx.val + (j + n.val)]? else some none)
  let Post (out : alloc.vec.Vec (Option ssa.ValId)) :=
    out.val.length = regs.val.length ∧
    (∀ i, i < nx.val ∨ nx.val + ny.val ≤ i → out.val[i]? = regs.val[i]?) ∧
    (∀ y < ny.val, out.val[nx.val + y]? =
      if y + n.val < ny.val then regs.val[nx.val + (y + n.val)]? else some none)
  have hmax := U32.max_eq
  unfold FnLift.lift_stack_loop at run
  refine BeamcProofs.Opt.Escape.loop_success
    (fun (c : alloc.vec.Vec (Option ssa.ValId) × U32) => FnLift.lift_stack_loop.body nx n ny c.1 c.2)
    Invariant Post ?_ ?_ (regs, 0#u32) v ?_ run
  · rintro ⟨current, y⟩ next ⟨within, len, fixed, prefixOk⟩ step
    dsimp only at within len fixed prefixOk
    simp only [FnLift.lift_stack_loop.body] at step
    split at step
    · rename_i lt
      have ylt : y.val < ny.val := lt
      obtain ⟨src, srcEq, step⟩ := (bind_eq_ok _ _ _).mp step
      have srcVal : src.val = min U32.max (y.val + n.val) := by
        have e : core.num.U32.saturating_add y n = src := by simpa [lift] using srcEq
        rw [← e]; exact saturating_add_val y n
      obtain ⟨value, valueEq, step⟩ := (bind_eq_ok _ _ _).mp step
      have valueIs : value = if y.val + n.val < ny.val then
          (regs.val[nx.val + (y.val + n.val)]?).getD none else none := by
        split at valueEq
        · rename_i inside
          have inside' : src.val < ny.val := inside
          have srcIs : src.val = y.val + n.val := by
            have small := inside'
            rw [srcVal] at small
            rw [srcVal]; have := U32.max_eq; omega
          obtain ⟨i1, i1Eq, valueEq⟩ := (bind_eq_ok _ _ _).mp valueEq
          obtain ⟨i2, i2Eq, valueEq⟩ := (bind_eq_ok _ _ _).mp valueEq
          have i1v : i1.val = nx.val + src.val := by
            have e := UScalar.add_equiv nx src; rw [i1Eq] at e; exact e.2.1
          have i2v : i2.val = nx.val + src.val := by
            have e : UScalar.cast .Usize i1 = i2 := by simpa [lift] using i2Eq
            rw [← e, cast_usize, i1v]
          obtain ⟨hi, valueAt⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ valueEq
          have valueOpt : current.val[i2.val]? = some value := by
            rw [valueAt]; exact List.getElem?_eq_getElem hi
          rw [i2v] at valueOpt
          rw [if_pos (by omega)]
          have keep := fixed (nx.val + src.val) (.inr (by omega))
          rw [← srcIs, ← keep, valueOpt]
          rfl
        · rename_i outside
          have outside' : ¬ src.val < ny.val := outside
          rw [if_neg (by rw [srcVal] at outside'; have := U32.max_eq; omega)]
          exact (Result.ok_injective valueEq).symm
      obtain ⟨i1, i1Eq, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨i2, i2Eq, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨_, back⟩, backEq, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨y1, y1Eq, step⟩ := (bind_eq_ok _ _ _).mp step
      have nextEq := Result.ok_injective step
      simp only [cont.injEq] at nextEq
      subst nextEq
      have i1v : i1.val = nx.val + y.val := by
        have e := UScalar.add_equiv nx y; rw [i1Eq] at e; exact e.2.1
      have i2v : i2.val = nx.val + y.val := by
        have e : UScalar.cast .Usize i1 = i2 := by simpa [lift] using i2Eq
        rw [← e, cast_usize, i1v]
      obtain ⟨inside, _, rfl⟩ := BeamcProofs.Opt.Escape.vidx_mut_ok _ _ _ _ backEq
      have y1v : y1.val = y.val + 1 := by
        have e := UScalar.add_equiv y 1#u32; rw [y1Eq] at e; simpa using e.2.1
      refine ⟨by change y1.val ≤ ny.val; omega, ?_, ?_, ?_⟩
      · simpa only [alloc.vec.Vec.set_val_eq, List.length_set] using len
      · intro i outside
        change i < nx.val ∨ nx.val + y1.val ≤ i at outside
        change ((current.set i2 value).val)[i]? = _
        rw [alloc.vec.Vec.set_val_eq, i2v, List.getElem?_set_ne (by omega)]
        exact fixed i (by omega)
      · intro j before
        change j < y1.val at before
        change ((current.set i2 value).val)[nx.val + j]? = _
        rw [alloc.vec.Vec.set_val_eq, i2v]
        rw [i2v] at inside
        by_cases last : j = y.val
        · subst last
          rw [List.getElem?_set_self inside, valueIs]
          split
          · rename_i inside2
            rw [List.getElem?_eq_getElem (by omega)]
            rfl
          · rfl
        · rw [List.getElem?_set_ne (by omega)]
          exact prefixOk j (by omega)
    · rename_i atEnd
      simp at step
  · rintro ⟨current, y⟩ out ⟨within, len, fixed, prefixOk⟩ step
    dsimp only at within len fixed prefixOk
    simp only [FnLift.lift_stack_loop.body] at step
    split at step
    · simp [bind_eq_ok] at step
    · rename_i atEnd
      have yEq : y.val = ny.val := by have : ¬ y.val < ny.val := atEnd; omega
      have outEq := Result.ok_injective step
      simp only [done.injEq] at outEq
      subst outEq
      refine ⟨len, fun i outside => fixed i (by rw [yEq]; exact outside), fun j inside => ?_⟩
      exact prefixOk j (by omega)
  · refine ⟨by simp, rfl, fun i _ => rfl, fun j inside => by simp at inside⟩

/-- Fresh analysis of `trim`: no handler push or pop. -/
theorem trim_effect_fields {state : FnLift} {input : LiftInput} {index : Usize}
    {ins : beam.BeamInstr} {effect : BeamcCore.Lift.ssa.lift.Eff} {count remaining : U64}
    (atIndex : input.m.code.val[index.val]? = some ins) (opcode : ins.opcode = 136#u16)
    (operands : ins.args.val = [.Unsigned count, .Unsigned remaining])
    (run : FnLift.effect_of state input index = ok (.Ok effect)) :
    effect.push = none ∧ effect.pop = none ∧ effect.trim = UScalar.cast .U32 count := by
  have indexed := LiftRegisters.indexed_of_getElem? input.m.code index ins atIndex
  have shape : FnLift.effect_of state input index = (do
      let e ← BeamcCore.Lift.ssa.lift.Eff.new
      let ba ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice beam.BeamArg) ins.args 0#usize
      let i ← BeamcCore.Lift.ssa.lift.uval ba
      let i1 ← lift (UScalar.cast .U32 i)
      ok (core.result.Result.Ok { e with trim := i1 })) := by
    rw [FnLift.effect_of, indexed, bind_ok, opcode]
    rfl
  rw [shape, BeamcCore.Lift.ssa.lift.Eff.new, bind_ok] at run
  obtain ⟨ba, baAt, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨c, cAt, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨c1, cast, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain rfl := (core.result.Result.Ok.inj (Result.ok_injective run)).symm
  obtain ⟨inside, baEq⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ baAt
  have baSome : ins.args.val[(0#usize : Usize).val]? = some ba := by rw [List.getElem?_eq_getElem inside, baEq]
  rw [operands] at baSome
  simp at baSome
  subst baSome
  have cIs : c = count := by
    simp [BeamcCore.Lift.ssa.lift.uval] at cAt
    exact cAt.symm
  subst cIs
  have castIs : c1 = UScalar.cast .U32 c := (Result.ok_injective cast).symm
  exact ⟨rfl, rfl, castIs⟩

theorem computed_trim_effect_fields {state after : FnLift} {input : LiftInput} {index : Usize}
    {ins : beam.BeamInstr} {effect : BeamcCore.Lift.ssa.lift.Eff} {count remaining : U64}
    (empty : state.effs.val = [])
    (atIndex : input.m.code.val[index.val]? = some ins)
    (opcode : ins.opcode = 136#u16)
    (operands : ins.args.val = [.Unsigned count, .Unsigned remaining])
    (computed : FnLift.compute_effects state input = ok (.Ok (), after))
    (read : FnLift.eff after index = ok effect) :
    effect.push = none ∧ effect.pop = none ∧ effect.trim = UScalar.cast .U32 count := by
  unfold FnLift.compute_effects at computed
  obtain ⟨⟨status, rows⟩, calculate, computed⟩ := (bind_eq_ok _ _ _).mp computed
  obtain ⟨statusEq, afterEq⟩ := Prod.mk.inj (Result.ok_injective computed)
  subst status after
  unfold FnLift.eff at read
  obtain ⟨relative, subtract, read⟩ := (bind_eq_ok _ _ _).mp read
  have diff := UScalar.sub_equiv index state.fi.start
  rw [subtract] at diff
  have indexAt : index.val = relative.val + state.fi.start.val := diff.2.1
  obtain ⟨inside, found⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ read
  have rowAt : rows.val[relative.val]? = some effect := by
    rw [List.getElem?_eq_getElem inside, found]
  let Shape (table : alloc.vec.Vec BeamcCore.Lift.ssa.lift.Eff) :=
    ∀ e, table.val[relative.val]? = some e → e.push = none ∧ e.pop = none ∧ e.trim = UScalar.cast .U32 count
  let Cursor := alloc.vec.Vec BeamcCore.Lift.ssa.lift.Eff × Usize
  let Inv (cursor : Cursor) := cursor.2.val = cursor.1.val.length + state.fi.start.val ∧ Shape cursor.1
  let Post (out : core.result.Result Unit CompileError × alloc.vec.Vec BeamcCore.Lift.ssa.lift.Eff) :=
    out.1 = .Ok () → Shape out.2
  unfold FnLift.compute_effects_loop at calculate
  refine (BeamcProofs.Opt.Escape.loop_success _ Inv Post ?_ ?_ _ _ ?_ calculate) rfl effect rowAt
  · rintro ⟨past, i⟩ next ⟨location, previous⟩ step
    change i.val = past.val.length + state.fi.start.val at location
    simp only [FnLift.compute_effects_loop.body] at step
    split at step
    · obtain ⟨status, analyzed, step⟩ := (bind_eq_ok _ _ _).mp step
      cases status with
      | Err err =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at step
      | Ok row =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at step
        obtain ⟨appended, push, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨advanced, advance, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain rfl := (ControlFlow.cont.inj (Result.ok_injective step)).symm
        have appendedRows := BeamcProofs.Ssa.push_ok _ _ _ push
        have nextIndex := BeamcProofs.Ssa.add1_ok _ _ advance
        refine ⟨?_, ?_⟩
        · change advanced.val = appended.val.length + state.fi.start.val
          rw [appendedRows, List.length_append, nextIndex]
          simp only [List.length_singleton]
          omega
        · intro e found
          change appended.val[relative.val]? = some e at found
          rw [appendedRows] at found
          by_cases old : relative.val < past.val.length
          · rw [List.getElem?_append_left old] at found
            exact previous e found
          · rw [List.getElem?_append_right (Nat.le_of_not_gt old)] at found
            have equal : relative.val = past.val.length := by
              have bound := List.getElem?_eq_some_iff.mp found
              have : relative.val - past.val.length < 1 := bound.1
              omega
            rw [equal, Nat.sub_self] at found
            obtain rfl := (Option.some.inj found).symm
            have currentEq : i = index := UScalar.eq_of_val_eq (by omega)
            subst i
            exact trim_effect_fields atIndex opcode operands analyzed
    · cases Result.ok_injective step
  · rintro ⟨past, i⟩ out ⟨_, previous⟩ step success
    simp only [FnLift.compute_effects_loop.body] at step
    split at step
    · obtain ⟨status, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases status with
      | Err err =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at step
        subst out
        cases success
      | Ok row =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
    · obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
      exact previous
  · refine ⟨by simp [empty], ?_⟩
    intro e found
    change state.effs.val[relative.val]? = some e at found
    simp [empty] at found


set_option maxHeartbeats 800000 in
/-- **A successful `trim` dispatch**: the Y shift loop on the actual layout, then the handler
stack effect; no bytecode skipped. -/
theorem trim_parts {state after : FnLift} {input : LiftInput} {ins : beam.BeamInstr}
    {index block skip : Usize}
    (found : input.m.code.val[index.val]? = some ins) (opcode : ins.opcode = 136#u16)
    (run : FnLift.lift_instr state input index block = ok (.Ok skip, after)) :
    skip = 0#usize ∧ ∃ (ba : beam.BeamArg) (count : U64) (v : alloc.vec.Vec (Option ssa.ValId)),
      Slice.index_usize (alloc.vec.Vec.deref ins.args) 0#usize = ok ba ∧
      BeamcCore.Lift.ssa.lift.uval ba = ok count ∧
      FnLift.lift_stack_loop state.lay.nx state.regs (UScalar.cast .U32 count) state.lay.ny 0#u32 = ok v ∧
      FnLift.apply_hstack { state with regs := v } input index = ok (.Ok (), after) := by
  have indexed := LiftRegisters.indexed_of_getElem? input.m.code index ins found
  rw [FnLift.lift_instr, indexed, bind_ok, opcode] at run
  change (do
    let (r, self1) ← FnLift.lift_stack state input (alloc.vec.Vec.deref ins.args) 136#u16 index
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
      let ba ← Slice.index_usize (alloc.vec.Vec.deref ins.args) 0#usize
      let i ← BeamcCore.Lift.ssa.lift.uval ba
      let n ← lift (UScalar.cast .U32 i)
      let v ← FnLift.lift_stack_loop state.lay.nx state.regs n state.lay.ny 0#u32
      let (r, self1) ← FnLift.apply_hstack { state with regs := v } input index
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        ok (core.result.Result.Ok (), self1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ←
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            Unit (core.convert.FromSame _) residual
        ok (r1, self1)) = _ at stack
    obtain ⟨ba, baAt, stack⟩ := (bind_eq_ok _ _ _).mp stack
    obtain ⟨count, countAt, stack⟩ := (bind_eq_ok _ _ _).mp stack
    obtain ⟨n, nAt, stack⟩ := (bind_eq_ok _ _ _).mp stack
    have nEq : UScalar.cast .U32 count = n := by simpa [lift] using nAt
    subst nEq
    obtain ⟨v, loopRun, stack⟩ := (bind_eq_ok _ _ _).mp stack
    obtain ⟨⟨r, applied⟩, applyRun, stack⟩ := (bind_eq_ok _ _ _).mp stack
    cases r with
    | Err err =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at stack
    | Ok u =>
      cases u
      simp [core.result.Result.Insts.CoreOpsTry.branch] at stack
      subst stack
      exact ⟨ba, count, v, baAt, countAt, loopRun, applyRun⟩

/-- A handler row after `trim N`: its slot was at least N and drops by N; its target and kind
stay. -/
def TrimmedRow (trim : U32) (row next : U32 × U32 × Bool) : Prop :=
  trim.val ≤ row.1.val ∧ next.1.val = row.1.val - trim.val ∧ next.2 = row.2

private abbrev Rows := alloc.vec.Vec (U32 × U32 × Bool)

/-- `apply_stack`'s trim loop lowers the slot of every row it passes by N, and stops at the first
row whose slot is below N. -/
theorem apply_stack_loop0_trim {stack out : Rows} {trim : U32} {k : Usize}
    (run : FnLift.apply_stack_loop0 stack trim 0#usize = ok (out, k)) :
    out.val.length = stack.val.length ∧ k.val ≤ stack.val.length ∧
      ∀ i, i < k.val → ∀ row next, stack.val[i]? = some row → out.val[i]? = some next →
        TrimmedRow trim row next := by
  let Inv (cursor : Rows × Usize) := cursor.1.val.length = stack.val.length ∧
    cursor.2.val ≤ stack.val.length ∧
    (∀ i, i < cursor.2.val → ∀ row next, stack.val[i]? = some row → cursor.1.val[i]? = some next →
      TrimmedRow trim row next) ∧
    ∀ i, cursor.2.val ≤ i → cursor.1.val[i]? = stack.val[i]?
  let Post (result : Rows × Usize) := result.1.val.length = stack.val.length ∧
    result.2.val ≤ stack.val.length ∧
    ∀ i, i < result.2.val → ∀ row next, stack.val[i]? = some row → result.1.val[i]? = some next →
      TrimmedRow trim row next
  unfold FnLift.apply_stack_loop0 at run
  refine BeamcProofs.Opt.Escape.loop_success _ Inv Post ?_ ?_ _ _ ?_ run
  · rintro ⟨st, j⟩ next ⟨len, within, trimmed, rest⟩ step
    dsimp only at len within trimmed rest
    simp only [FnLift.apply_stack_loop0.body] at step
    split at step
    · rename_i inside
      obtain ⟨⟨slot, _, _⟩, read, step⟩ := (bind_eq_ok _ _ _).mp step
      change (if slot ≥ trim then _ else ok (done (st, j))) = ok (cont next) at step
      split at step
      · rename_i large
        obtain ⟨⟨⟨slot', target, kind⟩, back⟩, mutRead, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨lowered, lowerRun, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨j1, advanced, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain rfl := (ControlFlow.cont.inj (Result.ok_injective step)).symm
        obtain ⟨bound, rowAt⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ read
        obtain ⟨_, itemAt, rfl⟩ := BeamcProofs.Opt.Escape.vidx_mut_ok _ _ _ _ mutRead
        have sameSlot : slot' = slot := by
          have := itemAt.trans rowAt.symm
          exact (Prod.mk.inj this).1
        subst sameSlot
        have nextIndex := BeamcProofs.Ssa.add1_ok _ _ advanced
        have lowerVal : lowered.val = slot'.val - trim.val := by
          have := UScalar.sub_equiv slot' trim
          rw [lowerRun] at this
          simp at this
          scalar_tac
        have largeVal : trim.val ≤ slot'.val := by scalar_tac
        have stackAt : stack.val[j.val]? = st.val[j.val]? := (rest j.val (le_refl _)).symm
        have lenVal : j.val < st.val.length := by
          have : (alloc.vec.Vec.len st).val = st.val.length := by simp [alloc.vec.Vec.len]
          scalar_tac
        refine ⟨?_, ?_, ?_, ?_⟩
        · simp [alloc.vec.Vec.set_val_eq, len]
        · show j1.val ≤ stack.val.length; omega
        · intro i below row next found found'
          change i < j1.val at below
          change (st.set j (lowered, target, kind)).val[i]? = some next at found'
          rw [alloc.vec.Vec.set_val_eq, List.getElem?_set] at found'
          by_cases same : j.val = i
          · subst same
            simp only [lenVal, if_true] at found'
            obtain rfl := (Option.some.inj found').symm
            rw [stackAt, List.getElem?_eq_getElem lenVal, ← itemAt] at found
            obtain rfl := (Option.some.inj found).symm
            exact ⟨largeVal, lowerVal, rfl⟩
          · simp only [same, if_false] at found'
            exact trimmed i (by omega) row next found found'
        · intro i later
          change j1.val ≤ i at later
          change (st.set j (lowered, target, kind)).val[i]? = stack.val[i]?
          rw [alloc.vec.Vec.set_val_eq, List.getElem?_set]
          have : j.val ≠ i := by omega
          simp only [this, if_false]
          exact rest i (by omega)
      · cases Result.ok_injective step
    · cases Result.ok_injective step
  · rintro ⟨st, j⟩ result ⟨len, within, trimmed, _⟩ step
    simp only [FnLift.apply_stack_loop0.body] at step
    split at step
    · obtain ⟨⟨slot, _, _⟩, _, step⟩ := (bind_eq_ok _ _ _).mp step
      change (if slot ≥ trim then _ else ok (done (st, j))) = ok (done result) at step
      split at step
      · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
      · obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
        exact ⟨len, within, trimmed⟩
    · obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
      exact ⟨len, within, trimmed⟩
  · refine ⟨rfl, Nat.zero_le _, fun i below => by simp at below, fun i _ => rfl⟩

/-- **`apply_stack` for `trim N`.** A successful handler-stack update with neither push nor pop
lowers every row's slot by the effect's trim, each slot being at least the trim. -/
theorem apply_stack_trim {stack out : Rows} {effect : BeamcCore.Lift.ssa.lift.Eff}
    (push : effect.push = none) (pop : effect.pop = none)
    (run : FnLift.apply_stack stack effect = ok (true, out)) :
    List.Forall₂ (TrimmedRow effect.trim) stack.val out.val := by
  unfold FnLift.apply_stack at run
  rw [push, pop] at run
  simp only [bind_ok] at run
  split at run
  · obtain ⟨⟨st2, k⟩, loopRun, run⟩ := (bind_eq_ok _ _ _).mp run
    change (if k = alloc.vec.Vec.len st2 then
        (do let b ← alloc.vec.Vec.is_empty st2; ok (b, st2)) else ok (false, st2)) = ok (true, out) at run
    by_cases valid : k = alloc.vec.Vec.len st2
    swap
    · rw [if_neg valid] at run
      cases (Prod.mk.inj (Result.ok_injective run)).1
    rw [if_pos valid] at run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    have whole : k.val = st2.val.length := by
      have : k = alloc.vec.Vec.len st2 := valid
      rw [this]; simp [alloc.vec.Vec.len]
    obtain ⟨len, _, trimmed⟩ := apply_stack_loop0_trim loopRun
    refine List.forall₂_iff_get.mpr ⟨len.symm, fun i h₁ h₂ => ?_⟩
    simp only [List.get_eq_getElem]
    exact trimmed i (by omega) _ _ (List.getElem?_eq_getElem h₁) (List.getElem?_eq_getElem h₂)
  · rename_i zero
    obtain rfl := (Prod.mk.inj (Result.ok_injective run)).2
    have trimZero : effect.trim.val = 0 := by scalar_tac
    refine List.forall₂_same.mpr fun row _ => ⟨by omega, by omega, rfl⟩

/-- **The `trim` register agreement**: the shifted Y bindings agree with the reference machine's
window shift (`LiftGuard.SourceTrim.regs`), X bindings are untouched, given a Y area that fits
the reference Y window. -/
theorem trim_registers (state : FnLift) (entry : List ssa.ValId) (source target : RegFile)
    (n : U32) (count remaining : Nat) (sameCount : n.val = count)
    {v : alloc.vec.Vec (Option ssa.ValId)}
    (fixed : ∀ i, i < state.lay.nx.val ∨ state.lay.nx.val + state.lay.ny.val ≤ i →
      v.val[i]? = state.regs.val[i]?)
    (shifted : ∀ y < state.lay.ny.val, v.val[state.lay.nx.val + y]? =
      if y + n.val < state.lay.ny.val then state.regs.val[state.lay.nx.val + (y + n.val)]? else some none)
    (nyNarrow : state.lay.ny.val ≤ 1024) (xNarrow : state.lay.nx.val ≤ 1024)
    (agree : RegistersAgree state entry source target) :
    RegistersAgree { state with regs := v } entry
      ((BeamcProofs.Sim.BeamToSsa.LiftGuard.SourceTrim.mk count remaining).regs source) target := by
  obtain ⟨xs, ys, dxs, dys, fs, dfs⟩ := agree
  have fAt : ∀ i < state.lay.nf.val, ∀ id,
      v.val[state.lay.nx.val + state.lay.ny.val + i]? = some (some id) →
      state.regs.val[state.lay.nx.val + state.lay.ny.val + i]? = some (some id) ∧
        (BeamcProofs.Sim.BeamToSsa.LiftGuard.SourceTrim.mk count remaining).regs source (2049 + i) =
          source (2049 + i) := by
    intro i inside id read
    rw [fixed _ (.inr (by omega))] at read
    exact ⟨read, BeamcProofs.Sim.BeamToSsa.LiftGuard.SourceTrim.regs_other _ _ (.inr (by omega))⟩
  have xAt : ∀ i < state.lay.nx.val, ∀ id, v.val[i]? = some (some id) →
      state.regs.val[i]? = some (some id) ∧
        (BeamcProofs.Sim.BeamToSsa.LiftGuard.SourceTrim.mk count remaining).regs source i = source i := by
    intro i inside id read
    rw [fixed i (.inl inside)] at read
    exact ⟨read, BeamcProofs.Sim.BeamToSsa.LiftGuard.SourceTrim.regs_other _ _ (.inl (by omega))⟩
  have yAt : ∀ i < state.lay.ny.val, ∀ id, v.val[state.lay.nx.val + i]? = some (some id) →
      i + count < state.lay.ny.val ∧ state.regs.val[state.lay.nx.val + (i + count)]? = some (some id) ∧
        (BeamcProofs.Sim.BeamToSsa.LiftGuard.SourceTrim.mk count remaining).regs source (1024 + i) =
          source (1024 + (i + count)) := by
    intro i inside id read
    rw [shifted i inside] at read
    split at read
    · rename_i within
      rw [sameCount] at within read
      refine ⟨within, read, ?_⟩
      rw [BeamcProofs.Sim.BeamToSsa.LiftGuard.SourceTrim.regs_kept _ _ (by simp only; omega)]
    · cases read
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i inside id read
    obtain ⟨old, same⟩ := xAt i inside id read
    rw [same]
    exact xs i inside id old
  · intro i inside id read
    obtain ⟨within, old, same⟩ := yAt i inside id read
    rw [same]
    exact ys (i + count) within id old
  · intro i inside id read
    obtain ⟨old, same⟩ := xAt i inside id read
    rw [same]
    exact dxs i inside id old
  · intro i inside id read
    obtain ⟨within, old, same⟩ := yAt i inside id read
    rw [same]
    exact dys (i + count) within id old
  · intro i inside id read
    obtain ⟨old, same⟩ := fAt i inside id read
    rw [same]
    exact fs i inside id old
  · intro i inside id read
    obtain ⟨old, same⟩ := fAt i inside id read
    rw [same]
    exact dfs i inside id old

end BeamcProofs.Sim.BeamToSsa.LiftFrame
