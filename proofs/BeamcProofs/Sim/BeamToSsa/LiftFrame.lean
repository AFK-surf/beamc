import BeamcProofs.Sim.BeamToSsa.LiftRegisters
import BeamcProofs.Opt.EscapeLoop
import BeamcProofs.Opt.EscapeCommon
import BeamcProofs.Opt.Extracted.ProgramSimulation

namespace BeamcProofs.Sim.BeamToSsa.LiftFrame

open Aeneas Aeneas.Std Result ControlFlow beamc_core BeamcCore.Opt Spec FullMachine
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok cast_usize)
open BeamcProofs.Opt.Extracted

/-- The reference machine separates the X and Y banks at 1024. The lifter
places the Y bank immediately after the function's actual X range. -/
structure RegistersAgree (state : FnLift) (entry : List ssa.ValId)
    (source target : RegFile) : Prop where
  x_agree : ∀ i < state.lay.nx.val, ∀ id, state.regs.val[i]? = some (some id) →
    source i = target (CoreToFullSsa.slot entry id)
  y_agree : ∀ i < state.lay.ny.val, ∀ id, state.regs.val[state.lay.nx.val + i]? = some (some id) →
    source (1024 + i) = target (CoreToFullSsa.slot entry id)
  /-- A mapped X register holds a value (so an edge argument read from it is defined). -/
  x_defined : ∀ i < state.lay.nx.val, ∀ id, state.regs.val[i]? = some (some id) →
    (source i).isSome
  /-- A mapped Y register holds a value. -/
  y_defined : ∀ i < state.lay.ny.val, ∀ id, state.regs.val[state.lay.nx.val + i]? = some (some id) →
    (source (1024 + i)).isSome
  /-- The F bank: the lifter places it after X and Y, the reference machine at `2049`
  (`Frontend.floatRegister`). -/
  f_agree : ∀ i < state.lay.nf.val, ∀ id,
    state.regs.val[state.lay.nx.val + state.lay.ny.val + i]? = some (some id) →
    source (2049 + i) = target (CoreToFullSsa.slot entry id)
  /-- A mapped F register holds a value. -/
  f_defined : ∀ i < state.lay.nf.val, ∀ id,
    state.regs.val[state.lay.nx.val + state.lay.ny.val + i]? = some (some id) →
    (source (2049 + i)).isSome

/-- `RegistersAgree` reads only a state's register map and layout, so it moves to any state with
the same ones (use it instead of unfolding the structure). -/
theorem RegistersAgree.transport {a b : FnLift} {entry : List ssa.ValId} {source target : RegFile}
    (agree : RegistersAgree a entry source target)
    (regs : b.regs.val = a.regs.val) (lay : b.lay = a.lay) : RegistersAgree b entry source target := by
  obtain ⟨xs, ys, dxs, dys, fs, dfs⟩ := agree
  exact ⟨by rw [regs, lay]; exact xs, by rw [regs, lay]; exact ys,
    by rw [regs, lay]; exact dxs, by rw [regs, lay]; exact dys,
    by rw [regs, lay]; exact fs, by rw [regs, lay]; exact dfs⟩

/-- Mapped ⇒ defined (X bank): a mapped X register holds a value, and the
target slot of its SSA name holds the same value. -/
theorem RegistersAgree.mapped_defined_x {state : FnLift} {entry : List ssa.ValId}
    {source target : RegFile} (agree : RegistersAgree state entry source target)
    {i : Nat} (inside : i < state.lay.nx.val) {id : ssa.ValId}
    (binding : state.regs.val[i]? = some (some id)) :
    ∃ value, source i = some value ∧ target (CoreToFullSsa.slot entry id) = some value := by
  obtain ⟨value, held⟩ := Option.isSome_iff_exists.mp (agree.x_defined i inside id binding)
  exact ⟨value, held, (agree.x_agree i inside id binding).symm.trans held⟩

/-- Mapped ⇒ defined (Y bank): a mapped Y register holds a value, and the
target slot of its SSA name holds the same value. -/
theorem RegistersAgree.mapped_defined_y {state : FnLift} {entry : List ssa.ValId}
    {source target : RegFile} (agree : RegistersAgree state entry source target)
    {i : Nat} (inside : i < state.lay.ny.val) {id : ssa.ValId}
    (binding : state.regs.val[state.lay.nx.val + i]? = some (some id)) :
    ∃ value, source (1024 + i) = some value ∧
      target (CoreToFullSsa.slot entry id) = some value := by
  obtain ⟨value, held⟩ := Option.isSome_iff_exists.mp (agree.y_defined i inside id binding)
  exact ⟨value, held, (agree.y_agree i inside id binding).symm.trans held⟩

/-- Mapped ⇒ defined (F bank): a mapped F register holds a value, and the
target slot of its SSA name holds the same value. -/
theorem RegistersAgree.mapped_defined_f {state : FnLift} {entry : List ssa.ValId}
    {source target : RegFile} (agree : RegistersAgree state entry source target)
    {i : Nat} (inside : i < state.lay.nf.val) {id : ssa.ValId}
    (binding : state.regs.val[state.lay.nx.val + state.lay.ny.val + i]? = some (some id)) :
    ∃ value, source (2049 + i) = some value ∧
      target (CoreToFullSsa.slot entry id) = some value := by
  obtain ⟨value, held⟩ := Option.isSome_iff_exists.mp (agree.f_defined i inside id binding)
  exact ⟨value, held, (agree.f_agree i inside id binding).symm.trans held⟩

theorem read_y_register (state : FnLift) (input : LiftInput) (index : Usize)
    {y slot : U32} {id : ssa.ValId}
    (mapped : state.lay.nx + y = ok slot)
    (binding : state.regs.val[slot.val]? = some (some id)) :
    FnLift.read state input (.YReg y) index = ok (.Ok id, state) := by
  simp only [FnLift.read, FnLift.rid, mapped, bind_ok,
    LiftRegisters.read_register state input index binding]

theorem write_y_register (state : FnLift) (input : LiftInput) (index : Usize)
    {y slot : U32} (id : ssa.ValId)
    (mapped : state.lay.nx + y = ok slot) (inside : slot.val < state.regs.val.length) :
    ∃ regs : alloc.vec.Vec (Option ssa.ValId),
      FnLift.write state input (.YReg y) id index = ok (.Ok (), { state with regs }) ∧
      regs.val = state.regs.val.set slot.val (some id) := by
  obtain ⟨updated, write, shape⟩ :=
    LiftEmission.write_register_binding (alloc.vec.Vec.deref state.regs) slot id (by
      simpa only [BeamcProofs.Ssa.deref_val] using inside)
  refine ⟨⟨updated⟩, ?_, ?_⟩
  · simp only [FnLift.write, FnLift.rid, mapped, lift, bind_ok, alloc.vec.Vec.deref_mut]
    have dereferenced : alloc.vec.Vec.deref state.regs = state.regs.slice := by
      apply Slice.ext
      exact BeamcProofs.Ssa.deref_val state.regs
    rw [dereferenced] at write
    simp [write, bind_ok]
  · simpa only [BeamcProofs.Ssa.deref_val, alloc.vec.Vec.val] using shape

private theorem add_value {left right sum : U32} (run : left + right = ok sum) :
    sum.val = left.val + right.val := by
  have shape := UScalar.add_equiv left right
  rw [run] at shape
  exact shape.2.1

/-- Clearing the actual Y bank drops all its SSA names. The X and F banks,
the generated blocks, the layout and the current block stay intact. -/
theorem kill_y_fields {state after : FnLift} (run : FnLift.kill_y state = ok after) :
    after = { state with regs := after.regs } ∧
    after.regs.val.length = state.regs.val.length ∧
    (∀ i, i < state.lay.nx.val ∨ state.lay.nx.val + state.lay.ny.val ≤ i →
      after.regs.val[i]? = state.regs.val[i]?) ∧
    (∀ y < state.lay.ny.val, after.regs.val[state.lay.nx.val + y]? = some none) := by
  unfold FnLift.kill_y at run
  obtain ⟨out, walked, run⟩ := (bind_eq_ok _ _ _).mp run
  let Invariant (cursor : FnLift × U32) :=
    let current := cursor.1
    let y := cursor.2.val
    current = { state with regs := current.regs } ∧ y ≤ state.lay.ny.val ∧
      current.regs.val.length = state.regs.val.length ∧
      (∀ i, i < state.lay.nx.val ∨ state.lay.nx.val + y ≤ i →
        current.regs.val[i]? = state.regs.val[i]?) ∧
      (∀ i < y, current.regs.val[state.lay.nx.val + i]? = some none)
  let Post out :=
    ∃ final : FnLift, Invariant (final, state.lay.ny) ∧
      FnLift.kill_y_loop.body final final.lay.ny = ok (done out)
  unfold FnLift.kill_y_loop at walked
  have derived := BeamcProofs.Opt.Escape.loop_success
    (fun (s, y) => FnLift.kill_y_loop.body s y) Invariant Post ?_ ?_ _ _ ?_ walked
  · obtain ⟨final, invariant, decoded⟩ := derived
    simp [FnLift.kill_y_loop.body] at decoded
    subst out
    obtain rfl := Result.ok_injective run
    exact ⟨invariant.1, invariant.2.2.1, invariant.2.2.2⟩
  · rintro ⟨current, y⟩ next ⟨same, within, size, fixed, cleared⟩ step
    simp only [FnLift.kill_y_loop.body] at step
    split at step
    · rename_i continues
      obtain ⟨slot, added, step⟩ := (bind_eq_ok _ _ _).mp step
      simp only [lift, bind_ok] at step
      obtain ⟨⟨_, writeBack⟩, indexed, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨successor, incremented, step⟩ := (bind_eq_ok _ _ _).mp step
      have nextEq : next = ({ current with regs := writeBack none }, successor) := by simpa using step.symm
      subst next
      obtain ⟨inside, _, rfl⟩ := BeamcProofs.Opt.Escape.vidx_mut_ok _ _ _ _ indexed
      have xSize : current.lay.nx = state.lay.nx := congrArg (·.lay.nx) same
      have ySize : current.lay.ny = state.lay.ny := congrArg (·.lay.ny) same
      have address : (UScalar.cast .Usize slot).val = state.lay.nx.val + y.val := by
        rw [cast_usize, add_value added, xSize]
      have advance := add_value incremented
      have beforeEnd : y.val < state.lay.ny.val := by
        rw [ySize] at continues
        exact continues
      change successor.val = y.val + 1 at advance
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · exact congrArg (fun (s : FnLift) => { s with regs := current.regs.set (UScalar.cast .Usize slot) none }) same
      · change successor.val ≤ state.lay.ny.val
        omega
      · simpa only [alloc.vec.Vec.set_val_eq, List.length_set] using size
      · intro i outside
        change i < state.lay.nx.val ∨ state.lay.nx.val + successor.val ≤ i at outside
        change ((current.regs.set (UScalar.cast .Usize slot) none).val)[i]? = _
        rw [alloc.vec.Vec.set_val_eq, address, List.getElem?_set_ne (by omega)]
        exact fixed i (show i < state.lay.nx.val ∨ state.lay.nx.val + y.val ≤ i by omega)
      · intro i before
        change i < successor.val at before
        change ((current.regs.set (UScalar.cast .Usize slot) none).val)[state.lay.nx.val + i]? = _
        rw [alloc.vec.Vec.set_val_eq, address]
        rw [address] at inside
        by_cases last : i = y.val
        · rw [last, List.getElem?_set_self inside]
        · rw [List.getElem?_set_ne (by omega)]
          exact cleared i (show i < y.val by omega)
    · simp at step
  · rintro ⟨current, y⟩ out ⟨same, within, size, fixed, cleared⟩ step
    have ySize : current.lay.ny = state.lay.ny := congrArg (·.lay.ny) same
    simp only [FnLift.kill_y_loop.body] at step
    split at step
    · simp [bind_eq_ok] at step
    · rename_i atEnd
      have cursor : y = state.lay.ny := by
        apply UScalar.eq_of_val_eq
        change y.val ≤ state.lay.ny.val at within
        rw [ySize] at atEnd
        have lower : state.lay.ny.val ≤ y.val := Nat.le_of_not_gt atEnd
        omega
      subst y
      exact ⟨current, ⟨same, within, size, fixed, cleared⟩,
        by simpa [FnLift.kill_y_loop.body, ySize] using step⟩
  · simp [Invariant]

theorem clobber_x_fields {state after : FnLift} (run : FnLift.clobber_x state = ok after) :
    after = { state with regs := after.regs } ∧
    after.regs.val.length = state.regs.val.length ∧
    (∀ i, state.lay.nx.val ≤ i → after.regs.val[i]? = state.regs.val[i]?) ∧
    (∀ i < state.lay.nx.val, after.regs.val[i]? = some none) := by
  unfold FnLift.clobber_x at run
  obtain ⟨out, walked, run⟩ := (bind_eq_ok _ _ _).mp run
  let inv (cursor : FnLift × U32) :=
    let (current, r) := cursor
    current = { state with regs := current.regs } ∧ r.val ≤ state.lay.nx.val ∧
      current.regs.val.length = state.regs.val.length ∧
      (∀ i, r.val ≤ i → current.regs.val[i]? = state.regs.val[i]?) ∧
      (∀ i < r.val, current.regs.val[i]? = some none)
  let Post out := ∃ final : FnLift, inv (final, state.lay.nx) ∧
    FnLift.clobber_x_loop.body final final.lay.nx = ok (done out)
  unfold FnLift.clobber_x_loop at walked
  have derived := BeamcProofs.Opt.Escape.loop_success
    (fun (current, r) => FnLift.clobber_x_loop.body current r) inv Post ?_ ?_ _ _ ?_ walked
  · obtain ⟨final, fields, decoded⟩ := derived
    simp [FnLift.clobber_x_loop.body] at decoded
    subst out
    obtain rfl := Result.ok_injective run
    exact ⟨fields.1, fields.2.2.1, fields.2.2.2⟩
  · rintro ⟨current, r⟩ next ⟨similar, bounded, sized, before, cleared⟩ step
    simp only [FnLift.clobber_x_loop.body] at step
    split at step
    · rename_i continues
      simp only [lift, bind_ok] at step
      obtain ⟨⟨_, put⟩, indexed, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨r', increment, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨inside, _, rfl⟩ := BeamcProofs.Opt.Escape.vidx_mut_ok _ _ _ _ indexed
      have nextEq := Result.ok_injective step
      cases nextEq
      have advance := add_value increment
      change r'.val = r.val + 1 at advance
      have matching : current.lay.nx = state.lay.nx := congrArg (·.lay.nx) similar
      rw [matching] at continues
      have prior : r.val < state.lay.nx.val := continues
      rw [cast_usize] at inside
      refine ⟨congrArg (fun (s : FnLift) =>
        { s with regs := current.regs.set (UScalar.cast .Usize r) none }) similar, by omega, ?_, ?_, ?_⟩
      · simpa only [alloc.vec.Vec.set_val_eq, List.length_set] using sized
      · intro i later
        change r'.val ≤ i at later
        change ((current.regs.set (UScalar.cast .Usize r) none).val)[i]? = _
        rw [alloc.vec.Vec.set_val_eq, cast_usize, List.getElem?_set_ne (by omega)]
        exact before i (by omega)
      · intro i earlier
        change i < r'.val at earlier
        change ((current.regs.set (UScalar.cast .Usize r) none).val)[i]? = _
        rw [alloc.vec.Vec.set_val_eq, cast_usize]
        by_cases last : i = r.val
        · rw [last, List.getElem?_set_self inside]
        · rw [List.getElem?_set_ne (by omega)]
          exact cleared i (by omega)
    · simp at step
  · rintro ⟨current, r⟩ out ⟨similar, bounded, sized, before, cleared⟩ step
    have matching : current.lay.nx = state.lay.nx := congrArg (·.lay.nx) similar
    simp only [FnLift.clobber_x_loop.body] at step
    split at step
    · simp [bind_eq_ok] at step
    · rename_i atEnd
      have cursor : r = state.lay.nx := by
        apply UScalar.eq_of_val_eq
        change r.val ≤ state.lay.nx.val at bounded
        rw [matching] at atEnd
        have lower : state.lay.nx.val ≤ r.val := Nat.le_of_not_gt atEnd
        omega
      subst r
      exact ⟨current, ⟨similar, bounded, sized, before, cleared⟩,
        by simpa [FnLift.clobber_x_loop.body, matching] using step⟩
  · simp [inv]

private theorem clone_vec {α : Type} (inst : core.clone.Clone α) (v : alloc.vec.Vec α)
    (same : ∀ x : α, inst.clone x = ok x) : alloc.vec.CloneVec.clone inst v = ok v := by
  obtain ⟨copy, run, equal⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).mp
    (Slice.clone_spec (s := v.slice) (clone := inst.clone) (fun x _ => same x))
  subst copy
  unfold alloc.vec.CloneVec.clone
  change Std.bind (Slice.clone inst.clone v.slice) _ = _
  rw [run, bind_ok]

private theorem clone_option {α : Type} (inst : core.clone.Clone α) (v : Option α)
    (same : ∀ x : α, inst.clone x = ok x) :
    core.option.Option.Insts.CoreCloneClone.clone inst v = ok v := by
  cases v <;> simp [core.option.Option.Insts.CoreCloneClone.clone, same, bind_ok]

theorem apply_hstack_fields {state after : FnLift} {input : LiftInput} {index : Usize}
    (run : FnLift.apply_hstack state input index = ok (.Ok (), after)) :
    after = { state with hstack := after.hstack } ∧
    ∃ effect : BeamcCore.Lift.ssa.lift.Eff,
      FnLift.eff state index = ok effect ∧ FnLift.apply_stack state.hstack effect = ok (true, after.hstack) := by
  unfold FnLift.apply_hstack at run
  obtain ⟨effect, read, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨cloned, copy, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨handlers, copyStack, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨valid, next⟩, apply, run⟩ := (bind_eq_ok _ _ _).mp run
  cases valid
  · simp [bind_eq_ok] at run
  · have shape := (Prod.mk.inj (Result.ok_injective run)).2
    have effCopy : BeamcCore.Lift.ssa.lift.Eff.Insts.CoreCloneClone.clone effect = ok effect := by
      have vec (v : alloc.vec.Vec U32) := clone_vec core.clone.CloneU32 v (fun _ => rfl)
      have pair (v : Option (U32 × U16)) := clone_option (BuiltinClone _) v (fun _ => rfl)
      have handler (v : Option (U32 × U32 × Bool)) := clone_option (BuiltinClone _) v (fun _ => rfl)
      have slot (v : Option U32) := clone_option core.clone.CloneU32 v (fun _ => rfl)
      cases effect
      simp only [BeamcCore.Lift.ssa.lift.Eff.Insts.CoreCloneClone.clone, vec, pair, handler, slot, lift, bind_ok]
    have effEq := Result.ok_injective (copy.symm.trans effCopy)
    have stackEq := Result.ok_injective (copyStack.symm.trans (clone_vec (BuiltinClone _)
      state.hstack (fun _ => rfl)))
    rw [effEq, stackEq] at apply
    exact ⟨shape.symm ▸ rfl, effect, read, by rwa [← shape]⟩

/-- Fresh analysis reads the concrete handler operand. TRY_CASE also
defines the three exception registers while popping the handler. -/
theorem handler_end_effect_fields {state : FnLift} {input : LiftInput} {index : Usize}
    {ins : beam.BeamInstr} {effect : BeamcCore.Lift.ssa.lift.Eff}
    (atIndex : input.m.code.val[index.val]? = some ins)
    (opcode : ins.opcode = 63#u16 ∨ ins.opcode = 105#u16 ∨ ins.opcode = 106#u16)
    (run : FnLift.effect_of state input index = ok (.Ok effect)) :
    ∃ operand slot, ins.args.val[0]? = some operand ∧ FnLift.y_num state operand = ok slot ∧
      effect.push = none ∧ effect.pop = some slot ∧ effect.trim = 0#u32 := by
  have indexed := LiftRegisters.indexed_of_getElem? input.m.code index ins atIndex
  let finish (updated : BeamcCore.Lift.ssa.lift.Eff) (y : U32) :
      Result (core.result.Result BeamcCore.Lift.ssa.lift.Eff CompileError) :=
    if ins.opcode = 106#u16 then do
      let defs ← alloc.vec.Vec.push updated.defs 0#u32
      let defs ← alloc.vec.Vec.push defs 1#u32
      let defs ← alloc.vec.Vec.push defs 2#u32
      ok (.Ok { updated with defs, kill_x := true, pop := some y })
    else
      ok (.Ok { updated with pop := some y })
  have shape : FnLift.effect_of state input index = (do
      let e ← BeamcCore.Lift.ssa.lift.Eff.new
      let arg ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice beam.BeamArg) ins.args 0#usize
      let rid ← FnLift.rid state arg
      let updated ← match rid with
        | none => ok e
        | some r => do
          let kills ← alloc.vec.Vec.push e.kills r
          ok { e with kills }
      let y ← FnLift.y_num state arg
      finish updated y) := by
    rw [FnLift.effect_of, indexed, bind_ok]
    rcases opcode with h | h | h <;> rw [h] <;> unfold finish <;> rw [h] <;> rfl
  have finishFields {updated : BeamcCore.Lift.ssa.lift.Eff} {slot : U32}
      (push : updated.push = none) (trim : updated.trim = 0#u32)
      (finished : finish updated slot = ok (.Ok effect)) :
      effect.push = none ∧ effect.pop = some slot ∧ effect.trim = 0#u32 := by
    unfold finish at finished
    split at finished
    · obtain ⟨_, _, finished⟩ := (bind_eq_ok _ _ _).mp finished
      obtain ⟨_, _, finished⟩ := (bind_eq_ok _ _ _).mp finished
      obtain ⟨_, _, finished⟩ := (bind_eq_ok _ _ _).mp finished
      obtain rfl := (core.result.Result.Ok.inj (Result.ok_injective finished)).symm
      exact ⟨push, rfl, trim⟩
    · obtain rfl := (core.result.Result.Ok.inj (Result.ok_injective finished)).symm
      exact ⟨push, rfl, trim⟩
  rw [shape, BeamcCore.Lift.ssa.lift.Eff.new, bind_ok] at run
  obtain ⟨operand, indexedArg, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨rid, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨updated, withKills, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨slot, selectedSlot, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨inside, atArg⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ indexedArg
  have found : ins.args.val[0]? = some operand :=
    (List.getElem?_eq_getElem inside).trans (congrArg some atArg.symm)
  have kept : updated.push = none ∧ updated.trim = 0#u32 := by
    cases rid
    · obtain rfl := (Result.ok_injective withKills).symm
      exact ⟨rfl, rfl⟩
    · obtain ⟨_, _, withKills⟩ := (bind_eq_ok _ _ _).mp withKills
      obtain rfl := (Result.ok_injective withKills).symm
      exact ⟨rfl, rfl⟩
  exact ⟨operand, slot, found, selectedSlot, finishFields kept.1 kept.2 run⟩

/-- The actual effect table stores the analyzed handler pop.
The compiler builds the table from an empty vector at function entry. -/
theorem computed_handler_end_effect_fields {state after : FnLift} {input : LiftInput} {index : Usize}
    {ins : beam.BeamInstr} {effect : BeamcCore.Lift.ssa.lift.Eff}
    (empty : state.effs.val = [])
    (atIndex : input.m.code.val[index.val]? = some ins)
    (opcode : ins.opcode = 63#u16 ∨ ins.opcode = 105#u16 ∨ ins.opcode = 106#u16)
    (computed : FnLift.compute_effects state input = ok (.Ok (), after))
    (read : FnLift.eff after index = ok effect) :
    ∃ operand slot, ins.args.val[0]? = some operand ∧ FnLift.y_num state operand = ok slot ∧
      effect.push = none ∧ effect.pop = some slot ∧ effect.trim = 0#u32 := by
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
    ∀ e, table.val[relative.val]? = some e →
      ∃ operand slot, ins.args.val[0]? = some operand ∧ FnLift.y_num state operand = ok slot ∧
        e.push = none ∧ e.pop = some slot ∧ e.trim = 0#u32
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
            obtain ⟨operand, slot, indexed, resolved, fields⟩ :=
              handler_end_effect_fields atIndex opcode analyzed
            refine ⟨operand, slot, indexed, ?_, fields⟩
            cases operand <;> exact resolved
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

/-- A handler entry's effect (`catch` 62, `try` 104) pushes the row of its Y slot and fail label,
and pops and trims nothing. -/
theorem handler_enter_effect_fields {state : FnLift} {input : LiftInput} {index : Usize}
    {ins : beam.BeamInstr} {effect : BeamcCore.Lift.ssa.lift.Eff}
    (atIndex : input.m.code.val[index.val]? = some ins)
    (opcode : ins.opcode = 62#u16 ∨ ins.opcode = 104#u16)
    (run : FnLift.effect_of state input index = ok (.Ok effect)) :
    ∃ operand slot labelArg label, ins.args.val[0]? = some operand ∧ FnLift.y_num state operand = ok slot ∧
      ins.args.val[1]? = some labelArg ∧ BeamcCore.Lift.ssa.lift.label_of labelArg = ok label ∧
      effect.push = some (slot, label, decide (ins.opcode = beam.opcodes.OP_CATCH)) ∧ effect.pop = none ∧
      effect.trim = 0#u32 := by
  have indexed := LiftRegisters.indexed_of_getElem? input.m.code index ins atIndex
  have shape : FnLift.effect_of state input index = (do
      let e ← BeamcCore.Lift.ssa.lift.Eff.new
      let arg ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice beam.BeamArg) ins.args 0#usize
      let y ← FnLift.y_num state arg
      let e1 ← FnLift.def_arg state e arg
      let arg1 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice beam.BeamArg) ins.args 1#usize
      let label ← BeamcCore.Lift.ssa.lift.label_of arg1
      ok (.Ok { e1 with push := some (y, label, decide (ins.opcode = beam.opcodes.OP_CATCH)) })) := by
    rw [FnLift.effect_of, indexed, bind_ok]
    rcases opcode with h | h <;> rw [h] <;> rfl
  rw [shape, BeamcCore.Lift.ssa.lift.Eff.new, bind_ok] at run
  obtain ⟨operand, indexedArg, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨y, yRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨e1, defRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨labelArg, indexedLabel, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨label, labelRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain rfl := (core.result.Result.Ok.inj (Result.ok_injective run)).symm
  obtain ⟨inside, atArg⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ indexedArg
  obtain ⟨inside1, atArg1⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ indexedLabel
  have kept : e1.pop = none ∧ e1.trim = 0#u32 := by
    unfold FnLift.def_arg at defRun
    obtain ⟨o, _, defRun⟩ := (bind_eq_ok _ _ _).mp defRun
    cases o with
    | none => obtain rfl := (Result.ok_injective defRun).symm; exact ⟨rfl, rfl⟩
    | some r =>
      obtain ⟨_, _, defRun⟩ := (bind_eq_ok _ _ _).mp defRun
      obtain rfl := (Result.ok_injective defRun).symm
      exact ⟨rfl, rfl⟩
  exact ⟨operand, y, labelArg, label, (List.getElem?_eq_getElem inside).trans (congrArg some atArg.symm), yRun,
    (List.getElem?_eq_getElem inside1).trans (congrArg some atArg1.symm), labelRun, rfl, kept.1, kept.2⟩

/-- The actual effect table stores the analyzed handler push.
The compiler builds the table from an empty vector at function entry. -/
theorem computed_handler_enter_effect_fields {state after : FnLift} {input : LiftInput} {index : Usize}
    {ins : beam.BeamInstr} {effect : BeamcCore.Lift.ssa.lift.Eff}
    (empty : state.effs.val = [])
    (atIndex : input.m.code.val[index.val]? = some ins)
    (opcode : ins.opcode = 62#u16 ∨ ins.opcode = 104#u16)
    (computed : FnLift.compute_effects state input = ok (.Ok (), after))
    (read : FnLift.eff after index = ok effect) :
    ∃ operand slot labelArg label, ins.args.val[0]? = some operand ∧ FnLift.y_num state operand = ok slot ∧
      ins.args.val[1]? = some labelArg ∧ BeamcCore.Lift.ssa.lift.label_of labelArg = ok label ∧
      effect.push = some (slot, label, decide (ins.opcode = beam.opcodes.OP_CATCH)) ∧ effect.pop = none ∧
      effect.trim = 0#u32 := by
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
    ∀ e, table.val[relative.val]? = some e →
      ∃ operand slot labelArg label, ins.args.val[0]? = some operand ∧ FnLift.y_num state operand = ok slot ∧
        ins.args.val[1]? = some labelArg ∧ BeamcCore.Lift.ssa.lift.label_of labelArg = ok label ∧
        e.push = some (slot, label, decide (ins.opcode = beam.opcodes.OP_CATCH)) ∧ e.pop = none ∧ e.trim = 0#u32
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
            obtain ⟨operand, slot, labelArg, label, indexed, resolved, labelAt, labelRun, fields⟩ :=
              handler_enter_effect_fields atIndex opcode analyzed
            refine ⟨operand, slot, labelArg, label, indexed, ?_, labelAt, labelRun, fields⟩
            cases operand <;> exact resolved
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

/-- Handler entry and normal exit use the same register clear and static
stack update. The analyzed effect determines whether a handler is pushed
or popped. -/
def HandlerStackOpcode (opcode : U16) : Prop :=
  (opcode = 62#u16 ∨ opcode = 104#u16) ∨ (opcode = 63#u16 ∨ opcode = 105#u16)

/-- These handler stack operations clear the resolved register, if any,
then apply the static effect without consuming any extra operands. -/
theorem handler_stack_dispatch_fields {state after : FnLift} {input : LiftInput}
    {index block skip : Usize} {ins : beam.BeamInstr}
    (atIndex : input.m.code.val[index.val]? = some ins)
    (opcode : HandlerStackOpcode ins.opcode)
    (run : FnLift.lift_instr state input index block = ok (.Ok skip, after)) :
    0#usize = skip ∧ ∃ operand slot, ins.args.val[0]? = some operand ∧
      FnLift.rid state operand = ok slot ∧
      (∀ r, slot = some r → r.val < state.regs.val.length) ∧
      FnLift.apply_hstack (match slot with
        | none => state
        | some r => { state with regs := state.regs.set (UScalar.cast .Usize r) none })
        input index = ok (.Ok (), after) := by
  have indexed := LiftRegisters.indexed_of_getElem? input.m.code index ins atIndex
  let operands := alloc.vec.Vec.deref ins.args
  have dispatch :
      FnLift.lift_instr state input index block = (do
        let (result, next) ← FnLift.lift_exception state input operands ins.opcode index
        let flow ← core.result.Result.Insts.CoreOpsTry.branch result
        match flow with
        | .Continue _ => ok (core.result.Result.Ok 0#usize, next)
        | .Break residual =>
          let err ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            Usize (core.convert.FromSame CompileError) residual
          ok (err, next)) := by
    rw [FnLift.lift_instr, indexed, bind_ok]
    rcases opcode with (opcode | opcode) | (opcode | opcode) <;> rw [opcode] <;> rfl
  rw [dispatch] at run
  obtain ⟨⟨outcome, next⟩, ending, run⟩ := (bind_eq_ok _ _ _).mp run
  cases outcome with
  | Err err => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok result =>
    cases result
    simp [core.result.Result.Insts.CoreOpsTry.branch] at run
    obtain ⟨skipEq, nextEq⟩ := run
    subst next
    let pop (cleared : FnLift) : Result (core.result.Result Unit CompileError × FnLift) := do
      let (outcome, next) ← FnLift.apply_hstack cleared input index
      let flow ← core.result.Result.Insts.CoreOpsTry.branch outcome
      match flow with
      | .Continue _ => ok (core.result.Result.Ok (), next)
      | .Break residual =>
        let err ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          Unit (core.convert.FromSame CompileError) residual
        ok (err, next)
    have shape : FnLift.lift_exception state input operands ins.opcode index = (do
      let arg ← Slice.index_usize operands 0#usize
      let slot ← FnLift.rid state arg
      let cleared ← match slot with
        | none => ok state
        | some slot => do
          let index ← lift (UScalar.cast .Usize slot)
          let (_, update) ← alloc.vec.Vec.index_mut
            (core.slice.index.SliceIndexUsizeSlice (Option ssa.ValId)) state.regs index
          ok { state with regs := update none }
      pop cleared) := by
      rcases opcode with (opcode | opcode) | (opcode | opcode) <;> rw [opcode] <;> rfl
    rw [shape] at ending
    obtain ⟨operand, operandAt, ending⟩ := (bind_eq_ok _ _ _).mp ending
    have first : ins.args.val[0]? = some operand := by
      cases firstArg : ins.args.val[0]? with
      | none => simp [operands, Slice.index_usize, firstArg] at operandAt
      | some arg =>
        have equal : arg = operand := by
          simpa [operands, Slice.index_usize, firstArg] using operandAt
        rw [equal]
    obtain ⟨slot, resolved, ending⟩ := (bind_eq_ok _ _ _).mp ending
    have applied (cleared : FnLift) (finished : pop cleared = ok (.Ok (), after)) :
        FnLift.apply_hstack cleared input index = ok (.Ok (), after) := by
      unfold pop at finished
      obtain ⟨⟨result, next⟩, ran, finished⟩ := (bind_eq_ok _ _ _).mp finished
      cases result with
      | Err err => simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at finished
      | Ok value =>
        cases value
        simp [core.result.Result.Insts.CoreOpsTry.branch] at finished
        subst next
        exact ran
    refine ⟨skipEq, operand, slot, first, resolved, ?_⟩
    cases slot with
    | none =>
      exact ⟨by simp, applied state (by simpa only [bind_ok] using ending)⟩
    | some slot =>
      simp only [lift, bind_ok, Std.bind_assoc] at ending
      obtain ⟨⟨_, _⟩, written, ending⟩ := (bind_eq_ok _ _ _).mp ending
      obtain ⟨inside, _, rfl⟩ := BeamcProofs.Opt.Escape.vidx_mut_ok _ _ _ _ written
      change Std.bind (ok { state with regs := state.regs.set (UScalar.cast .Usize slot) none }) pop =
        ok (.Ok (), after) at ending
      rw [bind_ok] at ending
      refine ⟨fun r equal => ?_, applied _ ending⟩
      obtain rfl := Option.some.inj equal
      simpa only [cast_usize] using inside

/-- Handler ends have the same emission shape as the other static
handler stack operations. -/
theorem handler_end_dispatch_fields {state after : FnLift} {input : LiftInput}
    {index block skip : Usize} {ins : beam.BeamInstr}
    (atIndex : input.m.code.val[index.val]? = some ins)
    (opcode : ins.opcode = 63#u16 ∨ ins.opcode = 105#u16)
    (run : FnLift.lift_instr state input index block = ok (.Ok skip, after)) :
    0#usize = skip ∧ ∃ operand slot, ins.args.val[0]? = some operand ∧
      FnLift.rid state operand = ok slot ∧
      (∀ r, slot = some r → r.val < state.regs.val.length) ∧
      FnLift.apply_hstack (match slot with
        | none => state
        | some r => { state with regs := state.regs.set (UScalar.cast .Usize r) none })
        input index = ok (.Ok (), after) :=
  handler_stack_dispatch_fields atIndex (Or.inr opcode) run

/-- The checked dispatch for OP_TRY_CASE reads its Y operand, applies the
static pop, emits the three-result exception read and replaces the X names. -/
theorem try_case_dispatch_fields {state after : FnLift} {input : LiftInput}
    {index block : Usize} {ins : beam.BeamInstr} {y : U32}
    (atIndex : input.m.code.val[index.val]? = some ins) (opcode : ins.opcode = 106#u16)
    (operand : ins.args.val[0]? = some (.YReg y))
    (run : FnLift.lift_instr state input index block = ok (.Ok 0#usize, after)) :
    ∃ (slot : U32) (popped allocated emitted clobbered : FnLift)
      (cls reason stacktrace : ssa.ValId) (readException : ssa.SsaInstr),
      slot.val = state.lay.nx.val + y.val ∧
      FnLift.apply_hstack { state with regs := state.regs.set (UScalar.cast .Usize slot) none }
        input index = ok (.Ok (), popped) ∧
      popped.blocks = state.blocks ∧ popped.cur = state.cur ∧
      allocated = { popped with val_types := allocated.val_types } ∧
      ssa.lift.get_exception_instr cls reason stacktrace = ok readException ∧
      FnLift.emit allocated readException = ok emitted ∧
      FnLift.clobber_x emitted = ok clobbered ∧
      after = { clobbered with regs := ((clobbered.regs.set 0#usize (some cls)).set
        1#usize (some reason)).set 2#usize (some stacktrace) } ∧
      ∃ (first second : FnLift) (t1 t2 t3 : ssa.ValType), FnLift.new_val popped t1 = ok (cls, first) ∧
        FnLift.new_val first t2 = ok (reason, second) ∧ FnLift.new_val second t3 = ok (stacktrace, allocated) := by
  have read : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice beam.BeamInstr)
      input.m.code index = ok ins := by
    simp [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize, atIndex]
  unfold FnLift.lift_instr at run
  rw [read, bind_ok, opcode] at run
  change (do
    let (result, next) ← FnLift.lift_exception state input (alloc.vec.Vec.deref ins.args) 106#u16 index
    let flow ← core.result.Result.Insts.CoreOpsTry.branch result
    match flow with
    | .Continue _ => ok (core.result.Result.Ok 0#usize, next)
    | .Break residual =>
      let err ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        Usize (core.convert.FromSame CompileError) residual
      ok (err, next)) = _ at run
  obtain ⟨⟨outcome, next⟩, dispatch, run⟩ := (bind_eq_ok _ _ _).mp run
  cases outcome with
  | Err reason =>
    change Std.bind
      (ok (core.ops.control_flow.ControlFlow.Break (core.result.Result.Err reason))) _ = _ at run
    simp [bind_ok, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok value =>
    cases value
    change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue ())) _ = _ at run
    rw [bind_ok] at run
    obtain rfl := (Prod.mk.inj (Result.ok_injective run)).2
    change FnLift.lift_exception state input (alloc.vec.Vec.deref ins.args) 106#u16 index = _ at dispatch
    have atOperand : Slice.index_usize (alloc.vec.Vec.deref ins.args) 0#usize = ok (.YReg y) := by
      simp [Slice.index_usize, BeamcProofs.Ssa.deref_val, operand]
    simp only [FnLift.lift_exception, atOperand, bind_ok, FnLift.rid] at dispatch
    obtain ⟨optionSlot, address, dispatch⟩ := (bind_eq_ok _ _ _).mp dispatch
    obtain ⟨slot, added, address⟩ := (bind_eq_ok _ _ _).mp address
    cases (Result.ok_injective address)
    simp only [bind_ok, lift] at dispatch
    obtain ⟨cleared, clearRun, dispatch⟩ := (bind_eq_ok _ _ _).mp dispatch
    obtain ⟨⟨_, put⟩, oldSlot, clearRun⟩ := (bind_eq_ok _ _ _).mp clearRun
    obtain ⟨_, _, rfl⟩ := BeamcProofs.Opt.Escape.vidx_mut_ok _ _ _ _ oldSlot
    obtain rfl := (Result.ok_injective clearRun).symm
    obtain ⟨⟨outcome, popped⟩, stack, dispatch⟩ := (bind_eq_ok _ _ _).mp dispatch
    cases outcome with
    | Err reason =>
      change Std.bind
        (ok (core.ops.control_flow.ControlFlow.Break (core.result.Result.Err reason))) _ = _ at dispatch
      simp [bind_ok, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at dispatch
    | Ok value =>
      cases value
      change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue ())) _ = _ at dispatch
      rw [bind_ok] at dispatch
      obtain ⟨⟨cls, first⟩, classRun, dispatch⟩ := (bind_eq_ok _ _ _).mp dispatch
      obtain ⟨⟨reason, second⟩, reasonRun, dispatch⟩ := (bind_eq_ok _ _ _).mp dispatch
      obtain ⟨⟨stacktrace, allocated⟩, traceRun, dispatch⟩ := (bind_eq_ok _ _ _).mp dispatch
      obtain ⟨readException, build, dispatch⟩ := (bind_eq_ok _ _ _).mp dispatch
      obtain ⟨emitted, emit, dispatch⟩ := (bind_eq_ok _ _ _).mp dispatch
      obtain ⟨clobbered, clear, dispatch⟩ := (bind_eq_ok _ _ _).mp dispatch
      obtain ⟨⟨_, putX0⟩, wroteX0, dispatch⟩ := (bind_eq_ok _ _ _).mp dispatch
      obtain ⟨_, _, rfl⟩ := BeamcProofs.Opt.Escape.vidx_mut_ok _ _ _ _ wroteX0
      obtain ⟨⟨_, putX1⟩, wroteX1, dispatch⟩ := (bind_eq_ok _ _ _).mp dispatch
      obtain ⟨_, _, rfl⟩ := BeamcProofs.Opt.Escape.vidx_mut_ok _ _ _ _ wroteX1
      obtain ⟨⟨_, putX2⟩, wroteX2, dispatch⟩ := (bind_eq_ok _ _ _).mp dispatch
      obtain ⟨_, _, rfl⟩ := BeamcProofs.Opt.Escape.vidx_mut_ok _ _ _ _ wroteX2
      have shape := (Prod.mk.inj (Result.ok_injective dispatch)).2.symm
      have poppedFields := apply_hstack_fields stack
      have allocation : allocated = { popped with val_types := allocated.val_types } := by
        conv => lhs; rw [LiftRegisters.value_allocation_shape traceRun]
        rw [LiftRegisters.value_allocation_shape reasonRun, LiftRegisters.value_allocation_shape classRun]
      have sameBlocks := congrArg FnLift.blocks poppedFields.1
      have sameCurrent := congrArg FnLift.cur poppedFields.1
      exact ⟨slot, popped, allocated, emitted, clobbered, cls, reason, stacktrace, readException,
        add_value added, stack, sameBlocks, sameCurrent, allocation, build, emit, clear, shape,
        first, second, _, _, _, classRun, reasonRun, traceRun⟩

/-- Nonzeroing allocate and deallocate apply exactly the Y-bank reset.
They do not emit any CoreSSA code, so their reference steps stutter on SSA. -/
theorem stack_reset_dispatch (state after : FnLift) (input : LiftInput) (index block : Usize)
    {ins : beam.BeamInstr} (atIndex : input.m.code.val[index.val]? = some ins)
    (opcode : ins.opcode = 12#u16 ∨ ins.opcode = 18#u16)
    (reset : FnLift.kill_y state = ok after) :
    FnLift.lift_instr state input index block = ok (.Ok 0#usize, after) := by
  have read : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice beam.BeamInstr)
      input.m.code index = ok ins := by
    simp [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize, atIndex]
  have allocateRun : FnLift.lift_stack state input (alloc.vec.Vec.deref ins.args) 12#u16 index =
      ok (.Ok (), after) := by
    change (do
      let s ← FnLift.kill_y state
      if (12#u16) = beam.opcodes.OP_ALLOCATE_ZERO then do
        let operand ← Slice.index_usize (alloc.vec.Vec.deref ins.args) 0#usize
        let count ← BeamcCore.Lift.ssa.lift.uval operand
        let n ← lift (UScalar.cast .U32 count)
        let cleared ← FnLift.init_y_nil s n
        ok (core.result.Result.Ok (), cleared)
      else ok (core.result.Result.Ok (), s)) = _
    have ordinary : (12#u16) ≠ beam.opcodes.OP_ALLOCATE_ZERO := by
      simp [beam.opcodes.OP_ALLOCATE_ZERO]
    simp [reset, ordinary]
  have deallocateRun : FnLift.lift_stack state input (alloc.vec.Vec.deref ins.args) 18#u16 index =
      ok (.Ok (), after) := by
    change Std.bind (FnLift.kill_y state) _ = _
    rw [reset, bind_ok]
  unfold FnLift.lift_instr
  rw [read, bind_ok]
  rcases opcode with op | op
  all_goals
    rw [op]
    change (do
      let (r, next) ← FnLift.lift_stack state input (alloc.vec.Vec.deref ins.args) _ index
      let flow ← core.result.Result.Insts.CoreOpsTry.branch r
      match flow with
      | .Continue _ => ok (core.result.Result.Ok 0#usize, next)
      | .Break residual =>
        let err ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          Usize (core.convert.FromSame CompileError) residual
        ok (err, next)) = _
    first | rw [allocateRun] | rw [deallocateRun]
    change Std.bind (ok (core.result.Result.Ok (), after)) _ = _
    rw [bind_ok]
    change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue ())) _ = _
    rw [bind_ok]

theorem registers_agree_after_reset {state after : FnLift} {entry : List ssa.ValId}
    {source target : RegFile} (reset : FnLift.kill_y state = ok after)
    (agree : RegistersAgree state entry source target) : RegistersAgree after entry source target := by
  obtain ⟨same, _, untouched, cleared⟩ := kill_y_fields reset
  have sameLayout : after.lay = state.lay := congrArg (·.lay) same
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i bounded id binding
    rw [sameLayout] at bounded
    exact agree.1 i bounded id ((untouched i (.inl bounded)).symm ▸ binding)
  · intro i bounded id binding
    rw [sameLayout] at bounded binding
    rw [cleared i bounded] at binding
    cases binding
  · intro i bounded id binding
    rw [sameLayout] at bounded
    exact agree.x_defined i bounded id ((untouched i (.inl bounded)).symm ▸ binding)
  · intro i bounded id binding
    rw [sameLayout] at bounded binding
    rw [cleared i bounded] at binding
    cases binding
  · intro i bounded id binding
    rw [sameLayout] at bounded binding
    exact agree.f_agree i bounded id ((untouched (state.lay.nx.val + state.lay.ny.val + i) (.inr (by omega))).symm ▸ binding)
  · intro i bounded id binding
    rw [sameLayout] at bounded binding
    exact agree.f_defined i bounded id ((untouched (state.lay.nx.val + state.lay.ny.val + i) (.inr (by omega))).symm ▸ binding)

/-- The existing FullBEAM decoding represents frame resets as forward inert
steps. Cleared Y names impose no register agreement after this step. -/
theorem frame_reset_steps (runtime : Runtime World) (beamProgram : FullBeam.Program)
    (ssaProgram : FullSsa.Program) (source target : State World)
    {state after : FnLift} {entry : List ssa.ValId}
    (reset : FnLift.kill_y state = ok after)
    (sourceAt : (beamProgram.code source.currentModule)[source.frame.point.pc]? =
      some (.jump (source.frame.point.pc + 1)))
    (regAgreement : RegistersAgree state entry source.frame.regs target.frame.regs) :
    FullBeam.step runtime beamProgram source = .next [] source.advance ∧
      ProgramSimulation.Steps (FullSsa.step runtime ssaProgram) target [] target ∧
      RegistersAgree after entry source.advance.frame.regs target.frame.regs := by
  refine ⟨?_, .refl _, registers_agree_after_reset reset regAgreement⟩
  simp [FullBeam.step, sourceAt, FullBeam.exec, jump, State.advance]

inductive Register where
  | x (index : U32)
  | y (index : U32)
  deriving DecidableEq

def Register.operand : Register → beam.BeamArg
  | .x index => .XReg index
  | .y index => .YReg index

def Register.beamSlot : Register → Nat
  | .x index => index.val
  | .y index => 1024 + index.val

def Register.liftSlot (state : FnLift) : Register → Nat
  | .x index => index.val
  | .y index => state.lay.nx.val + index.val

def Register.inRange (state : FnLift) : Register → Prop
  | .x index => index.val < state.lay.nx.val
  | .y index => index.val < state.lay.ny.val

/-- A BEAM destination is unaliased when its reference register slot is
outside the other bank's live range. This is a property of the destination,
even when the compiler reserves extra X slots. -/
def Register.unaliased (state : FnLift) : Register → Prop
  | .x index => (index.val < 1024 ∨ state.lay.ny.val ≤ index.val - 1024) ∧ index.val < 2049
  | .y index => state.lay.nx.val ≤ 1024 + index.val ∧ index.val < 1025

/-- An unaliased destination is below the F bank's reference slots. -/
theorem Register.unaliased_below_float {state : FnLift} {dst : Register}
    (safe : dst.unaliased state) : dst.beamSlot < 2049 := by
  cases dst <;> simp only [Register.unaliased, Register.beamSlot] at safe ⊢ <;> omega

theorem Register.unaliased_of_x_width {state : FnLift} {dst : Register}
    (range : dst.inRange state) (width : state.lay.nx.val ≤ 1024)
    (yWidth : state.lay.ny.val ≤ 1025) : dst.unaliased state := by
  cases dst <;> simp only [Register.inRange, Register.unaliased] at range ⊢ <;> omega

/-- The initialized emitter has room for all three register banks and the
checked total fits the lifter's scalar register indices. -/
def RegistersSized (state : FnLift) : Prop :=
  state.regs.val.length = state.lay.nx.val + state.lay.ny.val + state.lay.nf.val ∧
  state.regs.val.length ≤ U32.max

theorem RegistersSized.slot_inside {state : FnLift} (sized : RegistersSized state)
    {r : Register} (range : r.inRange state) : r.liftSlot state < state.regs.val.length := by
  rw [sized.1]
  cases r <;> simp only [Register.inRange, Register.liftSlot] at range ⊢ <;> omega

theorem RegistersSized.kill_y {state : FnLift} (sized : RegistersSized state) :
    ∃ after, FnLift.kill_y state = ok after := by
  have walk (remaining : Nat) : ∀ state (y : U32), RegistersSized state →
      state.lay.ny.val - y.val = remaining → ∃ result, FnLift.kill_y_loop state y = ok result := by
    induction remaining using Nat.strong_induction_on with
    | ind remaining ih =>
      intro state y sized count
      by_cases inside : y < state.lay.ny
      · have bounded : y.val < state.lay.ny.val := inside
        have width := sized.1
        have maxWidth := sized.2
        have addrFits : state.lay.nx.val + y.val ≤ UScalar.max .U32 := by
          rw [UScalar.max_UScalarTy_U32_eq]
          omega
        obtain ⟨slot, addrRun, address⟩ := BeamcProofs.uadd_ok state.lay.nx y addrFits
        let index := UScalar.cast .Usize slot
        have indexValue : index.val = state.lay.nx.val + y.val := (cast_usize slot).trans address
        have regBound : index.val < state.regs.val.length := by omega
        have read : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            (Option ssa.ValId)) state.regs index = ok (state.regs.val[index.val], state.regs.set index) := by
          rw [alloc.vec.Vec.index_mut_slice_index, alloc.vec.Vec.index_mut_usize,
            ← alloc.vec.Vec.index_slice_index]
          rw [LiftRegisters.indexed_of_getElem? _ _ _ (List.getElem?_eq_getElem regBound)]
          change Std.bind (ok state.regs.val[index.val]) _ = _
          rw [bind_ok]
        have nextFits : y.val + (1#u32).val ≤ UScalar.max .U32 := by
          rw [UScalar.max_UScalarTy_U32_eq]
          have maxY : state.lay.ny.val ≤ U32.max := by scalar_tac
          change y.val + 1 ≤ U32.max
          omega
        obtain ⟨next, step, advanced⟩ := BeamcProofs.uadd_ok y 1#u32 nextFits
        let cleared := { state with regs := state.regs.set index none }
        have stillSized : RegistersSized cleared := by
          simpa [RegistersSized, cleared, alloc.vec.Vec.set_val_eq] using sized
        have fewer : cleared.lay.ny.val - next.val < remaining := by
          change state.lay.ny.val - next.val < remaining
          have inc : next.val = y.val + 1 := advanced
          omega
        obtain ⟨result, continued⟩ := ih _ fewer cleared next stillSized rfl
        refine ⟨result, ?_⟩
        have readAt : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            (Option ssa.ValId)) state.regs (UScalar.cast .Usize slot) =
            ok (state.regs.val[index.val], state.regs.set index) := read
        have bodyRun : FnLift.kill_y_loop.body state y = ok (cont (cleared, next)) := by
          simp only [FnLift.kill_y_loop.body, ite_eq_left inside, addrRun, lift, bind_ok, readAt, step]
          rfl
        unfold FnLift.kill_y_loop
        rw [loop.eq_1]
        change Std.bind (FnLift.kill_y_loop.body state y) _ = _
        rw [bodyRun, bind_ok]
        exact continued
      · unfold FnLift.kill_y_loop
        rw [loop.eq_1]
        simp only [FnLift.kill_y_loop.body, ite_eq_right inside, bind_ok]
        exact ⟨_, rfl⟩
  obtain ⟨_, walked⟩ := walk _ state 0#u32 sized rfl
  unfold FnLift.kill_y
  rw [walked, bind_ok]
  exact ⟨_, rfl⟩

private theorem registers_agree_iff {state : FnLift} {entry : List ssa.ValId}
    {source target : RegFile} :
    RegistersAgree state entry source target ↔
      (∀ r : Register, r.inRange state → ∀ id,
        state.regs.val[r.liftSlot state]? = some (some id) →
        source r.beamSlot = target (CoreToFullSsa.slot entry id)) ∧
      (∀ r : Register, r.inRange state → ∀ id,
        state.regs.val[r.liftSlot state]? = some (some id) → (source r.beamSlot).isSome) ∧
      ((∀ i < state.lay.nf.val, ∀ id,
        state.regs.val[state.lay.nx.val + state.lay.ny.val + i]? = some (some id) →
        source (2049 + i) = target (CoreToFullSsa.slot entry id)) ∧
      (∀ i < state.lay.nf.val, ∀ id,
        state.regs.val[state.lay.nx.val + state.lay.ny.val + i]? = some (some id) →
        (source (2049 + i)).isSome)) := by
  constructor
  · rintro ⟨xs, ys, dxs, dys, fs, dfs⟩
    refine ⟨fun r h id read => ?_, fun r h id read => ?_, fs, dfs⟩
    · cases r with
      | x index => exact xs index.val h id read
      | y index => exact ys index.val h id read
    · cases r with
      | x index => exact dxs index.val h id read
      | y index => exact dys index.val h id read
  · rintro ⟨agree, defined, fs, dfs⟩
    refine ⟨?_, ?_, ?_, ?_, fs, dfs⟩
    · intro i inside id read
      let index := UScalar.ofNatCore (ty := .U32) i (by
        have bound := state.lay.nx.bv.isLt
        exact Nat.lt_trans inside bound)
      exact agree (.x index) inside id read
    · intro i inside id read
      let index := UScalar.ofNatCore (ty := .U32) i (by
        have bound := state.lay.ny.bv.isLt
        exact Nat.lt_trans inside bound)
      exact agree (.y index) inside id read
    · intro i inside id read
      let index := UScalar.ofNatCore (ty := .U32) i (by
        have bound := state.lay.nx.bv.isLt
        exact Nat.lt_trans inside bound)
      exact defined (.x index) inside id read
    · intro i inside id read
      let index := UScalar.ofNatCore (ty := .U32) i (by
        have bound := state.lay.ny.bv.isLt
        exact Nat.lt_trans inside bound)
      exact defined (.y index) inside id read

private theorem Register.slot_injective {state : FnLift} {a b : Register}
    (aRange : a.inRange state) (bRange : b.inRange state)
    (safe : b.unaliased state) :
    (a.liftSlot state = b.liftSlot state → a = b) ∧ (a.beamSlot = b.beamSlot → a = b) := by
  cases a <;> cases b <;> simp only [Register.liftSlot, Register.beamSlot, Register.inRange, Register.unaliased] at *
  all_goals constructor <;> intro equal
  all_goals first
    | congr
      exact UScalar.eq_of_val_eq (by omega)
    | omega

private theorem rid_slot {state : FnLift} {r : Register} {slot : U32}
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
    exact add_value computed

/-- A MOVE across either register bank updates the actual compiler binding
while preserving agreement on every live name. -/
theorem frame_move_registers (source target : RegFile)
    (state : FnLift) (input : LiftInput) (index block : Usize) (entry : List ssa.ValId)
    {ins : beam.BeamInstr} {src dst : Register} {srcSlot dstSlot : U32}
    {id : ssa.ValId} {value : FullVal}
    (atIndex : input.m.code.val[index.val]? = some ins) (opcode : ins.opcode = 64#u16)
    (arguments : ins.args.val = [src.operand, dst.operand])
    (srcRange : src.inRange state) (dstRange : dst.inRange state) (aliasFree : dst.unaliased state)
    (srcMapped : FnLift.rid state src.operand = ok (some srcSlot))
    (dstMapped : FnLift.rid state dst.operand = ok (some dstSlot))
    (binding : state.regs.val[srcSlot.val]? = some (some id))
    (inside : dstSlot.val < state.regs.val.length)
    (sourceRead : source src.beamSlot = some value)
    (agree : RegistersAgree state entry source target) :
    ∃ after,
      FnLift.lift_instr state input index block = ok (.Ok 0#usize, after) ∧
      after = { state with regs := after.regs } ∧
      after.regs.val.length = state.regs.val.length ∧
      RegistersAgree after entry (source.write dst.beamSlot value) target := by
  have read : FnLift.read state input src.operand index = ok (.Ok id, state) := by
    cases src <;>
      simp only [Register.operand] at srcMapped ⊢
    · simp only [FnLift.read, srcMapped, bind_ok, LiftRegisters.read_register state input index binding]
    · simp only [FnLift.read, srcMapped, bind_ok, LiftRegisters.read_register state input index binding]
  obtain ⟨regs, write, contents⟩ : ∃ regs : alloc.vec.Vec (Option ssa.ValId),
      FnLift.write state input dst.operand id index = ok (.Ok (), { state with regs }) ∧
      regs.val = state.regs.val.set dstSlot.val (some id) := by
    cases dst with
    | x register =>
      have same : register = dstSlot := Option.some.inj (Result.ok_injective dstMapped)
      subst dstSlot
      exact LiftRegisters.write_x_register state input index register id inside
    | y register =>
      simp only [Register.operand, FnLift.rid] at dstMapped
      obtain ⟨address, computed, resolved⟩ := (bind_eq_ok _ _ _).mp dstMapped
      have same : address = dstSlot := Option.some.inj (Result.ok_injective resolved)
      subst address
      exact write_y_register state input index id computed inside
  refine ⟨{ state with regs }, LiftRegisters.move_dispatch state state { state with regs }
    input index block atIndex opcode arguments read write, rfl, by simp [contents], registers_agree_iff.mpr ?_⟩
  have srcIndex := rid_slot srcMapped
  have dstIndex := rid_slot dstMapped
  have related := (registers_agree_iff.mp agree).1
  have definedBefore := (registers_agree_iff.mp agree).2.1
  have floatBefore := (registers_agree_iff.mp agree).2.2
  have dataEq : target (CoreToFullSsa.slot entry id) = some value := by
    rw [srcIndex] at binding
    exact (related src srcRange id binding).symm.trans sourceRead
  refine ⟨?_, ?_, ?_⟩
  rotate_left
  · intro register bounded valueId nextBinding
    have bad : register.inRange state := by cases register <;> exact bounded
    have sameSlot : register.liftSlot { state with regs } = register.liftSlot state := by
      cases register <;> rfl
    change regs.val[register.liftSlot { state with regs }]? = some (some valueId) at nextBinding
    rw [sameSlot, contents, dstIndex] at nextBinding
    by_cases equal : register = dst
    · subst register
      simp [RegFile.write]
    · have injects := Register.slot_injective bad dstRange aliasFree
      rw [List.getElem?_set_ne (fun h => equal (injects.1 h.symm))] at nextBinding
      have other : dst.beamSlot ≠ register.beamSlot := fun h => equal (injects.2 h.symm)
      simp only [RegFile.write, ite_eq_right other]
      exact definedBefore register bad valueId nextBinding
  · -- The F bank: the destination is an X or Y register, below both F ranges.
    have liftBelow : dst.liftSlot state < state.lay.nx.val + state.lay.ny.val := by
      cases dst <;> simp only [Register.liftSlot, Register.inRange] at dstRange ⊢ <;> omega
    have beamBelow := Register.unaliased_below_float aliasFree
    refine ⟨fun i bounded valueId nextBinding => ?_, fun i bounded valueId nextBinding => ?_⟩ <;>
    · change regs.val[state.lay.nx.val + state.lay.ny.val + i]? = some (some valueId) at nextBinding
      rw [contents, dstIndex, List.getElem?_set_ne (by omega)] at nextBinding
      simp only [RegFile.write, ite_eq_right (show dst.beamSlot ≠ 2049 + i by omega)]
      first
        | exact floatBefore.1 i bounded valueId nextBinding
        | exact floatBefore.2 i bounded valueId nextBinding
  intro register bounded valueId nextBinding
  have bad : register.inRange state := by cases register <;> exact bounded
  have sameSlot : register.liftSlot { state with regs } = register.liftSlot state := by
    cases register <;> rfl
  change regs.val[register.liftSlot { state with regs }]? = some (some valueId) at nextBinding
  rw [sameSlot, contents, dstIndex] at nextBinding
  by_cases equal : register = dst
  · subst register
    rw [dstIndex] at inside
    rw [List.getElem?_set_self inside] at nextBinding
    have same := Option.some.inj (Option.some.inj nextBinding)
    subst valueId
    simp [RegFile.write, dataEq]
  · have injects := Register.slot_injective bad dstRange aliasFree
    rw [List.getElem?_set_ne (fun h => equal (injects.1 h.symm))] at nextBinding
    have other : dst.beamSlot ≠ register.beamSlot := fun h => equal (injects.2 h.symm)
    simp only [RegFile.write, ite_eq_right other]
    exact related register bad valueId nextBinding

/-- The reference semantics executes a register MOVE while the target
stutters at the same SSA point. -/
theorem frame_move (runtime : Runtime World) (beamProgram : FullBeam.Program)
    (ssaProgram : FullSsa.Program) (source target : State World)
    (state : FnLift) (input : LiftInput) (index block : Usize) (entry : List ssa.ValId)
    {ins : beam.BeamInstr} {src dst : Register} {srcSlot dstSlot : U32}
    {id : ssa.ValId} {value : FullVal}
    (atIndex : input.m.code.val[index.val]? = some ins) (opcode : ins.opcode = 64#u16)
    (arguments : ins.args.val = [src.operand, dst.operand])
    (srcRange : src.inRange state) (dstRange : dst.inRange state) (aliasFree : dst.unaliased state)
    (srcMapped : FnLift.rid state src.operand = ok (some srcSlot))
    (dstMapped : FnLift.rid state dst.operand = ok (some dstSlot))
    (binding : state.regs.val[srcSlot.val]? = some (some id))
    (inside : dstSlot.val < state.regs.val.length)
    (sourceAt : (beamProgram.code source.currentModule)[source.frame.point.pc]? =
      some (.exec .move [.reg src.beamSlot] [dst.beamSlot]))
    (sourceRead : source.frame.regs src.beamSlot = some value)
    (agree : RegistersAgree state entry source.frame.regs target.frame.regs) :
    ∃ after,
      FnLift.lift_instr state input index block = ok (.Ok 0#usize, after) ∧
      after.blocks = state.blocks ∧
      FullBeam.step runtime beamProgram source =
        .next [] (source.advance.withRegs (source.frame.regs.write dst.beamSlot value)) ∧
      ProgramSimulation.Steps (FullSsa.step runtime ssaProgram) target [] target ∧
      RegistersAgree after entry (source.frame.regs.write dst.beamSlot value) target.frame.regs := by
  obtain ⟨after, emitted, blocks, _, related⟩ := frame_move_registers source.frame.regs target.frame.regs
    state input index block entry atIndex opcode arguments srcRange dstRange aliasFree srcMapped dstMapped
    binding inside sourceRead agree
  have sameBlocks := congrArg FnLift.blocks blocks
  exact ⟨after, emitted, sameBlocks,
    LiftBridge.move_step runtime beamProgram source src.beamSlot dst.beamSlot value sourceAt sourceRead,
    .refl _, related⟩

/-- A frame operation at a source point records the data needed by its
production emitter and the decoded source instruction at that point. -/
inductive FrameStep (program : FullBeam.Program) (input : LiftInput) (block : Usize) :
    FnLift → State World → FnLift → State World → Prop
  | reset {first last : FnLift} {source : State World} {index : Usize} {ins : beam.BeamInstr} :
      input.m.code.val[index.val]? = some ins →
      (ins.opcode = 12#u16 ∨ ins.opcode = 18#u16) →
      FnLift.kill_y first = ok last →
      (program.code source.currentModule)[source.frame.point.pc]? =
        some (.jump (source.frame.point.pc + 1)) →
      FrameStep program input block first source last source.advance
  | move {first last : FnLift} {source : State World} {index : Usize} {ins : beam.BeamInstr}
      {src dst : Register} {srcSlot dstSlot : U32} {id : ssa.ValId} {value : FullVal} :
      input.m.code.val[index.val]? = some ins → ins.opcode = 64#u16 →
      ins.args.val = [src.operand, dst.operand] →
      src.inRange first → dst.inRange first → dst.unaliased first →
      FnLift.rid first src.operand = ok (some srcSlot) →
      FnLift.rid first dst.operand = ok (some dstSlot) →
      first.regs.val[srcSlot.val]? = some (some id) → dstSlot.val < first.regs.val.length →
      (program.code source.currentModule)[source.frame.point.pc]? =
        some (.exec .move [.reg src.beamSlot] [dst.beamSlot]) →
      source.frame.regs src.beamSlot = some value →
      FnLift.lift_instr first input index block = ok (.Ok 0#usize, last) →
      FrameStep program input block first source last
        (source.advance.withRegs (source.frame.regs.write dst.beamSlot value))

private theorem frame_step (runtime : Runtime World) {program : FullBeam.Program}
    (code : FullSsa.Program) {input : LiftInput} {block : Usize} {entry : List ssa.ValId}
    {source next target : State World} {first last : FnLift}
    (operation : FrameStep program input block first source last next)
    (agree : RegistersAgree first entry source.frame.regs target.frame.regs) :
    FullBeam.step runtime program source = .next [] next ∧ last.blocks = first.blocks ∧
      RegistersAgree last entry next.frame.regs target.frame.regs := by
  cases operation with
  | reset atIndex opcode reset sourceAt =>
    obtain ⟨sourceStep, _, agreement⟩ := frame_reset_steps runtime program code source target
      reset sourceAt agree
    have sameBlocks := congrArg FnLift.blocks (kill_y_fields reset).1
    exact ⟨sourceStep, sameBlocks, agreement⟩
  | move atIndex opcode operands srcRange dstRange fits srcDst dstDst bound inside
      sourceAt sourceRead actual =>
    obtain ⟨last, emitted, blocks, sourceStep, _, agreement⟩ :=
      frame_move runtime program code source target first input _ block entry atIndex opcode operands
        srcRange dstRange fits srcDst dstDst bound inside sourceAt sourceRead agree
    have same := Prod.mk.inj (Result.ok_injective (emitted.symm.trans actual))
    cases same.2
    exact ⟨sourceStep, blocks, agreement⟩

/-- Arbitrarily long prefixes of frame resets and register aliases preserve
the linked target state. Each move or reset is tied to the production
dispatcher at its source index. -/
theorem frame_prefix_steps (runtime : Runtime World) {program : FullBeam.Program}
    (code : FullSsa.Program) {input : LiftInput} {block : Usize} {entry : List ssa.ValId}
    {source next target : State World} {first last : FnLift}
    (operations : Relation.ReflTransGen
      (fun start finish : FnLift × State World =>
        FrameStep program input block start.1 start.2 finish.1 finish.2)
      (first, source) (last, next))
    (agree : RegistersAgree first entry source.frame.regs target.frame.regs) :
    ProgramSimulation.Steps (FullBeam.step runtime program) source [] next ∧
      ProgramSimulation.Steps (FullSsa.step runtime code) target [] target ∧
      last.blocks = first.blocks ∧ RegistersAgree last entry next.frame.regs target.frame.regs := by
  suffices ∀ point : FnLift × State World,
      Relation.ReflTransGen (fun start finish : FnLift × State World =>
        FrameStep program input block start.1 start.2 finish.1 finish.2) (first, source) point →
      ProgramSimulation.Steps (FullBeam.step runtime program) source [] point.2 ∧
        point.1.blocks = first.blocks ∧ RegistersAgree point.1 entry point.2.frame.regs target.frame.regs by
    obtain ⟨walk, unchanged, related⟩ := this (last, next) operations
    exact ⟨walk, .refl _, unchanged, related⟩
  intro point path
  induction path with
  | refl => exact ⟨.refl _, rfl, agree⟩
  | tail _ operation ih =>
    obtain ⟨sourceStep, unchanged, related⟩ := frame_step runtime code operation ih.2.2
    exact ⟨ih.1.append (.next sourceStep (.refl _)), unchanged.trans ih.2.1, related⟩

end BeamcProofs.Sim.BeamToSsa.LiftFrame
