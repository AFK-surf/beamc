import BeamcProofs.Sim.BeamToSsa.LiftCfgSim
import BeamcProofs.Sim.BeamToSsa.LiftFrame

/-! A catch trampoline passes the catch value in X0 (`FnLift.edge_args … (some v)`): that is the edge
the lifter computes in a register state whose X0 names the catch value. -/

namespace BeamcProofs.Sim.BeamToSsa.LiftCatchEdge

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt Result
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)

/-- One step of `collect_edge_args` with X0 replaced is the step on the registers with X0 set. -/
theorem collect_body_x0 {regs regs' : Slice (Option ssa.ValId)} {params : Slice U32} {v : ssa.ValId}
    (shape : regs'.val = regs.val.set 0 (some v)) (pos : 0 < regs.val.length)
    (args : alloc.vec.Vec ssa.ValId) (k : Usize) (missing : Bool) :
    ssa.lift.collect_edge_args_loop.body regs' params none args k missing =
      ssa.lift.collect_edge_args_loop.body regs params (some v) args k missing := by
  have len : regs'.val.length = regs.val.length := by rw [shape, List.length_set]
  have read (i : Usize) : Slice.index_usize regs' i =
      if i.val = 0 then ok (some v) else Slice.index_usize regs i := by
    by_cases zero : i.val = 0
    · rw [if_pos zero]
      simp only [Slice.index_usize, Slice.getElem?_Usize_eq, shape, zero, List.getElem?_set_self pos]
    · rw [if_neg zero]
      simp only [Slice.index_usize, Slice.getElem?_Usize_eq, shape,
        List.getElem?_set_ne (Ne.symm zero)]
  unfold ssa.lift.collect_edge_args_loop.body
  dsimp only
  by_cases hk : k < Slice.len params
  · simp only [hk, ↓reduceIte]
    cases missing
    · simp only [Bool.false_eq_true, ↓reduceIte]
      congr 1
      funext r
      congr 1
      split
      · simp only [lift, bind_ok, read, U32.cast_Usize_val_eq]
        split
        · simp
        · rename_i h
          exact (h (by first | rfl | decide)).elim
      · rename_i nonzero
        simp only [lift, bind_ok, read]
        have hr : r.val ≠ 0 := by
          intro h
          exact nonzero (UScalar.eq_of_val_eq (h.trans (by first | rfl | decide)))
        simp only [U32.cast_Usize_val_eq, hr, ite_false, if_false]
    · simp only [↓reduceIte]
  · simp only [hk, ↓reduceIte]

/-- `collect_edge_args` with X0 replaced is `collect_edge_args` on the registers with X0 set. -/
theorem collect_x0 {regs regs' : Slice (Option ssa.ValId)} {params : Slice U32} {v : ssa.ValId}
    (shape : regs'.val = regs.val.set 0 (some v)) (pos : 0 < regs.val.length) :
    ssa.lift.collect_edge_args regs' params none = ssa.lift.collect_edge_args regs params (some v) := by
  unfold ssa.lift.collect_edge_args ssa.lift.collect_edge_args_loop
  have body : (fun (c : alloc.vec.Vec ssa.ValId × Usize × Bool) =>
      ssa.lift.collect_edge_args_loop.body regs' params none c.1 c.2.1 c.2.2) =
      (fun c => ssa.lift.collect_edge_args_loop.body regs params (some v) c.1 c.2.1 c.2.2) :=
    funext fun c => collect_body_x0 shape pos c.1 c.2.1 c.2.2
  simp only [body]

/-- **The catch trampoline's edge**: `edge_args` with X0 replaced by `v` is `edge_args` in the state
whose X0 register names `v`. -/
theorem edge_args_x0 {state : FnLift} {input : LiftInput} {dest index : Usize} {v : ssa.ValId}
    (pos : 0 < state.regs.val.length) :
    FnLift.edge_args { state with regs := state.regs.set 0#usize (some v) } input dest none index =
      FnLift.edge_args state input dest (some v) index := by
  unfold FnLift.edge_args
  have shape : (alloc.vec.Vec.deref (state.regs.set 0#usize (some v))).val =
      (alloc.vec.Vec.deref state.regs).val.set 0 (some v) := by
    simp [alloc.vec.Vec.set_val_eq]
  simp only [collect_x0 shape (by simpa using pos)]
  rfl

open BeamcProofs.Spec.FullMachine BeamcProofs.Opt.Extracted in
/-- **The catch value in X0 keeps the register agreement**: with a fresh value `v` (newer than every
mapped name) naming X0, the source holding `value` in X0 and the target holding it at `v`'s slot
agree, every other register as before. -/
theorem agree_x0 {state : FnLift} {entry : List ssa.ValId} {source target : RegFile} {v : ssa.ValId}
    {value : BeamcProofs.Spec.FullVal} (agree : LiftFrame.RegistersAgree state entry source target)
    (older : ∀ (i : Nat) (id : ssa.ValId), state.regs.val[i]? = some (some id) → id.val < v.val)
    (wide : 0 < state.lay.nx.val) (sized : 0 < state.regs.val.length) :
    LiftFrame.RegistersAgree { state with regs := state.regs.set 0#usize (some v) } entry
      (source.write 0 value) (target.write (CoreToFullSsa.slot entry v) value) := by
  have shape : (state.regs.set 0#usize (some v)).val = state.regs.val.set 0 (some v) := by
    simp [alloc.vec.Vec.set_val_eq]
  have other : ∀ (i : Nat) (id : ssa.ValId), i ≠ 0 → state.regs.val[i]? = some (some id) →
      CoreToFullSsa.slot entry v ≠ CoreToFullSsa.slot entry id := by
    intro i id _ named same
    have := CoreToFullSsa.slot_injective _ same
    have below := older i id named
    rw [this] at below
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i inside id named
    try dsimp only at inside named
    simp only [shape] at named
    by_cases zero : i = 0
    · subst i
      rw [List.getElem?_set_self sized] at named
      obtain rfl := Option.some.inj (Option.some.inj named)
      simp [RegFile.write]
    · rw [List.getElem?_set_ne (Ne.symm zero)] at named
      simp only [RegFile.write, if_neg (Ne.symm zero), if_neg (other i id zero named)]
      exact agree.x_agree i inside id named
  · intro i inside id named
    try dsimp only at inside named
    simp only [shape] at named
    rw [List.getElem?_set_ne (by omega)] at named
    simp only [RegFile.write, if_neg (show 0 ≠ 1024 + i by omega),
      if_neg (other _ id (by omega) named)]
    exact agree.y_agree i inside id named
  · intro i inside id named
    try dsimp only at inside named
    simp only [shape] at named
    by_cases zero : i = 0
    · subst i
      simp [RegFile.write]
    · rw [List.getElem?_set_ne (Ne.symm zero)] at named
      simp only [RegFile.write, if_neg (Ne.symm zero)]
      exact agree.x_defined i inside id named
  · intro i inside id named
    try dsimp only at inside named
    simp only [shape] at named
    rw [List.getElem?_set_ne (by omega)] at named
    simp only [RegFile.write, if_neg (show 0 ≠ 1024 + i by omega)]
    exact agree.y_defined i inside id named
  · intro i inside id named
    try dsimp only at inside named
    simp only [shape] at named
    rw [List.getElem?_set_ne (by omega)] at named
    simp only [RegFile.write, if_neg (show 0 ≠ 2049 + i by omega),
      if_neg (other _ id (by omega) named)]
    exact agree.f_agree i inside id named
  · intro i inside id named
    try dsimp only at inside named
    simp only [shape] at named
    rw [List.getElem?_set_ne (by omega)] at named
    simp only [RegFile.write, if_neg (show 0 ≠ 2049 + i by omega)]
    exact agree.f_defined i inside id named

end BeamcProofs.Sim.BeamToSsa.LiftCatchEdge
