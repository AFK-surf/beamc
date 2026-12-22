import BeamcProofs.Top.LayoutNarrow
import BeamcProofs.Top.Narrow
import BeamcProofs.Sim.BeamToSsa.LiftFuncRows
import BeamcProofs.Top.LiftHopF0PrepareExports

/-! # The narrow build's register window (E1, `check_narrow` batch 1)

`check_narrow` refuses, fail closed, a module with an instruction outside `registers_narrow`: an X
register at or beyond `MAX_REG`, an implicit X count beyond `MAX_REG`, a list inside an operand
list, a typed register in a `move`, or a typed register in a `bs_match`'s command list. From it:

* `CompileSpec.registersNarrow`: every instruction of every compiled module has its operands in
  `LayoutNarrow.XBelow`, its implicit X count at most 1024, and a `move` names no `TypedReg`
  (`srcPlain` / `dstPlain` of `LiftB0Frame.move_register_b0`);
* `bsMatchUntyped_of_registers` / `placedRegisters_of_narrow`: no `bs_match` of a placed module has a
  typed register in its command list, so its destinations are plain registers (`BSM-DST-PLAIN`);
* `xNarrow_of_narrow`: at every frame placement of the real program, `nx ≤ 1024` (`xNarrow`),
  through `LayoutNarrow.placement_nx_le` with the function's arity read from its `func_info`.
-/

namespace BeamcProofs.Top.NarrowRegisters

open Aeneas Aeneas.Std Result ControlFlow
open beamc_core BeamcCore.Opt
open BeamcProofs.Ssa (add1_ok bind_eq_ok loop_ind)
open BeamcProofs.Lift.AtomTable (vec_index_ok)
open BeamcProofs.Top.LayoutNarrow (XFlat XBelow)

private theorem vec_lt {α} (k : Usize) (v : alloc.vec.Vec α) :
    (k < alloc.vec.Vec.len v) ↔ k.val < v.val.length := by
  change k.val < (alloc.vec.Vec.len v).val ↔ _
  simp [alloc.vec.Vec.len]

private theorem max_reg_val : beamc_core.beam.MAX_REG.val = 1024 := by
  simp [beamc_core.beam.MAX_REG]

/-- An operand list names no typed register (`list_untyped`); any other operand qualifies. -/
def ListUntyped : beamc_core.beam.BeamArg → Prop
  | .List items => ∀ b ∈ items.val, ∀ r isY ty, b ≠ .TypedReg r isY ty
  | _ => True

/-- What `registers_narrow` guarantees of one instruction. -/
def RegistersNarrow (ins : beamc_core.beam.BeamInstr) : Prop :=
  (∀ a ∈ ins.args.val, XBelow a) ∧
    (∀ ix, BeamcCore.Lift.ssa.lift.implicit_x ins = ok ix → ix.val ≤ 1024) ∧
    (ins.opcode = beamc_core.beam.opcodes.OP_MOVE → ∀ a ∈ ins.args.val, ∀ r isY ty,
      a ≠ .TypedReg r isY ty) ∧
    (ins.opcode = beamc_core.beam.opcodes.OP_BS_MATCH → ∀ a ∈ ins.args.val, ListUntyped a)

theorem x_item_narrow_true {a : beamc_core.beam.BeamArg}
    (h : BeamcCore.Lift.ssa.program.x_item_narrow a = ok true) : XFlat a := by
  cases a <;> simp only [BeamcCore.Lift.ssa.program.x_item_narrow, ok.injEq] at h <;>
    simp only [XFlat]
  case XReg r =>
    have : r.val < beamc_core.beam.MAX_REG.val := by simpa using h
    rw [max_reg_val] at this; exact this
  case TypedReg reg isY ty =>
    intro hy
    subst hy
    simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at h
    have : reg.val < beamc_core.beam.MAX_REG.val := by simpa using h
    rw [max_reg_val] at this; exact this
  case List => cases h

theorem x_operand_narrow_true {a : beamc_core.beam.BeamArg}
    (h : BeamcCore.Lift.ssa.program.x_operand_narrow a = ok true) : XBelow a := by
  cases a <;> simp only [BeamcCore.Lift.ssa.program.x_operand_narrow] at h <;> simp only [XBelow]
  case XReg r =>
    have : r.val < beamc_core.beam.MAX_REG.val := by simpa using h
    rw [max_reg_val] at this; exact this
  case TypedReg reg isY ty =>
    intro hy
    subst hy
    simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at h
    have : reg.val < beamc_core.beam.MAX_REG.val := by simpa using h
    rw [max_reg_val] at this; exact this
  case List items =>
    unfold BeamcCore.Lift.ssa.program.x_operand_narrow_loop at h
    refine loop_ind _ (fun (z : Bool × Usize) => items.val.length - z.2.val)
      (fun z => z.1 = true → ∀ j (hj : j < z.2.val) (hl : j < items.val.length), XFlat (items.val[j]'hl))
      (fun y => y = true → ∀ b ∈ items.val, XFlat b) ?_ (true, 0#usize) true
      (fun _ j hj => absurd hj (by simp)) h rfl
    rintro ⟨ok1, k⟩ hinv
    dsimp only at hinv
    dsimp only
    simp only [BeamcCore.Lift.ssa.program.x_operand_narrow_loop.body]
    constructor
    · intro y hy hyt
      split at hy
      · obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        cases Result.ok_injective hy
      · rename_i hge
        have hy' := Result.ok_injective hy
        simp only [done.injEq] at hy'
        subst hy'
        rw [vec_lt] at hge
        intro b hb
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
        exact hinv hyt j (by omega) hj
    · intro x' hx
      split at hx
      · rename_i hlt
        rw [vec_lt] at hlt
        obtain ⟨ba, hba, hx⟩ := (bind_eq_ok _ _ _).mp hx
        obtain ⟨b, hb, hx⟩ := (bind_eq_ok _ _ _).mp hx
        obtain ⟨k1, hk1, hx⟩ := (bind_eq_ok _ _ _).mp hx
        have hk1v := add1_ok _ _ hk1
        have hx' := Result.ok_injective hx
        simp only [cont.injEq] at hx'
        subst hx'
        refine ⟨fun hok j hj hl => ?_, by dsimp only; omega⟩
        dsimp only at hok hj
        simp only [Bool.and_eq_true] at hok
        obtain ⟨_, hbav⟩ := vec_index_ok hba
        rcases Nat.lt_succ_iff_lt_or_eq.mp (hk1v ▸ hj) with hj | rfl
        · exact hinv hok.1 j hj hl
        · rw [hok.2] at hb
          rw [← hbav]
          exact x_item_narrow_true hb
      · cases Result.ok_injective hx
  all_goals trivial

theorem typed_register_false {a : beamc_core.beam.BeamArg}
    (h : BeamcCore.Lift.ssa.program.typed_register a = ok false) : ∀ r isY ty, a ≠ .TypedReg r isY ty := by
  intro r isY ty e
  subst e
  simp [BeamcCore.Lift.ssa.program.typed_register] at h

/-- `list_untyped` answering `true`. -/
theorem list_untyped_true {a : beamc_core.beam.BeamArg}
    (h : BeamcCore.Lift.ssa.program.list_untyped a = ok true) : ListUntyped a := by
  cases a <;> simp only [BeamcCore.Lift.ssa.program.list_untyped] at h <;> simp only [ListUntyped]
  case List items =>
    unfold BeamcCore.Lift.ssa.program.list_untyped_loop at h
    refine loop_ind _ (fun (z : Bool × Usize) => items.val.length - z.2.val)
      (fun z => z.1 = true → ∀ j (hj : j < z.2.val) (hl : j < items.val.length), ∀ r isY ty,
        items.val[j]'hl ≠ .TypedReg r isY ty)
      (fun y => y = true → ∀ b ∈ items.val, ∀ r isY ty, b ≠ .TypedReg r isY ty) ?_ (true, 0#usize) true
      (fun _ j hj => absurd hj (by simp)) h rfl
    rintro ⟨ok1, k⟩ hinv
    dsimp only at hinv
    dsimp only
    simp only [BeamcCore.Lift.ssa.program.list_untyped_loop.body]
    constructor
    · intro y hy hyt
      split at hy
      · obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        cases Result.ok_injective hy
      · rename_i hge
        have hy' := Result.ok_injective hy
        simp only [done.injEq] at hy'
        subst hy'
        rw [vec_lt] at hge
        intro b hb
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
        exact hinv hyt j (by omega) hj
    · intro x' hx
      split at hx
      · rename_i hlt
        rw [vec_lt] at hlt
        obtain ⟨ba, hba, hx⟩ := (bind_eq_ok _ _ _).mp hx
        obtain ⟨b, hb, hx⟩ := (bind_eq_ok _ _ _).mp hx
        obtain ⟨k1, hk1, hx⟩ := (bind_eq_ok _ _ _).mp hx
        have hk1v := add1_ok _ _ hk1
        have hx' := Result.ok_injective hx
        simp only [cont.injEq] at hx'
        subst hx'
        refine ⟨fun hok j hj hl => ?_, by dsimp only; omega⟩
        dsimp only at hok hj
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hok
        obtain ⟨_, hbav⟩ := vec_index_ok hba
        rcases Nat.lt_succ_iff_lt_or_eq.mp (hk1v ▸ hj) with hj | rfl
        · exact hinv hok.1 j hj hl
        · rw [hok.2] at hb
          rw [← hbav]
          exact typed_register_false hb
      · cases Result.ok_injective hx
  all_goals trivial

/-- `registers_narrow` answering `true`. -/
theorem registers_narrow_true {ins : beamc_core.beam.BeamInstr}
    (h : BeamcCore.Lift.ssa.program.registers_narrow ins = ok true) : RegistersNarrow ins := by
  unfold BeamcCore.Lift.ssa.program.registers_narrow at h
  obtain ⟨ix0, hix0, h⟩ := (bind_eq_ok _ _ _).mp h
  unfold BeamcCore.Lift.ssa.program.registers_narrow_loop at h
  have key := loop_ind _ (fun (z : Bool × Usize) => ins.args.val.length - z.2.val)
    (fun z => z.1 = true → ix0.val ≤ 1024 ∧ ∀ j (hj : j < z.2.val) (hl : j < ins.args.val.length),
      XBelow (ins.args.val[j]'hl) ∧ (ins.opcode = beamc_core.beam.opcodes.OP_MOVE →
        ∀ r isY ty, ins.args.val[j]'hl ≠ .TypedReg r isY ty) ∧
        (ins.opcode = beamc_core.beam.opcodes.OP_BS_MATCH → ListUntyped (ins.args.val[j]'hl)))
    (fun y => y = true → ix0.val ≤ 1024 ∧ ∀ j (hl : j < ins.args.val.length),
      XBelow (ins.args.val[j]'hl) ∧ (ins.opcode = beamc_core.beam.opcodes.OP_MOVE →
        ∀ r isY ty, ins.args.val[j]'hl ≠ .TypedReg r isY ty) ∧
        (ins.opcode = beamc_core.beam.opcodes.OP_BS_MATCH → ListUntyped (ins.args.val[j]'hl))) ?_
    (decide (ix0 ≤ beamc_core.beam.MAX_REG), 0#usize) true
    (fun hd => ⟨by
        have : ix0.val ≤ beamc_core.beam.MAX_REG.val := by simpa using hd
        rw [max_reg_val] at this; exact this,
      fun j hj => absurd hj (by simp)⟩) h rfl
  · obtain ⟨hix, all⟩ := key
    refine ⟨fun a ha => ?_, fun ix hix' => ?_, fun hop a ha r isY ty => ?_, fun hop a ha => ?_⟩
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
      exact (all j hj).1
    · rw [hix0] at hix'
      cases Result.ok_injective hix'
      exact hix
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
      exact (all j hj).2.1 hop r isY ty
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
      exact (all j hj).2.2 hop
  rintro ⟨ok1, k⟩ hinv
  dsimp only at hinv
  dsimp only
  simp only [BeamcCore.Lift.ssa.program.registers_narrow_loop.body]
  constructor
  · intro y hy hyt
    split at hy
    · obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      cases Result.ok_injective hy
    · rename_i hge
      have hy' := Result.ok_injective hy
      simp only [done.injEq] at hy'
      subst hy'
      rw [vec_lt] at hge
      obtain ⟨h0, all⟩ := hinv hyt
      exact ⟨h0, fun j hl => all j (by omega) hl⟩
  · intro x' hx
    split at hx
    · rename_i hlt
      rw [vec_lt] at hlt
      obtain ⟨ba, hba, hx⟩ := (bind_eq_ok _ _ _).mp hx
      obtain ⟨b, hb, hx⟩ := (bind_eq_ok _ _ _).mp hx
      obtain ⟨ok2, hok2, hx⟩ := (bind_eq_ok _ _ _).mp hx
      obtain ⟨k1, hk1, hx⟩ := (bind_eq_ok _ _ _).mp hx
      have hk1v := add1_ok _ _ hk1
      have hx' := Result.ok_injective hx
      simp only [cont.injEq] at hx'
      subst hx'
      refine ⟨fun hok => ?_, by dsimp only; omega⟩
      dsimp only at hok
      obtain ⟨_, hbav⟩ := vec_index_ok hba
      -- the step's flags: the old flag, the operand's window, (on a move) its plainness and (on a
      -- `bs_match`) its untyped command list
      have step : ok1 = true ∧ b = true ∧ (ins.opcode = beamc_core.beam.opcodes.OP_MOVE →
          BeamcCore.Lift.ssa.program.typed_register ba = ok false) ∧ (ins.opcode = beamc_core.beam.opcodes.OP_BS_MATCH →
          BeamcCore.Lift.ssa.program.list_untyped ba = ok true) := by
        split at hok2
        · rename_i hmove
          obtain ⟨b1, hb1, hok2⟩ := (bind_eq_ok _ _ _).mp hok2
          cases Result.ok_injective hok2
          simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hok
          cases b1
          · refine ⟨hok.1.1, hok.1.2, fun _ => hb1, fun e => ?_⟩
            have := hmove.symm.trans e
            simp [beamc_core.beam.opcodes.OP_MOVE, beamc_core.beam.opcodes.OP_BS_MATCH] at this
          · simp at hok
        · split at hok2
          · rename_i hmove hbsm
            obtain ⟨b1, hb1, hok2⟩ := (bind_eq_ok _ _ _).mp hok2
            cases Result.ok_injective hok2
            simp only [Bool.and_eq_true] at hok
            rw [hok.2] at hb1
            exact ⟨hok.1.1, hok.1.2, fun e => absurd e hmove, fun _ => hb1⟩
          · rename_i hmove hbsm
            cases Result.ok_injective hok2
            simp only [Bool.and_eq_true] at hok
            exact ⟨hok.1, hok.2, fun e => absurd e hmove, fun e => absurd e hbsm⟩
      obtain ⟨hok1, hbt, hplain, huntyped⟩ := step
      obtain ⟨h0, all⟩ := hinv hok1
      refine ⟨h0, fun j hj hl => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp (hk1v ▸ hj) with hj | rfl
      · exact all j hj hl
      · rw [hbt] at hb
        rw [← hbav]
        exact ⟨x_operand_narrow_true hb, fun hop => typed_register_false (hplain hop),
          fun hop => list_untyped_true (huntyped hop)⟩
    · cases Result.ok_injective hx

/-- `module_registers_narrow` answering `true`: every instruction of `m` is `RegistersNarrow`. -/
theorem module_registers_narrow_true {m : beamc_core.beam.BeamModule}
    (h : BeamcCore.Lift.ssa.program.module_registers_narrow m = ok true) :
    ∀ ins ∈ m.code.val, RegistersNarrow ins := by
  unfold BeamcCore.Lift.ssa.program.module_registers_narrow
    BeamcCore.Lift.ssa.program.module_registers_narrow_loop at h
  refine loop_ind _ (fun (z : Bool × Usize) => m.code.val.length - z.2.val)
    (fun z => z.1 = true → ∀ j (hj : j < z.2.val) (hl : j < m.code.val.length),
      RegistersNarrow (m.code.val[j]'hl))
    (fun y => y = true → ∀ ins ∈ m.code.val, RegistersNarrow ins) ?_ (true, 0#usize) true
    (fun _ j hj => absurd hj (by simp)) h rfl
  rintro ⟨ok1, k⟩ hinv
  dsimp only at hinv
  dsimp only
  simp only [BeamcCore.Lift.ssa.program.module_registers_narrow_loop.body]
  constructor
  · intro y hy hyt
    split at hy
    · obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      cases Result.ok_injective hy
    · rename_i hge
      have hy' := Result.ok_injective hy
      simp only [done.injEq] at hy'
      subst hy'
      rw [vec_lt] at hge
      intro ins hins
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hins
      exact hinv hyt j (by omega) hj
  · intro x' hx
    split at hx
    · rename_i hlt
      rw [vec_lt] at hlt
      obtain ⟨bi, hbi, hx⟩ := (bind_eq_ok _ _ _).mp hx
      obtain ⟨b, hb, hx⟩ := (bind_eq_ok _ _ _).mp hx
      obtain ⟨k1, hk1, hx⟩ := (bind_eq_ok _ _ _).mp hx
      have hk1v := add1_ok _ _ hk1
      have hx' := Result.ok_injective hx
      simp only [cont.injEq] at hx'
      subst hx'
      refine ⟨fun hok j hj hl => ?_, by dsimp only; omega⟩
      dsimp only at hok hj
      simp only [Bool.and_eq_true] at hok
      obtain ⟨_, hbiv⟩ := vec_index_ok hbi
      rcases Nat.lt_succ_iff_lt_or_eq.mp (hk1v ▸ hj) with hj | rfl
      · exact hinv hok.1 j hj hl
      · rw [hok.2] at hb
        rw [← hbiv]
        exact registers_narrow_true hb
    · cases Result.ok_injective hx

/-- `first_wide_register_module` reaching the end: every instruction of every module is
`RegistersNarrow`. -/
theorem first_wide_register_module_ok {prog : BeamcCore.Lift.beam.BeamProgram} {w : Usize}
    (h : BeamcCore.Lift.ssa.program.first_wide_register_module prog = ok w)
    (ge : prog.modules.val.length ≤ w.val) :
    ∀ m ∈ prog.modules.val, ∀ ins ∈ m.code.val, RegistersNarrow ins := by
  unfold BeamcCore.Lift.ssa.program.first_wide_register_module
    BeamcCore.Lift.ssa.program.first_wide_register_module_loop at h
  dsimp only at h
  have key := loop_ind _ (fun (z : Usize × Usize) => prog.modules.val.length - z.2.val)
    (fun z => z.1.val ≤ prog.modules.val.length ∧ (z.1.val = prog.modules.val.length →
      ∀ i (hi : i < prog.modules.val.length), i < z.2.val →
        ∀ ins ∈ (prog.modules.val[i]'hi).code.val, RegistersNarrow ins))
    (fun r : Usize => r.val ≤ prog.modules.val.length ∧ (r.val = prog.modules.val.length →
      ∀ i (hi : i < prog.modules.val.length), ∀ ins ∈ (prog.modules.val[i]'hi).code.val,
        RegistersNarrow ins)) ?_
    (alloc.vec.Vec.len prog.modules, 0#usize) w
    ⟨by simp [alloc.vec.Vec.len], fun _ i _ lt => absurd lt (by simp)⟩ h
  · intro m hm
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
    obtain ⟨le, all⟩ := key
    exact all (by omega) i hi
  rintro ⟨bad, i⟩ ⟨le, held⟩
  dsimp only at le held ⊢
  simp only [BeamcCore.Lift.ssa.program.first_wide_register_module_loop.body]
  constructor
  · intro y hy
    refine ⟨?_, fun yEq => ?_⟩
    · split at hy
      · split at hy
        · obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
          obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
          obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
          obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
          cases Result.ok_injective hy
        · cases Result.ok_injective hy; exact le
      · cases Result.ok_injective hy; exact le
    split at hy
    · rename_i same
      split at hy
      · obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        cases Result.ok_injective hy
      · rename_i ge'
        rw [vec_lt] at ge'
        have hy' := Result.ok_injective hy
        simp only [done.injEq] at hy'
        subst hy'
        intro i' hi'
        exact held yEq i' hi' (by omega)
    · rename_i notSame
      have hy' := Result.ok_injective hy
      simp only [done.injEq] at hy'
      subst hy'
      have : bad.val ≠ prog.modules.val.length := by
        intro e; apply notSame; apply UScalar.eq_of_val_eq; simp [alloc.vec.Vec.len, e]
      exact absurd yEq this
  · intro x' hx
    split at hx
    · rename_i same
      have bv : bad.val = prog.modules.val.length := by
        rw [same]; simp [alloc.vec.Vec.len]
      split at hx
      · rename_i lt
        rw [vec_lt] at lt
        obtain ⟨bm, hbm, hx⟩ := (bind_eq_ok _ _ _).mp hx
        obtain ⟨_, hbmv⟩ := vec_index_ok hbm
        obtain ⟨b, hb, hx⟩ := (bind_eq_ok _ _ _).mp hx
        obtain ⟨bad1, hbad1, hx⟩ := (bind_eq_ok _ _ _).mp hx
        obtain ⟨i3, hi3, hx⟩ := (bind_eq_ok _ _ _).mp hx
        have iv := add1_ok _ _ hi3
        have hx' := Result.ok_injective hx
        simp only [cont.injEq] at hx'
        subst hx'
        refine ⟨?_, by dsimp only; omega⟩
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte] at hbad1
          cases Result.ok_injective hbad1
          exact ⟨by dsimp only; omega, fun e => absurd e (by dsimp only at e ⊢; omega)⟩
        · simp only [↓reduceIte] at hbad1
          cases Result.ok_injective hbad1
          refine ⟨le, fun e i' hi' lt2 => ?_⟩
          dsimp only at e lt2
          rcases Nat.lt_or_ge i' i.val with l | g
          · exact held e i' hi' l
          · have e2 : i' = i.val := by omega
            subst e2
            rw [← hbmv]
            exact module_registers_narrow_true hb
      · cases Result.ok_injective hx
    · cases Result.ok_injective hx

/-- **The register window in the certified build** (`check_narrow`, `first_wide_register_module`). -/
theorem registers_of_narrow {prog : BeamcCore.Lift.beam.BeamProgram} {core : ssa.SsaProgram}
    (h : BeamcCore.Lift.ssa.program.check_narrow prog core true = ok (.Ok ())) :
    ∀ m ∈ prog.modules.val, ∀ ins ∈ m.code.val, RegistersNarrow ins := by
  obtain ⟨_, _, _, _, _, w, hw, wge, -⟩ := Narrow.check_narrow_ok' h
  exact first_wide_register_module_ok hw wge

/-- A prepared function's arity is at most 1024 when every implicit X count of its module is: the arity
is the `func_info`'s third operand, which is `implicit_x` of that instruction. -/
theorem arity_le_of_implicit {m : beamc_core.beam.BeamModule} {info : ssa.program.FuncInfo}
    {localName : U32}
    (operands : BeamcCore.Lift.ssa.program.func_info_operands m info.info_idx = ok (.Ok (localName, info.arity)))
    (opcode : ∃ ins, m.code.val[info.info_idx.val]? = some ins ∧ ins.opcode = beamc_core.beam.opcodes.OP_FUNC_INFO)
    (implicitX : ∀ ins ∈ m.code.val, ∀ ix, BeamcCore.Lift.ssa.lift.implicit_x ins = ok ix → ix.val ≤ 1024) :
    info.arity.val ≤ 1024 := by
  obtain ⟨ins, w, atIns, arg1, arg2, arityEq⟩ := PrepareExports.func_info_operands_ok operands
  obtain ⟨ins', atIns', op⟩ := opcode
  rw [atIns] at atIns'
  cases Option.some.inj atIns'
  have len3 : 2 < ins.args.val.length := (List.getElem?_eq_some_iff.mp arg2).1
  have h0 := BeamcProofs.Sim.BeamToSsa.LiftRegisters.indexed_of_getElem? ins.args 0#usize
    (ins.args.val[0]'(by omega)) (List.getElem?_eq_getElem _)
  have h2 := BeamcProofs.Sim.BeamToSsa.LiftRegisters.indexed_of_getElem? ins.args 2#usize _ arg2
  obtain ⟨u0, hu0⟩ : ∃ v, BeamcCore.Lift.ssa.lift.uval (ins.args.val[0]'(by omega)) = ok v := by
    cases ins.args.val[0]'(by omega) <;> simp only [BeamcCore.Lift.ssa.lift.uval] <;>
      first | exact ⟨_, rfl⟩ | (split <;> exact ⟨_, rfl⟩)
  have opc : ins.opcode = 2#u16 := by rw [op]; simp [beamc_core.beam.opcodes.OP_FUNC_INFO]
  have implicit : BeamcCore.Lift.ssa.lift.implicit_x ins = ok (UScalar.cast .U32 w) := by
    unfold BeamcCore.Lift.ssa.lift.implicit_x
    simp only [alloc.vec.Vec.is_empty, bind_ok]
    split
    · rename_i hz
      exfalso
      simp only [decide_eq_true_eq] at hz
      have : ins.args.val.length = 0 := hz
      omega
    · rw [h0, bind_ok, hu0, bind_ok, bind_ok, opc]
      simp only [h2, bind_ok, BeamcCore.Lift.ssa.lift.uval]
      first
        | rfl
        | decide
        | (split <;> first | rfl | (rename_i heq; simp at heq) | (simp_all))
  rw [arityEq]
  exact implicitX ins (List.mem_of_getElem? atIns) _ implicit

/-- `arity_le_of_implicit` in a module whose instructions are all `RegistersNarrow`. -/
theorem arity_le_of_registers {m : beamc_core.beam.BeamModule} {info : ssa.program.FuncInfo}
    {localName : U32}
    (operands : BeamcCore.Lift.ssa.program.func_info_operands m info.info_idx = ok (.Ok (localName, info.arity)))
    (opcode : ∃ ins, m.code.val[info.info_idx.val]? = some ins ∧ ins.opcode = beamc_core.beam.opcodes.OP_FUNC_INFO)
    (narrow : ∀ ins ∈ m.code.val, RegistersNarrow ins) :
    info.arity.val ≤ 1024 :=
  arity_le_of_implicit operands opcode fun ins member => (narrow ins member).2.1

/-- **`xNarrow` from the certified build** (`check_narrow`, `first_wide_register_module`): at every
frame placement of the real program the X area is at most `MAX_REG` (`LiftB0Frame`'s premise
`site.state.lay.nx.val ≤ 1024`). The placed function's arity is its `func_info`'s third operand
(`LiftFuncRows.prepared_rows`), whose implicit X count the check bounds. -/
theorem xNarrow_of_narrow {World : Type} {runtime : BeamcProofs.Spec.Runtime World}
    {core : BeamcCore.Opt.ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core]
    {real : LiftHopGeneric.RealLift core} {lifted : BeamcProofs.Sim.BeamToSsa.LiftSsaExt.Program}
    {folded : BeamcProofs.Sim.BeamToSsa.LiftGuard.SourceProgram}
    {s t : BeamcProofs.Spec.FullMachine.Frame}
    (setting : LiftHopGeneric.Setting runtime core real lifted folded)
    (narrow : BeamcCore.Lift.ssa.program.check_narrow real.beam core true = ok (.Ok ()))
    (site : BeamcProofs.Sim.BeamToSsa.LiftMixed.FramePlacement core s t) :
    site.state.lay.nx.val ≤ 1024 := by
  have regs := registers_of_narrow narrow
  obtain ⟨_, _, few, _⟩ := Narrow.check_narrow_ok narrow
  obtain ⟨plan, info, prepared, infoMem, atM, -, readyFi⟩ := site.lifted.origin _ setting.prog
  have narrowM := regs _ (List.mem_of_getElem? atM)
  obtain ⟨mi, m', rows, f, hf, atM', moduleIs, scanned, startIs, infoIs, -, -, localName, operands⟩ :=
    BeamcProofs.Sim.BeamToSsa.LiftFuncRows.prepared_rows prepared info infoMem
  have miSmall : mi < real.beam.modules.val.length := (List.getElem?_eq_some_iff.mp atM').1
  have sameIndex : info.module.val = mi := by rw [moduleIs]; exact Nat.mod_eq_of_lt (by omega)
  rw [sameIndex, atM'] at atM
  cases Option.some.inj atM
  have marker := BeamcProofs.Sim.BeamToSsa.LiftScan.scanned_function_marker scanned
    (List.getElem_mem hf)
  rw [← infoIs] at marker
  have opcode : ∃ ins, site.lifted.input.m.code.val[info.info_idx.val]? = some ins ∧
      ins.opcode = beamc_core.beam.opcodes.OP_FUNC_INFO := by
    unfold BeamcProofs.Sim.BeamToSsa.LiftScan.opcodeAt at marker
    cases hc : site.lifted.input.m.code.val[info.info_idx.val]? with
    | none => rw [hc] at marker; cases marker
    | some ins => rw [hc] at marker; exact ⟨ins, rfl, Option.some.inj marker⟩
  have arity := arity_le_of_registers operands opcode narrowM
  refine LayoutNarrow.placement_nx_le site (by rw [readyFi]; exact arity) ?_
  intro j ins _ _ atJ
  have := narrowM ins (List.mem_of_getElem? atJ)
  exact ⟨fun a member => .of_below (this.1 a member), this.2.1⟩

/-- **`srcPlain` / `dstPlain` at a placement** (`check_narrow`, `first_wide_register_module`): no
`move` of the placed module names a typed register. -/
theorem movePlain_of_narrow {World : Type} {runtime : BeamcProofs.Spec.Runtime World}
    {core : BeamcCore.Opt.ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core]
    {real : LiftHopGeneric.RealLift core} {lifted : BeamcProofs.Sim.BeamToSsa.LiftSsaExt.Program}
    {folded : BeamcProofs.Sim.BeamToSsa.LiftGuard.SourceProgram}
    {s t : BeamcProofs.Spec.FullMachine.Frame}
    (setting : LiftHopGeneric.Setting runtime core real lifted folded)
    (narrow : BeamcCore.Lift.ssa.program.check_narrow real.beam core true = ok (.Ok ()))
    (site : BeamcProofs.Sim.BeamToSsa.LiftMixed.FramePlacement core s t) :
    ∀ ins ∈ site.lifted.input.m.code.val, ins.opcode = beamc_core.beam.opcodes.OP_MOVE →
      ∀ a ∈ ins.args.val, ∀ r isY ty, a ≠ .TypedReg r isY ty :=
  fun ins hins hop =>
    (registers_of_narrow narrow _ (LiftHopGeneric.placement_module_mem setting site) ins hins).2.2.1 hop

/-- **`BSM-DST-PLAIN` from the register window** (`registers_narrow`'s `bs_match` clause): in a module
whose instructions are all `RegistersNarrow`, no item of a `bs_match`'s command list is a typed
register, so neither are its destinations (`integer` / `binary` at +5, `get_tail` at +3;
`LiftHop.BsMatchDispatch.MatchPiecePlacement.continuing`). It reads only the register clause, not
`check_narrow`'s opcode allow list (which refuses 182 today). -/
theorem bsMatchUntyped_of_registers {m : beamc_core.beam.BeamModule}
    (regs : ∀ ins ∈ m.code.val, RegistersNarrow ins) :
    ∀ ins ∈ m.code.val, ins.opcode = 182#u16 →
      ∀ items : alloc.vec.Vec beamc_core.beam.BeamArg, .List items ∈ ins.args.val →
        ∀ b ∈ items.val, ∀ r isY ty, b ≠ .TypedReg r isY ty :=
  fun ins hins hop items mem =>
    (regs ins hins).2.2.2 (by rw [hop]; simp [beamc_core.beam.opcodes.OP_BS_MATCH]) _ mem

/-- **The register window at a placement** (`check_narrow`, `first_wide_register_module`): every
instruction of the placed module is `RegistersNarrow`. -/
theorem placedRegisters_of_narrow {World : Type} {runtime : BeamcProofs.Spec.Runtime World}
    {core : BeamcCore.Opt.ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core]
    {real : LiftHopGeneric.RealLift core} {lifted : BeamcProofs.Sim.BeamToSsa.LiftSsaExt.Program}
    {folded : BeamcProofs.Sim.BeamToSsa.LiftGuard.SourceProgram}
    {s t : BeamcProofs.Spec.FullMachine.Frame}
    (setting : LiftHopGeneric.Setting runtime core real lifted folded)
    (narrow : BeamcCore.Lift.ssa.program.check_narrow real.beam core true = ok (.Ok ()))
    (site : BeamcProofs.Sim.BeamToSsa.LiftMixed.FramePlacement core s t) :
    ∀ ins ∈ site.lifted.input.m.code.val, RegistersNarrow ins :=
  registers_of_narrow narrow _ (LiftHopGeneric.placement_module_mem setting site)

end BeamcProofs.Top.NarrowRegisters
