import BeamcProofs.Top.LiftHopSharedFacts
import BeamcProofs.Top.LayoutNarrowY
import BeamcProofs.Top.NarrowStackY
import BeamcProofs.Top.LiftB0Tuple
import BeamcProofs.Top.DecodeProj

/-! # Program conditions the decoder gives (`FLOAT-BYTECODE` / `BIT-BYTECODE`)

The site theorems of the F3, F4 and F5 instructions put conditions on the program's bytecode. A module of a
real lifter output was accepted by `decode_module` (`RealLift.decoded`), whose validator checks most of
them (`beam/validate.rs`):

* `decoded_keeps`: every operand keeps the X and Y counts of the layout pass at most `MAX_REG`, at any
  nesting (the validator admits operand lists nested up to three deep);
* `decoded_implicit`: so does every implicit X count (call arities and `func_info`'s, at most 255);
* `decoded_alloc`: an `allocate*` asks for at most `MAX_REG` Y slots;
* `checked_fits`: the operands the lifter keeps 32 bits of fit in them (`check_narrowed`); `decoded_unit`
  is the unit of `bs_get_float2`, `decoded_index` the index of `set_tuple_element`.

Nothing here assumes `check_narrow`: the certified build refuses these opcodes today, so a fact taken from
its success would say nothing about a program that has one.
-/

namespace BeamcProofs.Top.DecoderFacts

open Aeneas Aeneas.Std Result
open BeamcProofs.Top.LiftHopGeneric
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.Top.LayoutNarrow (XFlat YFlat KeepsX KeepsY max_reg_in_flat max_reg_in_flat_y)
open BeamcProofs.Sim.BeamToSsa
open beamc_core.beam (BeamInstr BeamModule BeamArg)

set_option maxHeartbeats 2000000

/-- Every instruction of a module of a real lifter output passed `check_instr_operands`. -/
theorem decoded_checked {core : BeamcCore.Opt.ssa.SsaProgram} (real : RealLift core) {m : BeamModule}
    (member : m ∈ real.beam.modules.val) {ins : BeamInstr} (inCode : ins ∈ m.code.val) :
    ∃ (decoded : BeamModule) (dv : Slice Bool),
      beamc_core.beam.validate.check_instr_operands decoded dv ins = ok (.Ok ()) := by
  obtain ⟨bytes, decoded, decodes, rfl⟩ := real.decoded m member
  obtain ⟨dv, _, checked⟩ := BeamcProofs.Frontend.decode_module_operands decodes
  exact ⟨decoded, _, checked ins inCode⟩

/-! ## The layout counts -/

/-- `max_reg_in` keeps each count at most `MAX_REG` on this operand. -/
def Keeps (a : BeamArg) : Prop :=
  ∀ (mx my mf : U32) (r : U32 × U32 × U32), BeamcCore.Lift.ssa.lift.max_reg_in a mx my mf = ok r →
    (mx.val ≤ 1024 → r.1.val ≤ 1024) ∧ (my.val ≤ 1024 → r.2.1.val ≤ 1024)

/-- The loop over a list operand keeps the counts when each item does. -/
theorem max_reg_in_loop_keeps {items : alloc.vec.Vec BeamArg} (each : ∀ b ∈ items.val, Keeps b) :
    ∀ (n : Nat) (i : Usize) (mx my mf : U32) (r : U32 × U32 × U32), items.val.length - i.val = n →
      BeamcCore.Lift.ssa.lift.max_reg_in_loop items mx my mf i = ok r →
      (mx.val ≤ 1024 → r.1.val ≤ 1024) ∧ (my.val ≤ 1024 → r.2.1.val ≤ 1024) := by
  intro n
  induction n with
  | zero =>
    intro i mx my mf r hn run
    rw [BeamcCore.Lift.ssa.lift.max_reg_in_loop] at run
    split at run
    · rename_i inside
      have : i.val < items.val.length := by simpa using inside
      omega
    · obtain rfl := (Result.ok_injective run).symm; exact ⟨id, id⟩
  | succ n ih =>
    intro i mx my mf r hn run
    rw [BeamcCore.Lift.ssa.lift.max_reg_in_loop] at run
    split at run
    · obtain ⟨ba, hba, run⟩ := (bind_eq_ok _ _ _).mp run
      have member : ba ∈ items.val := by
        obtain ⟨inside, equal⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hba
        exact equal ▸ List.getElem_mem inside
      obtain ⟨⟨mx1, my1, mf1⟩, hr, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨i2, hi2, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨stepX, stepY⟩ := each _ member _ _ _ _ hr
      have e := UScalar.add_equiv i 1#usize
      rw [hi2] at e
      have i2v : i2.val = i.val + 1 := by simp at e; omega
      obtain ⟨restX, restY⟩ := ih i2 mx1 my1 mf1 r (by omega) run
      exact ⟨fun h => restX (stepX h), fun h => restY (stepY h)⟩
    · obtain rfl := (Result.ok_injective run).symm; exact ⟨id, id⟩

/-- **An operand the validator accepted keeps the layout counts at most `MAX_REG`**, whatever lists it
nests: `check_arg_ranges` walks the same nesting as `max_reg_in`, and refuses it past depth 2. -/
theorem max_reg_in_checked {m : BeamModule} {dv : Slice Bool} :
    ∀ (fuel : Nat) (a : BeamArg) (depth : U32), 3 - depth.val ≤ fuel →
      beamc_core.beam.validate.check_arg_ranges m dv a depth = ok (.Ok ()) → Keeps a := by
  intro fuel
  induction fuel with
  | zero =>
    intro a depth low accepted mx my mf r run
    cases a with
    | List items =>
      exfalso
      unfold beamc_core.beam.validate.check_arg_ranges at accepted
      split at accepted
      · obtain ⟨_, _, accepted⟩ := (BeamcProofs.Frontend.bind_tc_ok_iff _ _ _).mp accepted
        simp at accepted
      · rename_i shallow
        apply shallow
        show (2#u32 : U32).val < depth.val
        simp
        omega
    | _ =>
      have inRange := BeamcProofs.Frontend.check_arg_ranges_in_range accepted
      exact ⟨fun hmx => max_reg_in_flat (by first | trivial | exact inRange | exact fun _ => inRange) hmx run,
        fun hmy => max_reg_in_flat_y (by first | trivial | exact inRange | exact fun _ => inRange) hmy run⟩
  | succ fuel ih =>
    intro a depth low accepted mx my mf r run
    cases a with
    | List items =>
      unfold beamc_core.beam.validate.check_arg_ranges at accepted
      split at accepted
      · obtain ⟨_, _, accepted⟩ := (BeamcProofs.Frontend.bind_tc_ok_iff _ _ _).mp accepted
        simp at accepted
      · obtain ⟨deeper, added, accepted⟩ := (BeamcProofs.Frontend.bind_tc_ok_iff _ _ _).mp accepted
        have deeperVal : deeper.val = depth.val + 1 := by
          have e := UScalar.add_equiv depth 1#u32
          rw [added] at e
          simp at e
          omega
        have sameItems : (alloc.vec.Vec.deref items).val = items.val := by
          show (Slice.from items.val items.property).val = items.val
          rw [Slice.from_val]
        unfold beamc_core.beam.validate.check_args_ranges at accepted
        obtain ⟨err, loopRun, accepted⟩ := (BeamcProofs.Frontend.bind_tc_ok_iff _ _ _).mp accepted
        cases err with
        | some ce => simp at accepted
        | none =>
          have each : ∀ b ∈ items.val, Keeps b := by
            intro b member
            rw [← sameItems] at member
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem member
            exact ih _ deeper (by omega)
              (BeamcProofs.Frontend.check_args_ranges_loop_none _ none 0#usize rfl loopRun j hj (by simp))
          rw [BeamcCore.Lift.ssa.lift.max_reg_in] at run
          exact max_reg_in_loop_keeps each _ 0#usize mx my mf r rfl run
    | _ =>
      have inRange := BeamcProofs.Frontend.check_arg_ranges_in_range accepted
      exact ⟨fun hmx => max_reg_in_flat (by first | trivial | exact inRange | exact fun _ => inRange) hmx run,
        fun hmy => max_reg_in_flat_y (by first | trivial | exact inRange | exact fun _ => inRange) hmy run⟩

/-- **Every operand of a decoded instruction keeps the layout counts at most `MAX_REG`.** -/
theorem decoded_keeps {core : BeamcCore.Opt.ssa.SsaProgram} (real : RealLift core) {m : BeamModule}
    (member : m ∈ real.beam.modules.val) {ins : BeamInstr} (inCode : ins ∈ m.code.val) :
    ∀ a ∈ ins.args.val, KeepsX a ∧ KeepsY a := by
  intro a argMember
  obtain ⟨decoded, dv, checked⟩ := decoded_checked real member inCode
  obtain ⟨⟨r, ranges⟩, _⟩ := BeamcProofs.Frontend.check_instr_operands_parts checked
  have keeps : Keeps a := by
    unfold beamc_core.beam.validate.check_args_ranges at ranges
    obtain ⟨err, run, ranges⟩ := (BeamcProofs.Frontend.bind_tc_ok_iff _ _ _).mp ranges
    cases err with
    | some ce => simp at ranges
    | none =>
      rw [← LiftB0Tuple.deref_val] at argMember
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem argMember
      exact max_reg_in_checked 3 _ 0#u32 (by omega)
        (BeamcProofs.Frontend.check_args_ranges_loop_none _ none 0#usize rfl run j hj (by simp))
  exact ⟨fun mx my mf r small run => (keeps mx my mf r run).1 small,
    fun mx my mf r small run => (keeps mx my mf r run).2 small⟩

/-- **A decoded `allocate*` asks for at most `MAX_REG` Y slots.** -/
theorem decoded_alloc {core : BeamcCore.Opt.ssa.SsaProgram} (real : RealLift core) {m : BeamModule}
    (member : m ∈ real.beam.modules.val) {ins : BeamInstr} (inCode : ins ∈ m.code.val) :
    LayoutNarrow.AllocBelow ins := by
  intro op a found u value
  obtain ⟨decoded, dv, checked⟩ := decoded_checked real member inCode
  obtain ⟨w, at0, small⟩ :=
    NarrowStackY.check_bounds_alloc (NarrowStackY.check_instr_operands_bounds checked) op
  obtain rfl := Option.some.inj (at0.symm.trans found)
  have same : w = u := by
    simp only [BeamcCore.Lift.ssa.lift.uval] at value
    exact Result.ok_injective value
  subst same
  rw [UScalar.cast_val_eq]
  exact le_trans (Nat.mod_le _ _) small

/-! ## The implicit X count -/

private theorem opne {a b c : U16} (h : a = b) (d : b ≠ c) : ¬ a = c := by rw [h]; exact d

/-- The operand check of `check_bounds` at a bound of 255: position `pos` holds an unsigned at most 255. -/
local macro "bounded_operand" h:ident : tactic => `(tactic|
  (obtain ⟨ba, hba, $h:ident⟩ := (bind_eq_ok _ _ _).mp $h:ident
   obtain ⟨inside, equal⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hba
   cases ba
   case Unsigned v =>
     try dsimp only at $h:ident
     split at $h:ident
     · rename_i small
       exact ⟨v, by rw [← equal]; exact List.getElem?_eq_getElem inside, small⟩
     · obtain ⟨_, -, $h:ident⟩ := (bind_eq_ok _ _ _).mp $h:ident
       obtain ⟨_, -, $h:ident⟩ := (bind_eq_ok _ _ _).mp $h:ident
       cases Result.ok_injective $h:ident
   all_goals
     obtain ⟨_, -, $h:ident⟩ := (bind_eq_ok _ _ _).mp $h:ident
     obtain ⟨_, -, $h:ident⟩ := (bind_eq_ok _ _ _).mp $h:ident
     cases Result.ok_injective $h:ident))

open beamc_core.beam.opcodes in
/-- The arity operand of a call is an unsigned at most 255. -/
theorem check_bounds_arity {ins : BeamInstr}
    (h : beamc_core.beam.validate.check_bounds ins = ok (.Ok ()))
    (op : ins.opcode = OP_CALL ∨ ins.opcode = OP_CALL_LAST ∨ ins.opcode = OP_CALL_ONLY ∨
      ins.opcode = OP_CALL_EXT ∨ ins.opcode = OP_CALL_EXT_LAST ∨ ins.opcode = OP_CALL_EXT_ONLY ∨
      ins.opcode = OP_APPLY ∨ ins.opcode = OP_APPLY_LAST ∨ ins.opcode = OP_CALL_FUN) :
    ∃ v : U64, ins.args.val[(0#usize : Usize).val]? = some (.Unsigned v) ∧ v ≤ 255#u64 := by
  unfold beamc_core.beam.validate.check_bounds at h
  rcases op with op | op | op | op | op | op | op | op | op
  · rw [if_pos op] at h
    bounded_operand h
  · rw [if_neg (opne op (by with_unfolding_all decide) : ¬ ins.opcode = OP_CALL),
      if_pos op] at h
    bounded_operand h
  · rw [if_neg (opne op (by with_unfolding_all decide) : ¬ ins.opcode = OP_CALL),
      if_neg (opne op (by with_unfolding_all decide) : ¬ ins.opcode = OP_CALL_LAST),
      if_pos op] at h
    bounded_operand h
  · rw [if_neg (opne op (by with_unfolding_all decide) : ¬ ins.opcode = OP_CALL),
      if_neg (opne op (by with_unfolding_all decide) : ¬ ins.opcode = OP_CALL_LAST),
      if_neg (opne op (by with_unfolding_all decide) : ¬ ins.opcode = OP_CALL_ONLY),
      if_pos op] at h
    bounded_operand h
  · rw [if_neg (opne op (by with_unfolding_all decide) : ¬ ins.opcode = OP_CALL),
      if_neg (opne op (by with_unfolding_all decide) : ¬ ins.opcode = OP_CALL_LAST),
      if_neg (opne op (by with_unfolding_all decide) : ¬ ins.opcode = OP_CALL_ONLY),
      if_neg (opne op (by with_unfolding_all decide) : ¬ ins.opcode = OP_CALL_EXT),
      if_pos op] at h
    bounded_operand h
  · rw [if_neg (opne op (by with_unfolding_all decide) : ¬ ins.opcode = OP_CALL),
      if_neg (opne op (by with_unfolding_all decide) : ¬ ins.opcode = OP_CALL_LAST),
      if_neg (opne op (by with_unfolding_all decide) : ¬ ins.opcode = OP_CALL_ONLY),
      if_neg (opne op (by with_unfolding_all decide) : ¬ ins.opcode = OP_CALL_EXT),
      if_neg (opne op (by with_unfolding_all decide) : ¬ ins.opcode = OP_CALL_EXT_LAST),
      if_pos op] at h
    bounded_operand h
  · rw [if_neg (opne op (by with_unfolding_all decide) : ¬ ins.opcode = OP_CALL),
      if_neg (opne op (by with_unfolding_all decide) : ¬ ins.opcode = OP_CALL_LAST),
      if_neg (opne op (by with_unfolding_all decide) : ¬ ins.opcode = OP_CALL_ONLY),
      if_neg (opne op (by with_unfolding_all decide) : ¬ ins.opcode = OP_CALL_EXT),
      if_neg (opne op (by with_unfolding_all decide) : ¬ ins.opcode = OP_CALL_EXT_LAST),
      if_neg (opne op (by with_unfolding_all decide) : ¬ ins.opcode = OP_CALL_EXT_ONLY),
      if_pos op] at h
    bounded_operand h
  · rw [if_neg (opne op (by with_unfolding_all decide) : ¬ ins.opcode = OP_CALL),
      if_neg (opne op (by with_unfolding_all decide) : ¬ ins.opcode = OP_CALL_LAST),
      if_neg (opne op (by with_unfolding_all decide) : ¬ ins.opcode = OP_CALL_ONLY),
      if_neg (opne op (by with_unfolding_all decide) : ¬ ins.opcode = OP_CALL_EXT),
      if_neg (opne op (by with_unfolding_all decide) : ¬ ins.opcode = OP_CALL_EXT_LAST),
      if_neg (opne op (by with_unfolding_all decide) : ¬ ins.opcode = OP_CALL_EXT_ONLY),
      if_neg (opne op (by with_unfolding_all decide) : ¬ ins.opcode = OP_APPLY),
      if_pos op] at h
    bounded_operand h
  · rw [if_neg (opne op (by with_unfolding_all decide) : ¬ ins.opcode = OP_CALL),
      if_neg (opne op (by with_unfolding_all decide) : ¬ ins.opcode = OP_CALL_LAST),
      if_neg (opne op (by with_unfolding_all decide) : ¬ ins.opcode = OP_CALL_ONLY),
      if_neg (opne op (by with_unfolding_all decide) : ¬ ins.opcode = OP_CALL_EXT),
      if_neg (opne op (by with_unfolding_all decide) : ¬ ins.opcode = OP_CALL_EXT_LAST),
      if_neg (opne op (by with_unfolding_all decide) : ¬ ins.opcode = OP_CALL_EXT_ONLY),
      if_neg (opne op (by with_unfolding_all decide) : ¬ ins.opcode = OP_APPLY),
      if_neg (opne op (by with_unfolding_all decide) : ¬ ins.opcode = OP_APPLY_LAST),
      if_pos op] at h
    bounded_operand h

open beamc_core.beam.opcodes in
/-- `call_fun2`'s arity is its second operand. -/
theorem check_bounds_arity2 {ins : BeamInstr}
    (h : beamc_core.beam.validate.check_bounds ins = ok (.Ok ())) (op : ins.opcode = OP_CALL_FUN2) :
    ∃ v : U64, ins.args.val[(1#usize : Usize).val]? = some (.Unsigned v) ∧ v ≤ 255#u64 := by
  unfold beamc_core.beam.validate.check_bounds at h
  rw [if_neg (opne op (by with_unfolding_all decide) : ¬ ins.opcode = OP_CALL),
    if_neg (opne op (by with_unfolding_all decide) : ¬ ins.opcode = OP_CALL_LAST),
    if_neg (opne op (by with_unfolding_all decide) : ¬ ins.opcode = OP_CALL_ONLY),
    if_neg (opne op (by with_unfolding_all decide) : ¬ ins.opcode = OP_CALL_EXT),
    if_neg (opne op (by with_unfolding_all decide) : ¬ ins.opcode = OP_CALL_EXT_LAST),
    if_neg (opne op (by with_unfolding_all decide) : ¬ ins.opcode = OP_CALL_EXT_ONLY),
    if_neg (opne op (by with_unfolding_all decide) : ¬ ins.opcode = OP_APPLY),
    if_neg (opne op (by with_unfolding_all decide) : ¬ ins.opcode = OP_APPLY_LAST),
    if_neg (opne op (by with_unfolding_all decide) : ¬ ins.opcode = OP_CALL_FUN),
    if_pos op] at h
  bounded_operand h

/-- **The implicit X count of a decoded instruction is at most `MAX_REG`.** -/
theorem decoded_implicit {program : BeamcCore.Opt.ssa.SsaProgram} (real : RealLift program) {m : BeamModule}
    (member : m ∈ real.beam.modules.val) {ins : BeamInstr} (inCode : ins ∈ m.code.val) :
    ∀ ix, BeamcCore.Lift.ssa.lift.implicit_x ins = ok ix → ix.val ≤ 1024 := by
  intro ix run
  obtain ⟨_, _, checked⟩ := decoded_checked real member inCode
  have bounds := NarrowStackY.check_instr_operands_bounds checked
  have funcInfo : ins.opcode = 2#u16 → ∃ v : U64, ins.args.val[(2#usize : Usize).val]? = some (.Unsigned v) ∧
      v ≤ 255#u64 := by
    intro op
    obtain ⟨bytes, decoded, decodes, rfl⟩ := real.decoded m member
    obtain ⟨k, atK⟩ := List.mem_iff_getElem?.mp inCode
    obtain ⟨a, b, n, args, small, -⟩ := DecodeProj.decoded_func_info decodes atK (by rw [op]; rfl)
    exact ⟨n, by simp [args], small⟩
  unfold BeamcCore.Lift.ssa.lift.implicit_x at run
  obtain ⟨empty, -, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨a0, first, run⟩ := (bind_eq_ok _ _ _).mp run
  have firstSmall : ∀ v : U64, ins.args.val[(0#usize : Usize).val]? = some (.Unsigned v) → v ≤ 255#u64 →
      a0.val ≤ 255 := by
    intro v at0 small
    split at first
    · rw [← Result.ok_injective first]; simp
    · rw [LiftRegisters.indexed_of_getElem? ins.args 0#usize _ at0, bind_ok] at first
      simp only [BeamcCore.Lift.ssa.lift.uval, bind_ok] at first
      rw [← Result.ok_injective first, UScalar.cast_val_eq]
      exact le_trans (Nat.mod_le _ _) small
  have later : ∀ (k : Usize) (v : U64), ins.args.val[k.val]? = some (.Unsigned v) → v ≤ 255#u64 →
      (do
        let ba ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice BeamArg) ins.args k
        let i ← BeamcCore.Lift.ssa.lift.uval ba
        ok (UScalar.cast .U32 i) : Result U32) = ok ix → ix.val ≤ 1024 := by
    intro k v atK small h
    rw [LiftRegisters.indexed_of_getElem? ins.args k _ atK, bind_ok] at h
    simp only [BeamcCore.Lift.ssa.lift.uval, bind_ok] at h
    rw [← Result.ok_injective h, UScalar.cast_val_eq]
    have : v.val ≤ 255 := small
    exact le_trans (Nat.mod_le _ _) (by omega)
  have plus : ∀ k : U32, k.val ≤ 2 → a0.val ≤ 255 → a0 + k = ok ix → ix.val ≤ 1024 := by
    intro k two small h
    have e := UScalar.add_equiv a0 k
    rw [h] at e
    simp at e
    omega
  split at run
  all_goals first
    | (rename_i op
       obtain ⟨v, at0, small⟩ := check_bounds_arity bounds (by rw [op]; with_unfolding_all decide)
       have := firstSmall v at0 small
       first
         | (rw [← Result.ok_injective run]; omega)
         | exact plus _ (by simp) this run)
    | (rename_i op
       obtain ⟨v, at1, small⟩ := check_bounds_arity2 bounds (by rw [op]; with_unfolding_all decide)
       exact later _ v at1 small run)
    | (rename_i op
       obtain ⟨v, at2, small⟩ := funcInfo (by rw [op]; rfl)
       exact later _ v at2 small run)
    | (rw [← Result.ok_injective run]; simp; done)

/-! ## The operands kept in 32 bits -/

/-- `check_instr_operands` accepts an instruction only after `check_narrowed` did. -/
theorem checked_narrowed {m : BeamModule} {dv : Slice Bool} {ins : BeamInstr}
    (h : beamc_core.beam.validate.check_instr_operands m dv ins = ok (.Ok ())) :
    beamc_core.beam.validate.check_narrowed m ins = ok (.Ok ()) := by
  unfold beamc_core.beam.validate.check_instr_operands at h
  repeat' (first
    | (rw [BeamcProofs.Frontend.bind_tc_ok_iff] at h; obtain ⟨_, _, h⟩ := h)
    | (rw [BeamcProofs.Frontend.bind_ok_iff] at h; obtain ⟨_, _, h⟩ := h)
    | split at h
    | dsimp only at h)
  all_goals first
    | exact absurd h (BeamcProofs.Frontend.from_residual_ne_ok _ _ _)
    | (have e := Result.ok_injective h; cases e; done)
    | (simp only [BeamcProofs.Frontend.branch_continue_iff] at *
       subst_vars
       assumption)

/-- An unsigned operand at the first narrowed position fits in 32 bits. -/
theorem checked_fits {m : BeamModule} {ins : BeamInstr} {p q : Usize}
    (h : beamc_core.beam.validate.check_narrowed m ins = ok (.Ok ()))
    (positions : beamc_core.beam.validate.narrowed_positions ins.opcode = ok (p, q)) {v : U64}
    (found : ins.args.val[p.val]? = some (.Unsigned v)) : v.val ≤ U32.max := by
  unfold beamc_core.beam.validate.check_narrowed at h
  rw [positions, bind_ok] at h
  dsimp only at h
  obtain ⟨b, fits, h⟩ := (bind_eq_ok _ _ _).mp h
  cases b with
  | false =>
    exfalso
    obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    cases Result.ok_injective h
  | true =>
    unfold beamc_core.beam.validate.fits_u32_at at fits
    dsimp only at fits
    have inside : p.val < ins.args.val.length := (List.getElem?_eq_some_iff.mp found).1
    split at fits
    · rename_i past
      exfalso
      have : (Slice.len (alloc.vec.Vec.deref ins.args)).val ≤ p.val := past
      rw [Slice.len_val] at this
      simp only [Slice.length, BeamcProofs.Ssa.deref_val] at this
      omega
    · rw [LiftB0Tuple.index_usize_of_getElem _ p (.Unsigned v)
        (by rw [LiftB0Tuple.deref_val]; exact found), bind_ok] at fits
      simp only [lift, bind_ok] at fits
      have le : v.val ≤ (UScalar.cast .U64 Aeneas.Std.core.num.U32.MAX : U64).val := by
        have := Result.ok_injective fits
        simpa using this
      refine le_trans le ?_
      rw [UScalar.cast_val_eq]
      exact le_trans (Nat.mod_le _ _) (by simp [Aeneas.Std.core.num.U32.MAX, U32.max, U32.rMax, U32.numBits])

/-- **The unit of a decoded `bs_get_float2` fits in 32 bits.** -/
theorem decoded_unit {core : BeamcCore.Opt.ssa.SsaProgram} (real : RealLift core) {m : BeamModule}
    (member : m ∈ real.beam.modules.val) {ins : BeamInstr} (inCode : ins ∈ m.code.val)
    (op : ins.opcode.val = 118) (unit : U64) (found : ins.args.val[4]? = some (.Unsigned unit)) :
    unit.val ≤ U32.max := by
  obtain ⟨decoded, dv, checked⟩ := decoded_checked real member inCode
  have opcode : ins.opcode = 118#u16 := UScalar.eq_of_val_eq (by simpa using op)
  exact checked_fits (p := 4#usize) (q := 5#usize) (checked_narrowed checked)
    (by rw [opcode]; with_unfolding_all rfl) found

/-- **The index of a decoded `set_tuple_element` fits in 32 bits.** -/
theorem decoded_index {core : BeamcCore.Opt.ssa.SsaProgram} (real : RealLift core) {m : BeamModule}
    (member : m ∈ real.beam.modules.val) {ins : BeamInstr} (inCode : ins ∈ m.code.val)
    (op : ins.opcode.val = 67) (index : U64) (found : ins.args.val[2]? = some (.Unsigned index)) :
    index.val ≤ U32.max := by
  obtain ⟨decoded, dv, checked⟩ := decoded_checked real member inCode
  have opcode : ins.opcode = 67#u16 := UScalar.eq_of_val_eq (by simpa using op)
  exact checked_fits (p := 2#usize) (q := beamc_core.beam.validate.NO_POSITION) (checked_narrowed checked)
    (by rw [opcode]; with_unfolding_all rfl) found

end BeamcProofs.Top.DecoderFacts
