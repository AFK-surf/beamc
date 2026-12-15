import BeamcProofs.Top.NarrowRegisters
import BeamcProofs.Top.LiftHopSharedFacts

/-!
# An upper bound on `compute_layout`'s Y area (E1, `M1-Y-NARROW`, `nyNarrow`)

`compute_layout` starts the Y count at `0` and raises it to `r + 1` for every Y operand `r` of the
function's instructions (`max_reg_in`, one level into a `List` operand) and to the frame size of
every `allocate` / `allocate_zero` / `allocate_heap` / `allocate_heap_zero` (`uval` of its first
operand), then caps it at `MAX_REG + 2`. No new check is needed for a real lifter output:

* validate's `check_arg_ranges` refuses a Y register (plain or typed) at or past `MAX_REG = 1024`,
  at the top level and in an operand list (`Frontend.check_args_ranges_all`,
  `Frontend.check_arg_ranges_list_items`);
* validate's `check_bounds` refuses an `allocate*` whose first operand is not an unsigned at most
  `MAX_REG` (`check_bounds_alloc` below);
* the narrow build refuses a list inside an operand list (`NarrowRegisters.registers_of_narrow`,
  `XFlat`), so `max_reg_in` looks one level deep.

So the Y area at any frame placement is at most `1024` (`placement_ny_le`, `nyNarrow_of_narrow`).
-/

namespace BeamcProofs.Top.NarrowStackY

open Aeneas Aeneas.Std Result
open BeamcProofs.Sim BeamcProofs.Sim.BeamToSsa
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.Top.LayoutNarrow (XFlat XBelow)

/-- A non-`List` operand whose Y register, if any, is below `MAX_REG`. -/
def YFlat : beamc_core.beam.BeamArg → Prop
  | .YReg r => r.val < 1024
  | .TypedReg r isY _ => isY = true → r.val < 1024
  | .List _ => False
  | _ => True

/-- An operand whose Y registers (if any) are below `MAX_REG`, one level into a `List`. -/
def YBelow : beamc_core.beam.BeamArg → Prop
  | .YReg r => r.val < 1024
  | .TypedReg r isY _ => isY = true → r.val < 1024
  | .List items => ∀ b ∈ items.val, YFlat b
  | _ => True

/-- The four frame allocations `instruction_layout` reads a frame size from. -/
def AllocOp (op : U16) : Prop :=
  op = beamc_core.beam.opcodes.OP_ALLOCATE ∨ op = beamc_core.beam.opcodes.OP_ALLOCATE_ZERO ∨
    op = beamc_core.beam.opcodes.OP_ALLOCATE_HEAP ∨ op = beamc_core.beam.opcodes.OP_ALLOCATE_HEAP_ZERO

/-- A frame allocation names its frame size as an unsigned at most `MAX_REG`. -/
def AllocBelow (ins : beamc_core.beam.BeamInstr) : Prop :=
  AllocOp ins.opcode → ∃ w : U64, ins.args.val[0]? = some (.Unsigned w) ∧ w.val ≤ 1024

private theorem index_some {α : Type} {v : alloc.vec.Vec α} {i : Usize} {x : α}
    (run : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok x) :
    v.val[i.val]? = some x := by
  obtain ⟨inside, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ run
  exact List.getElem?_eq_getElem inside

private theorem succ_le {r i : U32} (run : r + 1#u32 = ok i) (small : r.val < 1024) : i.val ≤ 1024 := by
  have e := UScalar.add_equiv r 1#u32
  rw [run] at e
  simp at e
  omega

/-! ### `max_reg_in` keeps the Y count at most `1024` -/

theorem max_reg_in_flat {a : beamc_core.beam.BeamArg} {mx my mf : U32} {r : U32 × U32 × U32}
    (flat : YFlat a) (hmy : my.val ≤ 1024)
    (run : BeamcCore.Lift.ssa.lift.max_reg_in a mx my mf = ok r) : r.2.1.val ≤ 1024 := by
  cases a <;> rw [BeamcCore.Lift.ssa.lift.max_reg_in] at run
  case YReg reg =>
    obtain ⟨i, hi, run⟩ := (bind_eq_ok _ _ _).mp run
    split at run <;> obtain rfl := (Result.ok_injective run).symm
    · exact succ_le hi flat
    · exact hmy
  case TypedReg reg isY ty =>
    split at run
    · rename_i isYt
      obtain ⟨i, hi, run⟩ := (bind_eq_ok _ _ _).mp run
      split at run <;> obtain rfl := (Result.ok_injective run).symm
      · exact succ_le hi (flat (by simpa using isYt))
      · exact hmy
    · obtain ⟨i, hi, run⟩ := (bind_eq_ok _ _ _).mp run
      split at run <;> obtain rfl := (Result.ok_injective run).symm <;> exact hmy
  case List items => exact flat.elim
  case XReg reg =>
    obtain ⟨i, hi, run⟩ := (bind_eq_ok _ _ _).mp run
    split at run <;> obtain rfl := (Result.ok_injective run).symm <;> exact hmy
  case FReg reg =>
    obtain ⟨i, hi, run⟩ := (bind_eq_ok _ _ _).mp run
    split at run <;> obtain rfl := (Result.ok_injective run).symm <;> exact hmy
  all_goals (obtain rfl := (Result.ok_injective run).symm; exact hmy)

theorem max_reg_in_loop_flat {items : alloc.vec.Vec beamc_core.beam.BeamArg}
    (flat : ∀ b ∈ items.val, YFlat b) :
    ∀ (n : Nat) (i : Usize) (mx my mf : U32) (r : U32 × U32 × U32),
      items.val.length - i.val = n → my.val ≤ 1024 →
      BeamcCore.Lift.ssa.lift.max_reg_in_loop items mx my mf i = ok r → r.2.1.val ≤ 1024 := by
  intro n
  induction n with
  | zero =>
    intro i mx my mf r hn hmy run
    rw [BeamcCore.Lift.ssa.lift.max_reg_in_loop] at run
    split at run
    · rename_i inside
      have : i.val < items.val.length := by simpa using inside
      omega
    · obtain rfl := (Result.ok_injective run).symm; exact hmy
  | succ n ih =>
    intro i mx my mf r hn hmy run
    rw [BeamcCore.Lift.ssa.lift.max_reg_in_loop] at run
    split at run
    · obtain ⟨ba, hba, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨⟨mx1, my1, mf1⟩, hr, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨i2, hi2, run⟩ := (bind_eq_ok _ _ _).mp run
      have step := max_reg_in_flat (flat ba (List.mem_of_getElem? (index_some hba))) hmy hr
      have e := UScalar.add_equiv i 1#usize
      rw [hi2] at e
      have i2v : i2.val = i.val + 1 := by simp at e; omega
      exact ih i2 mx1 my1 mf1 r (by omega) step run
    · obtain rfl := (Result.ok_injective run).symm; exact hmy

theorem max_reg_in_below {a : beamc_core.beam.BeamArg} {mx my mf : U32} {r : U32 × U32 × U32}
    (below : YBelow a) (hmy : my.val ≤ 1024)
    (run : BeamcCore.Lift.ssa.lift.max_reg_in a mx my mf = ok r) : r.2.1.val ≤ 1024 := by
  cases a
  case List items =>
    rw [BeamcCore.Lift.ssa.lift.max_reg_in] at run
    exact max_reg_in_loop_flat below _ 0#usize mx my mf r rfl hmy run
  all_goals exact max_reg_in_flat (by first | (simp only [YFlat]; done) | simpa only [YFlat, YBelow] using below) hmy run

theorem instruction_layout_loop_below {ins : beamc_core.beam.BeamInstr} {mx my mf : U32} {k : Usize}
    {out : U16 × alloc.vec.Vec beamc_core.beam.BeamArg × U32 × U32 × U32}
    (below : ∀ a ∈ ins.args.val, YBelow a) (hmy : my.val ≤ 1024)
    (run : FnLift.instruction_layout_loop ins mx my mf k = ok out) :
    out.1 = ins.opcode ∧ out.2.1 = ins.args ∧ out.2.2.2.1.val ≤ 1024 := by
  unfold FnLift.instruction_layout_loop at run
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun (s : U32 × U32 × U32 × Usize) => s.2.1.val ≤ 1024)
    (fun o => o.1 = ins.opcode ∧ o.2.1 = ins.args ∧ o.2.2.2.1.val ≤ 1024)
    ?_ ?_ (mx, my, mf, k) out hmy run
  · rintro ⟨mx1, my1, mf1, k1⟩ next hmy1 step
    simp only [FnLift.instruction_layout_loop.body] at step
    split at step
    · obtain ⟨a, ha, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨r1, r2, r3⟩, hr, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨k2, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain rfl := (ControlFlow.cont.inj (Result.ok_injective step)).symm
      exact max_reg_in_below (below a (List.mem_of_getElem? (index_some ha))) hmy1 hr
    · cases Result.ok_injective step
  · rintro ⟨mx1, my1, mf1, k1⟩ result hmy1 step
    simp only [FnLift.instruction_layout_loop.body] at step
    split at step
    · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
    · obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
      exact ⟨rfl, rfl, hmy1⟩

/-- The frame size an `allocate*` branch of `instruction_layout` reads is at most `1024`. -/
private theorem alloc_size_le {args : alloc.vec.Vec beamc_core.beam.BeamArg}
    {ba : beamc_core.beam.BeamArg} {u : U64} {s : U32} {w : U64}
    (hba : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice beamc_core.beam.BeamArg)
      args 0#usize = ok ba)
    (hu : BeamcCore.Lift.ssa.lift.uval ba = ok u) (hs : lift (UScalar.cast .U32 u) = ok s)
    (at0 : args.val[0]? = some (.Unsigned w)) (wle : w.val ≤ 1024) : s.val ≤ 1024 := by
  have h0 : args.val[0]? = some ba := index_some hba
  rw [h0] at at0
  cases Option.some.inj at0
  simp only [BeamcCore.Lift.ssa.lift.uval] at hu
  cases Result.ok_injective hu
  simp only [lift] at hs
  cases Result.ok_injective hs
  rw [UScalar.cast_val_eq]
  exact Nat.le_trans (Nat.mod_le _ _) wle

theorem instruction_layout_below {ins : beamc_core.beam.BeamInstr} {mx my mf : U32}
    {out : U32 × U32 × U32}
    (below : ∀ a ∈ ins.args.val, YBelow a) (alloc : AllocBelow ins)
    (hmy : my.val ≤ 1024)
    (run : FnLift.instruction_layout ins mx my mf = ok out) : out.2.1.val ≤ 1024 := by
  unfold FnLift.instruction_layout at run
  obtain ⟨loopOut, hloop, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨i, v, mx1, my1, mf1⟩ := loopOut
  obtain ⟨hi, hv, hmy1⟩ := instruction_layout_loop_below below hmy hloop
  simp only at hi hv hmy1 run
  subst hi hv
  have eta : ({ opcode := ins.opcode, args := ins.args } : beamc_core.beam.BeamInstr) = ins := rfl
  rw [eta] at run
  obtain ⟨ix, hix, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨mx2, hmx2, run⟩ := (bind_eq_ok _ _ _).mp run
  split at run
  · rename_i hop
    obtain ⟨ba, hba, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨u, hu, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨s, hs, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨w, at0, wle⟩ := alloc (Or.inl hop)
    have sb := alloc_size_le hba hu hs at0 wle
    split at run <;> obtain rfl := (Result.ok_injective run).symm
    · exact sb
    · exact hmy1
  · split at run
    · rename_i hop
      obtain ⟨ba, hba, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨u, hu, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨s, hs, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨w, at0, wle⟩ := alloc (Or.inr (Or.inl hop))
      have sb := alloc_size_le hba hu hs at0 wle
      split at run <;> obtain rfl := (Result.ok_injective run).symm
      · exact sb
      · exact hmy1
    · split at run
      · rename_i hop
        obtain ⟨ba, hba, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨u, hu, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨s, hs, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨w, at0, wle⟩ := alloc (Or.inr (Or.inr (Or.inl hop)))
        have sb := alloc_size_le hba hu hs at0 wle
        split at run <;> obtain rfl := (Result.ok_injective run).symm
        · exact sb
        · exact hmy1
      · split at run
        · rename_i hop
          obtain ⟨ba, hba, run⟩ := (bind_eq_ok _ _ _).mp run
          obtain ⟨u, hu, run⟩ := (bind_eq_ok _ _ _).mp run
          obtain ⟨s, hs, run⟩ := (bind_eq_ok _ _ _).mp run
          obtain ⟨w, at0, wle⟩ := alloc (Or.inr (Or.inr (Or.inr hop)))
          have sb := alloc_size_le hba hu hs at0 wle
          split at run <;> obtain rfl := (Result.ok_injective run).symm
          · exact sb
          · exact hmy1
        · obtain rfl := (Result.ok_injective run).symm
          exact hmy1

theorem compute_layout_loop_below {stop start : Usize} {bm : beamc_core.beam.BeamModule}
    {mx my mf : U32} {out : U32 × U32 × U32}
    (below : ∀ (j : Nat) ins, start.val ≤ j → j < stop.val → bm.code.val[j]? = some ins →
      (∀ a ∈ ins.args.val, YBelow a) ∧ AllocBelow ins)
    (hmy : my.val ≤ 1024)
    (run : FnLift.compute_layout_loop stop bm mx my mf start = ok out) : out.2.1.val ≤ 1024 := by
  unfold FnLift.compute_layout_loop at run
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun (c : U32 × U32 × U32 × Usize) => c.2.1.val ≤ 1024 ∧ start.val ≤ c.2.2.2.val)
    (fun o => o.2.1.val ≤ 1024)
    ?_ ?_ (mx, my, mf, start) out ⟨hmy, le_refl _⟩ run
  · rintro ⟨mx1, my1, mf1, k⟩ next ⟨hmy1, lo⟩ step
    simp only [FnLift.compute_layout_loop.body] at step
    by_cases inside : k < stop
    · simp only [inside, ↓reduceIte] at step
      have klt : k.val < stop.val := inside
      obtain ⟨bi, hbi, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨a, b, c⟩, hlay, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨k2, hk2, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain rfl := (ControlFlow.cont.inj (Result.ok_injective step)).symm
      obtain ⟨args, alloc⟩ := below k.val bi lo klt (index_some hbi)
      have e := UScalar.add_equiv k 1#usize
      rw [hk2] at e
      have k2v : k2.val = k.val + 1 := by simp at e; omega
      have lo' : start.val ≤ k.val := lo
      exact ⟨instruction_layout_below args alloc hmy1 hlay, by show start.val ≤ k2.val; omega⟩
    · simp only [inside, ↓reduceIte] at step
      cases Result.ok_injective step
  · rintro ⟨mx1, my1, mf1, k⟩ result ⟨hmy1, lo⟩ step
    simp only [FnLift.compute_layout_loop.body] at step
    by_cases inside : k < stop
    · simp only [inside, ↓reduceIte] at step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
    · simp only [inside, ↓reduceIte] at step
      obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
      exact hmy1

/-- **`compute_layout`'s Y area is at most `MAX_REG`** when every Y operand of the function's
instructions (one level into `List`s) is below `1024` and every frame allocation asks for at most
`1024` slots. -/
theorem compute_layout_ny_le {self : FnLift} {input : LiftInput} {out : FnLift}
    (below : ∀ (j : Nat) ins, self.fi.start.val ≤ j → j < self.fi.end.val → input.m.code.val[j]? = some ins →
      (∀ a ∈ ins.args.val, YBelow a) ∧ AllocBelow ins)
    (run : FnLift.compute_layout self input = ok out) : out.lay.ny.val ≤ 1024 := by
  unfold FnLift.compute_layout at run
  obtain ⟨mx, -, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨mx1, my, mf⟩, loopRun, run⟩ := (bind_eq_ok _ _ _).mp run
  have myBound := compute_layout_loop_below below (by simp) loopRun
  try simp only at run myBound
  obtain ⟨capW, capRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨nx, -, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨ny, nyRun, run⟩ := (bind_eq_ok _ _ _).mp run
  have nyBound : ny.val ≤ 1024 := by
    have capV : capW.val = 1026 := by
      have e := UScalar.add_equiv beamc_core.beam.MAX_REG 2#u32
      rw [capRun] at e
      simp [beamc_core.beam.MAX_REG] at e
      omega
    split at nyRun
    · rename_i over
      have : my.val > capW.val := over
      omega
    · rw [← Result.ok_injective nyRun]; exact myBound
  split at run <;> obtain rfl := (Result.ok_injective run).symm <;> exact nyBound

/-- **The Y area at a frame placement is at most `MAX_REG`** (`placement_lay`). -/
theorem placement_ny_le {core : BeamcCore.Opt.ssa.SsaProgram} [LiftMixed.ProgOf core]
    {s t : BeamcProofs.Spec.FullMachine.Frame} (site : LiftMixed.FramePlacement core s t)
    (below : ∀ (j : Nat) ins, site.lifted.ready.fi.start.val ≤ j → j < site.lifted.ready.fi.end.val →
      site.lifted.input.m.code.val[j]? = some ins →
      (∀ a ∈ ins.args.val, YBelow a) ∧ AllocBelow ins) :
    site.state.lay.ny.val ≤ 1024 := by
  obtain ⟨info, split, layout, splitFi, readyFi, layoutRun, lay⟩ := LiftHopGeneric.placement_lay site
  rw [lay]
  have same : split.fi = site.lifted.ready.fi := splitFi.trans readyFi.symm
  exact compute_layout_ny_le (by rw [same]; exact below) layoutRun

/-! ### validate's facts -/

set_option maxHeartbeats 1000000 in
/-- `check_instr_operands` accepts an instruction only after `check_bounds` did. -/
theorem check_instr_operands_bounds {m : beamc_core.beam.BeamModule} {defined : Slice Bool}
    {ins : beamc_core.beam.BeamInstr}
    (h : beamc_core.beam.validate.check_instr_operands m defined ins = ok (.Ok ())) :
    beamc_core.beam.validate.check_bounds ins = ok (.Ok ()) := by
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

private theorem opne {a b c : U16} (h : a = b) (d : b ≠ c) : ¬ a = c := by rw [h]; exact d

set_option maxHeartbeats 1000000 in
/-- **`check_bounds` on a frame allocation**: its frame size is an unsigned at most `MAX_REG`. -/
theorem check_bounds_alloc {ins : beamc_core.beam.BeamInstr}
    (h : beamc_core.beam.validate.check_bounds ins = ok (.Ok ())) : AllocBelow ins := by
  intro op
  unfold beamc_core.beam.validate.check_bounds at h
  rcases op with op | op | op | op
  · rw [if_neg (opne op (by with_unfolding_all decide) : ¬ ins.opcode = beamc_core.beam.opcodes.OP_CALL), if_neg (opne op (by with_unfolding_all decide) : ¬ ins.opcode = beamc_core.beam.opcodes.OP_CALL_LAST), if_neg (opne op (by with_unfolding_all decide) : ¬ ins.opcode = beamc_core.beam.opcodes.OP_CALL_ONLY), if_neg (opne op (by with_unfolding_all decide) : ¬ ins.opcode = beamc_core.beam.opcodes.OP_CALL_EXT), if_neg (opne op (by with_unfolding_all decide) : ¬ ins.opcode = beamc_core.beam.opcodes.OP_CALL_EXT_LAST), if_neg (opne op (by with_unfolding_all decide) : ¬ ins.opcode = beamc_core.beam.opcodes.OP_CALL_EXT_ONLY), if_neg (opne op (by with_unfolding_all decide) : ¬ ins.opcode = beamc_core.beam.opcodes.OP_APPLY), if_neg (opne op (by with_unfolding_all decide) : ¬ ins.opcode = beamc_core.beam.opcodes.OP_APPLY_LAST), if_neg (opne op (by with_unfolding_all decide) : ¬ ins.opcode = beamc_core.beam.opcodes.OP_CALL_FUN), if_neg (opne op (by with_unfolding_all decide) : ¬ ins.opcode = beamc_core.beam.opcodes.OP_CALL_FUN2), if_pos op] at h
    obtain ⟨mx, hmx, h⟩ := (bind_eq_ok _ _ _).mp h
    simp only [lift] at hmx
    cases Result.ok_injective hmx
    obtain ⟨ba, hba, h⟩ := (bind_eq_ok _ _ _).mp h
    cases ba
    case Unsigned v =>
      dsimp only at h
      split at h
      · rename_i hle
        refine ⟨v, index_some hba, ?_⟩
        have le1 : v.val ≤ (UScalar.cast .U64 beamc_core.beam.MAX_REG).val := hle
        refine Nat.le_trans le1 ?_
        rw [UScalar.cast_val_eq]
        exact Nat.le_trans (Nat.mod_le _ _) (by simp [beamc_core.beam.MAX_REG])
      · obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
        cases Result.ok_injective h
    all_goals
      obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
      cases Result.ok_injective h
  · rw [if_neg (opne op (by with_unfolding_all decide) : ¬ ins.opcode = beamc_core.beam.opcodes.OP_CALL), if_neg (opne op (by with_unfolding_all decide) : ¬ ins.opcode = beamc_core.beam.opcodes.OP_CALL_LAST), if_neg (opne op (by with_unfolding_all decide) : ¬ ins.opcode = beamc_core.beam.opcodes.OP_CALL_ONLY), if_neg (opne op (by with_unfolding_all decide) : ¬ ins.opcode = beamc_core.beam.opcodes.OP_CALL_EXT), if_neg (opne op (by with_unfolding_all decide) : ¬ ins.opcode = beamc_core.beam.opcodes.OP_CALL_EXT_LAST), if_neg (opne op (by with_unfolding_all decide) : ¬ ins.opcode = beamc_core.beam.opcodes.OP_CALL_EXT_ONLY), if_neg (opne op (by with_unfolding_all decide) : ¬ ins.opcode = beamc_core.beam.opcodes.OP_APPLY), if_neg (opne op (by with_unfolding_all decide) : ¬ ins.opcode = beamc_core.beam.opcodes.OP_APPLY_LAST), if_neg (opne op (by with_unfolding_all decide) : ¬ ins.opcode = beamc_core.beam.opcodes.OP_CALL_FUN), if_neg (opne op (by with_unfolding_all decide) : ¬ ins.opcode = beamc_core.beam.opcodes.OP_CALL_FUN2), if_neg (opne op (by with_unfolding_all decide) : ¬ ins.opcode = beamc_core.beam.opcodes.OP_ALLOCATE), if_pos op] at h
    obtain ⟨mx, hmx, h⟩ := (bind_eq_ok _ _ _).mp h
    simp only [lift] at hmx
    cases Result.ok_injective hmx
    obtain ⟨ba, hba, h⟩ := (bind_eq_ok _ _ _).mp h
    cases ba
    case Unsigned v =>
      dsimp only at h
      split at h
      · rename_i hle
        refine ⟨v, index_some hba, ?_⟩
        have le1 : v.val ≤ (UScalar.cast .U64 beamc_core.beam.MAX_REG).val := hle
        refine Nat.le_trans le1 ?_
        rw [UScalar.cast_val_eq]
        exact Nat.le_trans (Nat.mod_le _ _) (by simp [beamc_core.beam.MAX_REG])
      · obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
        cases Result.ok_injective h
    all_goals
      obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
      cases Result.ok_injective h
  · rw [if_neg (opne op (by with_unfolding_all decide) : ¬ ins.opcode = beamc_core.beam.opcodes.OP_CALL), if_neg (opne op (by with_unfolding_all decide) : ¬ ins.opcode = beamc_core.beam.opcodes.OP_CALL_LAST), if_neg (opne op (by with_unfolding_all decide) : ¬ ins.opcode = beamc_core.beam.opcodes.OP_CALL_ONLY), if_neg (opne op (by with_unfolding_all decide) : ¬ ins.opcode = beamc_core.beam.opcodes.OP_CALL_EXT), if_neg (opne op (by with_unfolding_all decide) : ¬ ins.opcode = beamc_core.beam.opcodes.OP_CALL_EXT_LAST), if_neg (opne op (by with_unfolding_all decide) : ¬ ins.opcode = beamc_core.beam.opcodes.OP_CALL_EXT_ONLY), if_neg (opne op (by with_unfolding_all decide) : ¬ ins.opcode = beamc_core.beam.opcodes.OP_APPLY), if_neg (opne op (by with_unfolding_all decide) : ¬ ins.opcode = beamc_core.beam.opcodes.OP_APPLY_LAST), if_neg (opne op (by with_unfolding_all decide) : ¬ ins.opcode = beamc_core.beam.opcodes.OP_CALL_FUN), if_neg (opne op (by with_unfolding_all decide) : ¬ ins.opcode = beamc_core.beam.opcodes.OP_CALL_FUN2), if_neg (opne op (by with_unfolding_all decide) : ¬ ins.opcode = beamc_core.beam.opcodes.OP_ALLOCATE), if_neg (opne op (by with_unfolding_all decide) : ¬ ins.opcode = beamc_core.beam.opcodes.OP_ALLOCATE_ZERO), if_pos op] at h
    obtain ⟨mx, hmx, h⟩ := (bind_eq_ok _ _ _).mp h
    simp only [lift] at hmx
    cases Result.ok_injective hmx
    obtain ⟨ba, hba, h⟩ := (bind_eq_ok _ _ _).mp h
    cases ba
    case Unsigned v =>
      dsimp only at h
      split at h
      · rename_i hle
        refine ⟨v, index_some hba, ?_⟩
        have le1 : v.val ≤ (UScalar.cast .U64 beamc_core.beam.MAX_REG).val := hle
        refine Nat.le_trans le1 ?_
        rw [UScalar.cast_val_eq]
        exact Nat.le_trans (Nat.mod_le _ _) (by simp [beamc_core.beam.MAX_REG])
      · obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
        cases Result.ok_injective h
    all_goals
      obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
      cases Result.ok_injective h
  · rw [if_neg (opne op (by with_unfolding_all decide) : ¬ ins.opcode = beamc_core.beam.opcodes.OP_CALL), if_neg (opne op (by with_unfolding_all decide) : ¬ ins.opcode = beamc_core.beam.opcodes.OP_CALL_LAST), if_neg (opne op (by with_unfolding_all decide) : ¬ ins.opcode = beamc_core.beam.opcodes.OP_CALL_ONLY), if_neg (opne op (by with_unfolding_all decide) : ¬ ins.opcode = beamc_core.beam.opcodes.OP_CALL_EXT), if_neg (opne op (by with_unfolding_all decide) : ¬ ins.opcode = beamc_core.beam.opcodes.OP_CALL_EXT_LAST), if_neg (opne op (by with_unfolding_all decide) : ¬ ins.opcode = beamc_core.beam.opcodes.OP_CALL_EXT_ONLY), if_neg (opne op (by with_unfolding_all decide) : ¬ ins.opcode = beamc_core.beam.opcodes.OP_APPLY), if_neg (opne op (by with_unfolding_all decide) : ¬ ins.opcode = beamc_core.beam.opcodes.OP_APPLY_LAST), if_neg (opne op (by with_unfolding_all decide) : ¬ ins.opcode = beamc_core.beam.opcodes.OP_CALL_FUN), if_neg (opne op (by with_unfolding_all decide) : ¬ ins.opcode = beamc_core.beam.opcodes.OP_CALL_FUN2), if_neg (opne op (by with_unfolding_all decide) : ¬ ins.opcode = beamc_core.beam.opcodes.OP_ALLOCATE), if_neg (opne op (by with_unfolding_all decide) : ¬ ins.opcode = beamc_core.beam.opcodes.OP_ALLOCATE_ZERO), if_neg (opne op (by with_unfolding_all decide) : ¬ ins.opcode = beamc_core.beam.opcodes.OP_ALLOCATE_HEAP), if_pos op] at h
    obtain ⟨mx, hmx, h⟩ := (bind_eq_ok _ _ _).mp h
    simp only [lift] at hmx
    cases Result.ok_injective hmx
    obtain ⟨ba, hba, h⟩ := (bind_eq_ok _ _ _).mp h
    cases ba
    case Unsigned v =>
      dsimp only at h
      split at h
      · rename_i hle
        refine ⟨v, index_some hba, ?_⟩
        have le1 : v.val ≤ (UScalar.cast .U64 beamc_core.beam.MAX_REG).val := hle
        refine Nat.le_trans le1 ?_
        rw [UScalar.cast_val_eq]
        exact Nat.le_trans (Nat.mod_le _ _) (by simp [beamc_core.beam.MAX_REG])
      · obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
        cases Result.ok_injective h
    all_goals
      obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
      cases Result.ok_injective h

private theorem deref_val {α} (v : alloc.vec.Vec α) : (alloc.vec.Vec.deref v).val = v.val := by
  show (Slice.from v.val v.property).val = v.val
  rw [Slice.from_val]

/-- Every instruction of a module of a real lifter output names its Y registers below `1024`
(top level and in operand lists, given the narrow build's flat lists) and sizes its frame
allocations at most `1024`. -/
theorem real_module_y {core : BeamcCore.Opt.ssa.SsaProgram} (real : LiftHopGeneric.RealLift core)
    {m : beamc_core.beam.BeamModule} (member : m ∈ real.beam.modules.val)
    (flatLists : ∀ ins ∈ m.code.val, ∀ a ∈ ins.args.val, XBelow a) :
    ∀ ins ∈ m.code.val, (∀ a ∈ ins.args.val, YBelow a) ∧ AllocBelow ins := by
  obtain ⟨bytes, decoded, decodes, rfl⟩ := real.decoded m member
  obtain ⟨dv, _, checked⟩ := BeamcProofs.Frontend.decode_module_operands decodes
  intro ins insMember
  have ops := checked ins insMember
  refine ⟨fun a argMember => ?_, check_bounds_alloc (check_instr_operands_bounds ops)⟩
  obtain ⟨⟨r, ranges⟩, _⟩ := BeamcProofs.Frontend.check_instr_operands_parts ops
  have top := BeamcProofs.Frontend.check_args_ranges_all ranges a (by rw [deref_val]; exact argMember)
  have flat := flatLists ins insMember a argMember
  cases a with
  | YReg r => simpa [YBelow, BeamcProofs.Frontend.ArgInRange] using top
  | TypedReg r isY t =>
    simp only [YBelow]
    intro _
    simpa [BeamcProofs.Frontend.ArgInRange] using top
  | List items =>
    simp only [YBelow]
    have flat' : ∀ b ∈ items.val, XFlat b := by simpa [XBelow] using flat
    -- the list's own `check_arg_ranges` run, from the operand loop
    unfold beamc_core.beam.validate.check_args_ranges at ranges
    obtain ⟨err, run, ranges⟩ := (BeamcProofs.Frontend.bind_tc_ok_iff _ _ _).mp ranges
    cases err with
    | some ce => simp at ranges
    | none =>
      have mem' : beamc_core.beam.BeamArg.List items ∈ (alloc.vec.Vec.deref ins.args).val := by
        rw [deref_val]; exact argMember
      obtain ⟨j, hj, atJ⟩ := List.getElem_of_mem mem'
      have one := BeamcProofs.Frontend.check_args_ranges_loop_none _ none 0#usize rfl run j hj (by simp)
      rw [atJ] at one
      have items' := BeamcProofs.Frontend.check_arg_ranges_list_items one
      intro b bm
      have inRange := items' b bm
      have bFlat : XFlat b := flat' b bm
      cases b with
      | YReg r => simpa [YFlat, BeamcProofs.Frontend.ArgInRange] using inRange
      | TypedReg r isY t =>
        simp only [YFlat]
        intro _
        simpa [BeamcProofs.Frontend.ArgInRange] using inRange
      | List _ => exact bFlat.elim
      | _ => trivial
  | _ => trivial

/-- **`nyNarrow` at a placement (`M1-Y-NARROW`)**: the Y area of every frame placement of a real
lifter output that passed the narrow check is at most `1024` (`site.state.lay.ny.val ≤ 1024`). -/
theorem nyNarrow_of_narrow {World : Type} {runtime : BeamcProofs.Spec.Runtime World}
    {core : BeamcCore.Opt.ssa.SsaProgram} [LiftMixed.ProgOf core]
    {real : LiftHopGeneric.RealLift core} {lifted : LiftSsaExt.Program}
    {folded : LiftGuard.SourceProgram}
    {s t : BeamcProofs.Spec.FullMachine.Frame}
    (setting : LiftHopGeneric.Setting runtime core real lifted folded)
    (narrow : BeamcCore.Lift.ssa.program.check_narrow real.beam core true = ok (.Ok ()))
    (site : LiftMixed.FramePlacement core s t) :
    site.state.lay.ny.val ≤ 1024 := by
  have member := LiftHopGeneric.SharedRegisters.placement_module setting site
  have regs := NarrowRegisters.registers_of_narrow narrow _ member
  have ys := real_module_y real member (fun ins hins => (regs ins hins).1)
  refine placement_ny_le site ?_
  intro j ins _ _ atJ
  exact ys ins (List.mem_of_getElem? atJ)

end BeamcProofs.Top.NarrowStackY
