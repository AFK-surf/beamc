import BeamcProofs.Top.LayoutNarrow

/-!
# An upper bound on `compute_layout`'s Y area (C3, F3 floats)

The Y half of `LayoutNarrow`: `compute_layout` raises the Y count to `r + 1` for every Y operand `r`
of the function's instructions (one level into a `List`) and to the frame size of every `allocate*`,
then caps it at `MAX_REG + 2`. With every Y operand below `1024` (`YBelow`) and every frame at most
`1024` (`AllocBelow`), the Y area is at most `1024` (`placement_ny_le`).
-/

namespace BeamcProofs.Top.LayoutNarrow

open Aeneas Aeneas.Std Result
open BeamcProofs.Sim BeamcProofs.Sim.BeamToSsa
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok)
open beamc_core.beam.opcodes (OP_ALLOCATE OP_ALLOCATE_ZERO OP_ALLOCATE_HEAP OP_ALLOCATE_HEAP_ZERO)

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

/-- An `allocate*` asks for at most `MAX_REG` Y slots. -/
def AllocBelow (ins : beamc_core.beam.BeamInstr) : Prop :=
  (ins.opcode = OP_ALLOCATE ∨ ins.opcode = OP_ALLOCATE_ZERO ∨ ins.opcode = OP_ALLOCATE_HEAP ∨
    ins.opcode = OP_ALLOCATE_HEAP_ZERO) →
  ∀ a, ins.args.val[0]? = some a → ∀ u, BeamcCore.Lift.ssa.lift.uval a = ok u →
    (UScalar.cast .U32 u).val ≤ 1024

private theorem index_some {α : Type} {v : alloc.vec.Vec α} {i : Usize} {x : α}
    (run : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok x) :
    v.val[i.val]? = some x := by
  obtain ⟨inside, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ run
  exact List.getElem?_eq_getElem inside

/-- `r + 1` for a register below `1024`. -/
private theorem succ_le {r i : U32} (run : r + 1#u32 = ok i) (small : r.val < 1024) : i.val ≤ 1024 := by
  have e := UScalar.add_equiv r 1#u32
  rw [run] at e
  simp at e
  omega

theorem max_reg_in_flat_y {a : beamc_core.beam.BeamArg} {mx my mf : U32} {r : U32 × U32 × U32}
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
    · rename_i isTrue
      obtain ⟨i, hi, run⟩ := (bind_eq_ok _ _ _).mp run
      split at run <;> obtain rfl := (Result.ok_injective run).symm
      · exact succ_le hi (flat isTrue)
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

/-- The loop over a `List` operand's items keeps the Y count at most `1024`. -/
theorem max_reg_in_loop_flat_y {items : alloc.vec.Vec beamc_core.beam.BeamArg}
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
      have step := max_reg_in_flat_y (flat ba (List.mem_of_getElem? (index_some hba))) hmy hr
      have e := UScalar.add_equiv i 1#usize
      rw [hi2] at e
      have i2v : i2.val = i.val + 1 := by simp at e; omega
      exact ih i2 mx1 my1 mf1 r (by omega) step run
    · obtain rfl := (Result.ok_injective run).symm; exact hmy

theorem max_reg_in_below_y {a : beamc_core.beam.BeamArg} {mx my mf : U32} {r : U32 × U32 × U32}
    (below : YBelow a) (hmy : my.val ≤ 1024)
    (run : BeamcCore.Lift.ssa.lift.max_reg_in a mx my mf = ok r) : r.2.1.val ≤ 1024 := by
  cases a
  case List items =>
    rw [BeamcCore.Lift.ssa.lift.max_reg_in] at run
    exact max_reg_in_loop_flat_y below _ 0#usize mx my mf r rfl hmy run
  all_goals exact max_reg_in_flat_y (by first | (simp only [YFlat]; done) | simpa only [YFlat, YBelow] using below) hmy run

theorem instruction_layout_loop_below_y {ins : beamc_core.beam.BeamInstr} {mx my mf : U32} {k : Usize}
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
      exact max_reg_in_below_y (below a (List.mem_of_getElem? (index_some ha))) hmy1 hr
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

/-- One allocation branch of `instruction_layout`: the Y count is the old one or the frame size. -/
private theorem alloc_step {v : alloc.vec.Vec beamc_core.beam.BeamArg} {mx2 my1 mf1 : U32} {out : U32 × U32 × U32}
    (bound : ∀ a, v.val[0]? = some a → ∀ u, BeamcCore.Lift.ssa.lift.uval a = ok u →
      (UScalar.cast .U32 u).val ≤ 1024) (hmy1 : my1.val ≤ 1024)
    (run : (do
      let ba ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice beamc_core.beam.BeamArg) v 0#usize
      let i1 ← BeamcCore.Lift.ssa.lift.uval ba
      let s ← lift (UScalar.cast .U32 i1)
      if s > my1 then ok (mx2, s, mf1) else ok (mx2, my1, mf1)) = ok out) : out.2.1.val ≤ 1024 := by
  obtain ⟨a, atA, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨u, atU, run⟩ := (bind_eq_ok _ _ _).mp run
  simp only [lift, bind_ok] at run
  split at run <;> obtain rfl := (Result.ok_injective run).symm
  · exact bound a (by simpa using index_some atA) u atU
  · exact hmy1

theorem instruction_layout_below_y {ins : beamc_core.beam.BeamInstr} {mx my mf : U32}
    {out : U32 × U32 × U32} (below : ∀ a ∈ ins.args.val, YBelow a) (alloc : AllocBelow ins)
    (hmy : my.val ≤ 1024)
    (run : FnLift.instruction_layout ins mx my mf = ok out) : out.2.1.val ≤ 1024 := by
  unfold FnLift.instruction_layout at run
  obtain ⟨loopOut, hloop, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨i, v, mx1, my1, mf1⟩ := loopOut
  obtain ⟨hi, hv, hmy1⟩ := instruction_layout_loop_below_y below hmy hloop
  simp only at hi hv hmy1 run
  subst hi hv
  obtain ⟨ix, -, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨mx2, -, run⟩ := (bind_eq_ok _ _ _).mp run
  split at run
  · rename_i op; exact alloc_step (alloc (.inl op)) hmy1 run
  · split at run
    · rename_i op; exact alloc_step (alloc (.inr (.inl op))) hmy1 run
    · split at run
      · rename_i op; exact alloc_step (alloc (.inr (.inr (.inl op)))) hmy1 run
      · split at run
        · rename_i op; exact alloc_step (alloc (.inr (.inr (.inr op)))) hmy1 run
        · obtain rfl := (Result.ok_injective run).symm
          exact hmy1

theorem compute_layout_loop_below_y {stop start : Usize} {bm : beamc_core.beam.BeamModule}
    {mx my mf : U32} {out : U32 × U32 × U32}
    (below : ∀ (j : Nat) ins, bm.code.val[j]? = some ins → (∀ a ∈ ins.args.val, YBelow a) ∧ AllocBelow ins)
    (hmy : my.val ≤ 1024)
    (run : FnLift.compute_layout_loop stop bm mx my mf start = ok out) : out.2.1.val ≤ 1024 := by
  unfold FnLift.compute_layout_loop at run
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun (c : U32 × U32 × U32 × Usize) => c.2.1.val ≤ 1024) (fun o => o.2.1.val ≤ 1024)
    ?_ ?_ (mx, my, mf, start) out hmy run
  · rintro ⟨mx1, my1, mf1, k⟩ next hmy1 step
    simp only [FnLift.compute_layout_loop.body] at step
    split at step
    · obtain ⟨bi, hbi, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨a, b, c⟩, hlay, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨k2, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain rfl := (ControlFlow.cont.inj (Result.ok_injective step)).symm
      obtain ⟨args, alloc⟩ := below k.val bi (index_some hbi)
      exact instruction_layout_below_y args alloc hmy1 hlay
    · cases Result.ok_injective step
  · rintro ⟨mx1, my1, mf1, k⟩ result hmy1 step
    simp only [FnLift.compute_layout_loop.body] at step
    split at step
    · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
    · obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
      exact hmy1

/-- **`compute_layout`'s Y area is at most `MAX_REG`** when every Y operand of the module's
instructions is below it and every `allocate*` asks for at most it. -/
theorem compute_layout_ny_le {self : FnLift} {input : LiftInput} {out : FnLift}
    (below : ∀ (j : Nat) ins, input.m.code.val[j]? = some ins → (∀ a ∈ ins.args.val, YBelow a) ∧ AllocBelow ins)
    (run : FnLift.compute_layout self input = ok out) : out.lay.ny.val ≤ 1024 := by
  unfold FnLift.compute_layout at run
  obtain ⟨mx, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨mx1, my, mf⟩, loopRun, run⟩ := (bind_eq_ok _ _ _).mp run
  have myBound := compute_layout_loop_below_y below (by simp) loopRun
  try simp only at run myBound
  obtain ⟨capW, capRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨nx, _, run⟩ := (bind_eq_ok _ _ _).mp run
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
    (below : ∀ (j : Nat) ins, site.lifted.input.m.code.val[j]? = some ins →
      (∀ a ∈ ins.args.val, YBelow a) ∧ AllocBelow ins) :
    site.state.lay.ny.val ≤ 1024 := by
  obtain ⟨info, split, layout, splitFi, readyFi, layoutRun, lay⟩ := LiftHopGeneric.placement_lay site
  rw [lay]
  exact compute_layout_ny_le below layoutRun

end BeamcProofs.Top.LayoutNarrow
