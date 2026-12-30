import BeamcProofs.Top.LiftHopF0Layout

/-!
# An upper bound on `compute_layout`'s X area (LV for E1, `check_narrow` batch 1, `xNarrow`)

`compute_layout` starts the X count at `max(arity, 3)` and raises it to `r + 1` for every X operand
`r` of the function's instructions (`max_reg_in`, one level into a `List` operand) and to every
implicit X count (`implicit_x`), then caps it at `MAX_REG + 2`. With the arity, every X operand and
every implicit count at most `1024` (`XBelow`), the X area is at most `1024`
(`compute_layout_nx_le`), and so is the layout at any frame placement (`placement_nx_le`).

`XBelow` is the **one-level** form: the items of a `List` operand are themselves not `List`s
(`XFlat`), and their X registers are below `1024`. The Rust check refuses nested lists holding
registers to match.
-/

namespace BeamcProofs.Top.LayoutNarrow

open Aeneas Aeneas.Std Result
open BeamcProofs.Sim BeamcProofs.Sim.BeamToSsa
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok)

/-- A non-`List` operand whose X register, if any, is below `MAX_REG`. -/
def XFlat : beamc_core.beam.BeamArg → Prop
  | .XReg r => r.val < 1024
  | .TypedReg r isY _ => isY = false → r.val < 1024
  | .List _ => False
  | _ => True

/-- An operand whose X registers (if any) are below `MAX_REG`, one level into a `List`. -/
def XBelow : beamc_core.beam.BeamArg → Prop
  | .XReg r => r.val < 1024
  | .TypedReg r isY _ => isY = false → r.val < 1024
  | .List items => ∀ b ∈ items.val, XFlat b
  | _ => True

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

theorem max_reg_in_flat {a : beamc_core.beam.BeamArg} {mx my mf : U32} {r : U32 × U32 × U32}
    (flat : XFlat a) (hmx : mx.val ≤ 1024)
    (run : BeamcCore.Lift.ssa.lift.max_reg_in a mx my mf = ok r) : r.1.val ≤ 1024 := by
  cases a <;> rw [BeamcCore.Lift.ssa.lift.max_reg_in] at run
  case XReg reg =>
    obtain ⟨i, hi, run⟩ := (bind_eq_ok _ _ _).mp run
    split at run <;> obtain rfl := (Result.ok_injective run).symm
    · exact succ_le hi flat
    · exact hmx
  case TypedReg reg isY ty =>
    split at run
    · obtain ⟨i, hi, run⟩ := (bind_eq_ok _ _ _).mp run
      split at run <;> obtain rfl := (Result.ok_injective run).symm <;> exact hmx
    · rename_i notY
      obtain ⟨i, hi, run⟩ := (bind_eq_ok _ _ _).mp run
      split at run <;> obtain rfl := (Result.ok_injective run).symm
      · exact succ_le hi (flat (by simpa using notY))
      · exact hmx
  case List items => exact flat.elim
  case YReg reg =>
    obtain ⟨i, hi, run⟩ := (bind_eq_ok _ _ _).mp run
    split at run <;> obtain rfl := (Result.ok_injective run).symm <;> exact hmx
  case FReg reg =>
    obtain ⟨i, hi, run⟩ := (bind_eq_ok _ _ _).mp run
    split at run <;> obtain rfl := (Result.ok_injective run).symm <;> exact hmx
  all_goals (obtain rfl := (Result.ok_injective run).symm; exact hmx)

/-- The loop over a `List` operand's items keeps the X count at most `1024`. -/
theorem max_reg_in_loop_flat {items : alloc.vec.Vec beamc_core.beam.BeamArg}
    (flat : ∀ b ∈ items.val, XFlat b) :
    ∀ (n : Nat) (i : Usize) (mx my mf : U32) (r : U32 × U32 × U32),
      items.val.length - i.val = n → mx.val ≤ 1024 →
      BeamcCore.Lift.ssa.lift.max_reg_in_loop items mx my mf i = ok r → r.1.val ≤ 1024 := by
  intro n
  induction n with
  | zero =>
    intro i mx my mf r hn hmx run
    rw [BeamcCore.Lift.ssa.lift.max_reg_in_loop] at run
    split at run
    · rename_i inside
      have : i.val < items.val.length := by simpa using inside
      omega
    · obtain rfl := (Result.ok_injective run).symm; exact hmx
  | succ n ih =>
    intro i mx my mf r hn hmx run
    rw [BeamcCore.Lift.ssa.lift.max_reg_in_loop] at run
    split at run
    · obtain ⟨ba, hba, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨⟨mx1, my1, mf1⟩, hr, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨i2, hi2, run⟩ := (bind_eq_ok _ _ _).mp run
      have step := max_reg_in_flat (flat ba (List.mem_of_getElem? (index_some hba))) hmx hr
      have e := UScalar.add_equiv i 1#usize
      rw [hi2] at e
      have i2v : i2.val = i.val + 1 := by simp at e; omega
      exact ih i2 mx1 my1 mf1 r (by omega) step run
    · obtain rfl := (Result.ok_injective run).symm; exact hmx

theorem max_reg_in_below {a : beamc_core.beam.BeamArg} {mx my mf : U32} {r : U32 × U32 × U32}
    (below : XBelow a) (hmx : mx.val ≤ 1024)
    (run : BeamcCore.Lift.ssa.lift.max_reg_in a mx my mf = ok r) : r.1.val ≤ 1024 := by
  cases a
  case List items =>
    rw [BeamcCore.Lift.ssa.lift.max_reg_in] at run
    exact max_reg_in_loop_flat below _ 0#usize mx my mf r rfl hmx run
  all_goals exact max_reg_in_flat (by first | (simp only [XFlat]; done) | simpa only [XFlat, XBelow] using below) hmx run

/-- `max_reg_in` keeps the X count at most `MAX_REG` on this operand. -/
def KeepsX (a : beamc_core.beam.BeamArg) : Prop :=
  ∀ (mx my mf : U32) (r : U32 × U32 × U32), mx.val ≤ 1024 →
    BeamcCore.Lift.ssa.lift.max_reg_in a mx my mf = ok r → r.1.val ≤ 1024

theorem KeepsX.of_below {a : beamc_core.beam.BeamArg} (below : XBelow a) : KeepsX a :=
  fun _ _ _ _ hmx run => max_reg_in_below below hmx run

theorem instruction_layout_loop_below {ins : beamc_core.beam.BeamInstr} {mx my mf : U32} {k : Usize}
    {out : U16 × alloc.vec.Vec beamc_core.beam.BeamArg × U32 × U32 × U32}
    (below : ∀ a ∈ ins.args.val, KeepsX a) (hmx : mx.val ≤ 1024)
    (run : FnLift.instruction_layout_loop ins mx my mf k = ok out) :
    out.1 = ins.opcode ∧ out.2.1 = ins.args ∧ out.2.2.1.val ≤ 1024 := by
  unfold FnLift.instruction_layout_loop at run
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun (s : U32 × U32 × U32 × Usize) => s.1.val ≤ 1024)
    (fun o => o.1 = ins.opcode ∧ o.2.1 = ins.args ∧ o.2.2.1.val ≤ 1024)
    ?_ ?_ (mx, my, mf, k) out hmx run
  · rintro ⟨mx1, my1, mf1, k1⟩ next hmx1 step
    simp only [FnLift.instruction_layout_loop.body] at step
    split at step
    · obtain ⟨a, ha, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨r1, r2, r3⟩, hr, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨k2, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain rfl := (ControlFlow.cont.inj (Result.ok_injective step)).symm
      exact below a (List.mem_of_getElem? (index_some ha)) _ _ _ _ hmx1 hr
    · cases Result.ok_injective step
  · rintro ⟨mx1, my1, mf1, k1⟩ result hmx1 step
    simp only [FnLift.instruction_layout_loop.body] at step
    split at step
    · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
    · obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
      exact ⟨rfl, rfl, hmx1⟩

/-- An allocation branch of `instruction_layout` returns the raised X count unchanged. -/
macro "alloc_branch" run:ident : tactic =>
  `(tactic| (obtain ⟨_, _, $run:ident⟩ := (bind_eq_ok _ _ _).mp $run:ident
             obtain ⟨_, _, $run:ident⟩ := (bind_eq_ok _ _ _).mp $run:ident
             obtain ⟨_, _, $run:ident⟩ := (bind_eq_ok _ _ _).mp $run:ident
             split at $run:ident <;>
               exact (congrArg Prod.fst (Result.ok_injective $run:ident)).symm))

theorem instruction_layout_below {ins : beamc_core.beam.BeamInstr} {mx my mf : U32}
    {out : U32 × U32 × U32}
    (below : ∀ a ∈ ins.args.val, KeepsX a)
    (implicit : ∀ ix, BeamcCore.Lift.ssa.lift.implicit_x ins = ok ix → ix.val ≤ 1024)
    (hmx : mx.val ≤ 1024)
    (run : FnLift.instruction_layout ins mx my mf = ok out) : out.1.val ≤ 1024 := by
  unfold FnLift.instruction_layout at run
  obtain ⟨loopOut, hloop, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨i, v, mx1, my1, mf1⟩ := loopOut
  obtain ⟨hi, hv, hmx1⟩ := instruction_layout_loop_below below hmx hloop
  simp only at hi hv run
  subst hi hv
  have eta : ({ opcode := ins.opcode, args := ins.args } : beamc_core.beam.BeamInstr) = ins := rfl
  rw [eta] at run
  obtain ⟨ix, hix, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨mx2, hmx2, run⟩ := (bind_eq_ok _ _ _).mp run
  have bound : mx2.val ≤ 1024 := by
    split at hmx2
    · rw [← Result.ok_injective hmx2]; exact implicit _ hix
    · rw [← Result.ok_injective hmx2]; exact hmx1
  have first : out.1 = mx2 := by
    split at run
    · alloc_branch run
    · split at run
      · alloc_branch run
      · split at run
        · alloc_branch run
        · split at run
          · alloc_branch run
          · exact (congrArg Prod.fst (Result.ok_injective run)).symm
  rw [first]; exact bound

theorem compute_layout_loop_below {stop start : Usize} {bm : beamc_core.beam.BeamModule}
    {mx my mf : U32} {out : U32 × U32 × U32}
    (below : ∀ (j : Nat) ins, start.val ≤ j → j < stop.val → bm.code.val[j]? = some ins →
      (∀ a ∈ ins.args.val, KeepsX a) ∧
      ∀ ix, BeamcCore.Lift.ssa.lift.implicit_x ins = ok ix → ix.val ≤ 1024)
    (hmx : mx.val ≤ 1024)
    (run : FnLift.compute_layout_loop stop bm mx my mf start = ok out) : out.1.val ≤ 1024 := by
  unfold FnLift.compute_layout_loop at run
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun (c : U32 × U32 × U32 × Usize) => c.1.val ≤ 1024 ∧ start.val ≤ c.2.2.2.val)
    (fun o => o.1.val ≤ 1024)
    ?_ ?_ (mx, my, mf, start) out ⟨hmx, le_refl _⟩ run
  · rintro ⟨mx1, my1, mf1, k⟩ next ⟨hmx1, lo⟩ step
    simp only [FnLift.compute_layout_loop.body] at step
    by_cases inside : k < stop
    · simp only [inside, ↓reduceIte] at step
      have klt : k.val < stop.val := inside
      obtain ⟨bi, hbi, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨a, b, c⟩, hlay, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨k2, hk2, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain rfl := (ControlFlow.cont.inj (Result.ok_injective step)).symm
      obtain ⟨args, implicit⟩ := below k.val bi lo klt (index_some hbi)
      have e := UScalar.add_equiv k 1#usize
      rw [hk2] at e
      have k2v : k2.val = k.val + 1 := by simp at e; omega
      have lo' : start.val ≤ k.val := lo
      exact ⟨instruction_layout_below args implicit hmx1 hlay, by show start.val ≤ k2.val; omega⟩
    · simp only [inside, ↓reduceIte] at step
      cases Result.ok_injective step
  · rintro ⟨mx1, my1, mf1, k⟩ result ⟨hmx1, lo⟩ step
    simp only [FnLift.compute_layout_loop.body] at step
    by_cases inside : k < stop
    · simp only [inside, ↓reduceIte] at step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
    · simp only [inside, ↓reduceIte] at step
      obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
      exact hmx1

/-- **`compute_layout`'s X area is at most `MAX_REG`** when the arity and every implicit X count
are, and every operand of the function's instructions keeps the count there. -/
theorem compute_layout_nx_le {self : FnLift} {input : LiftInput} {out : FnLift}
    (arity : self.fi.arity.val ≤ 1024)
    (below : ∀ (j : Nat) ins, self.fi.start.val ≤ j → j < self.fi.end.val → input.m.code.val[j]? = some ins →
      (∀ a ∈ ins.args.val, KeepsX a) ∧
      ∀ ix, BeamcCore.Lift.ssa.lift.implicit_x ins = ok ix → ix.val ≤ 1024)
    (run : FnLift.compute_layout self input = ok out) : out.lay.nx.val ≤ 1024 := by
  unfold FnLift.compute_layout at run
  obtain ⟨mx, hmx, run⟩ := (bind_eq_ok _ _ _).mp run
  have mxBound : mx.val ≤ 1024 := by
    split at hmx <;> obtain rfl := (Result.ok_injective hmx).symm
    · exact arity
    · simp
  obtain ⟨⟨mx1, my, mf⟩, loopRun, run⟩ := (bind_eq_ok _ _ _).mp run
  have mx1Bound := compute_layout_loop_below below mxBound loopRun
  try simp only at run mx1Bound
  obtain ⟨capW, capRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨nx, nxRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨ny, nyRun, run⟩ := (bind_eq_ok _ _ _).mp run
  have nxBound : nx.val ≤ 1024 := by
    have capV : capW.val = 1026 := by
      have e := UScalar.add_equiv beamc_core.beam.MAX_REG 2#u32
      rw [capRun] at e
      simp [beamc_core.beam.MAX_REG] at e
      omega
    split at nxRun
    · rename_i over
      have : mx1.val > capW.val := over
      omega
    · rw [← Result.ok_injective nxRun]; exact mx1Bound
  split at run <;> obtain rfl := (Result.ok_injective run).symm <;> exact nxBound

/-- **The X area at a frame placement is at most `MAX_REG`** (`placement_lay`): for the placed
function (`site.lifted.ready.fi`, the `FuncInfo` the layout was computed from). -/
theorem placement_nx_le {core : BeamcCore.Opt.ssa.SsaProgram} [LiftMixed.ProgOf core]
    {s t : BeamcProofs.Spec.FullMachine.Frame} (site : LiftMixed.FramePlacement core s t)
    (arity : site.lifted.ready.fi.arity.val ≤ 1024)
    (below : ∀ (j : Nat) ins, site.lifted.ready.fi.start.val ≤ j → j < site.lifted.ready.fi.end.val →
      site.lifted.input.m.code.val[j]? = some ins →
      (∀ a ∈ ins.args.val, KeepsX a) ∧
      ∀ ix, BeamcCore.Lift.ssa.lift.implicit_x ins = ok ix → ix.val ≤ 1024) :
    site.state.lay.nx.val ≤ 1024 := by
  obtain ⟨info, split, layout, splitFi, readyFi, layoutRun, lay⟩ := LiftHopGeneric.placement_lay site
  rw [lay]
  have same : split.fi = site.lifted.ready.fi := splitFi.trans readyFi.symm
  exact compute_layout_nx_le (by rw [same]; exact arity) (by rw [same]; exact below) layoutRun

end BeamcProofs.Top.LayoutNarrow
