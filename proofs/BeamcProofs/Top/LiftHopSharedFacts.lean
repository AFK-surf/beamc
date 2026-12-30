/-
**G3b `UniqueIds`, `RegistersBelow` and `LayoutWide`.** The functions of a real lifter output have
distinct ids: the prepared function table has fewer than `2^32` rows (`check_function_count`) and
row `i` is lifted as `FuncId(i as u32)` (`LiftFunctionCount.lift_program_ids_nodup`). The register layout of a placement is the one
`compute_layout` computed over the function's code range (`LinkedLift.prepared`), carried unchanged
through the analysis passes, the `lift_all` entry setup and the emission schedule. Every
instruction strictly inside a block lies in that range (`split_blocks` records block bounds inside
`[fi.start, fi.end]`), and the decoder bounds its register operands below `MAX_REG = 1024`, under
the layout cap `MAX_REG + 2`. So every register operand of an in-block instruction, and every
item of an operand list (`max_reg_in` scans them too), is inside the layout, and the X area has
at least the three registers `compute_layout` starts with.
-/
import BeamcProofs.Top.LiftHopShared
import BeamcProofs.Sim.BeamToSsa.LiftAnalysisGrowth
import BeamcProofs.Sim.BeamToSsa.LiftF0Split
import BeamcProofs.Sim.BeamToSsa.LiftStartTables
import BeamcProofs.Sim.BeamToSsa.LiftBoundsFields
import BeamcProofs.Sim.BeamToSsa.LiftEdgeLabel
import BeamcProofs.Sim.BeamToSsa.LiftEmissionSchedule
import BeamcProofs.Frontend.DecodeShapeArgs
import BeamcProofs.Frontend.DecodeShapes
import BeamcProofs.Sim.BeamToSsa.LiftFunctionCount

namespace BeamcProofs.Top

open Aeneas Aeneas.Std Result ControlFlow
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim
open BeamcProofs.Sim.BeamToSsa
open BeamcCore.Opt BeamcCore.Lift
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok vidx_ok add1_ok)

namespace LiftHopGeneric

namespace SharedRegisters

/-! ### The running maxima of `compute_layout` -/

/-- A register operand's register is below the running maxima `(mx, my, mf)`. -/
def ItemBounded (mx my mf : U32) : beamc_core.beam.BeamArg → Prop
  | .XReg r => r.val < mx.val
  | .YReg r => r.val < my.val
  | .FReg r => r.val < mf.val
  | .TypedReg r isY _ => if isY then r.val < my.val else r.val < mx.val
  | _ => True

/-- An operand's registers are below the running maxima: a register operand as `ItemBounded`, and
every item of an operand list. -/
def Bounded (mx my mf : U32) : beamc_core.beam.BeamArg → Prop
  | .XReg r => r.val < mx.val
  | .YReg r => r.val < my.val
  | .FReg r => r.val < mf.val
  | .TypedReg r isY _ => if isY then r.val < my.val else r.val < mx.val
  | .List items => ∀ b ∈ items.val, ItemBounded mx my mf b
  | _ => True

theorem ItemBounded.mono {mx my mf mx' my' mf' : U32} (hx : mx.val ≤ mx'.val) (hy : my.val ≤ my'.val)
    (hf : mf.val ≤ mf'.val) {a : beamc_core.beam.BeamArg} (held : ItemBounded mx my mf a) :
    ItemBounded mx' my' mf' a := by
  cases a with
  | XReg r => exact Nat.lt_of_lt_of_le held hx
  | YReg r => exact Nat.lt_of_lt_of_le held hy
  | FReg r => exact Nat.lt_of_lt_of_le held hf
  | TypedReg r isY t =>
    cases isY
    · exact Nat.lt_of_lt_of_le held hx
    · exact Nat.lt_of_lt_of_le held hy
  | _ => trivial

theorem Bounded.mono {mx my mf mx' my' mf' : U32} (hx : mx.val ≤ mx'.val) (hy : my.val ≤ my'.val)
    (hf : mf.val ≤ mf'.val) {a : beamc_core.beam.BeamArg} (held : Bounded mx my mf a) :
    Bounded mx' my' mf' a := by
  cases a with
  | XReg r => exact Nat.lt_of_lt_of_le held hx
  | YReg r => exact Nat.lt_of_lt_of_le held hy
  | FReg r => exact Nat.lt_of_lt_of_le held hf
  | TypedReg r isY t =>
    cases isY
    · exact Nat.lt_of_lt_of_le held hx
    · exact Nat.lt_of_lt_of_le held hy
  | List items => exact fun b member => (held b member).mono hx hy hf
  | _ => trivial

/-- A bounded operand is bounded as an item (a list is no register). -/
theorem Bounded.item {mx my mf : U32} {a : beamc_core.beam.BeamArg} (held : Bounded mx my mf a) :
    ItemBounded mx my mf a := by
  cases a <;> first | exact held | trivial

/-- The maxima only grow. -/
def Grows (mx my mf : U32) (out : U32 × U32 × U32) : Prop :=
  mx.val ≤ out.1.val ∧ my.val ≤ out.2.1.val ∧ mf.val ≤ out.2.2.val

theorem Grows.trans {mx my mf : U32} {mid out : U32 × U32 × U32} (first : Grows mx my mf mid)
    (second : Grows mid.1 mid.2.1 mid.2.2 out) : Grows mx my mf out :=
  ⟨le_trans first.1 second.1, le_trans first.2.1 second.2.1, le_trans first.2.2 second.2.2⟩

theorem Grows.refl (mx my mf : U32) : Grows mx my mf (mx, my, mf) := ⟨le_refl _, le_refl _, le_refl _⟩

private theorem succ_val {r i : U32} (h : r + 1#u32 = ok i) : i.val = r.val + 1 := by
  have := UScalar.add_equiv r 1#u32
  rw [h] at this
  simp at this
  simpa using this.2.1

unseal Result in
/-- `max_reg_in` raises the maxima past the operand's register (nested lists only raise them). -/
theorem max_reg_in_spec : ∀ (a : beamc_core.beam.BeamArg) (mx my mf : U32) (out : U32 × U32 × U32),
    BeamcCore.Lift.ssa.lift.max_reg_in a mx my mf = ok out →
      Grows mx my mf out ∧ Bounded out.1 out.2.1 out.2.2 a := by
  refine BeamcCore.Lift.ssa.lift.max_reg_in.fixpoint_induct
    (fun loop => ∀ items mx my mf i out, loop items mx my mf i = ok out → Grows mx my mf out ∧
      ∀ j, i.val ≤ j → ∀ b, items.val[j]? = some b → ItemBounded out.1 out.2.1 out.2.2 b)
    (fun f => ∀ a mx my mf out, f a mx my mf = ok out → Grows mx my mf out ∧ Bounded out.1 out.2.1 out.2.2 a)
    ?_ ?_ ?_ ?_
  · apply Lean.Order.admissible_pi; intro items
    apply Lean.Order.admissible_pi; intro mx
    apply Lean.Order.admissible_pi; intro my
    apply Lean.Order.admissible_pi; intro mf
    apply Lean.Order.admissible_pi; intro i
    apply Lean.Order.admissible_pi; intro out
    apply Lean.Order.admissible_apply (fun _ (g : U32 → U32 → U32 → Usize → Result (U32 × U32 × U32)) =>
      g mx my mf i = ok out → Grows mx my mf out ∧
        ∀ j, i.val ≤ j → ∀ b, items.val[j]? = some b → ItemBounded out.1 out.2.1 out.2.2 b) items
    apply Lean.Order.admissible_apply (fun _ (g : U32 → U32 → Usize → Result (U32 × U32 × U32)) =>
      g my mf i = ok out → Grows mx my mf out ∧
        ∀ j, i.val ≤ j → ∀ b, items.val[j]? = some b → ItemBounded out.1 out.2.1 out.2.2 b) mx
    apply Lean.Order.admissible_apply (fun _ (g : U32 → Usize → Result (U32 × U32 × U32)) =>
      g mf i = ok out → Grows mx my mf out ∧
        ∀ j, i.val ≤ j → ∀ b, items.val[j]? = some b → ItemBounded out.1 out.2.1 out.2.2 b) my
    apply Lean.Order.admissible_apply (fun _ (g : Usize → Result (U32 × U32 × U32)) =>
      g i = ok out → Grows mx my mf out ∧
        ∀ j, i.val ≤ j → ∀ b, items.val[j]? = some b → ItemBounded out.1 out.2.1 out.2.2 b) mf
    apply Lean.Order.admissible_apply
      (fun _ (r : Result (U32 × U32 × U32)) => r = ok out → Grows mx my mf out ∧
        ∀ j, i.val ≤ j → ∀ b, items.val[j]? = some b → ItemBounded out.1 out.2.1 out.2.2 b) i
    intro chain hchain hyp run
    exact hyp _ (Aeneas.Data.Coinductive.ITree.csup_ret_mem hchain run) rfl
  · apply Lean.Order.admissible_pi; intro a
    apply Lean.Order.admissible_pi; intro mx
    apply Lean.Order.admissible_pi; intro my
    apply Lean.Order.admissible_pi; intro mf
    apply Lean.Order.admissible_pi; intro out
    apply Lean.Order.admissible_apply (fun _ (g : U32 → U32 → U32 → Result (U32 × U32 × U32)) =>
      g mx my mf = ok out → Grows mx my mf out ∧ Bounded out.1 out.2.1 out.2.2 a) a
    apply Lean.Order.admissible_apply (fun _ (g : U32 → U32 → Result (U32 × U32 × U32)) =>
      g my mf = ok out → Grows mx my mf out ∧ Bounded out.1 out.2.1 out.2.2 a) mx
    apply Lean.Order.admissible_apply (fun _ (g : U32 → Result (U32 × U32 × U32)) =>
      g mf = ok out → Grows mx my mf out ∧ Bounded out.1 out.2.1 out.2.2 a) my
    apply Lean.Order.admissible_apply
      (fun _ (r : Result (U32 × U32 × U32)) => r = ok out → Grows mx my mf out ∧
        Bounded out.1 out.2.1 out.2.2 a) mf
    intro chain hchain hyp run
    exact hyp _ (Aeneas.Data.Coinductive.ITree.csup_ret_mem hchain run) rfl
  · intro loop f loopHeld fHeld items mx my mf i out run
    dsimp only at run
    split at run
    · obtain ⟨ba, baAt, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨⟨mx1, my1, mf1⟩, inner, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨i2, advanced, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨grown, here⟩ := fHeld ba mx my mf _ inner
      obtain ⟨later, rest⟩ := loopHeld items mx1 my1 mf1 i2 out run
      obtain ⟨inside, baEq⟩ := vidx_ok _ _ _ baAt
      have nextIndex := add1_ok _ _ advanced
      refine ⟨grown.trans later, fun j low b found => ?_⟩
      by_cases same : j = i.val
      · subst same
        rw [List.getElem?_eq_getElem inside, ← baEq] at found
        obtain rfl := Option.some.inj found
        exact here.item.mono later.1 later.2.1 later.2.2
      · exact rest j (by omega) b found
    · rename_i past
      obtain rfl := (Result.ok_injective run).symm
      refine ⟨Grows.refl mx my mf, fun j low b found => ?_⟩
      have short := (List.getElem?_eq_some_iff.mp found).1
      have pastLen : items.val.length ≤ i.val := by scalar_tac
      omega
  · intro loop loopHeld a mx my mf out run
    dsimp only at run
    cases a with
    | XReg r =>
      obtain ⟨i, hi, run⟩ := (bind_eq_ok _ _ _).mp run
      have iv := succ_val hi
      split at run
      all_goals
        obtain rfl := (Result.ok_injective run).symm
        refine ⟨⟨?_, ?_, ?_⟩, ?_⟩ <;> dsimp only [Bounded] <;> scalar_tac
    | YReg r =>
      obtain ⟨i, hi, run⟩ := (bind_eq_ok _ _ _).mp run
      have iv := succ_val hi
      split at run
      all_goals
        obtain rfl := (Result.ok_injective run).symm
        refine ⟨⟨?_, ?_, ?_⟩, ?_⟩ <;> dsimp only [Bounded] <;> scalar_tac
    | FReg r =>
      obtain ⟨i, hi, run⟩ := (bind_eq_ok _ _ _).mp run
      have iv := succ_val hi
      split at run
      all_goals
        obtain rfl := (Result.ok_injective run).symm
        refine ⟨⟨?_, ?_, ?_⟩, ?_⟩ <;> dsimp only [Bounded] <;> scalar_tac
    | TypedReg reg isY t =>
      cases isY
      · simp only [Bool.false_eq_true, ite_false] at run
        obtain ⟨i, hi, run⟩ := (bind_eq_ok _ _ _).mp run
        have iv := succ_val hi
        split at run
        all_goals
          obtain rfl := (Result.ok_injective run).symm
          refine ⟨⟨?_, ?_, ?_⟩, ?_⟩ <;> simp only [Bounded, Bool.false_eq_true, ite_false] <;> scalar_tac
      · simp only [ite_true] at run
        obtain ⟨i, hi, run⟩ := (bind_eq_ok _ _ _).mp run
        have iv := succ_val hi
        split at run
        all_goals
          obtain rfl := (Result.ok_injective run).symm
          refine ⟨⟨?_, ?_, ?_⟩, ?_⟩ <;> simp only [Bounded, ite_true] <;> scalar_tac
    | List items =>
      obtain ⟨grown, items⟩ := loopHeld items mx my mf 0#usize out run
      refine ⟨grown, fun b member => ?_⟩
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem member
      exact items j (Nat.zero_le _) _ (List.getElem?_eq_getElem hj)
    | _ => obtain rfl := (Result.ok_injective run).symm; exact ⟨Grows.refl mx my mf, trivial⟩

/-- `instruction_layout`'s operand loop bounds every operand. -/
theorem instruction_layout_loop_spec (ins : beamc_core.beam.BeamInstr) (mx my mf : U32)
    (out : U16 × alloc.vec.Vec beamc_core.beam.BeamArg × U32 × U32 × U32)
    (run : FnLift.instruction_layout_loop ins mx my mf 0#usize = ok out) :
    out.1 = ins.opcode ∧ out.2.1 = ins.args ∧ Grows mx my mf out.2.2 ∧
      ∀ a ∈ ins.args.val, Bounded out.2.2.1 out.2.2.2.1 out.2.2.2.2 a := by
  unfold FnLift.instruction_layout_loop at run
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun (s : U32 × U32 × U32 × Usize) => Grows mx my mf (s.1, s.2.1, s.2.2.1) ∧
      ∀ j a, j < s.2.2.2.val → ins.args.val[j]? = some a → Bounded s.1 s.2.1 s.2.2.1 a)
    (fun (o : U16 × alloc.vec.Vec beamc_core.beam.BeamArg × U32 × U32 × U32) =>
      o.1 = ins.opcode ∧ o.2.1 = ins.args ∧ Grows mx my mf o.2.2 ∧
        ∀ a ∈ ins.args.val, Bounded o.2.2.1 o.2.2.2.1 o.2.2.2.2 a)
    ?_ ?_ _ _ ⟨Grows.refl mx my mf, fun j a below _ => by simp at below⟩ run
  · rintro ⟨mx', my', mf', k⟩ next ⟨grown, bounded⟩ step
    dsimp only at grown bounded
    simp only [FnLift.instruction_layout_loop.body] at step
    split at step
    · obtain ⟨ba, baAt, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨mx1, my1, mf1⟩, inner, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨k1, advanced, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain rfl := (ControlFlow.cont.inj (Result.ok_injective step)).symm
      obtain ⟨more, here⟩ := max_reg_in_spec ba mx' my' mf' _ inner
      obtain ⟨inside, baEq⟩ := vidx_ok _ _ _ baAt
      have nextIndex := add1_ok _ _ advanced
      refine ⟨grown.trans more, fun j a below found => ?_⟩
      dsimp only at below ⊢
      by_cases old : j < k.val
      · exact (bounded j a old found).mono more.1 more.2.1 more.2.2
      · have : j = k.val := by omega
        subst this
        rw [List.getElem?_eq_getElem inside, ← baEq] at found
        obtain rfl := Option.some.inj found
        exact here
    · cases Result.ok_injective step
  · rintro ⟨mx', my', mf', k⟩ o ⟨grown, bounded⟩ step
    dsimp only at grown bounded
    simp only [FnLift.instruction_layout_loop.body] at step
    split at step
    · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
    · rename_i past
      obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
      refine ⟨rfl, rfl, grown, fun a member => ?_⟩
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem member
      have : ins.args.val.length ≤ k.val := by scalar_tac
      exact bounded j _ (by omega) (List.getElem?_eq_getElem hj)

/-- `instruction_layout` bounds every operand of the instruction. -/
theorem instruction_layout_spec (ins : beamc_core.beam.BeamInstr) (mx my mf : U32) (out : U32 × U32 × U32)
    (run : FnLift.instruction_layout ins mx my mf = ok out) :
    Grows mx my mf out ∧ ∀ a ∈ ins.args.val, Bounded out.1 out.2.1 out.2.2 a := by
  unfold FnLift.instruction_layout at run
  obtain ⟨⟨i, v, mx1, my1, mf1⟩, loopRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨rfl, rfl, grown, bounded⟩ := instruction_layout_loop_spec ins mx my mf _ loopRun
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨mx2, mx2Run, run⟩ := (bind_eq_ok _ _ _).mp run
  have raised : mx1.val ≤ mx2.val := by
    split at mx2Run <;> (obtain rfl := (Result.ok_injective mx2Run).symm) <;> scalar_tac
  have final : Grows mx2 my1 mf1 out := by
    repeat' (first
      | (split at run)
      | (rw [bind_eq_ok] at run; obtain ⟨_, _, run⟩ := run))
    all_goals (obtain rfl := (Result.ok_injective run).symm; refine ⟨?_, ?_, ?_⟩ <;> dsimp only <;> scalar_tac)
  refine ⟨grown.trans ⟨le_trans raised final.1, final.2.1, final.2.2⟩, fun a member => ?_⟩
  exact (bounded a member).mono (le_trans raised final.1) final.2.1 final.2.2

/-- `compute_layout`'s loop bounds every operand of every instruction it visits. -/
theorem compute_layout_loop_spec (stop : Usize) (bm : beamc_core.beam.BeamModule) (mx my mf : U32)
    (start : Usize) (out : U32 × U32 × U32)
    (run : FnLift.compute_layout_loop stop bm mx my mf start = ok out) :
    Grows mx my mf out ∧ ∀ j, start.val ≤ j → j < stop.val → ∀ ins, bm.code.val[j]? = some ins →
      ∀ a ∈ ins.args.val, Bounded out.1 out.2.1 out.2.2 a := by
  unfold FnLift.compute_layout_loop at run
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun (s : U32 × U32 × U32 × Usize) => Grows mx my mf (s.1, s.2.1, s.2.2.1) ∧ start.val ≤ s.2.2.2.val ∧
      ∀ j, start.val ≤ j → j < s.2.2.2.val → ∀ ins, bm.code.val[j]? = some ins →
        ∀ a ∈ ins.args.val, Bounded s.1 s.2.1 s.2.2.1 a)
    (fun (o : U32 × U32 × U32) => Grows mx my mf o ∧ ∀ j, start.val ≤ j → j < stop.val →
      ∀ ins, bm.code.val[j]? = some ins → ∀ a ∈ ins.args.val, Bounded o.1 o.2.1 o.2.2 a)
    ?_ ?_ _ _ ⟨Grows.refl mx my mf, le_refl _, fun j low high => by dsimp only at high; omega⟩ run
  · rintro ⟨mx', my', mf', i⟩ next ⟨grown, low, bounded⟩ step
    dsimp only at grown low bounded
    simp only [FnLift.compute_layout_loop.body] at step
    split at step
    · obtain ⟨bi, biAt, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨mx1, my1, mf1⟩, inner, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨i2, advanced, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain rfl := (ControlFlow.cont.inj (Result.ok_injective step)).symm
      obtain ⟨more, here⟩ := instruction_layout_spec bi mx' my' mf' _ inner
      obtain ⟨inside, biEq⟩ := vidx_ok _ _ _ biAt
      have nextIndex := add1_ok _ _ advanced
      refine ⟨grown.trans more, by dsimp only; omega, fun j jLow jHigh ins found a member => ?_⟩
      dsimp only at jHigh ⊢
      by_cases old : j < i.val
      · exact (bounded j jLow old ins found a member).mono more.1 more.2.1 more.2.2
      · have : j = i.val := by omega
        subst this
        rw [List.getElem?_eq_getElem inside, ← biEq] at found
        obtain rfl := Option.some.inj found
        exact here a member
    · cases Result.ok_injective step
  · rintro ⟨mx', my', mf', i⟩ o ⟨grown, low, bounded⟩ step
    dsimp only at grown low bounded
    simp only [FnLift.compute_layout_loop.body] at step
    split at step
    · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
    · rename_i past
      obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
      refine ⟨grown, fun j jLow jHigh => bounded j jLow (by scalar_tac)⟩

/-- A validated register operand (below `MAX_REG = 1024`) that the maxima bound is inside the
capped layout `compute_layout` installs. -/
private theorem register_below_capped {m1 m2 m3 cap nx ny nf : U32} {a : beamc_core.beam.BeamArg}
    (bounded : Bounded m1 m2 m3 a) (valid : Bounded 1024#u32 1024#u32 1024#u32 a) (capVal : cap.val = 1026)
    (hx : nx = if m1 > cap then cap else m1) (hy : ny = if m2 > cap then cap else m2)
    (hf : nf = if m3 > cap then cap else m3) :
    RegisterBelow ⟨nx, ny, nf⟩ a := by
  have lx : ∀ r : U32, r.val < 1024 → r.val < m1.val → r.val < nx.val := by
    intro r small below; subst hx; split <;> scalar_tac
  have ly : ∀ r : U32, r.val < 1024 → r.val < m2.val → r.val < ny.val := by
    intro r small below; subst hy; split <;> scalar_tac
  have lf : ∀ r : U32, r.val < 1024 → r.val < m3.val → r.val < nf.val := by
    intro r small below; subst hf; split <;> scalar_tac
  have item : ∀ b, ItemBounded m1 m2 m3 b → ItemBounded 1024#u32 1024#u32 1024#u32 b →
      RegisterItemBelow ⟨nx, ny, nf⟩ b := by
    intro b bounded valid
    cases b with
    | XReg r => exact lx r valid bounded
    | YReg r => exact ly r valid bounded
    | FReg r => exact lf r valid bounded
    | TypedReg r isY t =>
      cases isY
      · exact lx r valid bounded
      · exact ly r valid bounded
    | _ => trivial
  cases a with
  | XReg r => exact lx r valid bounded
  | YReg r => exact ly r valid bounded
  | FReg r => exact lf r valid bounded
  | TypedReg r isY t =>
    cases isY
    · exact lx r valid bounded
    · exact ly r valid bounded
  | List items => exact fun b member => item b (bounded b member) (valid b member)
  | _ => trivial

/-- **`compute_layout`.** The layout has at least three X registers, and every validated register
operand of an instruction in `[fi.start, fi.end)` is inside it. -/
theorem compute_layout_spec (self : FnLift) (input : LiftInput) (after : FnLift)
    (run : FnLift.compute_layout self input = ok after) :
    3 ≤ after.lay.nx.val ∧ ∀ j, self.fi.start.val ≤ j → j < self.fi.end.val → ∀ ins,
      input.m.code.val[j]? = some ins → ∀ a ∈ ins.args.val, Bounded 1024#u32 1024#u32 1024#u32 a →
        RegisterBelow after.lay a := by
  unfold FnLift.compute_layout at run
  obtain ⟨mx, mxRun, run⟩ := (bind_eq_ok _ _ _).mp run
  have three : 3 ≤ mx.val := by
    split at mxRun <;> (obtain rfl := (Result.ok_injective mxRun).symm) <;> scalar_tac
  obtain ⟨⟨mx1, my, mf⟩, loopRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨grown, bounded⟩ := compute_layout_loop_spec _ _ _ _ _ _ _ loopRun
  obtain ⟨cap, capRun, run⟩ := (bind_eq_ok _ _ _).mp run
  have capVal : cap.val = 1026 := by
    have := UScalar.add_equiv beamc_core.beam.MAX_REG 2#u32
    rw [capRun] at this
    simp [beamc_core.beam.MAX_REG] at this
    omega
  obtain ⟨nx, nxRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨ny, nyRun, run⟩ := (bind_eq_ok _ _ _).mp run
  have hx : nx = if mx1 > cap then cap else mx1 := by
    split at nxRun <;> (obtain rfl := (Result.ok_injective nxRun).symm) <;> simp_all
  have hy : ny = if my > cap then cap else my := by
    split at nyRun <;> (obtain rfl := (Result.ok_injective nyRun).symm) <;> simp_all
  have wide : 3 ≤ nx.val := by
    have := grown.1
    subst hx; split <;> scalar_tac
  split at run
  · rename_i over
    obtain rfl := (Result.ok_injective run).symm
    refine ⟨wide, fun j low high ins found a member valid => ?_⟩
    exact register_below_capped (bounded j low high ins found a member) valid capVal hx hy (by simp [over])
  · rename_i under
    obtain rfl := (Result.ok_injective run).symm
    refine ⟨wide, fun j low high ins found a member valid => ?_⟩
    exact register_below_capped (bounded j low high ins found a member) valid capVal hx hy (by simp [under])

/-! ### The layout survives to every placement -/

/-- The register names of any state are 32-bit, so every state keeps its own growth relation with
the widest floor. -/
private theorem keeps_refl (state : FnLift) : LiftEmissionGrowth.Keeps (2 ^ 32) state state := by
  refine ⟨rfl, le_refl _, .refl _, ⟨fun _ id _ => ?_, rfl⟩, rfl, rfl, LiftEmissionGrowth.frozen_refl state,
    List.prefix_rfl, List.prefix_rfl⟩
  have : id.val < 2 ^ 32 := by scalar_tac
  exact lt_max_of_lt_left this

private theorem entry_new_value_lay {state after : FnLift} {ty : ssa.ValType} {id : ssa.ValId}
    (run : FnLift.new_val state ty = ok (id, after)) : after.lay = state.lay := by
  simp only [FnLift.new_val, lift, bind_ok] at run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain rfl := (Prod.mk.inj (Result.ok_injective run)).2.symm
  rfl

private theorem entry_new_block_lay {state after : FnLift} {id : U32}
    (run : FnLift.new_block state = ok (id, after)) : after.lay = state.lay := by
  simp only [FnLift.new_block, lift, bind_ok] at run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain rfl := (Prod.mk.inj (Result.ok_injective run)).2.symm
  rfl

private theorem entry_parameter_loop_lay {state after : FnLift} {params args : alloc.vec.Vec ssa.ValId}
    {i : U32} (run : FnLift.lift_all_loop0 state params i = ok (LiftLiteral.entryParameters after args)) :
    after.lay = state.lay := by
  let body (cursor : FnLift × alloc.vec.Vec ssa.ValId × U32) :=
    FnLift.lift_all_loop0.body cursor.1 cursor.2.1 cursor.2.2
  refine LiftStartTables.loop_preserves_fields body (fun a => a.1.lay)
    (fun (_, _, _, _, _, _, _, _, lay, _, _, _, _, _, _, _, _, _, _, _, _, _, _) => lay)
    ?_ ?_ (initial := (state, params, i)) run
  · rintro ⟨before, parameters, j⟩ result step
    unfold body FnLift.lift_all_loop0.body at step
    split at step
    · obtain ⟨⟨_, _⟩, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
    · obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
      rfl
  · rintro ⟨before, parameters, j⟩ result step
    unfold body FnLift.lift_all_loop0.body at step
    split at step
    · obtain ⟨⟨_, _⟩, newValue, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain rfl := (ControlFlow.cont.inj (Result.ok_injective step)).symm
      exact entry_new_value_lay newValue
    · cases Result.ok_injective step

private theorem live_parameter_loop_lay {state after : FnLift} {total i : U32} {block : Usize}
    {slots outSlots : alloc.vec.Vec U32} {args outArgs : alloc.vec.Vec ssa.ValId}
    (run : FnLift.lift_all_loop1_loop0 state total block slots args i = ok (after, outSlots, outArgs)) :
    after.lay = state.lay := by
  let body (cursor : FnLift × alloc.vec.Vec U32 × alloc.vec.Vec ssa.ValId × U32) :=
    FnLift.lift_all_loop1_loop0.body total block cursor.1 cursor.2.1 cursor.2.2.1 cursor.2.2.2
  refine LiftStartTables.loop_preserves_fields body (fun a => a.1.lay) (fun a => a.1.lay)
    ?_ ?_ (initial := (state, slots, args, i)) run
  · rintro ⟨_, _, _, _⟩ result step
    unfold body FnLift.lift_all_loop1_loop0.body at step
    split at step
    · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨_, _, _⟩, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
    · obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
      rfl
  · rintro ⟨_, _, _, _⟩ result step
    unfold body FnLift.lift_all_loop1_loop0.body at step
    split at step
    · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨_, _, _⟩, assign, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain rfl := (ControlFlow.cont.inj (Result.ok_injective step)).symm
      split at assign
      · obtain ⟨_, _, assign⟩ := (bind_eq_ok _ _ _).mp assign
        obtain ⟨_, _, assign⟩ := (bind_eq_ok _ _ _).mp assign
        obtain ⟨_, _, assign⟩ := (bind_eq_ok _ _ _).mp assign
        obtain ⟨⟨_, _⟩, newValue, assign⟩ := (bind_eq_ok _ _ _).mp assign
        obtain ⟨_, _, assign⟩ := (bind_eq_ok _ _ _).mp assign
        obtain rfl := (Prod.mk.inj (Result.ok_injective assign)).1.symm
        exact entry_new_value_lay newValue
      · obtain rfl := (Prod.mk.inj (Result.ok_injective assign)).1.symm
        rfl
    · cases Result.ok_injective step

private theorem entry_schedule_lay {state after : FnLift} {nb b : Usize} {total : U32}
    (run : LiftLiteral.entrySchedule state nb total b = ok (LiftLiteral.entryScheduleFields after)) :
    after.lay = state.lay := by
  refine LiftStartTables.loop_preserves_fields (LiftLiteral.entryScheduleBody nb total)
    (fun (_, _, _, lay, _, _, _, _, _, _, _, _, _, _, _, _, _, _) => lay)
    (fun (_, _, _, lay, _, _, _, _, _, _, _, _, _, _, _, _, _) => lay)
    ?_ ?_ (initial := LiftLiteral.entryScheduleCursor state b) run
  · rintro ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ result step
    dsimp only [LiftLiteral.entryScheduleBody] at step
    unfold FnLift.lift_all_loop1.body at step
    split at step
    · obtain ⟨slot, _, step⟩ := (bind_eq_ok _ _ _).mp step
      by_cases reachable : core.option.Option.is_some slot = true
      · simp only [ite_eq_left reachable, lift, bind_ok] at step
        obtain ⟨⟨_, _⟩, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨_, _⟩, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨_, _, _⟩, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨_, _⟩, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
      · simp only [ite_eq_right reachable] at step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
    · obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
      rfl
  · rintro ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ result step
    dsimp only [LiftLiteral.entryScheduleBody] at step
    unfold FnLift.lift_all_loop1.body at step
    split at step
    · obtain ⟨slot, _, step⟩ := (bind_eq_ok _ _ _).mp step
      by_cases reachable : core.option.Option.is_some slot = true
      · simp only [ite_eq_left reachable, lift, bind_ok] at step
        obtain ⟨⟨_, _⟩, newBlock, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨_, _⟩, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨_, _, _⟩, params, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨_, _⟩, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain rfl := (ControlFlow.cont.inj (Result.ok_injective step)).symm
        exact (live_parameter_loop_lay params).trans (entry_new_block_lay newBlock)
      · simp only [ite_eq_right reachable] at step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain rfl := (ControlFlow.cont.inj (Result.ok_injective step)).symm
        rfl
    · cases Result.ok_injective step

/-- `lift_all` keeps the register layout. -/
theorem lift_all_lay {state emitted : FnLift} {input : LiftInput}
    (run : FnLift.lift_all state input = ok (.Ok (), emitted)) : emitted.lay = state.lay := by
  obtain ⟨start, entry, initialized, params, args, before, scheduled, total, allocated, arguments, installed,
    planned, jump, _, walk⟩ := LiftLiteral.lift_all_start_run run
  have initial : initialized.lay = state.lay := by
    unfold LiftLiteral.allocateEntryBlock at allocated
    obtain ⟨_, _, allocated⟩ := (bind_eq_ok _ _ _).mp allocated
    obtain ⟨_, _, allocated⟩ := (bind_eq_ok _ _ _).mp allocated
    exact (entry_new_block_lay allocated).trans rfl
  have install : before.lay = params.lay := by
    unfold LiftLiteral.installEntryParams at installed
    obtain ⟨_, _, installed⟩ := (bind_eq_ok _ _ _).mp installed
    obtain ⟨⟨_, _⟩, _, installed⟩ := (bind_eq_ok _ _ _).mp installed
    obtain ⟨_, _, installed⟩ := (bind_eq_ok _ _ _).mp installed
    obtain rfl := (Result.ok_injective installed).symm
    rfl
  have started : start.lay = scheduled.lay := by
    obtain ⟨_, _, _, _, _, _, _, _, _, finished⟩ := jump
    simp only [FnLift.terminate, lift, bind_ok] at finished
    obtain ⟨⟨_, _⟩, _, finished⟩ := (bind_eq_ok _ _ _).mp finished
    obtain rfl := (Result.ok_injective finished).symm
    rfl
  exact (LiftEmissionEffects.function_emission_frame walk).lay.trans (started.trans
    ((entry_schedule_lay planned).trans (install.trans ((entry_parameter_loop_lay arguments).trans initial))))

/-- The analysis passes of `lift_function`: the analysed layout is `compute_layout`'s over the
function's own range, which holds the block bounds `split_blocks` records. -/
theorem prepared_layout {input : LiftInput} {info : ssa.program.FuncInfo} {ready : FnLift}
    (prepared : LiftFunction.Prepared input info ready) :
    3 ≤ ready.lay.nx.val ∧
      (∀ j, info.start.val ≤ j → j < info.end.val → ∀ ins, input.m.code.val[j]? = some ins →
        ∀ a ∈ ins.args.val, Bounded 1024#u32 1024#u32 1024#u32 a → RegisterBelow ready.lay a) ∧
      (∀ (k : Nat) (p : Usize), ready.bstart.val[k]? = some p → info.start.val ≤ p.val) ∧
      (∀ (k : Nat) (p : Usize), ready.bend.val[k]? = some p → p.val ≤ info.end.val) := by
  obtain ⟨labels, split, layout, effects, pruned, handlers, labelRun, splitRun, layoutRun, effectsRun, prunedRun,
    handlerRun, liveRun⟩ := prepared
  obtain ⟨labels', split', labelRun', splitRun', _, _, starts, ends, _, _⟩ :=
    LiftF0Split.prepared_frame ⟨labels, split, layout, effects, pruned, handlers, labelRun, splitRun, layoutRun,
      effectsRun, prunedRun, handlerRun, liveRun⟩
  have sameLabels : labels' = labels := Result.ok_injective (labelRun'.symm.trans labelRun)
  rw [sameLabels] at splitRun'
  have sameSplit : split' = split := (Prod.mk.inj (Result.ok_injective (splitRun'.symm.trans splitRun))).2
  rw [sameSplit] at starts ends
  have splitFi : split.fi = info := by
    unfold FnLift.split_blocks at splitRun
    obtain ⟨⟨_, _, _, _⟩, _, splitRun⟩ := (bind_eq_ok _ _ _).mp splitRun
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective splitRun)
    rfl
  have effectsLay := (LiftEmissionGrowth.Worker.compute_effects layout input (keeps_refl layout) _ effectsRun).1.1
  have prunedLay := (LiftEmissionGrowth.Worker.prune_guard_failures effects input (keeps_refl effects) _ prunedRun).1.1
  have handlerLay := (LiftEmissionGrowth.Worker.handler_analysis pruned input (keeps_refl pruned) _ handlerRun).1.1
  have liveLay := (LiftEmissionGrowth.Worker.liveness handlers (keeps_refl handlers) _ liveRun).1.1
  have lay : ready.lay = layout.lay := liveLay.trans (handlerLay.trans (prunedLay.trans effectsLay))
  obtain ⟨wide, covered⟩ := compute_layout_spec split input layout layoutRun
  rw [splitFi] at covered
  obtain ⟨low, high⟩ := split_ranges splitRun
  refine ⟨lay ▸ wide, fun j l h ins found a member valid => lay ▸ covered j l h ins found a member valid,
    fun k p found => low k p (starts ▸ found), fun k p found => high k p (ends ▸ found)⟩
where
  /-- `split_blocks` records block starts and ends inside the function's range. -/
  split_ranges {input : LiftInput} {info : ssa.program.FuncInfo} {labels : alloc.vec.Vec U32} {split : FnLift}
      (run : FnLift.split_blocks (LiftFunction.initialState input info labels) input = ok (.Ok (), split)) :
      (∀ (k : Nat) (p : Usize), split.bstart.val[k]? = some p → info.start.val ≤ p.val) ∧
        (∀ (k : Nat) (p : Usize), split.bend.val[k]? = some p → p.val ≤ info.end.val) := by
    unfold FnLift.split_blocks at run
    obtain ⟨⟨status, starts, ends, marks⟩, loopRun, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨statusOk, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    subst statusOk
    unfold FnLift.split_blocks_loop at loopRun
    let Inv (s : alloc.vec.Vec Usize × alloc.vec.Vec Usize × alloc.vec.Vec U32 × Usize) : Prop :=
      info.start.val ≤ s.2.2.2.val ∧ (∀ (k : Nat) (p : Usize), s.1.val[k]? = some p → info.start.val ≤ p.val) ∧
        (∀ (k : Nat) (p : Usize), s.2.1.val[k]? = some p → p.val ≤ info.end.val)
    let Goal (o : core.result.Result Unit beamc_core.CompileError × alloc.vec.Vec Usize × alloc.vec.Vec Usize ×
        alloc.vec.Vec U32) : Prop :=
      (∀ (k : Nat) (p : Usize), o.2.1.val[k]? = some p → info.start.val ≤ p.val) ∧
        (∀ (k : Nat) (p : Usize), o.2.2.1.val[k]? = some p → p.val ≤ info.end.val)
    refine BeamcProofs.Opt.Escape.loop_success _ Inv Goal ?_ ?_ _ _ ?_ loopRun
    · rintro ⟨cur, ends', labels', i⟩ next ⟨low, startsLow, endsHigh⟩ step
      dsimp only at low startsLow endsHigh
      simp only [FnLift.split_blocks_loop.body] at step
      split at step
      · rename_i inside
        have insideVal : i.val < info.end.val := by
          simp only [LiftFunction.initialState] at inside
          scalar_tac
        obtain ⟨bi, biAt, step⟩ := (bind_eq_ok _ _ _).mp step
        split at step
        · obtain ⟨ba, baAt, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain ⟨v, vRun, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain ⟨lab, labRun, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain ⟨⟨_, back⟩, backRun, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain ⟨number, numberRun, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain ⟨empty?, emptyRun, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain ⟨⟨ends'', labels''⟩, pairRun, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain ⟨starts', pushStart, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain ⟨ends''', pushEnd, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain ⟨i', advance, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain rfl := (ControlFlow.cont.inj (Result.ok_injective step)).symm
          have nextIndex := add1_ok _ _ advance
          have startsEq := BeamcProofs.Ssa.push_ok _ _ _ pushStart
          have endsEq := BeamcProofs.Ssa.push_ok _ _ _ pushEnd
          have endsInside : ∀ (k : Nat) (p : Usize), ends''.val[k]? = some p → p.val ≤ info.end.val := by
            split at pairRun
            · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective pairRun)
              exact endsHigh
            · obtain ⟨last, lastRun, pairRun⟩ := (bind_eq_ok _ _ _).mp pairRun
              obtain ⟨⟨_, back1⟩, back1Run, pairRun⟩ := (bind_eq_ok _ _ _).mp pairRun
              obtain ⟨_, _, rfl⟩ := BeamcProofs.Opt.Escape.vidx_mut_ok _ _ _ _ back1Run
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective pairRun)
              intro k p found
              rw [alloc.vec.Vec.set_val_eq, List.getElem?_set] at found
              split at found
              · obtain rfl := Option.some.inj found
                omega
              · exact endsHigh k p found
          refine ⟨by dsimp only; omega, fun k p found => ?_, fun k p found => ?_⟩
          · change starts'.val[k]? = some p at found
            rw [startsEq, List.getElem?_append] at found
            split at found
            · exact startsLow k p found
            · rw [List.getElem?_singleton] at found
              split at found
              · obtain rfl := Option.some.inj found; exact low
              · cases found
          · change ends'''.val[k]? = some p at found
            rw [endsEq, List.getElem?_append] at found
            split at found
            · exact endsInside k p found
            · rw [List.getElem?_singleton] at found
              split at found
              · obtain rfl := Option.some.inj found; exact le_refl _
              · cases found
        · obtain ⟨empty?, emptyRun, step⟩ := (bind_eq_ok _ _ _).mp step
          split at step
          · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
            cases Result.ok_injective step
          · obtain ⟨i', advance, step⟩ := (bind_eq_ok _ _ _).mp step
            obtain rfl := (ControlFlow.cont.inj (Result.ok_injective step)).symm
            have nextIndex := add1_ok _ _ advance
            exact ⟨by dsimp only; omega, startsLow, endsHigh⟩
      · cases Result.ok_injective step
    · rintro ⟨cur, ends', labels', i⟩ out ⟨low, startsLow, endsHigh⟩ step
      dsimp only at low startsLow endsHigh
      simp only [FnLift.split_blocks_loop.body] at step
      split at step
      · obtain ⟨bi, _, step⟩ := (bind_eq_ok _ _ _).mp step
        split at step
        · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
          cases Result.ok_injective step
        · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
          split at step
          · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
            obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
            exact ⟨startsLow, endsHigh⟩
          · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
            cases Result.ok_injective step
      · obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
        exact ⟨startsLow, endsHigh⟩
    · refine ⟨le_refl _, fun k p found => ?_, fun k p found => ?_⟩ <;> simp [LiftFunction.initialState] at found

/-- A block's dispatcher walk only moves the bytecode cursor forward. -/
theorem emission_index_mono {input : LiftInput} {block : Usize} {start finish : FnLift × Usize}
    (steps : LiftCfgSim.EmissionSteps input block start finish) : start.2.val ≤ finish.2.val := by
  induction steps with
  | refl => exact le_refl _
  | next _ _ _ width ih => omega

/-- At a placement strictly inside its block, the bytecode index is in the function's code range,
and the placement's layout is the one `compute_layout` computed over that range. -/
theorem placement_layout {core : ssa.SsaProgram} [LiftMixed.ProgOf core] {s t : Frame}
    (site : LiftMixed.FramePlacement core s t) :
    3 ≤ site.state.lay.nx.val ∧
      ∀ stop, site.state.bend.val[site.block.val]? = some stop → site.bytecode < stop →
        ∀ ins, site.lifted.input.m.code.val[site.bytecode.val]? = some ins → ∀ a ∈ ins.args.val,
          Bounded 1024#u32 1024#u32 1024#u32 a → RegisterBelow site.state.lay a := by
  obtain ⟨info, prepared⟩ := site.lifted.prepared
  obtain ⟨wide, covered, startsLow, endsHigh⟩ := prepared_layout prepared
  have scheduleLay : site.lifted.emitted.lay = site.lifted.start.lay :=
    (LiftEmissionEffects.function_emission_frame site.lifted.schedule).lay
  have emittedLay : site.lifted.emitted.lay = site.lifted.ready.lay := lift_all_lay site.lifted.liftAll
  have stateLay : site.state.lay = site.lifted.ready.lay :=
    (LiftMixed.LinkedLift.emitsIn_frame site.lifted site.emission).2.2.trans (scheduleLay.symm.trans emittedLay)
  obtain ⟨_, blockIn, _, start, _, path, _, _, _, started, before, _, _⟩ := site.emission
  have bounds : LiftBoundsFields.effectTable site.state = LiftBoundsFields.effectTable site.lifted.start :=
    (LiftBoundsFields.emission_bounds before).trans
      ((LiftBoundsFields.block_start_bounds started).trans (LiftBoundsFields.function_bounds path))
  have startTables := site.lifted.startTables
  simp only [LiftMixed.analysisTables, Prod.mk.injEq] at startTables
  have pathBounds := LiftBoundsFields.function_bounds path
  simp only [LiftBoundsFields.effectTable, Prod.mk.injEq] at pathBounds bounds
  have blockInStarts : blockIn.bstart = site.lifted.ready.bstart := pathBounds.1.trans startTables.2.2.1
  have stateEnds : site.state.bend = site.lifted.ready.bend := bounds.2.1.trans startTables.2.2.2.1
  obtain ⟨_, label, _, _, _, labelAt, startIndex, _, _⟩ := LiftMixed.block_start_shape started
  have walked := emission_index_mono before
  rw [blockInStarts] at labelAt
  have low := startsLow _ _ labelAt
  refine ⟨stateLay ▸ wide, fun stop stopAt within ins found a member valid => ?_⟩
  rw [stateEnds] at stopAt
  have high := endsHigh _ _ stopAt
  have withinVal : site.bytecode.val < stop.val := within
  rw [stateLay]
  exact covered site.bytecode.val (by dsimp only at walked; omega) (by omega) ins found a member valid

/-! ### Decoded operands -/

/-- The items of every operand list that `check_args_ranges` accepted are in range. -/
theorem check_args_ranges_list_items {m : beamc_core.beam.BeamModule} {defined : Slice Bool}
    {args : Slice beamc_core.beam.BeamArg} {depth : U32} {r : Unit}
    (h : beamc_core.beam.validate.check_args_ranges m defined args depth = ok (.Ok r)) :
    ∀ items, beamc_core.beam.BeamArg.List items ∈ args.val → ∀ a ∈ items.val,
      BeamcProofs.Frontend.ArgInRange m defined a := by
  unfold beamc_core.beam.validate.check_args_ranges at h
  obtain ⟨err, run, h⟩ := (BeamcProofs.Frontend.bind_tc_ok_iff _ _ _).mp h
  cases err with
  | some ce => simp at h
  | none =>
    intro items member
    obtain ⟨j, hj, found⟩ := List.getElem_of_mem member
    have accepted := BeamcProofs.Frontend.check_args_ranges_loop_none _ none 0#usize rfl run j hj (by simp)
    rw [found] at accepted
    exact BeamcProofs.Frontend.check_arg_ranges_list_items accepted

/-- Every register operand of a module of a real lifter output is below `MAX_REG = 1024`. -/
theorem real_module_registers {core : ssa.SsaProgram} (real : RealLift core)
    {m : beamc_core.beam.BeamModule} (member : m ∈ real.beam.modules.val) :
    ∀ ins ∈ m.code.val, ∀ a ∈ ins.args.val, Bounded 1024#u32 1024#u32 1024#u32 a := by
  obtain ⟨bytes, decoded, decodes, rfl⟩ := real.decoded m member
  obtain ⟨dv, _, checked⟩ := BeamcProofs.Frontend.decode_module_operands decodes
  intro ins insMember a argMember
  obtain ⟨⟨_, ranges⟩, _⟩ := BeamcProofs.Frontend.check_instr_operands_parts (checked ins insMember)
  have inRange := BeamcProofs.Frontend.check_args_ranges_all ranges a (by simpa using argMember)
  cases a with
  | XReg r => simpa [Bounded, BeamcProofs.Frontend.ArgInRange] using inRange
  | YReg r => simpa [Bounded, BeamcProofs.Frontend.ArgInRange] using inRange
  | FReg r => simpa [Bounded, BeamcProofs.Frontend.ArgInRange] using inRange
  | TypedReg r isY t =>
    cases isY <;> simpa [Bounded, BeamcProofs.Frontend.ArgInRange] using inRange
  | List items =>
    intro b itemMember
    have itemRange := check_args_ranges_list_items ranges items
      (by simpa using argMember) b itemMember
    cases b with
    | XReg r => simpa [ItemBounded, BeamcProofs.Frontend.ArgInRange] using itemRange
    | YReg r => simpa [ItemBounded, BeamcProofs.Frontend.ArgInRange] using itemRange
    | FReg r => simpa [ItemBounded, BeamcProofs.Frontend.ArgInRange] using itemRange
    | TypedReg r isY t =>
      cases isY <;> simpa [ItemBounded, BeamcProofs.Frontend.ArgInRange] using itemRange
    | _ => trivial
  | _ => trivial

/-- The lifted module of a placement in the `Setting` of a real lifter output is one of its
modules (`LIFT-PLACEMENT-ORIGIN`). -/
theorem placement_module {World : Type} {runtime : Runtime World} {core : ssa.SsaProgram}
    [LiftMixed.ProgOf core] {real : RealLift core} {lifted : LiftSsaExt.Program}
    {folded : LiftGuard.SourceProgram} (setting : Setting runtime core real lifted folded) {s t : Frame}
    (site : LiftMixed.FramePlacement core s t) : site.lifted.input.m ∈ real.beam.modules.val := by
  obtain ⟨_, info, _, _, moduleAt, _⟩ := site.lifted.origin real.source setting.prog
  exact List.mem_of_getElem? moduleAt

end SharedRegisters

/-- **G3b `UniqueIds`, proved.** -/
theorem uniqueIds : UniqueIds := fun _ _ real => LiftFunctionCount.lift_program_ids_nodup real.lifts

open SharedRegisters in
/-- **G3b `RegistersBelow`, proved.** -/
theorem registersBelow : RegistersBelow := by
  intro World runtime core _ real lifted folded s t ins setting site stop stopAt within found arg member
  exact (placement_layout site).2 stop stopAt within ins found arg member
    (real_module_registers real (placement_module setting site) ins (List.mem_of_getElem? found) arg member)

open SharedRegisters in
/-- **G3b `LayoutWide`, proved.** -/
theorem layoutWide : LayoutWide := by
  intro World runtime core _ real lifted folded s t _ site
  exact (placement_layout site).1

end LiftHopGeneric

end BeamcProofs.Top
