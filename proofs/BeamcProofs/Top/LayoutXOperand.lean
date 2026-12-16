/-
**The X area covers every X operand (any Y area).** `compute_layout` raises the X count past every
X operand of the function's instructions and past every implicit X count, whatever the instructions
do to the Y area (`allocate*` included). So at a frame placement an X operand `x[r]` of the placed
function (with `r` under the cap `MAX_REG + 2`) is inside the X bank: `r < nx`. With no F operand
the F area is empty. Neither needs `ny = 0` (`LiftHopF0Layout.compute_layout_simple` does).
-/
import BeamcProofs.Top.LiftHopF0Layout

namespace BeamcProofs.Top.LayoutXOperand

open Aeneas Aeneas.Std Result
open BeamcProofs.Sim BeamcProofs.Sim.BeamToSsa
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok)

/-- A scalar operand: no list (so `max_reg_in` does not recurse) and no F register. -/
def LayoutLeaf : beamc_core.beam.BeamArg → Prop
  | .List _ | .FReg _ => False
  | _ => True

/-- An operand `compute_layout` reads without touching the F area: a scalar one, or a list of
them (`make_fun3`'s free variables). -/
def LayoutArg : beamc_core.beam.BeamArg → Prop
  | .List l => ∀ a ∈ l.val, LayoutLeaf a
  | a => LayoutLeaf a

/-- The X registers an operand names: itself, or an item of a list operand. -/
def XNamed (x : U32) : beamc_core.beam.BeamArg → Prop
  | .XReg r => r = x
  | .List l => .XReg x ∈ l.val
  | _ => False

private theorem index_some {α : Type} {v : alloc.vec.Vec α} {i : Usize} {x : α}
    (run : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok x) :
    v.val[i.val]? = some x := by
  obtain ⟨inside, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ run
  exact List.getElem?_eq_getElem inside

private theorem succ_val {r i : U32} (run : r + 1#u32 = ok i) : i.val = r.val + 1 := by
  have e := UScalar.add_equiv r 1#u32
  rw [run] at e
  simp at e
  omega

/-- `max_reg_in` on a scalar operand: the X count only grows, past `r` for `x[r]`; F is kept. -/
theorem max_reg_in_leaf {a : beamc_core.beam.BeamArg} {mx my mf : U32} {r : U32 × U32 × U32}
    (leaf : LayoutLeaf a) (run : BeamcCore.Lift.ssa.lift.max_reg_in a mx my mf = ok r) :
    mx.val ≤ r.1.val ∧ r.2.2 = mf ∧ ∀ x, a = .XReg x → x.val < r.1.val := by
  cases a <;> simp only [LayoutLeaf] at leaf <;> rw [BeamcCore.Lift.ssa.lift.max_reg_in] at run
  case XReg reg =>
    obtain ⟨i, hi, run⟩ := (bind_eq_ok _ _ _).mp run
    have iv := succ_val hi
    by_cases up : i > mx
    · simp only [up, ↓reduceIte] at run
      obtain rfl := (Result.ok_injective run).symm
      have : mx.val < i.val := up
      refine ⟨by simp only; omega, rfl, fun x e => ?_⟩
      cases e; simp only; omega
    · simp only [up, ↓reduceIte] at run
      obtain rfl := (Result.ok_injective run).symm
      have : ¬ mx.val < i.val := up
      refine ⟨le_refl _, rfl, fun x e => ?_⟩
      cases e; simp only; omega
  case YReg reg =>
    obtain ⟨i, -, run⟩ := (bind_eq_ok _ _ _).mp run
    split at run <;> obtain rfl := (Result.ok_injective run).symm <;>
      exact ⟨le_refl _, rfl, fun x e => by cases e⟩
  case TypedReg reg isY ty =>
    split at run
    · obtain ⟨i, -, run⟩ := (bind_eq_ok _ _ _).mp run
      split at run <;> obtain rfl := (Result.ok_injective run).symm <;>
        exact ⟨le_refl _, rfl, fun x e => by cases e⟩
    · obtain ⟨i, hi, run⟩ := (bind_eq_ok _ _ _).mp run
      have iv := succ_val hi
      by_cases up : i > mx
      · simp only [up, ↓reduceIte] at run
        obtain rfl := (Result.ok_injective run).symm
        have : mx.val < i.val := up
        exact ⟨by simp only; omega, rfl, fun x e => by cases e⟩
      · simp only [up, ↓reduceIte] at run
        obtain rfl := (Result.ok_injective run).symm
        exact ⟨le_refl _, rfl, fun x e => by cases e⟩
  all_goals (obtain rfl := (Result.ok_injective run).symm; exact ⟨le_refl _, rfl, fun x e => by cases e⟩)

/-- The list loop of `max_reg_in` over scalar operands: the X count grows past every `x[r]` item
from `i` on; F is kept. -/
theorem max_reg_in_loop_leaf {items : alloc.vec.Vec beamc_core.beam.BeamArg}
    (leaf : ∀ a ∈ items.val, LayoutLeaf a) :
    ∀ (n : Nat) {mx my mf : U32} {i : Usize} {r : U32 × U32 × U32}, items.val.length - i.val = n →
      BeamcCore.Lift.ssa.lift.max_reg_in_loop items mx my mf i = ok r →
      mx.val ≤ r.1.val ∧ r.2.2 = mf ∧
        ∀ x (j : Nat), i.val ≤ j → items.val[j]? = some (.XReg x) → x.val < r.1.val := by
  intro n
  induction n with
  | zero =>
    intro mx my mf i r hn run
    rw [BeamcCore.Lift.ssa.lift.max_reg_in_loop] at run
    split at run
    · rename_i h
      exfalso
      have : i.val < items.val.length := by simpa using h
      omega
    · obtain rfl := (Result.ok_injective run).symm
      refine ⟨le_refl _, rfl, fun x j lo at' => ?_⟩
      have : j < items.val.length := (List.getElem?_eq_some_iff.mp at').1
      omega
  | succ n ih =>
    intro mx my mf i r hn run
    rw [BeamcCore.Lift.ssa.lift.max_reg_in_loop] at run
    split at run
    · obtain ⟨ba, hba, run1⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨⟨mx1, my1, mf1⟩, hm, run2⟩ := (bind_eq_ok _ _ _).mp run1
      obtain ⟨i2, hi2, run3⟩ := (bind_eq_ok _ _ _).mp run2
      have i2v := BeamcProofs.Ssa.add1_ok _ _ hi2
      have atI := index_some hba
      obtain ⟨h1, e1, here⟩ := max_reg_in_leaf (leaf ba (List.mem_of_getElem? atI)) hm
      simp only at h1 e1 here
      subst e1
      obtain ⟨h2, e2, later⟩ := ih (by rw [i2v]; omega) run3
      refine ⟨le_trans h1 h2, e2, fun x j lo at' => ?_⟩
      by_cases eq : j = i.val
      · subst eq
        rw [atI] at at'
        exact lt_of_lt_of_le (here x (Option.some.inj at')) h2
      · exact later x j (by rw [i2v]; omega) at'
    · obtain rfl := (Result.ok_injective run).symm
      refine ⟨le_refl _, rfl, fun x j lo at' => ?_⟩
      rename_i h
      have : ¬ i.val < items.val.length := by simpa using h
      have : j < items.val.length := (List.getElem?_eq_some_iff.mp at').1
      omega

/-- `max_reg_in` on an operand without F registers: the X count grows past every X register it
names; F is kept. -/
theorem max_reg_in_arg {a : beamc_core.beam.BeamArg} {mx my mf : U32} {r : U32 × U32 × U32}
    (arg : LayoutArg a) (run : BeamcCore.Lift.ssa.lift.max_reg_in a mx my mf = ok r) :
    mx.val ≤ r.1.val ∧ r.2.2 = mf ∧ ∀ x, XNamed x a → x.val < r.1.val := by
  cases a with
  | List l =>
    rw [BeamcCore.Lift.ssa.lift.max_reg_in] at run
    obtain ⟨h1, e1, named⟩ := max_reg_in_loop_leaf arg _ rfl run
    refine ⟨h1, e1, fun x mem => ?_⟩
    obtain ⟨j, at'⟩ := List.mem_iff_getElem?.mp mem
    exact named x j (by simp) at'
  | _ =>
    obtain ⟨h1, e1, named⟩ := max_reg_in_leaf (by revert arg; simp [LayoutArg, LayoutLeaf]) run
    exact ⟨h1, e1, fun x n => named x (by simp only [XNamed] at n <;> rw [n])⟩

theorem instruction_layout_loop_arg {ins : beamc_core.beam.BeamInstr} {mx my mf : U32}
    {out : U16 × alloc.vec.Vec beamc_core.beam.BeamArg × U32 × U32 × U32}
    (args : ∀ a ∈ ins.args.val, LayoutArg a)
    (run : FnLift.instruction_layout_loop ins mx my mf 0#usize = ok out) :
    out.1 = ins.opcode ∧ out.2.1 = ins.args ∧ mx.val ≤ out.2.2.1.val ∧ out.2.2.2.2 = mf ∧
      ∀ a ∈ ins.args.val, ∀ x, XNamed x a → x.val < out.2.2.1.val := by
  unfold FnLift.instruction_layout_loop at run
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun (s : U32 × U32 × U32 × Usize) => mx.val ≤ s.1.val ∧ s.2.2.1 = mf ∧
      ∀ (j : Nat) a x, j < s.2.2.2.val → ins.args.val[j]? = some a → XNamed x a → x.val < s.1.val)
    (fun o => o.1 = ins.opcode ∧ o.2.1 = ins.args ∧ mx.val ≤ o.2.2.1.val ∧ o.2.2.2.2 = mf ∧
      ∀ a ∈ ins.args.val, ∀ x, XNamed x a → x.val < o.2.2.1.val)
    ?_ ?_ (mx, my, mf, 0#usize) out ⟨le_refl _, rfl, fun j _ _ lt => by simp at lt⟩ run
  · rintro ⟨mx1, my1, mf1, k1⟩ next ⟨hmx, rfl, seen⟩ step
    simp only [FnLift.instruction_layout_loop.body] at step
    split at step
    · obtain ⟨a, ha, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨r1, r2, r3⟩, hr, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨k2, hk2, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain rfl := (ControlFlow.cont.inj (Result.ok_injective step)).symm
      have k2v := BeamcProofs.Ssa.add1_ok _ _ hk2
      have atK := index_some ha
      obtain ⟨m1, rfl, named⟩ := max_reg_in_arg (args a (List.mem_of_getElem? atK)) hr
      refine ⟨le_trans hmx m1, rfl, fun j b x lt at' n => ?_⟩
      simp only at lt ⊢
      by_cases eq : j = k1.val
      · subst eq
        rw [atK] at at'
        obtain rfl := Option.some.inj at'
        exact named x n
      · exact lt_of_lt_of_le (seen j b x (by show j < k1.val; omega) at' n) m1
    · cases Result.ok_injective step
  · rintro ⟨mx1, my1, mf1, k1⟩ result ⟨hmx, rfl, seen⟩ step
    simp only [FnLift.instruction_layout_loop.body] at step
    split at step
    · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
    · rename_i h
      have past : ¬ k1.val < ins.args.val.length := by simpa using h
      obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
      refine ⟨rfl, rfl, hmx, rfl, fun a mem x n => ?_⟩
      obtain ⟨j, at'⟩ := List.mem_iff_getElem?.mp mem
      have : j < ins.args.val.length := (List.getElem?_eq_some_iff.mp at').1
      exact seen j a x (by simp only; omega) at' n

/-- An allocation branch of `instruction_layout` returns the raised X count and the F count unchanged. -/
macro "alloc_keeps" run:ident : tactic =>
  `(tactic| (obtain ⟨_, _, $run:ident⟩ := (bind_eq_ok _ _ _).mp $run:ident
             obtain ⟨_, _, $run:ident⟩ := (bind_eq_ok _ _ _).mp $run:ident
             obtain ⟨_, _, $run:ident⟩ := (bind_eq_ok _ _ _).mp $run:ident
             split at $run:ident <;>
               (have e := (Result.ok_injective $run:ident).symm; subst e; exact ⟨rfl, rfl⟩)))

/-- `instruction_layout` on an instruction without F operands (allocating or not): the X count
grows past every X operand and the implicit X count; F is kept. -/
theorem instruction_layout_arg {ins : beamc_core.beam.BeamInstr} {mx my mf : U32}
    {out : U32 × U32 × U32}
    (args : ∀ a ∈ ins.args.val, LayoutArg a)
    (run : FnLift.instruction_layout ins mx my mf = ok out) :
    mx.val ≤ out.1.val ∧ out.2.2 = mf ∧
      (∀ a ∈ ins.args.val, ∀ x, XNamed x a → x.val < out.1.val) ∧
      ∀ ix, BeamcCore.Lift.ssa.lift.implicit_x ins = ok ix → ix.val ≤ out.1.val := by
  unfold FnLift.instruction_layout at run
  obtain ⟨loopOut, hloop, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨i, v, mx1, my1, mf1⟩ := loopOut
  obtain ⟨hi, hv, hmx, hmf, named⟩ := instruction_layout_loop_arg args hloop
  simp only at hi hv run named hmx hmf
  subst hi hv
  have eta : ({ opcode := ins.opcode, args := ins.args } : beamc_core.beam.BeamInstr) = ins := rfl
  rw [eta] at run
  obtain ⟨ix, hix, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨mx2, hmx2, run⟩ := (bind_eq_ok _ _ _).mp run
  have bounds : mx1.val ≤ mx2.val ∧ ix.val ≤ mx2.val := by
    split at hmx2
    · obtain rfl := (Result.ok_injective hmx2).symm
      exact ⟨by scalar_tac, le_refl _⟩
    · obtain rfl := (Result.ok_injective hmx2).symm
      exact ⟨le_refl _, by scalar_tac⟩
  have shape : out.1 = mx2 ∧ out.2.2 = mf1 := by
    split at run
    · alloc_keeps run
    · split at run
      · alloc_keeps run
      · split at run
        · alloc_keeps run
        · split at run
          · alloc_keeps run
          · obtain rfl := (Result.ok_injective run).symm
            exact ⟨rfl, rfl⟩
  obtain ⟨e1, e2⟩ := shape
  rw [e1]
  refine ⟨le_trans hmx bounds.1, e2.trans hmf, fun a mem x n => lt_of_lt_of_le (named a mem x n) bounds.1,
    fun ix' run' => ?_⟩
  obtain rfl := Result.ok_injective (hix.symm.trans run')
  exact bounds.2

/-- `compute_layout`'s loop over a code range without F operands: the X count grows past every X
operand and every implicit X count in the range; F is kept. -/
theorem compute_layout_loop_arg {stop start : Usize} {bm : beamc_core.beam.BeamModule}
    {mx my mf : U32} {out : U32 × U32 × U32}
    (args : ∀ (j : Nat) ins, start.val ≤ j → j < stop.val → bm.code.val[j]? = some ins →
      ∀ a ∈ ins.args.val, LayoutArg a)
    (run : FnLift.compute_layout_loop stop bm mx my mf start = ok out) :
    out.2.2 = mf ∧
      (∀ (j : Nat) ins, start.val ≤ j → j < stop.val → bm.code.val[j]? = some ins →
        ∀ a ∈ ins.args.val, ∀ x, XNamed x a → x.val < out.1.val) ∧
      ∀ (j : Nat) ins ix, start.val ≤ j → j < stop.val → bm.code.val[j]? = some ins →
        BeamcCore.Lift.ssa.lift.implicit_x ins = ok ix → ix.val ≤ out.1.val := by
  unfold FnLift.compute_layout_loop at run
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun (c : U32 × U32 × U32 × Usize) => c.2.2.1 = mf ∧ start.val ≤ c.2.2.2.val ∧
      (∀ (j : Nat) ins, start.val ≤ j → j < c.2.2.2.val → bm.code.val[j]? = some ins →
        ∀ a ∈ ins.args.val, ∀ x, XNamed x a → x.val < c.1.val) ∧
      ∀ (j : Nat) ins ix, start.val ≤ j → j < c.2.2.2.val → bm.code.val[j]? = some ins →
        BeamcCore.Lift.ssa.lift.implicit_x ins = ok ix → ix.val ≤ c.1.val)
    (fun o => o.2.2 = mf ∧
      (∀ (j : Nat) ins, start.val ≤ j → j < stop.val → bm.code.val[j]? = some ins →
        ∀ a ∈ ins.args.val, ∀ x, XNamed x a → x.val < o.1.val) ∧
      ∀ (j : Nat) ins ix, start.val ≤ j → j < stop.val → bm.code.val[j]? = some ins →
        BeamcCore.Lift.ssa.lift.implicit_x ins = ok ix → ix.val ≤ o.1.val)
    ?_ ?_ (mx, my, mf, start) out
    ⟨rfl, le_refl _, fun j _ lo hi => by simp only at hi; omega,
      fun j _ _ lo hi => by simp only at hi; omega⟩ run
  · rintro ⟨mx1, my1, mf1, k⟩ next ⟨rfl, lo, seenX, seenI⟩ step
    simp only [FnLift.compute_layout_loop.body] at step
    by_cases inside : k < stop
    · simp only [inside, ↓reduceIte] at step
      have klt : k.val < stop.val := inside
      obtain ⟨bi, hbi, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨a, b, c⟩, hlay, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨k2, hk2, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain rfl := (ControlFlow.cont.inj (Result.ok_injective step)).symm
      have atK := index_some hbi
      have lo' : start.val ≤ k.val := lo
      obtain ⟨m1, rfl, namedK, implicitK⟩ := instruction_layout_arg (args k.val bi lo' klt atK) hlay
      have k2v := BeamcProofs.Ssa.add1_ok _ _ hk2
      refine ⟨rfl, by show start.val ≤ k2.val; omega, fun j ins lj hj atJ => ?_,
        fun j ins ix lj hj atJ ixRun => ?_⟩
      · have hj' : j < k2.val := hj
        by_cases here : j = k.val
        · subst here
          rw [atK] at atJ
          obtain rfl := Option.some.inj atJ
          exact namedK
        · exact fun a mem x n =>
            lt_of_lt_of_le (seenX j ins lj (by show j < k.val; omega) atJ a mem x n) m1
      · have hj' : j < k2.val := hj
        by_cases here : j = k.val
        · subst here
          rw [atK] at atJ
          obtain rfl := Option.some.inj atJ
          exact implicitK ix ixRun
        · exact le_trans (seenI j ins ix lj (by show j < k.val; omega) atJ ixRun) m1
    · simp only [inside, ↓reduceIte] at step
      cases Result.ok_injective step
  · rintro ⟨mx1, my1, mf1, k⟩ result ⟨rfl, lo, seenX, seenI⟩ step
    simp only [FnLift.compute_layout_loop.body] at step
    by_cases inside : k < stop
    · simp only [inside, ↓reduceIte] at step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
    · simp only [inside, ↓reduceIte] at step
      have kge : stop.val ≤ k.val := by
        have : ¬ k.val < stop.val := inside
        omega
      obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
      exact ⟨rfl, fun j ins lj hj atJ => seenX j ins lj (by show j < k.val; omega) atJ,
        fun j ins ix lj hj atJ ixRun => seenI j ins ix lj (by show j < k.val; omega) atJ ixRun⟩

/-- **`compute_layout` on a function without F operands**: no F area, and an X area past every X
operand and at least every implicit X count of its code range (both up to the cap `MAX_REG + 2`).
The Y area is whatever the function needs. -/
theorem compute_layout_arg {self : FnLift} {input : LiftInput} {out : FnLift}
    (args : ∀ (j : Nat) ins, self.fi.start.val ≤ j → j < self.fi.end.val → input.m.code.val[j]? = some ins →
      ∀ a ∈ ins.args.val, LayoutArg a)
    (run : FnLift.compute_layout self input = ok out) :
    out.lay.nf.val = 0 ∧
      (∀ (j : Nat) ins, self.fi.start.val ≤ j → j < self.fi.end.val → input.m.code.val[j]? = some ins →
        ∀ a ∈ ins.args.val, ∀ x, XNamed x a → x.val < 1026 → x.val < out.lay.nx.val) ∧
      ∀ (j : Nat) ins ix, self.fi.start.val ≤ j → j < self.fi.end.val → input.m.code.val[j]? = some ins →
        BeamcCore.Lift.ssa.lift.implicit_x ins = ok ix → ix.val ≤ 1026 → ix.val ≤ out.lay.nx.val := by
  unfold FnLift.compute_layout at run
  obtain ⟨mx, -, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨mx1, my, mf⟩, loopRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨rfl, named, implicit⟩ := compute_layout_loop_arg args loopRun
  simp only at run named implicit
  obtain ⟨cap, capRun, run⟩ := (bind_eq_ok _ _ _).mp run
  have capV : cap.val = 1026 := by
    have e := UScalar.add_equiv beamc_core.beam.MAX_REG 2#u32
    rw [capRun] at e
    simp [beamc_core.beam.MAX_REG] at e
    omega
  obtain ⟨nx, nxRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨ny, -, run⟩ := (bind_eq_ok _ _ _).mp run
  have nxLt : ∀ v : Nat, v < mx1.val → v < 1026 → v < nx.val := by
    intro v h1 h2
    split at nxRun <;> obtain rfl := (Result.ok_injective nxRun).symm <;> scalar_tac
  have nxLe : ∀ v : Nat, v ≤ mx1.val → v ≤ 1026 → v ≤ nx.val := by
    intro v h1 h2
    split at nxRun <;> obtain rfl := (Result.ok_injective nxRun).symm <;> scalar_tac
  split at run <;> obtain rfl := (Result.ok_injective run).symm
  · exact absurd (show (0#u32 : U32) > cap from by assumption) (by scalar_tac)
  · exact ⟨rfl, fun j ins lj hj atJ a mem x n small => nxLt _ (named j ins lj hj atJ a mem x n) small,
      fun j ins ix lj hj atJ ixRun small => nxLe _ (implicit j ins ix lj hj atJ ixRun) small⟩

/-- **An X operand of the placed function is inside the X bank** (any Y area): at a frame placement
whose function has no F operand, an X register `x[r]` (`r < MAX_REG + 2`) named by an operand of an
instruction in the function's code range is below `nx`. -/
theorem placement_x_operand {core : BeamcCore.Opt.ssa.SsaProgram} [LiftMixed.ProgOf core]
    {s t : BeamcProofs.Spec.FullMachine.Frame} (site : LiftMixed.FramePlacement core s t)
    (args : ∀ ins ∈ site.lifted.input.m.code.val, ∀ a ∈ ins.args.val, LayoutArg a)
    {j : Nat} (lo : site.lifted.ready.fi.start.val ≤ j) (hi : j < site.lifted.ready.fi.end.val)
    {ins : beamc_core.beam.BeamInstr} (found : site.lifted.input.m.code.val[j]? = some ins)
    {a : beamc_core.beam.BeamArg} (mem : a ∈ ins.args.val) {x : U32} (named : XNamed x a)
    (small : x.val < 1026) :
    x.val < site.state.lay.nx.val := by
  obtain ⟨info, split, layout, splitFi, readyFi, layoutRun, siteLay⟩ := LiftHopGeneric.placement_lay site
  have same : split.fi = site.lifted.ready.fi := splitFi.trans readyFi.symm
  obtain ⟨-, xs, -⟩ := compute_layout_arg (self := split)
    (fun _ ins' _ _ at' => args ins' (List.mem_of_getElem? at')) layoutRun
  rw [siteLay]
  exact xs j ins (by rw [same]; exact lo) (by rw [same]; exact hi) found a mem x named small

/-- **The implicit X count of an instruction of the placed function is inside the X bank** (any Y
area, up to the cap). -/
theorem placement_implicit_x {core : BeamcCore.Opt.ssa.SsaProgram} [LiftMixed.ProgOf core]
    {s t : BeamcProofs.Spec.FullMachine.Frame} (site : LiftMixed.FramePlacement core s t)
    (args : ∀ ins ∈ site.lifted.input.m.code.val, ∀ a ∈ ins.args.val, LayoutArg a)
    {j : Nat} (lo : site.lifted.ready.fi.start.val ≤ j) (hi : j < site.lifted.ready.fi.end.val)
    {ins : beamc_core.beam.BeamInstr} (found : site.lifted.input.m.code.val[j]? = some ins)
    {ix : U32} (implicit : BeamcCore.Lift.ssa.lift.implicit_x ins = ok ix) (small : ix.val ≤ 1026) :
    ix.val ≤ site.state.lay.nx.val := by
  obtain ⟨info, split, layout, splitFi, readyFi, layoutRun, siteLay⟩ := LiftHopGeneric.placement_lay site
  have same : split.fi = site.lifted.ready.fi := splitFi.trans readyFi.symm
  obtain ⟨-, -, imp⟩ := compute_layout_arg (self := split)
    (fun _ ins' _ _ at' => args ins' (List.mem_of_getElem? at')) layoutRun
  rw [siteLay]
  exact imp j ins ix (by rw [same]; exact lo) (by rw [same]; exact hi) found implicit small

/-- **No F area at a placement** whose module has no F operand (any Y area). -/
theorem placement_no_f {core : BeamcCore.Opt.ssa.SsaProgram} [LiftMixed.ProgOf core]
    {s t : BeamcProofs.Spec.FullMachine.Frame} (site : LiftMixed.FramePlacement core s t)
    (args : ∀ ins ∈ site.lifted.input.m.code.val, ∀ a ∈ ins.args.val, LayoutArg a) :
    site.state.lay.nf.val = 0 := by
  obtain ⟨info, split, layout, -, -, layoutRun, siteLay⟩ := LiftHopGeneric.placement_lay site
  obtain ⟨nf0, -, -⟩ := compute_layout_arg (self := split)
    (fun _ ins' _ _ at' => args ins' (List.mem_of_getElem? at')) layoutRun
  rw [siteLay]
  exact nf0

/-- A plain operand (`SimpleArg`, today's F0) has no F register. -/
theorem layoutArg_of_simple {a : beamc_core.beam.BeamArg} (simple : LiftHopGeneric.SimpleArg a) :
    LayoutArg a := by
  cases a with
  | List l =>
    intro b mem
    have := simple b mem
    cases b <;> simp_all [LiftHopGeneric.SimpleLeaf, LayoutLeaf]
  | _ => revert simple; simp [LiftHopGeneric.SimpleArg, LiftHopGeneric.SimpleLeaf, LayoutArg, LayoutLeaf]

end BeamcProofs.Top.LayoutXOperand
