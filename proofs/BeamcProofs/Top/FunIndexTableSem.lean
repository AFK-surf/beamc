import BeamcProofs.Top.FunIndexDef
import BeamcProofs.Lift.AtomTable
import BeamcProofs.Top.Orch

/-! # `fun_index_table`, read back (IMAGE-FUNS)

The extracted `ssa::program::fun_index_table` (Lift slice) computes, for each key `(module atom,
FuncId)`, the FunT index and the FunT free count of the FunT entry `LiftFunIndex.funIndexOf` reads:
the first module of the plan with that atom, then that module's first FunT entry whose label
`label_func` maps to the FuncId. `NO_FUN_INDEX` where there is none. -/

namespace BeamcProofs.Top.FunIndexTableSem

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.Lift
open BeamcProofs.Lift.AtomTable (slice_index_ok add_one_val)

private theorem bind_eq_ok {α β} (x : Result α) (g : α → Result β) (y : β) :
    Std.bind x g = ok y ↔ ∃ a, x = ok a ∧ g a = ok y := by
  cases x with
  | ret a => simp
  | vis e k => simp
  | div => simp

private theorem loop_ind {α β} (body : α → Result (ControlFlow α β)) (μ : α → Nat) (I : α → Prop)
    (Q : β → Prop)
    (hstep : ∀ x, I x → (∀ y, body x = ok (done y) → Q y) ∧
      (∀ x', body x = ok (cont x') → I x' ∧ μ x' < μ x)) :
    ∀ x y, I x → loop body x = ok y → Q y := by
  intro x
  induction h : μ x using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    intro y hx hl
    rw [loop.eq_1] at hl
    rw [bind_eq_ok] at hl
    obtain ⟨r, hr, hl⟩ := hl
    cases r with
    | done z => simp at hl; subst hl; exact (hstep x hx).1 z hr
    | cont x' =>
      simp only at hl
      obtain ⟨hi, hμ⟩ := (hstep x hx).2 x' hr
      exact ih (μ x') (h ▸ hμ) x' rfl y hi hl

theorem deref_val {α} (v : alloc.vec.Vec α) : (alloc.vec.Vec.deref v).val = v.val := by
  show (Slice.from v.val v.property).val = v.val
  rw [Slice.from_val]

private theorem cast_val (x : Std.U32) : (UScalar.cast .Usize x).val = x.val := by simp

/-- The FunT entry a FuncId's closure is: its label maps to `id`. -/
def Names (label_func : List Std.U32) (id : Std.U32) (fe : beamc_core.beam.FunEntry) : Bool :=
  decide (label_func[fe.label.val]? = some id)

/-- The search loop shared by `fun_index_in` and `fun_free_in`: the field `get` of the first FunT
entry that names `id`, `NO_FUN_INDEX` if none. -/
private theorem first_entry_loop {funs : Slice beamc_core.beam.FunEntry} {label_func : Slice Std.U32}
    {id : Std.U32} (get : beamc_core.beam.FunEntry → Std.U32)
    (body : Std.U32 × Bool × Std.Usize → Result (ControlFlow (Std.U32 × Bool × Std.Usize) Std.U32))
    (hbody : ∀ (v : Std.U32) (found : Bool) (e : Std.Usize), body (v, found, e) = (do
      let i := Slice.len funs
      if e < i
      then
        let fe ← Slice.index_usize funs e
        let label ← lift (UScalar.cast .Usize fe.label)
        let (v1, found1) ←
          if found
          then ok (v, found)
          else
            let i1 := Slice.len label_func
            if label < i1
            then
              do
              let i2 ← Slice.index_usize label_func label
              if i2 = id
              then ok (get fe, true)
              else ok (v, found)
            else ok (v, found)
        let e1 ← e + 1#usize
        ok (cont (v1, found1, e1))
      else ok (done v)))
    {r : Std.U32} (h : loop body (ssa.program.NO_FUN_INDEX, false, 0#usize) = ok r) :
    r = ((funs.val.find? (Names label_func.val id)).map get).getD ssa.program.NO_FUN_INDEX := by
  refine loop_ind body (fun z => funs.val.length + 1 - z.2.2.val)
    (fun z => z.2.2.val ≤ funs.val.length ∧
      ((funs.val.take z.2.2.val).find? (Names label_func.val id)).map get =
        (if z.2.1 then some z.1 else none) ∧
      (z.2.1 = false → z.1 = ssa.program.NO_FUN_INDEX))
    (fun r => r = ((funs.val.find? (Names label_func.val id)).map get).getD ssa.program.NO_FUN_INDEX)
    ?_ _ r ⟨by simp, by simp, fun _ => rfl⟩ h
  rintro ⟨v, found, e⟩ ⟨he, hfind, hno⟩
  dsimp only at he hfind hno
  rw [hbody]
  by_cases hlt : e < Slice.len funs
  · have hev : e.val < funs.val.length := by simpa [Slice.len] using hlt
    simp only [hlt, ↓reduceIte]
    constructor
    · intro y hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      cases Result.ok_injective hy
    · intro x' hx0
      obtain ⟨fe, hfe, hx1⟩ := (bind_eq_ok _ _ _).mp hx0
      obtain ⟨hfidx, hfeq⟩ := slice_index_ok hfe
      obtain ⟨label, hlabel, hx⟩ := (bind_eq_ok _ _ _).mp hx1
      have hlv : label.val = fe.label.val := by
        simp only [lift] at hlabel
        rw [← Result.ok_injective hlabel]; exact cast_val _
      obtain ⟨⟨v1, f1⟩, hstep, hx⟩ := (bind_eq_ok _ _ _).mp hx
      obtain ⟨e1, he1, hx⟩ := (bind_eq_ok _ _ _).mp hx
      have he1v := add_one_val he1
      have hx' := Result.ok_injective hx
      simp only [cont.injEq] at hx'
      rw [← hx']
      dsimp only
      have takeSucc : funs.val.take (e.val + 1) = funs.val.take e.val ++ [fe] := by
        rw [hfeq]; exact List.take_succ_eq_append_getElem hev
      refine ⟨⟨by omega, ?_, ?_⟩, by omega⟩
      · rw [he1v, takeSucc, List.find?_append]
        cases found with
        | true =>
          simp only [↓reduceIte] at hstep
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hstep)
          cases hpre : (funs.val.take e.val).find? (Names label_func.val id) with
          | none => rw [hpre] at hfind; simp at hfind
          | some _ => simp [hpre] at hfind ⊢; exact hfind
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hstep
          have pre : (funs.val.take e.val).find? (Names label_func.val id) = none := by
            cases hpre : (funs.val.take e.val).find? (Names label_func.val id) with
            | none => rfl
            | some _ => rw [hpre] at hfind; simp at hfind
          rw [pre, Option.none_or]
          by_cases hl : label < Slice.len label_func
          · have hlv' : label.val < label_func.val.length := by simpa [Slice.len] using hl
            simp only [hl, ↓reduceIte] at hstep
            obtain ⟨i2, hi2, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
            obtain ⟨hi2idx, hi2eq⟩ := slice_index_ok hi2
            have hat : label_func.val[fe.label.val]? = some i2 := by
              rw [← hlv, List.getElem?_eq_getElem hlv', hi2eq]
            by_cases hid : i2 = id
            · rw [if_pos hid] at hstep
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hstep)
              have : Names label_func.val id fe = true := by
                simp only [Names, decide_eq_true_eq, hat, hid]
              simp [List.find?, this]
            · rw [if_neg hid] at hstep
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hstep)
              have : Names label_func.val id fe = false := by
                simp only [Names, decide_eq_false_iff_not, hat]
                simpa using hid
              simp [List.find?, this]
          · simp only [hl, ↓reduceIte] at hstep
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hstep)
            have hge : label_func.val.length ≤ label.val := by
              have : ¬ label.val < label_func.val.length := fun c => hl (by simpa [Slice.len] using c)
              omega
            have : Names label_func.val id fe = false := by
              simp only [Names, decide_eq_false_iff_not, ← hlv, List.getElem?_eq_none hge]
              simp
            simp [List.find?, this]
      · intro hf
        cases found with
        | true =>
          simp only [↓reduceIte] at hstep
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hstep)
          cases hf
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hstep
          split at hstep
          · obtain ⟨i2, -, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
            split at hstep
            · obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective hstep); cases hf
            · obtain ⟨rfl, -⟩ := Prod.mk.inj (Result.ok_injective hstep); exact hno rfl
          · obtain ⟨rfl, -⟩ := Prod.mk.inj (Result.ok_injective hstep); exact hno rfl
  · have hge : funs.val.length ≤ e.val := by
      have : ¬ e.val < funs.val.length := fun c => hlt (by simpa [Slice.len] using c)
      omega
    simp only [hlt, ↓reduceIte]
    constructor
    · intro y hy
      have hy' := Result.ok_injective hy
      simp only [done.injEq] at hy'
      subst hy'
      rw [List.take_of_length_le hge] at hfind
      cases found with
      | true => simp only [↓reduceIte] at hfind; rw [hfind]; rfl
      | false => simp only [Bool.false_eq_true, ↓reduceIte] at hfind; rw [hfind, hno rfl]; rfl
    · intro x' hx
      cases Result.ok_injective hx

/-- `fun_index_in`: the FunT index of the first entry naming `id`. -/
theorem fun_index_in_val {funs : Slice beamc_core.beam.FunEntry} {label_func : Slice Std.U32}
    {id r : Std.U32} (h : ssa.program.fun_index_in funs label_func id = ok r) :
    r = ((funs.val.find? (Names label_func.val id)).map (·.index)).getD ssa.program.NO_FUN_INDEX := by
  unfold ssa.program.fun_index_in ssa.program.fun_index_in_loop at h
  exact first_entry_loop (·.index) _ (fun v found e => by
    simp only [ssa.program.fun_index_in_loop.body]) h

/-- `fun_free_in`: the FunT free count of the first entry naming `id`. -/
theorem fun_free_in_val {funs : Slice beamc_core.beam.FunEntry} {label_func : Slice Std.U32}
    {id r : Std.U32} (h : ssa.program.fun_free_in funs label_func id = ok r) :
    r = ((funs.val.find? (Names label_func.val id)).map (·.num_free)).getD ssa.program.NO_FUN_INDEX := by
  unfold ssa.program.fun_free_in ssa.program.fun_free_in_loop at h
  exact first_entry_loop (·.num_free) _ (fun v found e => by
    simp only [ssa.program.fun_free_in_loop.body]) h


/-- The first of the first `n` module contexts with atom `a`: `first_module_with_atom`. -/
def FirstWithAtom (mods : List BeamcCore.Opt.ssa.program.ModCtx) (n : Nat) (a : Std.U32) (k : Nat) : Prop :=
  (k < n ∧ k < mods.length ∧ (∃ h : k < mods.length, mods[k].mod_atom = a) ∧
      ∀ j < k, ∀ h : j < mods.length, mods[j].mod_atom ≠ a) ∨
    (k = n ∧ ∀ j < n, ∀ h : j < mods.length, mods[j].mod_atom ≠ a)

theorem first_module_with_atom_val {mods : Slice BeamcCore.Opt.ssa.program.ModCtx} {n : Std.Usize} {a : Std.U32}
    {k : Std.Usize} (h : ssa.program.first_module_with_atom mods n a = ok k) :
    FirstWithAtom mods.val n.val a k.val := by
  unfold ssa.program.first_module_with_atom ssa.program.first_module_with_atom_loop at h
  refine loop_ind _ (fun (z : Std.Usize × Std.Usize) => n.val + 1 - z.2.val)
    (fun z => z.2.val ≤ n.val ∧
      ((z.1 = n ∧ ∀ j < z.2.val, ∀ h : j < mods.val.length, mods.val[j].mod_atom ≠ a) ∨
       (z.1.val < z.2.val ∧ z.1.val < mods.val.length ∧
         (∃ h : z.1.val < mods.val.length, mods.val[z.1.val].mod_atom = a) ∧
         ∀ j < z.1.val, ∀ h : j < mods.val.length, mods.val[j].mod_atom ≠ a)))
    (fun k => FirstWithAtom mods.val n.val a k.val)
    ?_ (n, 0#usize) k ⟨by simp, .inl ⟨rfl, fun j hj => by simp at hj⟩⟩ h
  rintro ⟨k, j⟩ ⟨hj, hI⟩
  dsimp only at hj hI
  simp only [ssa.program.first_module_with_atom_loop.body]
  by_cases hjn : j < n
  · have hjnv : j.val < n.val := hjn
    simp only [hjn, ↓reduceIte]
    by_cases hjl : j < Slice.len mods
    · have hjlv : j.val < mods.val.length := by simpa [Slice.len] using hjl
      simp only [hjl, ↓reduceIte]
      constructor
      · intro y hy
        obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        cases Result.ok_injective hy
      · intro x' hx0
        obtain ⟨k1, hk1, hx1⟩ := (bind_eq_ok _ _ _).mp hx0
        obtain ⟨j1, hj1, hx2⟩ := (bind_eq_ok _ _ _).mp hx1
        have hj1v := add_one_val hj1
        have hx' := Result.ok_injective hx2
        simp only [cont.injEq] at hx'
        rw [← hx']
        dsimp only
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        rw [hj1v]
        rcases hI with ⟨hkn, hnone⟩ | ⟨hkj, hkl, hkat, hbefore⟩
        · rw [if_pos hkn] at hk1
          obtain ⟨mc, hmc, hk1⟩ := (bind_eq_ok _ _ _).mp hk1
          obtain ⟨hmcidx, hmceq⟩ := slice_index_ok hmc
          by_cases hat : mc.mod_atom = a
          · rw [if_pos hat] at hk1
            have hk1j := Result.ok_injective hk1
            right
            refine ⟨by rw [← hk1j]; omega, by rw [← hk1j]; exact hjlv, ⟨by rw [← hk1j]; exact hjlv, ?_⟩, ?_⟩
            · simp only [← hk1j]; rw [← hmceq]; exact hat
            · intro j' hj' hl; rw [← hk1j] at hj'; exact hnone j' hj' hl
          · rw [if_neg hat] at hk1
            have hk1k := Result.ok_injective hk1
            left
            refine ⟨by rw [← hk1k]; exact hkn, fun j' hj' hl => ?_⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hj' with hlt | heq
            · exact hnone j' hlt hl
            · subst heq; rw [← hmceq]; exact hat
        · have hkn : ¬ k = n := by
            intro e; subst e; omega
          rw [if_neg hkn] at hk1
          have hk1k := Result.ok_injective hk1
          right
          rw [← hk1k]
          exact ⟨by omega, hkl, hkat, hbefore⟩
    · have hge : mods.val.length ≤ j.val := by
        have : ¬ j.val < mods.val.length := fun c => hjl (by simpa [Slice.len] using c)
        omega
      simp only [hjl, ↓reduceIte]
      constructor
      · intro y hy
        have hy' := Result.ok_injective hy
        simp only [done.injEq] at hy'
        rw [← hy']
        rcases hI with ⟨hkn, hnone⟩ | ⟨hkj, hkl, hkat, hbefore⟩
        · right; refine ⟨by rw [hkn], fun j' _ hl => hnone j' (by omega) hl⟩
        · left; exact ⟨by omega, hkl, hkat, hbefore⟩
      · intro x' hx; cases Result.ok_injective hx
  · have hge : n.val ≤ j.val := by
      have : ¬ j.val < n.val := hjn
      omega
    simp only [hjn, ↓reduceIte]
    constructor
    · intro y hy
      have hy' := Result.ok_injective hy
      simp only [done.injEq] at hy'
      rw [← hy']
      rcases hI with ⟨hkn, hnone⟩ | ⟨hkj, hkl, hkat, hbefore⟩
      · right; refine ⟨by rw [hkn], fun j' hj' hl => hnone j' (by omega) hl⟩
      · left; exact ⟨by omega, hkl, hkat, hbefore⟩
    · intro x' hx; cases Result.ok_injective hx


private theorem zip_find_first {α β : Type} {l1 : List α} {l2 : List β} {p : β → Bool} :
    ∀ {k : Nat} (hk1 : k < l1.length) (hk2 : k < l2.length), p l2[k] = true →
      (∀ j < k, ∀ h : j < l2.length, p l2[j] = false) →
      (l1.zip l2).find? (fun q => p q.2) = some (l1[k], l2[k]) := by
  induction l1 generalizing l2 with
  | nil => intro k hk1; simp at hk1
  | cons x xs ih =>
    cases l2 with
    | nil => intro k _ hk2; simp at hk2
    | cons y ys =>
      intro k hk1 hk2 hp hbefore
      cases k with
      | zero => simp at hp; simp [List.find?, hp]
      | succ k =>
        have hy : p y = false := hbefore 0 (by omega) (by simp)
        simp only [List.zip_cons_cons, List.find?, hy]
        exact ih (by simpa using hk1) (by simpa using hk2) (by simpa using hp)
          (fun j hj h => by
            have := hbefore (j + 1) (by omega) (by simpa using h)
            rwa [List.getElem_cons_succ] at this)

private theorem names_iff (label_func : List Std.U32) (id : Std.U32) (fe : beamc_core.beam.FunEntry) :
    Names label_func id fe = decide ((label_func[fe.label.val]?).map (·.val) = some id.val) := by
  unfold Names
  congr 1
  apply propext
  constructor
  · intro h; rw [h]; rfl
  · intro h
    cases hx : label_func[fe.label.val]? with
    | none => rw [hx] at h; simp at h
    | some v =>
      rw [hx] at h
      simp only [Option.map_some, Option.some.injEq] at h
      exact congrArg some (UScalar.eq_of_val_eq h)

/-- **`fun_index_of` / `fun_free_of` read `funIndexOf`**: a key with a FunT index (not
`NO_FUN_INDEX`) has `funIndexOf`'s entry, with that index and the free count `fun_free_of` gives. -/
private theorem finish_case {plan : ssa.program.LiftPlan} {a id r f : Std.U32} {k n : Nat}
    (hn1 : n ≤ plan.prog.modules.val.length) (hn2 : n ≤ plan.ctx.mods.val.length)
    (hk : FirstWithAtom plan.ctx.mods.val n a k) (hkn : k < n)
    (hi : r = (((plan.prog.modules.val[k]'(by omega)).funs.val.find?
      (Names (plan.ctx.mods.val[k]'(by omega)).label_func.val id)).map (·.index)).getD
        ssa.program.NO_FUN_INDEX)
    (hf : f = (((plan.prog.modules.val[k]'(by omega)).funs.val.find?
      (Names (plan.ctx.mods.val[k]'(by omega)).label_func.val id)).map (·.num_free)).getD
        ssa.program.NO_FUN_INDEX)
    (hr : r ≠ ssa.program.NO_FUN_INDEX) :
    LiftFunIndex.funIndexOf plan a.val id.val = some (r.val, f.val) := by
  rcases hk with ⟨-, -, ⟨hkl, hat⟩, hbefore⟩ | ⟨rfl, -⟩
  · have hzip := zip_find_first (l1 := plan.prog.modules.val) (l2 := plan.ctx.mods.val)
      (p := fun mc => decide (mc.mod_atom.val = a.val)) (k := k) (by omega) hkl
      (by simp [hat]) (fun j hj h => by
        have := hbefore j hj h
        simp only [decide_eq_false_iff_not]
        intro e; exact this (UScalar.eq_of_val_eq e))
    unfold LiftFunIndex.funIndexOf
    rw [hzip]
    simp only [Option.bind_eq_bind, Option.bind_some]
    have hpred : (fun fe : beamc_core.beam.FunEntry =>
        decide ((plan.ctx.mods.val[k].label_func.val[fe.label.val]?).map (·.val) = some id.val)) =
        Names plan.ctx.mods.val[k].label_func.val id := by
      funext fe; exact (names_iff _ _ _).symm
    cases hfe : (plan.prog.modules.val[k]).funs.val.find? (Names plan.ctx.mods.val[k].label_func.val id) with
    | none => rw [hfe] at hi; exact absurd hi hr
    | some fe =>
      rw [hfe] at hi hf
      simp only [Option.map_some, Option.getD_some] at hi hf
      subst hi hf
      simp only [hpred, hfe]
      rfl
  · omega

/-- The module `fun_index_of` / `fun_free_of` reads: the first plan module with the atom, among
the first `min` of the two lengths. -/
def ReadsModule (plan : ssa.program.LiftPlan) (a : Std.U32) (k : Nat) : Prop :=
  FirstWithAtom plan.ctx.mods.val (min plan.prog.modules.val.length plan.ctx.mods.val.length) a k ∧
    k < min plan.prog.modules.val.length plan.ctx.mods.val.length

private theorem first_unique {mods : List BeamcCore.Opt.ssa.program.ModCtx} {n : Nat} {a : Std.U32}
    {k k' : Nat} (h : FirstWithAtom mods n a k) (h' : FirstWithAtom mods n a k') : k = k' := by
  rcases h with ⟨hkn, -, ⟨hl, hat⟩, hb⟩ | ⟨rfl, hnone⟩ <;>
    rcases h' with ⟨hkn', -, ⟨hl', hat'⟩, hb'⟩ | ⟨rfl, hnone'⟩
  · rcases Nat.lt_trichotomy k k' with hlt | heq | hgt
    · exact absurd hat (hb' k hlt hl)
    · exact heq
    · exact absurd hat' (hb k' hgt hl')
  · exact absurd hat (hnone' k hkn hl)
  · exact absurd hat' (hnone k' hkn' hl')
  · rfl

private theorem len_min (plan : ssa.program.LiftPlan) :
    (if alloc.vec.Vec.len plan.prog.modules < alloc.vec.Vec.len plan.ctx.mods then
      (alloc.vec.Vec.len plan.prog.modules).val else (alloc.vec.Vec.len plan.ctx.mods).val) =
      min plan.prog.modules.val.length plan.ctx.mods.val.length := by
  split
  · rename_i h; have : plan.prog.modules.val.length < plan.ctx.mods.val.length := by
      simpa [alloc.vec.Vec.len] using h
    simp [alloc.vec.Vec.len]; omega
  · rename_i h; have : ¬ plan.prog.modules.val.length < plan.ctx.mods.val.length := by
      simpa [alloc.vec.Vec.len] using h
    simp [alloc.vec.Vec.len]; omega

theorem funIndexOf_of_fun_index {plan : ssa.program.LiftPlan} {a id r f : Std.U32}
    (hi : ssa.program.fun_index_of plan a id = ok r) (hf : ssa.program.fun_free_of plan a id = ok f)
    (hr : r ≠ ssa.program.NO_FUN_INDEX) :
    LiftFunIndex.funIndexOf plan a.val id.val = some (r.val, f.val) := by
  unfold ssa.program.fun_index_of at hi
  unfold ssa.program.fun_free_of at hf
  by_cases hlen : alloc.vec.Vec.len plan.prog.modules < alloc.vec.Vec.len plan.ctx.mods
  · rw [if_pos hlen] at hi hf
    obtain ⟨k, hk, hi1⟩ := (bind_eq_ok _ _ _).mp hi
    obtain ⟨k', hk', hf1⟩ := (bind_eq_ok _ _ _).mp hf
    have hfirst := first_module_with_atom_val hk
    have hfirst' := first_module_with_atom_val hk'
    rw [deref_val] at hfirst hfirst'
    have hkk : k' = k := UScalar.eq_of_val_eq (first_unique hfirst' hfirst)
    subst hkk
    by_cases hkn : k' < alloc.vec.Vec.len plan.prog.modules
    · rw [if_pos hkn] at hi1 hf1
      obtain ⟨bm, hbm, hi2⟩ := (bind_eq_ok _ _ _).mp hi1
      obtain ⟨mc, hmc, hi3⟩ := (bind_eq_ok _ _ _).mp hi2
      obtain ⟨bm', hbm', hf2⟩ := (bind_eq_ok _ _ _).mp hf1
      obtain ⟨mc', hmc', hf3⟩ := (bind_eq_ok _ _ _).mp hf2
      obtain ⟨hbml, hbmeq⟩ := BeamcProofs.Lift.AtomTable.vec_index_ok hbm
      obtain ⟨hmcl, hmceq⟩ := BeamcProofs.Lift.AtomTable.vec_index_ok hmc
      obtain ⟨hbml', hbmeq'⟩ := BeamcProofs.Lift.AtomTable.vec_index_ok hbm'
      obtain ⟨hmcl', hmceq'⟩ := BeamcProofs.Lift.AtomTable.vec_index_ok hmc'
      have hri := fun_index_in_val hi3
      have hfi := fun_free_in_val hf3
      simp only [deref_val] at hri hfi
      rw [hbmeq, hmceq] at hri
      rw [hbmeq', hmceq'] at hfi
      refine finish_case (n := (alloc.vec.Vec.len plan.prog.modules).val) ?_ ?_ hfirst hkn hri hfi hr
      · simp [alloc.vec.Vec.len]
      · have := hlen; simp [alloc.vec.Vec.len] at this ⊢; omega
    · rw [if_neg hkn] at hi1
      exact absurd (Result.ok_injective hi1).symm hr
  · rw [if_neg hlen] at hi hf
    obtain ⟨k, hk, hi1⟩ := (bind_eq_ok _ _ _).mp hi
    obtain ⟨k', hk', hf1⟩ := (bind_eq_ok _ _ _).mp hf
    have hfirst := first_module_with_atom_val hk
    have hfirst' := first_module_with_atom_val hk'
    rw [deref_val] at hfirst hfirst'
    have hkk : k' = k := UScalar.eq_of_val_eq (first_unique hfirst' hfirst)
    subst hkk
    by_cases hkn : k' < alloc.vec.Vec.len plan.ctx.mods
    · rw [if_pos hkn] at hi1 hf1
      obtain ⟨bm, hbm, hi2⟩ := (bind_eq_ok _ _ _).mp hi1
      obtain ⟨mc, hmc, hi3⟩ := (bind_eq_ok _ _ _).mp hi2
      obtain ⟨bm', hbm', hf2⟩ := (bind_eq_ok _ _ _).mp hf1
      obtain ⟨mc', hmc', hf3⟩ := (bind_eq_ok _ _ _).mp hf2
      obtain ⟨hbml, hbmeq⟩ := BeamcProofs.Lift.AtomTable.vec_index_ok hbm
      obtain ⟨hmcl, hmceq⟩ := BeamcProofs.Lift.AtomTable.vec_index_ok hmc
      obtain ⟨hbml', hbmeq'⟩ := BeamcProofs.Lift.AtomTable.vec_index_ok hbm'
      obtain ⟨hmcl', hmceq'⟩ := BeamcProofs.Lift.AtomTable.vec_index_ok hmc'
      have hri := fun_index_in_val hi3
      have hfi := fun_free_in_val hf3
      simp only [deref_val] at hri hfi
      rw [hbmeq, hmceq] at hri
      rw [hbmeq', hmceq'] at hfi
      refine finish_case (n := (alloc.vec.Vec.len plan.ctx.mods).val) ?_ ?_ hfirst hkn hri hfi hr
      · have := hlen; simp [alloc.vec.Vec.len] at this ⊢; omega
      · simp [alloc.vec.Vec.len]
    · rw [if_neg hkn] at hi1
      exact absurd (Result.ok_injective hi1).symm hr


/-- The loop of `fun_index_table`: entry `g` of each table is `fun_index_of` / `fun_free_of` of key
`g` on the plan the loop's fields make up. -/
theorem fun_index_table_loop_val {funcs : Slice (Std.U32 × Std.U32)} {plan : ssa.program.LiftPlan}
    {fi ff : alloc.vec.Vec Std.U32}
    (h : ssa.program.fun_index_table_loop funcs plan.prog plan.ctx plan.literals plan.exports_in_order
      plan.fun_keys plan.records (alloc.vec.Vec.with_capacity Std.U32 (Slice.len funcs))
      (alloc.vec.Vec.with_capacity Std.U32 (Slice.len funcs)) 0#usize = ok (fi, ff)) :
    fi.val.length = funcs.val.length ∧ ff.val.length = funcs.val.length ∧
      ∀ g (hg : g < funcs.val.length) (h1 : g < fi.val.length) (h2 : g < ff.val.length),
        ssa.program.fun_index_of plan (funcs.val[g]).1 (funcs.val[g]).2 = ok fi.val[g] ∧
        ssa.program.fun_free_of plan (funcs.val[g]).1 (funcs.val[g]).2 = ok ff.val[g] := by
  unfold ssa.program.fun_index_table_loop at h
  have hplan : ssa.program.LiftPlan.mk plan.prog plan.ctx plan.literals plan.exports_in_order
      plan.fun_keys plan.records = plan := rfl
  refine loop_ind _ (fun (z : alloc.vec.Vec Std.U32 × alloc.vec.Vec Std.U32 × Std.Usize) =>
      funcs.val.length + 1 - z.2.2.val)
    (fun z => z.2.2.val ≤ funcs.val.length ∧ z.1.val.length = z.2.2.val ∧ z.2.1.val.length = z.2.2.val ∧
      ∀ g (hg : g < z.2.2.val) (h1 : g < z.1.val.length) (h2 : g < z.2.1.val.length),
        ∃ hk : g < funcs.val.length,
        ssa.program.fun_index_of plan (funcs.val[g]).1 (funcs.val[g]).2 = ok z.1.val[g] ∧
        ssa.program.fun_free_of plan (funcs.val[g]).1 (funcs.val[g]).2 = ok z.2.1.val[g])
    (fun y => y.1.val.length = funcs.val.length ∧ y.2.val.length = funcs.val.length ∧
      ∀ g (hg : g < funcs.val.length) (h1 : g < y.1.val.length) (h2 : g < y.2.val.length),
        ssa.program.fun_index_of plan (funcs.val[g]).1 (funcs.val[g]).2 = ok y.1.val[g] ∧
        ssa.program.fun_free_of plan (funcs.val[g]).1 (funcs.val[g]).2 = ok y.2.val[g])
    ?_ _ _ ⟨by simp, by simp [alloc.vec.Vec.with_capacity], by simp [alloc.vec.Vec.with_capacity],
      fun g hg => by simp at hg⟩ h
  rintro ⟨idx, fr, g⟩ ⟨hg, hl1, hl2, hI⟩
  dsimp only at hg hl1 hl2 hI
  simp only [ssa.program.fun_index_table_loop.body]
  by_cases hlt : g < Slice.len funcs
  · have hgv : g.val < funcs.val.length := by simpa [Slice.len] using hlt
    simp only [hlt, ↓reduceIte]
    constructor
    · intro y hy0
      obtain ⟨_, -, hy1⟩ := (bind_eq_ok _ _ _).mp hy0
      obtain ⟨_, -, hy2⟩ := (bind_eq_ok _ _ _).mp hy1
      obtain ⟨_, -, hy3⟩ := (bind_eq_ok _ _ _).mp hy2
      obtain ⟨_, -, hy4⟩ := (bind_eq_ok _ _ _).mp hy3
      obtain ⟨_, -, hy5⟩ := (bind_eq_ok _ _ _).mp hy4
      obtain ⟨_, -, hy6⟩ := (bind_eq_ok _ _ _).mp hy5
      cases Result.ok_injective hy6
    · intro x' hx0
      obtain ⟨⟨i1, i2⟩, hp, hx1⟩ := (bind_eq_ok _ _ _).mp hx0
      obtain ⟨hpl, hpeq⟩ := slice_index_ok hp
      obtain ⟨i3, hi3, hx2⟩ := (bind_eq_ok _ _ _).mp hx1
      obtain ⟨idx1, hidx1, hx3⟩ := (bind_eq_ok _ _ _).mp hx2
      obtain ⟨i4, hi4, hx4⟩ := (bind_eq_ok _ _ _).mp hx3
      obtain ⟨fr1, hfr1, hx5⟩ := (bind_eq_ok _ _ _).mp hx4
      obtain ⟨g1, hg1, hx6⟩ := (bind_eq_ok _ _ _).mp hx5
      have hg1v := add_one_val hg1
      have hpush1 := BeamcProofs.Top.Orch.push_ok _ _ _ hidx1
      have hpush2 := BeamcProofs.Top.Orch.push_ok _ _ _ hfr1
      have hx' := Result.ok_injective hx6
      simp only [cont.injEq] at hx'
      rw [← hx']
      dsimp only
      rw [hplan] at hi3 hi4
      refine ⟨⟨by omega, by rw [hpush1]; simp; omega, by rw [hpush2]; simp; omega, ?_⟩, by omega⟩
      intro j hj h1 h2
      rw [hg1v] at hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt' | heq
      · obtain ⟨hk, a1, a2⟩ := hI j hlt' (by omega) (by omega)
        refine ⟨hk, ?_, ?_⟩
        · rw [a1]; congr 1; simp only [hpush1]; rw [List.getElem_append_left]
        · rw [a2]; congr 1; simp only [hpush2]; rw [List.getElem_append_left]
      · subst heq
        refine ⟨hgv, ?_, ?_⟩
        · have e := hpeq; rw [← e]; rw [hi3]; congr 1; simp only [hpush1]
          rw [List.getElem_append_right (by omega)]; simp [hl1]
        · have e := hpeq; rw [← e]; rw [hi4]; congr 1; simp only [hpush2]
          rw [List.getElem_append_right (by omega)]; simp [hl2]
  · have hge : funcs.val.length ≤ g.val := by
      have : ¬ g.val < funcs.val.length := fun c => hlt (by simpa [Slice.len] using c)
      omega
    simp only [hlt, ↓reduceIte]
    constructor
    · intro y hy
      have hy' := Result.ok_injective hy
      simp only [done.injEq] at hy'
      rw [← hy']
      dsimp only
      refine ⟨by omega, by omega, fun j hj h1 h2 => ?_⟩
      obtain ⟨_, a1, a2⟩ := hI j (by omega) h1 h2
      exact ⟨a1, a2⟩
    · intro x' hx; cases Result.ok_injective hx


/-- `fun_index_table` (Lift slice) `Ok`: the plan `lift_prepare` builds, and the loop's tables. -/
theorem fun_index_table_val {prog : beam.BeamProgram} {funcs : Slice (Std.U32 × Std.U32)}
    {fi ff : alloc.vec.Vec Std.U32}
    (h : ssa.program.fun_index_table prog funcs = ok (.Ok (fi, ff))) :
    ∃ plan, ssa.program.lift_prepare prog = ok (.Ok plan) ∧
      fi.val.length = funcs.val.length ∧ ff.val.length = funcs.val.length ∧
      ∀ g (hg : g < funcs.val.length) (h1 : g < fi.val.length) (h2 : g < ff.val.length),
        ssa.program.fun_index_of plan (funcs.val[g]).1 (funcs.val[g]).2 = ok fi.val[g] ∧
        ssa.program.fun_free_of plan (funcs.val[g]).1 (funcs.val[g]).2 = ok ff.val[g] := by
  unfold ssa.program.fun_index_table at h
  obtain ⟨r, hr, h1⟩ := (bind_eq_ok _ _ _).mp h
  cases r with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h1
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h1
  | Ok plan =>
    refine ⟨plan, hr, ?_⟩
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h1
    obtain ⟨⟨i1, f1⟩, hl, h2⟩ := (bind_eq_ok _ _ _).mp h1
    have e := Result.ok_injective h2
    simp only [core.result.Result.Ok.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact fun_index_table_loop_val hl

end BeamcProofs.Top.FunIndexTableSem
