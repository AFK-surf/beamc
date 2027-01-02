import BeamcProofs.Opt.Extracted.WellFormed
import BeamcProofs.Ssa.VerifyWF
import BeamcProofs.SsaSym.Typed
/-!
# `wf` acceptance gives the typed row rules

`SsaSym/Typed.lean` states the row rules of `opt/wf.rs` in spec form (`RowTyped`, `TermTyped`,
`WfTyped`). This file proves that a function accepted by the extracted checker
(`opt.wf.check_function`, via `WellFormed.function_checks`) satisfies them:
`wfTyped_of_check_function`.
-/

namespace BeamcProofs.SsaSym

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.Opt
open BeamcProofs.Ssa (add1_ok bind_eq_ok sidx_ok vidx_ok)

/-! ## The `?` operator and the type queries -/

-- One `?` in a successful checker run (hypothesis `h`): the queried result is `Ok v`
-- (`hv : A = ok (.Ok v)`), and `h` becomes the rest of the run.
set_option hygiene false in
macro "peel_try " v:ident hv:ident : tactic => `(tactic| (
  obtain ⟨r_, $hv, h⟩ := (bind_eq_ok _ _ _).mp h
  rcases r_ with $v:ident | e_
  all_goals first
    | (simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok] at h; done)
    | simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h))

-- A boolean test in a successful run: both outcomes, failing ones closed.
set_option hygiene false in
macro "peel_bool " b:ident hb:ident : tactic => `(tactic| (
  obtain ⟨$b, $hb, h⟩ := (bind_eq_ok _ _ _).mp h
  cases $b:ident
  all_goals (try simp only [Bool.false_eq_true, ↓reduceIte] at h)
  all_goals try (simp [bind_eq_ok] at h; done)))

-- Unfold one row of `Ctx.instr` (its side-exit check included).
set_option hygiene false in
macro "unfold_row" : tactic => `(tactic|
  simp only [opt.wf.Ctx.instr, opt.ir.instr_side_exit, bind_ok] at h)

/-- `ValType` equality as the checker computes it. -/
theorem valType_eq_true {a b : ssa.ValType}
    (h : ssa.ValType.Insts.CoreCmpPartialEqValType.eq a b = ok true) : a = b := by
  cases a <;> cases b <;>
    simp_all [ssa.ValType.Insts.CoreCmpPartialEqValType.eq, ssa.ValType.read_discriminant]

theorem valType_eq_false {a b : ssa.ValType}
    (h : ssa.ValType.Insts.CoreCmpPartialEqValType.eq a b = ok false) : a ≠ b := by
  cases a <;> cases b <;>
    simp_all [ssa.ValType.Insts.CoreCmpPartialEqValType.eq, ssa.ValType.read_discriminant]

theorem valType_ne_false {a b : ssa.ValType}
    (h : core.cmp.PartialEq.ne.trait_default ssa.ValType.Insts.CoreCmpPartialEqValType a b = ok false) :
    a = b := by
  cases a <;> cases b <;>
    simp_all [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
      ssa.ValType.Insts.CoreCmpPartialEqValType.eq, ssa.ValType.read_discriminant]

theorem valType_ne_true {a b : ssa.ValType}
    (h : core.cmp.PartialEq.ne.trait_default ssa.ValType.Insts.CoreCmpPartialEqValType a b = ok true) :
    a ≠ b := by
  cases a <;> cases b <;>
    simp_all [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
      ssa.ValType.Insts.CoreCmpPartialEqValType.eq, ssa.ValType.read_discriminant]

/-- `ty` returns the value's type. -/
theorem ty_ok {self : opt.wf.Ctx} {v : ssa.ValId} {t : ssa.ValType}
    (h : opt.wf.Ctx.ty self v = ok (.Ok t)) : TyIs self.f v t := by
  unfold opt.wf.Ctx.ty at h
  obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
  dsimp only at h
  split at h
  · rename_i inside
    obtain ⟨i2, hi2, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨vt, hvt, h⟩ := (bind_eq_ok _ _ _).mp h
    cases Result.ok_injective h
    obtain ⟨range, value⟩ := vidx_ok _ _ _ hvt
    have same : i2 = i := by rw [hi] at hi2; exact (Result.ok_injective hi2).symm
    subst same
    have index : i2.val = v.val := by
      have cast : UScalar.cast .Usize v = i2 := Result.ok_injective hi
      rw [← cast]
      exact BeamcProofs.Ssa.cast_usize v
    unfold TyIs
    rw [← index, List.getElem?_eq_getElem range, value]
  · obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    simp at h

/-- `want` checks the value's type. -/
theorem want_ok {self : opt.wf.Ctx} {v : ssa.ValId} {t : ssa.ValType}
    (h : opt.wf.Ctx.want self v t = ok (.Ok ())) : TyIs self.f v t := by
  unfold opt.wf.Ctx.want opt.wf.Ctx.want_type at h
  peel_try vt hvt
  obtain ⟨b, hb, h⟩ := (bind_eq_ok _ _ _).mp h
  cases b
  · obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    simp at h
  · cases valType_eq_true hb
    exact ty_ok hvt

/-- `int_like` is `IntLike`. -/
theorem int_like_ok {self : opt.wf.Ctx} {t : ssa.ValType}
    (h : opt.wf.Ctx.int_like self t = ok true) : IntLike t := by
  cases t <;> simp_all [opt.wf.Ctx.int_like, ssa.ValType.Insts.CoreCmpPartialEqValType.eq,
    ssa.ValType.read_discriminant, IntLike]


/-- `want_all` checks the type of every listed value. -/
theorem want_all_ok {self : opt.wf.Ctx} {vs : Slice ssa.ValId} {t : ssa.ValType}
    (h : opt.wf.Ctx.want_all self vs t = ok (.Ok ())) : AllTy self.f vs.val t := by
  unfold opt.wf.Ctx.want_all at h
  obtain ⟨b, hb, h⟩ := (bind_eq_ok _ _ _).mp h
  cases b
  · simp [bind_eq_ok] at h
  unfold opt.wf.Ctx.want_all_loop at hb
  have post := BeamcProofs.Opt.Extracted.loop_partial
    (fun ((k1, ok2) : Usize × Bool) => opt.wf.Ctx.want_all_loop.body vs t self.f.val_types k1 ok2)
    (fun x => x.2 = true → ∀ i : Nat, i < x.1.val → ∀ v, vs.val[i]? = some v → TyIs self.f v t)
    (fun y => y = true → ∀ i : Nat, i < vs.val.length → ∀ v, vs.val[i]? = some v → TyIs self.f v t)
    ?_ (0#usize, true) (by intro _ i hi; simp at hi) true hb rfl
  · intro v member
    obtain ⟨i, hi, at_i⟩ := List.getElem_of_mem member
    exact post i hi v (by rw [← at_i]; exact List.getElem?_eq_getElem hi)
  · rintro ⟨k, b⟩ hinv
    dsimp only at hinv ⊢
    refine ⟨fun y hy => ?_, fun x' hx' => ?_⟩
    · simp only [opt.wf.Ctx.want_all_loop.body] at hy
      split at hy
      · simp [bind_eq_ok] at hy
      · rename_i outside
        have same : b = y := by simpa using hy
        subst same
        intro hb i hi v hv
        exact hinv hb i (by simp at outside; omega) v hv
    · simp only [opt.wf.Ctx.want_all_loop.body] at hx'
      split at hx'
      · rename_i inside
        obtain ⟨vi, hvi, hx'⟩ := (bind_eq_ok _ _ _).mp hx'
        obtain ⟨value, hvalue, hx'⟩ := (bind_eq_ok _ _ _).mp hx'
        obtain ⟨ok2, hok2, hx'⟩ := (bind_eq_ok _ _ _).mp hx'
        obtain ⟨k1, hk1, hx'⟩ := (bind_eq_ok _ _ _).mp hx'
        have step : x' = (k1, ok2) := by simpa using hx'.symm
        subst step
        have next := add1_ok _ _ hk1
        obtain ⟨range, atK⟩ := sidx_ok _ _ _ hvi
        have castEq : UScalar.cast .Usize vi = value := Result.ok_injective hvalue
        dsimp only
        intro good i hi v hv
        split at hok2
        · simp at hok2
          subst hok2
          cases good
        · rename_i fits
          obtain ⟨vt, hvt, hok2⟩ := (bind_eq_ok _ _ _).mp hok2
          obtain ⟨bad, hbad, hok2⟩ := (bind_eq_ok _ _ _).mp hok2
          cases bad
          · simp at hok2
            subst hok2
            by_cases last : i = k.val
            · subst last
              have hv' : v = vi := by
                rw [List.getElem?_eq_getElem range] at hv
                exact (Option.some.inj hv).symm.trans atK.symm
              subst hv'
              have eq := valType_ne_false hbad
              obtain ⟨vrange, vtEq⟩ := vidx_ok _ _ _ hvt
              unfold TyIs
              have index : value.val = v.val := by rw [← castEq]; exact BeamcProofs.Ssa.cast_usize v
              rw [← index, List.getElem?_eq_getElem vrange, ← vtEq, eq]
            · exact hinv good i (by omega) v hv
          · simp at hok2
            subst hok2
            cases good
      · simp at hx'

/-- Related lists of equal length, entry by entry. -/
theorem forall₂_of_getElem? {α β : Type} {R : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, l₁.length = l₂.length →
      (∀ (i : Nat) a b, l₁[i]? = some a → l₂[i]? = some b → R a b) → List.Forall₂ R l₁ l₂
  | [], [], _, _ => .nil
  | a :: xs, b :: bs, len, h =>
    .cons (h 0 a b rfl rfl) (forall₂_of_getElem? (by simpa using len)
      (fun i x y hx hy => h (i + 1) x y (by simpa using hx) (by simpa using hy)))
  | [], _ :: _, len, _ => by simp at len
  | _ :: _, [], len, _ => by simp at len

/-- The index a cast value id reads. -/
theorem cast_val {v : ssa.ValId} {i : Usize} (h : lift (UScalar.cast .Usize v) = ok i) :
    i.val = v.val := by
  have cast : UScalar.cast .Usize v = i := Result.ok_injective h
  rw [← cast]
  exact BeamcProofs.Ssa.cast_usize v

/-- A type read from `val_types` at a cast id is that id's type. -/
theorem read_type {f : ssa.SsaFunction} {v : ssa.ValId} {i : Usize} {t : ssa.ValType}
    (cast : lift (UScalar.cast .Usize v) = ok i)
    (read : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.ValType) f.val_types i =
      ok t) : TyIs f v t := by
  obtain ⟨range, value⟩ := vidx_ok _ _ _ read
  unfold TyIs
  rw [← cast_val cast, List.getElem?_eq_getElem range, value]

/-- `want_types` checks the value at each position against the type at that position. -/
theorem want_types_ok {self : opt.wf.Ctx} {vs : Slice ssa.ValId} {ts : Slice ssa.ValType}
    {message : Str} (h : opt.wf.Ctx.want_types self vs ts message = ok (.Ok ())) :
    ∀ (i : Nat) (v : ssa.ValId) (t : ssa.ValType), vs.val[i]? = some v → ts.val[i]? = some t →
      TyIs self.f v t := by
  unfold opt.wf.Ctx.want_types at h
  obtain ⟨⟨k, bad⟩, hloop, h⟩ := (bind_eq_ok _ _ _).mp h
  unfold opt.wf.Ctx.want_types_loop at hloop
  have post := BeamcProofs.Opt.Extracted.loop_partial
    (fun ((k1, bad1) : Usize × Bool) => opt.wf.Ctx.want_types_loop.body vs ts self.f.val_types k1 bad1)
    (fun x => (x.2 = false → ∀ i : Nat, i < x.1.val → ∀ v t, vs.val[i]? = some v →
        ts.val[i]? = some t → TyIs self.f v t) ∧
      (x.2 = true → ∀ v t, vs.val[x.1.val]? = some v → ts.val[x.1.val]? = some t → ¬ TyIs self.f v t))
    (fun y => (y.2 = false → ∀ i : Nat, i < vs.val.length → ∀ v t, vs.val[i]? = some v →
        ts.val[i]? = some t → TyIs self.f v t) ∧
      (y.2 = true → ∀ v t, vs.val[y.1.val]? = some v → ts.val[y.1.val]? = some t → ¬ TyIs self.f v t))
    ?_ (0#usize, false) ⟨by intro _ i hi; simp at hi, by intro h; cases h⟩ (k, bad) hloop
  · cases bad
    · intro i v t hv ht
      exact post.1 rfl i (List.getElem?_eq_some_iff.mp hv).1 v t hv ht
    · exfalso
      obtain ⟨vi, hvi, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨vt, hvt, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨r1, v1⟩ := sidx_ok _ _ _ hvi
      obtain ⟨r2, v2⟩ := sidx_ok _ _ _ hvt
      have typed : TyIs self.f vi vt := by
        unfold opt.wf.Ctx.want_type at h
        peel_try vt' hvt'
        obtain ⟨b, hb, h⟩ := (bind_eq_ok _ _ _).mp h
        cases b
        · simp [bind_eq_ok] at h
        · cases valType_eq_true hb
          exact ty_ok hvt'
      exact post.2 rfl vi vt (by rw [List.getElem?_eq_getElem r1, v1])
        (by rw [List.getElem?_eq_getElem r2, v2]) typed
  · rintro ⟨k, bad⟩ ⟨good, badWhy⟩
    dsimp only at good badWhy ⊢
    refine ⟨fun y hy => ?_, fun x' hx' => ?_⟩
    · simp only [opt.wf.Ctx.want_types_loop.body] at hy
      split at hy
      · split at hy
        · rename_i isBad
          have same : (k, bad) = y := by simpa using hy
          subst same
          exact ⟨fun hb => by simp_all, badWhy⟩
        · obtain ⟨vi, _, hy⟩ := (bind_eq_ok _ _ _).mp hy
          obtain ⟨value, _, hy⟩ := (bind_eq_ok _ _ _).mp hy
          split at hy
          · simp at hy
          · obtain ⟨_, _, hy⟩ := (bind_eq_ok _ _ _).mp hy
            obtain ⟨_, _, hy⟩ := (bind_eq_ok _ _ _).mp hy
            obtain ⟨b, _, hy⟩ := (bind_eq_ok _ _ _).mp hy
            split at hy
            · simp at hy
            · obtain ⟨_, _, hy⟩ := (bind_eq_ok _ _ _).mp hy
              simp at hy
      · rename_i outside
        have same : (k, bad) = y := by simpa using hy
        subst same
        exact ⟨fun hb i hi v t hv ht => good hb i (by simp at outside; omega) v t hv ht, badWhy⟩
    · simp only [opt.wf.Ctx.want_types_loop.body] at hx'
      split at hx'
      · split at hx'
        · simp at hx'
        · rename_i notBad
          simp only [Bool.not_eq_true] at notBad
          subst notBad
          obtain ⟨vi, hvi, hx'⟩ := (bind_eq_ok _ _ _).mp hx'
          obtain ⟨value, hvalue, hx'⟩ := (bind_eq_ok _ _ _).mp hx'
          obtain ⟨r1, v1⟩ := sidx_ok _ _ _ hvi
          have atK : vs.val[k.val]? = some vi := by rw [List.getElem?_eq_getElem r1, v1]
          split at hx'
          · rename_i outRange
            have step : x' = (k, true) := by simpa using hx'.symm
            subst step
            refine ⟨fun h => by simp at h, fun _ v t hv _ typed => ?_⟩
            cases (Option.some.inj (atK.symm.trans hv))
            have inside := (List.getElem?_eq_some_iff.mp typed).1
            rw [← cast_val hvalue] at inside
            simp at outRange
            omega
          · obtain ⟨vt, hvt, hx'⟩ := (bind_eq_ok _ _ _).mp hx'
            obtain ⟨vt1, hvt1, hx'⟩ := (bind_eq_ok _ _ _).mp hx'
            obtain ⟨b, hb, hx'⟩ := (bind_eq_ok _ _ _).mp hx'
            obtain ⟨r2, v2⟩ := sidx_ok _ _ _ hvt1
            have atT : ts.val[k.val]? = some vt1 := by rw [List.getElem?_eq_getElem r2, v2]
            have typedK : TyIs self.f vi vt := read_type hvalue hvt
            split at hx'
            · rename_i differs
              subst differs
              have step : x' = (k, true) := by simpa using hx'.symm
              subst step
              refine ⟨fun h => by simp at h, fun _ v t hv ht typed => ?_⟩
              cases (Option.some.inj (atK.symm.trans hv))
              cases (Option.some.inj (atT.symm.trans ht))
              exact valType_ne_true hb (Option.some.inj (typedK.symm.trans typed))
            · rename_i same
              simp only [Bool.not_eq_true] at same
              subst same
              obtain ⟨k1, hk1, hx'⟩ := (bind_eq_ok _ _ _).mp hx'
              have step : x' = (k1, false) := by simpa using hx'.symm
              subst step
              have next := add1_ok _ _ hk1
              have eq := valType_ne_false hb
              refine ⟨fun _ i hi v t hv ht => ?_, fun h => by simp at h⟩
              by_cases last : i = k.val
              · subst last
                cases (Option.some.inj (atK.symm.trans hv))
                cases (Option.some.inj (atT.symm.trans ht))
                rw [← eq]
                exact typedK
              · exact good rfl i (by simp only at hi; omega) v t hv ht
      · simp at hx'

/-- A type read from the `val_types` slice at a cast id is that id's type. -/
theorem read_type_slice {f : ssa.SsaFunction} {v : ssa.ValId} {i : Usize} {t : ssa.ValType}
    (cast : lift (UScalar.cast .Usize v) = ok i)
    (read : Slice.index_usize (alloc.vec.Vec.deref f.val_types) i = ok t) : TyIs f v t := by
  obtain ⟨range, value⟩ := sidx_ok _ _ _ read
  simp only [BeamcProofs.Ssa.deref_val] at range value
  unfold TyIs
  rw [← cast_val cast, List.getElem?_eq_getElem range, value]

/-- `all_call_args_match` compares each argument's type with the parameter type. -/
theorem call_args_ok {f : ssa.SsaFunction} {args : Slice ssa.ValId} {expected : Slice ssa.ValType}
    {fid : U32}
    (h : opt.wf.all_call_args_match (alloc.vec.Vec.deref f.val_types) args expected fid =
      ok (.Ok true)) :
    ∀ (i : Nat) (a : ssa.ValId) (t : ssa.ValType), args.val[i]? = some a → expected.val[i]? = some t →
      TyIs f a t := by
  unfold opt.wf.all_call_args_match at h
  obtain ⟨⟨valid, same⟩, hloop, h⟩ := (bind_eq_ok _ _ _).mp h
  cases valid
  · simp [bind_eq_ok] at h
  have sameTrue : same = true := by simpa using h
  subst sameTrue
  unfold opt.wf.all_call_args_match_loop at hloop
  have post := BeamcProofs.Opt.Extracted.loop_partial
    (fun ((k1, valid1, matches1) : Usize × Bool × Bool) =>
      opt.wf.all_call_args_match_loop.body (alloc.vec.Vec.deref f.val_types) args expected k1 valid1 matches1)
    (fun x => x.2.1 = true → x.2.2 = true → ∀ i : Nat, i < x.1.val → ∀ a t,
      args.val[i]? = some a → expected.val[i]? = some t → TyIs f a t)
    (fun y => y.1 = true → y.2 = true → ∀ i : Nat, i < args.val.length → ∀ a t,
      args.val[i]? = some a → expected.val[i]? = some t → TyIs f a t)
    ?_ (0#usize, true, true) (by intro _ _ i hi; simp at hi) (true, true) hloop rfl rfl
  · intro i a t ha ht
    exact post i (List.getElem?_eq_some_iff.mp ha).1 a t ha ht
  · rintro ⟨k, valid, same⟩ hinv
    refine ⟨fun y hy => ?_, fun x' hx' => ?_⟩
    · simp only [opt.wf.all_call_args_match_loop.body] at hy
      split at hy
      · split at hy
        · simp [bind_eq_ok] at hy
        · rename_i notValid
          have same' : (valid, same) = y := by simpa using hy
          subst same'
          intro hv
          simp_all
      · rename_i outside
        have same' : (valid, same) = y := by simpa using hy
        subst same'
        intro hv hm i hi a t ha ht
        exact hinv hv hm i (by simp at outside; simp only; omega) a t ha ht
    · simp only [opt.wf.all_call_args_match_loop.body] at hx'
      split at hx'
      · split at hx'
        · rename_i isValid
          obtain ⟨vi, hvi, hx'⟩ := (bind_eq_ok _ _ _).mp hx'
          obtain ⟨arg, harg, hx'⟩ := (bind_eq_ok _ _ _).mp hx'
          obtain ⟨⟨valid1, same1⟩, hpair, hx'⟩ := (bind_eq_ok _ _ _).mp hx'
          obtain ⟨k1, hk1, hx'⟩ := (bind_eq_ok _ _ _).mp hx'
          have step : x' = (k1, valid1, same1) := by simpa using hx'.symm
          subst step
          have next := add1_ok _ _ hk1
          obtain ⟨r1, v1⟩ := sidx_ok _ _ _ hvi
          have atK : args.val[k.val]? = some vi := by rw [List.getElem?_eq_getElem r1, v1]
          intro hv1 hs1 i hi a t ha ht
          simp only at hv1 hs1 hi
          split at hpair
          · have := Result.ok_injective hpair
            simp only [Prod.mk.injEq] at this
            simp_all
          · obtain ⟨vt, hvt, hpair⟩ := (bind_eq_ok _ _ _).mp hpair
            obtain ⟨vt1, hvt1, hpair⟩ := (bind_eq_ok _ _ _).mp hpair
            obtain ⟨b, hb, hpair⟩ := (bind_eq_ok _ _ _).mp hpair
            obtain ⟨b1, hb1, hpair⟩ := (bind_eq_ok _ _ _).mp hpair
            have pairEq := Result.ok_injective hpair
            simp only [Prod.mk.injEq] at pairEq
            obtain ⟨rfl, rfl⟩ := pairEq
            obtain ⟨r2, v2⟩ := sidx_ok _ _ _ hvt1
            have atT : expected.val[k.val]? = some vt1 := by rw [List.getElem?_eq_getElem r2, v2]
            cases b
            · have b1eq : b1 = same := by simpa using hb1.symm
              subst b1eq
              by_cases last : i = k.val
              · subst last
                cases Option.some.inj (atK.symm.trans ha)
                cases Option.some.inj (atT.symm.trans ht)
                rw [← valType_ne_false hb]
                exact read_type_slice harg hvt
              · exact hinv isValid hs1 i (by simp only at hi ⊢; omega) a t ha ht
            · have : b1 = false := by simpa using hb1.symm
              rw [this] at hs1
              cases hs1
        · simp at hx'
      · simp at hx'

/-- `callee` checks the callee's parameter types. -/
theorem callee_ok {self : opt.wf.Ctx} {c : ssa.FuncId} {args : Slice ssa.ValId}
    (h : opt.wf.Ctx.callee self c args = ok (.Ok ())) :
    ∃ g, self.p.functions.val[c.val]? = some g ∧ List.Forall₂ (TyIs self.f) args.val g.param_types.val := by
  unfold opt.wf.Ctx.callee at h
  obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
  dsimp only at h
  split at h
  · simp [bind_eq_ok] at h
  obtain ⟨i2, hi2, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨g, hg, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨range, value⟩ := vidx_ok _ _ _ hg
  have index : i2.val = c.val := cast_val hi2
  refine ⟨g, by rw [← index, List.getElem?_eq_getElem range, value], ?_⟩
  split at h
  · simp [bind_eq_ok] at h
  rename_i lengths
  peel_try same hsame
  cases same
  · simp [bind_eq_ok] at h
  refine forall₂_of_getElem? (by simp at lengths; simpa [eq_comm] using lengths) ?_
  intro i a t ha ht
  exact call_args_ok hsame i a t ha (by simpa using ht)

/-- `edge` checks each block argument against the matching block parameter's type. -/
theorem edge_ok {self : opt.wf.Ctx} {target : ssa.BlockId} {args : Slice ssa.ValId}
    (h : opt.wf.Ctx.edge self target args = ok (.Ok ())) : EdgeTyped self.f target args.val := by
  unfold opt.wf.Ctx.edge at h
  obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
  dsimp only at h
  split at h
  · simp [bind_eq_ok] at h
  obtain ⟨blk, hblk, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨range, value⟩ := vidx_ok _ _ _ hblk
  have index : i.val = target.val := by
    have cast : UScalar.cast .Usize target = i := Result.ok_injective hi
    rw [← cast]
    exact BeamcProofs.Ssa.cast_usize target
  refine ⟨blk, by rw [← index, List.getElem?_eq_getElem range, value], ?_⟩
  split at h
  · simp [bind_eq_ok] at h
  rename_i lengths
  obtain ⟨⟨valid, good⟩, hloop, h⟩ := (bind_eq_ok _ _ _).mp h
  cases valid
  · simp [bind_eq_ok] at h
  cases good
  · simp [bind_eq_ok] at h
  unfold opt.wf.Ctx.edge_loop at hloop
  have post := BeamcProofs.Opt.Extracted.loop_partial
    (fun ((k1, valid1, ok2) : Usize × Bool × Bool) =>
      opt.wf.Ctx.edge_loop.body self.f.val_types args blk.params k1 valid1 ok2)
    (fun x => x.2.1 = true → x.2.2 = true → ∀ i : Nat, i < x.1.val → ∀ a q,
      args.val[i]? = some a → blk.params.val[i]? = some q → ∃ t, TyIs self.f a t ∧ TyIs self.f q t)
    (fun y => y.1 = true → y.2 = true → ∀ i : Nat, i < blk.params.val.length → ∀ a q,
      args.val[i]? = some a → blk.params.val[i]? = some q → ∃ t, TyIs self.f a t ∧ TyIs self.f q t)
    ?_ (0#usize, true, true) (by intro _ _ i hi; simp at hi) (true, true) hloop rfl rfl
  · refine forall₂_of_getElem? (by simp at lengths; simpa [eq_comm] using lengths) ?_
    intro i a q ha hq
    exact post i (List.getElem?_eq_some_iff.mp hq).1 a q ha hq
  · rintro ⟨k, valid, good⟩ hinv
    refine ⟨fun y hy => ?_, fun x' hx' => ?_⟩
    · simp only [opt.wf.Ctx.edge_loop.body] at hy
      split at hy
      · split at hy
        · simp [bind_eq_ok] at hy
        · have same' : (valid, good) = y := by simpa using hy
          subst same'
          intro hv
          simp_all
      · rename_i outside
        have same' : (valid, good) = y := by simpa using hy
        subst same'
        intro hv hm i hi a q ha hq
        exact hinv hv hm i (by simp at outside; simp only; omega) a q ha hq
    · simp only [opt.wf.Ctx.edge_loop.body] at hx'
      split at hx'
      · split at hx'
        · rename_i isValid
          obtain ⟨vi, hvi, hx'⟩ := (bind_eq_ok _ _ _).mp hx'
          obtain ⟨arg, harg, hx'⟩ := (bind_eq_ok _ _ _).mp hx'
          obtain ⟨vi1, hvi1, hx'⟩ := (bind_eq_ok _ _ _).mp hx'
          obtain ⟨param, hparam, hx'⟩ := (bind_eq_ok _ _ _).mp hx'
          obtain ⟨⟨valid1, good1⟩, hpair, hx'⟩ := (bind_eq_ok _ _ _).mp hx'
          obtain ⟨k1, hk1, hx'⟩ := (bind_eq_ok _ _ _).mp hx'
          have step : x' = (k1, valid1, good1) := by simpa using hx'.symm
          subst step
          have next := add1_ok _ _ hk1
          obtain ⟨r1, v1⟩ := sidx_ok _ _ _ hvi
          obtain ⟨r2, v2⟩ := vidx_ok _ _ _ hvi1
          have atA : args.val[k.val]? = some vi := by rw [List.getElem?_eq_getElem r1, v1]
          have atP : blk.params.val[k.val]? = some vi1 := by rw [List.getElem?_eq_getElem r2, v2]
          intro hv1 hs1 i hi a q ha hq
          simp only at hv1 hs1 hi
          split at hpair
          · have := Result.ok_injective hpair
            simp only [Prod.mk.injEq] at this
            simp_all
          · split at hpair
            · have := Result.ok_injective hpair
              simp only [Prod.mk.injEq] at this
              simp_all
            · obtain ⟨vt, hvt, hpair⟩ := (bind_eq_ok _ _ _).mp hpair
              obtain ⟨vt1, hvt1, hpair⟩ := (bind_eq_ok _ _ _).mp hpair
              obtain ⟨b, hb, hpair⟩ := (bind_eq_ok _ _ _).mp hpair
              obtain ⟨b1, hb1, hpair⟩ := (bind_eq_ok _ _ _).mp hpair
              have pairEq := Result.ok_injective hpair
              simp only [Prod.mk.injEq] at pairEq
              obtain ⟨rfl, rfl⟩ := pairEq
              cases b
              · have b1eq : b1 = good := by simpa using hb1.symm
                subst b1eq
                by_cases last : i = k.val
                · subst last
                  cases Option.some.inj (atA.symm.trans ha)
                  cases Option.some.inj (atP.symm.trans hq)
                  refine ⟨vt, read_type harg hvt, ?_⟩
                  rw [valType_ne_false hb]
                  exact read_type hparam hvt1
                · exact hinv isValid hs1 i (by simp only at hi ⊢; omega) a q ha hq
              · have : b1 = false := by simpa using hb1.symm
                rw [this] at hs1
                cases hs1
        · simp at hx'
      · simp at hx'


/-- A failed `!=` test on lengths is an equality. -/
theorem eq_of_not_bne {a b : Usize} (h : ¬ (a != b) = true) : a = b := by
  by_contra hne
  exact h (bne_iff_ne.mpr hne)

/-- A one-element vector read at index 0. -/
theorem singleton_of {ds : alloc.vec.Vec ssa.ValId} {vi : ssa.ValId}
    (len : alloc.vec.Vec.len ds = 1#usize)
    (read : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.ValId) ds 0#usize = ok vi) :
    ds.val = [vi] := by
  obtain ⟨_, value⟩ := vidx_ok _ _ _ read
  have count : ds.val.length = 1 := by
    have := congrArg UScalar.val len
    simpa using this
  rcases hds : ds.val with _ | ⟨a, _ | ⟨b, rest⟩⟩ <;> simp_all

/-- A one-element slice, by its length. -/
theorem slice_one {ds : Slice ssa.ValId} (len : Slice.len ds = 1#usize) : ∃ d, ds.val = [d] := by
  have count : ds.val.length = 1 := by
    have := congrArg UScalar.val len
    simpa using this
  rcases hds : ds.val with _ | ⟨a, _ | ⟨b, rest⟩⟩ <;> simp_all

/-- `one_truth`: exactly one destination, of type `Bool` or `Term`. -/
theorem one_truth_ok {self : opt.wf.Ctx} {ds : Slice ssa.ValId}
    (h : opt.wf.Ctx.one_truth self ds = ok (.Ok ())) :
    ∃ d, ds.val = [d] ∧ (TyIs self.f d .Bool ∨ TyIs self.f d .Term) := by
  unfold opt.wf.Ctx.one_truth at h
  dsimp only at h
  split at h
  · simp [bind_eq_ok] at h
  rename_i len
  obtain ⟨d, hd⟩ := slice_one (eq_of_not_bne len)
  obtain ⟨vi, hvi, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, rfl⟩ := sidx_ok _ _ _ hvi
  refine ⟨d, hd, ?_⟩
  simp only [hd] at h
  peel_try t ht
  peel_bool b hb
  · exact .inl (valType_ne_false hb ▸ ty_ok ht)
  · peel_bool b1 hb1
    exact .inr (valType_ne_false hb1 ▸ ty_ok ht)

/-- `guard_result`: no destination, or one of type `Bool` or `Term`. -/
theorem guard_result_ok {self : opt.wf.Ctx} {ds : Slice ssa.ValId}
    (h : opt.wf.Ctx.guard_result self ds = ok (.Ok ())) :
    ds.val = [] ∨ ∃ d, ds.val = [d] ∧ (TyIs self.f d .Bool ∨ TyIs self.f d .Term) := by
  unfold opt.wf.Ctx.guard_result at h
  obtain ⟨b, hb, h⟩ := (bind_eq_ok _ _ _).mp h
  cases b
  · exact .inr (one_truth_ok (by simpa using h))
  · left
    simp only [core.slice.Slice.is_empty] at hb
    simpa using hb

/-- `terms dsts 1`: exactly one destination, of type `Term`. -/
theorem terms_one_ok {self : opt.wf.Ctx} {ds : Slice ssa.ValId}
    (h : opt.wf.Ctx.terms self ds 1#usize = ok (.Ok ())) :
    ∃ d, ds.val = [d] ∧ TyIs self.f d .Term := by
  unfold opt.wf.Ctx.terms at h
  dsimp only at h
  split at h
  · simp [bind_eq_ok] at h
  rename_i len
  obtain ⟨d, hd⟩ := slice_one (eq_of_not_bne len)
  exact ⟨d, hd, want_all_ok h d (by simp [hd])⟩

/-- `want_type` checks the value's type. -/
theorem want_type_ok {self : opt.wf.Ctx} {v : ssa.ValId} {t : ssa.ValType} {message : Str}
    (h : opt.wf.Ctx.want_type self v t message = ok (.Ok ())) : TyIs self.f v t := by
  unfold opt.wf.Ctx.want_type at h
  peel_try vt hvt
  obtain ⟨b, hb, h⟩ := (bind_eq_ok _ _ _).mp h
  cases b
  · obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    simp at h
  · cases valType_eq_true hb
    exact ty_ok hvt

/-- `terms dsts n`: exactly `n` destinations, all of type `Term`. -/
theorem terms_ok {self : opt.wf.Ctx} {ds : Slice ssa.ValId} {n : Usize}
    (h : opt.wf.Ctx.terms self ds n = ok (.Ok ())) :
    ds.val.length = n.val ∧ AllTy self.f ds.val .Term := by
  unfold opt.wf.Ctx.terms at h
  dsimp only at h
  split at h
  · simp [bind_eq_ok] at h
  rename_i len
  refine ⟨?_, want_all_ok h⟩
  have := congrArg UScalar.val (eq_of_not_bne len)
  simpa using this

/-- `one_result dsts t`: exactly one destination, of type `t`. -/
theorem one_result_ok {self : opt.wf.Ctx} {ds : Slice ssa.ValId} {t : ssa.ValType}
    (h : opt.wf.Ctx.one_result self ds t = ok (.Ok ())) :
    ∃ d, ds.val = [d] ∧ TyIs self.f d t := by
  unfold opt.wf.Ctx.one_result at h
  dsimp only at h
  split at h
  · simp [bind_eq_ok] at h
  rename_i len
  obtain ⟨d, hd⟩ := slice_one (eq_of_not_bne len)
  obtain ⟨vi, hvi, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, rfl⟩ := sidx_ok _ _ _ hvi
  refine ⟨d, hd, ?_⟩
  simp only [hd] at h
  exact want_type_ok h

/-- `prim_results` (complete since M1b) is `primRule`. The `MapGetElements` count
(`args.length - 1`) is not needed by the typing and not restated. -/
theorem prim_results_ok {self : opt.wf.Ctx} {op : ssa.PrimOp} {ds xs : Slice ssa.ValId}
    (h : opt.wf.Ctx.prim_results self op ds xs = ok (.Ok ())) :
    (primRule op).Typed self.f xs.val ds.val := by
  cases op <;> simp only [opt.wf.Ctx.prim_results] at h <;> simp only [primRule, ResultRule.Typed]
  case MapGetElements =>
    obtain ⟨b, hb, h⟩ := (bind_eq_ok _ _ _).mp h
    cases b
    · simp only [Bool.false_eq_true, ite_false] at h
      obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
      refine ⟨?_, (terms_ok h).2⟩
      simp only [core.slice.Slice.is_empty] at hb
      intro empty
      simp [empty] at hb
    · simp only [ite_true] at h
      obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
      simp at h
  case NifStart =>
    obtain ⟨b, hb, h⟩ := (bind_eq_ok _ _ _).mp h
    simp only [core.slice.Slice.is_empty] at hb
    cases b
    · simp only [Bool.false_eq_true, ite_false] at h
      have nonempty : xs.val ≠ [] := by
        intro empty
        simp [empty] at hb
      simp only [nonempty, ite_false]
      exact one_truth_ok h
    · simp only [ite_true] at h
      have empty : xs.val = [] := by simpa using hb
      simp only [empty, ite_true]
      exact List.eq_nil_of_length_eq_zero (by simpa using (terms_ok h).1)
  all_goals first
    | exact guard_result_ok h
    | exact one_result_ok h
    | (obtain ⟨len, all⟩ := terms_ok h
       exact ⟨by simpa using len, all⟩)

/-! ## The row rules -/

/-- Shared shape of the arithmetic rows. -/
theorem arith_row {self : opt.wf.Ctx} {d l r : ssa.ValId} {t : ssa.ValType}
    (ht : opt.wf.Ctx.ty self d = ok (.Ok t)) (hb : opt.wf.Ctx.int_like self t = ok true)
    (h1 : opt.wf.Ctx.want self l t = ok (.Ok ())) (h2 : opt.wf.Ctx.want self r t = ok (.Ok ())) :
    ∃ t, IntLike t ∧ TyIs self.f d t ∧ TyIs self.f l t ∧ TyIs self.f r t :=
  ⟨t, int_like_ok hb, ty_ok ht, want_ok h1, want_ok h2⟩

/-- **The instruction rule.** A row accepted by `Ctx.instr` satisfies `RowTyped`. -/
theorem instr_typed {p : ssa.SsaProgram} {f : ssa.SsaFunction} {fid : U32} {ins : ssa.SsaInstr}
    (h : opt.wf.Ctx.instr ⟨p, f, fid⟩ ins = ok (.Ok ())) : RowTyped (sigsOf p) f ins := by
  cases ins with
  | ConstSmall d v =>
    unfold_row
    peel_try t ht
    peel_bool b hb
    exact ⟨t, int_like_ok hb, ty_ok ht⟩
  | ConstAtom d a =>
    unfold_row
    peel_try u hu
    exact want_ok hu
  | ConstNil d =>
    unfold_row
    peel_try u hu
    exact want_ok hu
  | ConstFloatBits d bits =>
    unfold_row
    peel_try t ht
    peel_bool b hb
    · exact .inl (valType_ne_false hb ▸ ty_ok ht)
    · peel_bool b1 hb1
      exact .inr (valType_ne_false hb1 ▸ ty_ok ht)
  | BoxI64 d src =>
    unfold_row
    peel_try u1 h1
    peel_try u2 h2
    exact ⟨want_ok h1, want_ok h2⟩
  | UnboxI64 d src fb =>
    unfold_row
    peel_try us hs
    peel_try u1 h1
    peel_try u2 h2
    exact ⟨want_ok h1, want_ok h2⟩
  | Add d l r fl | Sub d l r fl | Mul d l r fl =>
    rcases fl with _ | fb
    · unfold_row
      peel_try t ht
      peel_bool b hb
      peel_try u1 h1
      peel_try u2 h2
      exact arith_row ht hb h1 h2
    · unfold_row
      peel_try us hs
      peel_try t ht
      peel_bool b hb
      peel_try u1 h1
      peel_try u2 h2
      exact arith_row ht hb h1 h2
  | IntDiv d l r fb | IntRem d l r fb =>
    unfold_row
    peel_try us hs
    peel_try t ht
    peel_bool b hb
    peel_try u1 h1
    peel_try u2 h2
    exact arith_row ht hb h1 h2
  | CmpEq d l r | CmpLt d l r =>
    unfold_row
    peel_try t ht
    peel_bool b hb
    · -- the result is `Bool`
      peel_try lt hlt
      peel_bool b2 hb2
      peel_try u hu
      exact ⟨.inl (valType_ne_false hb ▸ ty_ok ht), lt, valType_eq_false hb2, ty_ok hlt, want_ok hu⟩
    · peel_bool b1 hb1
      peel_try lt hlt
      peel_bool b2 hb2
      peel_try u hu
      exact ⟨.inr (valType_ne_false hb1 ▸ ty_ok ht), lt, valType_eq_false hb2, ty_ok hlt, want_ok hu⟩
  | MakeTuple d es _ =>
    unfold_row
    peel_try u1 h1
    peel_try u2 h2
    exact ⟨want_ok h1, by simpa using want_all_ok h2⟩
  | TupleGet d tup _ =>
    unfold_row
    peel_try u1 h1
    peel_try u2 h2
    exact ⟨want_ok h1, want_ok h2⟩
  | MakeCons d hd tl =>
    unfold_row
    peel_try u1 h1
    peel_try u2 h2
    peel_try u3 h3
    exact ⟨want_ok h1, want_ok h2, want_ok h3⟩
  | ConsHead d l | ConsTail d l =>
    unfold_row
    peel_try u1 h1
    peel_try u2 h2
    exact ⟨want_ok h1, want_ok h2⟩
  | CallBif d m n xs exc =>
    rcases exc with _ | fb
    · unfold_row
      peel_try u1 h1
      peel_try u2 h2
      exact ⟨want_ok h1, by simpa using want_all_ok h2⟩
    · unfold_row
      peel_try us hs
      peel_try u1 h1
      peel_try u2 h2
      exact ⟨want_ok h1, by simpa using want_all_ok h2⟩
  | CallApply d m n xs exc =>
    rcases exc with _ | fb
    · unfold_row
      peel_try u1 h1
      peel_try u2 h2
      peel_try u3 h3
      peel_try u4 h4
      exact ⟨want_ok h1, want_ok h2, want_ok h3, by simpa using want_all_ok h4⟩
    · unfold_row
      peel_try us hs
      peel_try u1 h1
      peel_try u2 h2
      peel_try u3 h3
      peel_try u4 h4
      exact ⟨want_ok h1, want_ok h2, want_ok h3, by simpa using want_all_ok h4⟩
  | CallFun d g xs exc =>
    rcases exc with _ | fb
    · unfold_row
      peel_try u1 h1
      peel_try u2 h2
      peel_try u3 h3
      exact ⟨want_ok h1, want_ok h2, by simpa using want_all_ok h3⟩
    · unfold_row
      peel_try us hs
      peel_try u1 h1
      peel_try u2 h2
      peel_try u3 h3
      exact ⟨want_ok h1, want_ok h2, by simpa using want_all_ok h3⟩
  | Send d pid msg _ =>
    unfold_row
    peel_try u1 h1
    peel_try u2 h2
    peel_try u3 h3
    exact ⟨want_ok h1, want_ok h2, want_ok h3⟩
  | MakeFun d c free =>
    unfold_row
    peel_try u1 h1
    peel_try u2 h2
    exact ⟨want_ok h1, by simpa using want_all_ok h2⟩
  | RecvPeek d hm =>
    unfold_row
    peel_try u1 h1
    peel_try t ht
    peel_bool b hb
    · exact ⟨want_ok h1, .inl (valType_ne_false hb ▸ ty_ok ht)⟩
    · peel_bool b1 hb1
      exact ⟨want_ok h1, .inr (valType_ne_false hb1 ▸ ty_ok ht)⟩
  | ConstLiteral d lit =>
    unfold_row
    peel_try u1 h1
    exact want_ok h1
  | CallDirect ds c xs exc =>
    rcases exc with _ | fb
    · unfold_row
      peel_try uc hc
      obtain ⟨g, atG, argsTyped⟩ := callee_ok hc
      obtain ⟨i1, hi1, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨g', hg', h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨range, value⟩ := vidx_ok _ _ _ hg'
      have same : g' = g := by
        have index : i1.val = c.val := cast_val hi1
        have : p.functions.val[c.val]? = some g' := by
          rw [← index, List.getElem?_eq_getElem range, value]
        exact Option.some.inj (this.symm.trans atG)
      subst same
      split at h
      · simp [bind_eq_ok] at h
      rename_i lengths
      peel_try uw hw
      refine ⟨⟨g'.param_types.val, by simp [sigsOf, atG], by simpa using argsTyped⟩,
        g'.ret_types.val, by simp [sigsOf, atG], ?_⟩
      refine forall₂_of_getElem? (by simp at lengths; simpa [eq_comm] using lengths) ?_
      intro i a t ha ht
      exact want_types_ok hw i a t (by simpa using ha) (by simpa using ht)
    · unfold_row
      peel_try us hs
      peel_try uc hc
      obtain ⟨g, atG, argsTyped⟩ := callee_ok hc
      obtain ⟨i1, hi1, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨g', hg', h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨range, value⟩ := vidx_ok _ _ _ hg'
      have same : g' = g := by
        have index : i1.val = c.val := cast_val hi1
        have : p.functions.val[c.val]? = some g' := by
          rw [← index, List.getElem?_eq_getElem range, value]
        exact Option.some.inj (this.symm.trans atG)
      subst same
      split at h
      · simp [bind_eq_ok] at h
      rename_i lengths
      peel_try uw hw
      refine ⟨⟨g'.param_types.val, by simp [sigsOf, atG], by simpa using argsTyped⟩,
        g'.ret_types.val, by simp [sigsOf, atG], ?_⟩
      refine forall₂_of_getElem? (by simp at lengths; simpa [eq_comm] using lengths) ?_
      intro i a t ha ht
      exact want_types_ok hw i a t (by simpa using ha) (by simpa using ht)
  | Prim ds op xs fl =>
    rcases fl with _ | fb
    all_goals unfold_row
    on_goal 2 => peel_try us hs
    all_goals
      peel_try u1 hd
      peel_try u2 hx
      cases op <;> dsimp only at h
      case IntBitOp bop =>
        split at h
        · simp [bind_eq_ok] at h
        split at h
        · simp [bind_eq_ok] at h
        rename_i len
        obtain ⟨vi, hvi, h⟩ := (bind_eq_ok _ _ _).mp h
        have single := singleton_of (eq_of_not_bne len) hvi
        peel_try w hw
        show PrimTyped _ _ _ _
        simp only [PrimTyped, PrimArgsTyped, primResultTypes, single]
        refine ⟨?_, .cons (want_ok hw) .nil⟩
        clear * - h
        cases (‹ssa.IntBitOp›) <;> dsimp only at h
        all_goals
          repeat (split at h; · simp [bind_eq_ok] at h)
          peel_try wa hwa
          simpa using want_all_ok hwa
      case FloatFromTerm | FloatUnbox =>
        split at h
        · simp [bind_eq_ok] at h
        rename_i hlen
        peel_try wa hwa
        peel_try r hr
        show PrimTyped _ _ _ _
        simp only [PrimTyped, PrimArgsTyped, primResultTypes]
        exact ⟨⟨by simpa [Slice.len] using congrArg UScalar.val (eq_of_not_bne hlen),
            by simpa using want_all_ok hwa⟩,
          by simpa [alloc.vec.Vec.deref] using prim_results_ok hr⟩
      case FloatArith fop | FloatArithUnchecked fop =>
        cases (‹ssa.FloatOp›) <;> dsimp only at h
        all_goals
          simp only [bind_ok] at h
          split at h
          · simp [bind_eq_ok] at h
          rename_i hlen
          peel_try wa hwa
          peel_try r hr
          show PrimTyped _ _ _ _
          simp only [PrimTyped, PrimArgsTyped, primResultTypes]
          exact ⟨⟨by simpa [Slice.len] using congrArg UScalar.val (eq_of_not_bne hlen),
              by simpa using want_all_ok hwa⟩,
            by simpa [alloc.vec.Vec.deref] using prim_results_ok hr⟩
      case Bif ib m n =>
        clear * - h
        cases (‹ssa.InlineBif›) <;> dsimp only at h
        case TupleSize | ByteSize | BitSize | MathSqrt =>
          split at h
          · simp [bind_eq_ok] at h
          rename_i len
          obtain ⟨vi, hvi, h⟩ := (bind_eq_ok _ _ _).mp h
          have single := singleton_of (eq_of_not_bne len) hvi
          peel_try w hw
          show PrimTyped _ _ _ _
          simp only [PrimTyped, PrimArgsTyped, primResultTypes, single]
          exact ⟨trivial, .cons (want_ok hw) .nil⟩
        case Band | Bor | Bxor | Bsl | Bsr | Bnot =>
          split at h
          · simp [bind_eq_ok] at h
          rename_i len
          obtain ⟨vi, hvi, h⟩ := (bind_eq_ok _ _ _).mp h
          have single := singleton_of (eq_of_not_bne len) hvi
          peel_try w hw
          split at h
          · simp [bind_eq_ok] at h
          peel_try wa hwa
          show PrimTyped _ _ _ _
          simp only [PrimTyped, PrimArgsTyped, primResultTypes, single]
          exact ⟨by simpa using want_all_ok hwa, .cons (want_ok hw) .nil⟩
        all_goals
          peel_try r hr
          show PrimTyped _ _ _ _
          simp only [PrimTyped, PrimArgsTyped, primResultTypes]
          exact ⟨trivial, by simpa [alloc.vec.Vec.deref] using prim_results_ok hr⟩
      all_goals
        peel_try r hr
        show PrimTyped _ _ _ _
        simp only [PrimTyped, PrimArgsTyped, primResultTypes]
        exact ⟨trivial, by simpa [alloc.vec.Vec.deref] using prim_results_ok hr⟩
  | RecvWait _ _ | RecvRemove | RedsCheck _ | HeapCheck _ | Line _ => trivial

/-! ## The terminator rule -/

private theorem anyM_false {α : Type} {p : α → Result Bool} {items : List α}
    (run : List.anyM p items = ok false) : ∀ x ∈ items, p x = ok false := by
  induction items with
  | nil => intro _ member; cases member
  | cons head rest ih =>
    simp only [List.anyM] at run
    obtain ⟨first, firstRun, run⟩ := (bind_eq_ok _ _ _).mp run
    cases first
    · intro x member
      rcases List.mem_cons.mp member with rfl | inside
      · exact firstRun
      · exact ih run x inside
    · cases Result.ok_injective run

/-- Equal result-type vectors, as the tail-call check compares them. -/
theorem rets_ne_false {a b : alloc.vec.Vec ssa.ValType}
    (h : alloc.vec.partial_eq.PartialEqVec.ne ssa.ValType.Insts.CoreCmpPartialEqValType a b = ok false) :
    a.val = b.val := by
  simp only [alloc.vec.partial_eq.PartialEqVec.ne] at h
  split at h
  · rename_i lengths
    have pairs := anyM_false h
    change a.val.length = b.val.length at lengths
    apply List.ext_getElem lengths
    intro i left right
    have member : (a.val[i], b.val[i]) ∈ a.val.zip b.val := by
      rw [List.mem_iff_getElem]
      exact ⟨i, by simp [List.length_zip]; omega, by simp⟩
    have entry := pairs _ member
    generalize a.val[i] = x at entry
    generalize b.val[i] = y at entry
    cases x <;> cases y <;>
      simp_all [core.cmp.PartialEq.ne.default, ssa.ValType.Insts.CoreCmpPartialEqValType.eq,
        ssa.ValType.read_discriminant]
  · cases Result.ok_injective h

/-- The `Switch` loop checks every case edge, then the default edge. -/
theorem term_loop_ok {p : ssa.SsaProgram} {f : ssa.SsaFunction} {fid : U32}
    {cases : alloc.vec.Vec ssa.SwitchCase} {default : ssa.BlockId}
    {defaultArgs : alloc.vec.Vec ssa.ValId}
    (h : opt.wf.Ctx.term_loop p f fid cases default defaultArgs 0#usize = ok (.Ok ())) :
    (∀ c ∈ cases.val, EdgeTyped f c.target c.args.val) ∧ EdgeTyped f default defaultArgs.val := by
  unfold opt.wf.Ctx.term_loop at h
  have post := BeamcProofs.Opt.Extracted.loop_partial
    (fun k1 => opt.wf.Ctx.term_loop.body p f fid cases default defaultArgs k1)
    (fun (k : Usize) => ∀ i : Nat, i < k.val → ∀ c, cases.val[i]? = some c → EdgeTyped f c.target c.args.val)
    (fun y => y = .Ok () → (∀ i : Nat, i < cases.val.length → ∀ c, cases.val[i]? = some c →
      EdgeTyped f c.target c.args.val) ∧ EdgeTyped f default defaultArgs.val)
    ?_ 0#usize (by intro i hi; simp at hi) _ h rfl
  · refine ⟨fun c member => ?_, post.2⟩
    obtain ⟨i, hi, at_i⟩ := List.getElem_of_mem member
    exact post.1 i hi c (by rw [← at_i]; exact List.getElem?_eq_getElem hi)
  · intro k hinv
    refine ⟨fun y hy => ?_, fun k' hk' => ?_⟩
    · simp only [opt.wf.Ctx.term_loop.body] at hy
      split at hy
      · obtain ⟨sc, hsc, hy⟩ := (bind_eq_ok _ _ _).mp hy
        obtain ⟨r, hr, hy⟩ := (bind_eq_ok _ _ _).mp hy
        rcases r with _ | e
        · simp [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, bind_eq_ok] at hy
        · simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok] at hy
          intro hy'
          simp_all
      · rename_i outside
        obtain ⟨r, hr, hy⟩ := (bind_eq_ok _ _ _).mp hy
        rcases r with _ | e
        · simp [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hy
          subst hy
          intro _
          refine ⟨fun i hi c hc => hinv i (by simp at outside; omega) c hc, ?_⟩
          simpa using edge_ok hr
        · simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok] at hy
          intro hy'
          simp_all
    · simp only [opt.wf.Ctx.term_loop.body] at hk'
      split at hk'
      · obtain ⟨sc, hsc, hk'⟩ := (bind_eq_ok _ _ _).mp hk'
        obtain ⟨r, hr, hk'⟩ := (bind_eq_ok _ _ _).mp hk'
        rcases r with _ | e
        · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hk'
          obtain ⟨k1, hk1, hk'⟩ := (bind_eq_ok _ _ _).mp hk'
          have step : k' = k1 := by simpa using hk'.symm
          subst step
          have next := add1_ok _ _ hk1
          obtain ⟨range, value⟩ := vidx_ok _ _ _ hsc
          intro i hi c hc
          by_cases last : i = k.val
          · subst last
            rw [List.getElem?_eq_getElem range, ← value] at hc
            cases Option.some.inj hc
            simpa using edge_ok hr
          · exact hinv i (by omega) c hc
        · simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok] at hk'
      · obtain ⟨r, hr, hk'⟩ := (bind_eq_ok _ _ _).mp hk'
        rcases r with _ | e <;>
          simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok] at hk'

/-- **The terminator rule.** A terminator accepted by `Ctx.term` satisfies `TermTyped`. -/
theorem term_typed {p : ssa.SsaProgram} {f : ssa.SsaFunction} {fid : U32} {t : ssa.SsaTerm}
    (h : opt.wf.Ctx.term ⟨p, f, fid⟩ t = ok (.Ok ())) : TermTyped (sigsOf p) f t := by
  cases t with
  | Return vs =>
    simp only [opt.wf.Ctx.term] at h
    split at h
    · simp [bind_eq_ok] at h
    rename_i lengths
    peel_try u hu
    refine forall₂_of_getElem? (by simp at lengths; simpa using lengths) ?_
    intro i a t ha ht
    exact want_types_ok hu i a t (by simpa using ha) (by simpa using ht)
  | Jump target args =>
    simp only [opt.wf.Ctx.term] at h
    peel_try u hu
    show EdgeTyped f target args.val
    simpa using edge_ok hu
  | Branch c yes ys no ns =>
    simp only [opt.wf.Ctx.term] at h
    peel_try t ht
    peel_bool b hb
    · peel_try u1 h1
      peel_try u2 h2
      exact ⟨.inl (valType_ne_false hb ▸ ty_ok ht), by simpa using edge_ok h1, by simpa using edge_ok h2⟩
    · peel_bool b1 hb1
      peel_try u1 h1
      peel_try u2 h2
      exact ⟨.inr (valType_ne_false hb1 ▸ ty_ok ht), by simpa using edge_ok h1, by simpa using edge_ok h2⟩
  | TailCallDirect c xs =>
    simp only [opt.wf.Ctx.term] at h
    peel_try uc hc
    obtain ⟨g, atG, argsTyped⟩ := callee_ok hc
    obtain ⟨i1, hi1, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨g', hg', h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨range, value⟩ := vidx_ok _ _ _ hg'
    have same : g' = g := by
      have index : i1.val = c.val := cast_val hi1
      have : p.functions.val[c.val]? = some g' := by
        rw [← index, List.getElem?_eq_getElem range, value]
      exact Option.some.inj (this.symm.trans atG)
    subst same
    peel_bool b hb
    refine ⟨⟨g'.param_types.val, by simp [sigsOf, atG], by simpa using argsTyped⟩, ?_⟩
    simp [sigsOf, atG, rets_ne_false hb]
  | Raise k reason =>
    simp only [opt.wf.Ctx.term] at h
    peel_try u hu
    exact want_ok hu
  | Unreachable => trivial
  | Switch v kind cases d da =>
    simp only [opt.wf.Ctx.term] at h
    peel_try t ht
    exact term_loop_ok h
  | TailCallApply m n xs =>
    simp only [opt.wf.Ctx.term] at h
    peel_try u1 h1
    peel_try u2 h2
    peel_try u3 h3
    exact ⟨want_ok h1, want_ok h2, by simpa using want_all_ok h3⟩
  | TailCallFun g xs =>
    simp only [opt.wf.Ctx.term] at h
    peel_try u1 h1
    peel_try u2 h2
    exact ⟨want_ok h1, by simpa using want_all_ok h2⟩
  | TailCallBif m n xs =>
    simp only [opt.wf.Ctx.term] at h
    peel_try u1 h1
    show AllTy f xs.val .Term
    simpa using want_all_ok h1

/-! ## The function rule -/

/-- **`wf` acceptance gives `WfTyped`.** A function the production checker accepts satisfies
the typed row and terminator rules, with the program's signatures. -/
theorem wfTyped_of_check_function {p : ssa.SsaProgram} {index : Usize} {f : ssa.SsaFunction}
    (accepted : opt.wf.check_function p index = ok (.Ok ()))
    (found : p.functions.val[index.val]? = some f) : WfTyped (sigsOf p) f := by
  obtain ⟨actual, fetched, checks⟩ := BeamcProofs.Opt.Extracted.WellFormed.function_checks accepted
  cases Option.some.inj (fetched.symm.trans found)
  obtain ⟨entry, atEntry, count, params⟩ := checks.entry
  refine ⟨⟨entry, atEntry, forall₂_of_getElem? count ?_⟩, fun b blk atB => ?_⟩
  · intro i a t ha ht
    have h0 : 0 < f.blocks.val.length := (List.getElem?_eq_some_iff.mp atEntry).1
    have hEntryEq : f.blocks.val[0] = entry := (List.getElem?_eq_some_iff.mp atEntry).2
    have hi : i < entry.params.val.length := (List.getElem?_eq_some_iff.mp ha).1
    have hi' : i < f.param_types.val.length := (List.getElem?_eq_some_iff.mp ht).1
    obtain ⟨hv, hty⟩ := BeamcProofs.Ssa.check_entry_param_types_ok f h0 params i (by simpa [hEntryEq] using hi) hi'
    unfold TyIs
    simp only [hEntryEq] at hv hty
    have haEq : entry.params.val[i] = a := (List.getElem?_eq_some_iff.mp ha).2
    have htEq : f.param_types.val[i] = t := (List.getElem?_eq_some_iff.mp ht).2
    rw [List.getElem?_eq_getElem (by simpa [haEq] using hv)]
    simpa [haEq, htEq] using congrArg some hty
  · have inside := (List.getElem?_eq_some_iff.mp atB).1
    let i : Usize := UScalar.ofNatCore b (by
      have bound := f.blocks.property
      scalar_tac)
    have typing := checks.blocks i blk atB
    refine ⟨fun ins member => ?_, term_typed typing.terminator⟩
    obtain ⟨j, hj, at_j⟩ := List.getElem_of_mem member
    let jj : Usize := UScalar.ofNatCore j (by
      have bound := blk.instrs.property
      scalar_tac)
    exact instr_typed (typing.instructions jj ins (by rw [← at_j]; exact List.getElem?_eq_getElem hj))

/-- **`wf` acceptance of a program gives `WfTyped` for every function.** -/
theorem wfTyped_of_check_program {p : ssa.SsaProgram} {i : Nat} {f : ssa.SsaFunction}
    (accepted : opt.wf.check_program p = ok (.Ok ()))
    (found : p.functions.val[i]? = some f) : WfTyped (sigsOf p) f := by
  have inside := (List.getElem?_eq_some_iff.mp found).1
  let index : Usize := UScalar.ofNatCore i (by
    have bound := p.functions.property
    scalar_tac)
  exact wfTyped_of_check_function
    ((BeamcProofs.Opt.Extracted.WellFormed.program_checks accepted).1 index inside) found

end BeamcProofs.SsaSym
