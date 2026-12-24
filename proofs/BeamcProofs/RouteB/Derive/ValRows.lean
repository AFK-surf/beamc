import BeamcProofs.RouteB.Checker.DeriveFrame
import BeamcProofs.RouteB.Derive.ValVerdict

/-! # The four value rows keep the replay's invariant (DECIDE-SOUND (b); B3)

`row_type`, `row_type_inv`, `row_hdr` and `row_cmp`, read off the extraction. Each theorem opens its
row's body, turns the state reads into facts about words (`DeriveReads`) and closes with the verdict
of the test (`ValVerdict`). `row_type_inv` takes its premise from `Γ`'s value facts, which are
decisions of the run, so its operand has a value.
-/

namespace BeamcProofs.RouteB.Derive

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.Spec BeamcProofs.Sim BeamcProofs.Sim.ReprRules
open BeamcProofs.SsaSym (denote typeTestVal)
open BeamcProofs.SsaSym.Ext (absArena)
open BeamcProofs.SsaSym.W (WEnv)
open BeamcProofs.RouteB.Cut
open BeamcProofs.RouteB.Checker.MachInv (wArena PathVal)
open BeamcProofs.RouteB.Checker.JustifiesFrame

/-! ## Reading extracted conditions -/

/-- `peel_bind` that drops the equation it opened: a later `subst` would bring it back under the
name of the current one. Scoped: modules downstream have a `local` tactic of this name. -/
scoped syntax (name := pbTac) "pb " ident (" as " rcasesPat)? (" with " ident)? : tactic

macro_rules (kind := pbTac)
  | `(tactic| pb $h:ident as $p:rcasesPat with $e:ident) =>
    `(tactic| (replace $h:ident := (bind_eq_ok _ _ _).mp $h:ident
               obtain ⟨$p, $e:ident, $h:ident⟩ := $h:ident
               try dsimp only at $h:ident))
  | `(tactic| pb $h:ident as $p:rcasesPat) =>
    `(tactic| (replace $h:ident := (bind_eq_ok _ _ _).mp $h:ident
               obtain ⟨$p, _, $h:ident⟩ := $h:ident
               try dsimp only at $h:ident))
  | `(tactic| pb $h:ident) =>
    `(tactic| (replace $h:ident := (bind_eq_ok _ _ _).mp $h:ident
               obtain ⟨_, _, $h:ident⟩ := $h:ident
               try dsimp only at $h:ident))

/-- An `if` chain whose first two branches the extraction copied. -/
theorem dup_or {α} {p q : Prop} [Decidable p] [Decidable q] {A B : Result α} {x : α}
    (h : (if p then A else if q then A else B) = ok x) :
    ((p ∨ q) ∧ A = ok x) ∨ (¬ p ∧ ¬ q ∧ B = ok x) := by
  replace h := ite_ok h
  rcases h with ⟨hp, h⟩ | ⟨hp, h⟩
  · exact .inl ⟨.inl hp, h⟩
  · replace h := ite_ok h
    rcases h with ⟨hq, h⟩ | ⟨hq, h⟩
    · exact .inl ⟨.inr hq, h⟩
    · exact .inr ⟨hp, hq, h⟩

theorem guard_ok {p : Prop} [Decidable p] {X : Result Bool} (h : (if p then X else ok false) = ok true) :
    p ∧ X = ok true := by
  replace h := ite_ok h
  rcases h with ⟨hp, h⟩ | ⟨-, h⟩
  · exact ⟨hp, h⟩
  · cases Result.ok_injective h

theorem ite_bool {p : Prop} [Decidable p] {b : Bool} (h : (if p then ok true else ok false) = ok b) :
    b = true ↔ p := by
  replace h := ite_ok h
  rcases h with ⟨hp, h⟩ | ⟨hp, h⟩
  · exact ⟨fun _ => hp, fun _ => (Result.ok_injective h).symm⟩
  · exact ⟨fun e => by (rw [← Result.ok_injective h] at e; cases e), fun e => absurd e hp⟩

theorem ne_of_bne {a b : U32} (h : (a != b) = true) : a ≠ b := by
  first | exact bne_iff_ne.mp h | simpa using h

theorem deref_vals {α} (v : alloc.vec.Vec α) : (alloc.vec.Vec.deref v).val = v.val := by
  show (Slice.from v.val v.property).val = v.val
  rw [Slice.from_val]

theorem usize_next {a b : Usize} (h : a + 1#usize = ok b) : b.val = a.val + 1 := by
  have e := UScalar.add_equiv a 1#usize
  rw [h] at e
  exact e.2.1

theorem opType_val : (ssa_sym.ssa.OP_TYPE_TEST : U16).val = 100 := by
  unfold ssa_sym.ssa.OP_TYPE_TEST; rfl

theorem is_empty_ok {α} {s : Slice α} (h : core.slice.Slice.is_empty s = ok true) : s.val = [] := by
  simp only [core.slice.Slice.is_empty, Slice.len] at h
  ok_inj h
  simpa using h

theorem len_one {α} {s : Slice α} {x : α} (h1 : Slice.len s = 1#usize)
    (hx : Slice.index_usize s 0#usize = ok x) : s.val = [x] := by
  obtain ⟨hlt, he⟩ := BeamcCore.Opt.InterfProofs.sidx_ok _ _ _ hx
  have hl : s.val.length = 1 := by
    have := congrArg UScalar.val h1
    simpa [Slice.len] using this
  obtain ⟨y, hy⟩ := List.length_eq_one_iff.mp hl
  have : x = y := by rw [he]; simp [hy]
  rw [hy, this]

theorem has_val_mem {v : Slice (U32 × Bool)} {cond : U32} {b : Bool}
    (h : certcheck_derive.has_val v cond b = ok true) : (cond, b) ∈ v.val := by
  unfold certcheck_derive.has_val certcheck_derive.has_val_loop at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun (q : Bool × Usize) => q.1 = true → (cond, b) ∈ v.val)
    (fun (r : Bool) => r = true → (cond, b) ∈ v.val) ?_ ?_ _ _ (by intro e; cases e) h rfl
  · rintro ⟨f, i⟩ ⟨f', i'⟩ inv hb
    unfold certcheck_derive.has_val_loop.body at hb
    dsimp only at hb inv ⊢
    hsplit hb
    · hsplit hb
      · simp at hb
      pb hb as ⟨i2, b1⟩ with hx
      try simp only [uncurry_apply_pair] at hb
      pb hb as found1 with hf
      pb hb as i3
      ok_inj hb; obtain ⟨rfl, rfl⟩ := hb
      intro e
      obtain ⟨hlt, he⟩ := BeamcCore.Opt.InterfProofs.sidx_ok _ _ _ hx
      hsplit hf
      · ok_inj hf; subst hf
        have hc : i2 = cond := by assumption
        have hb' : b1 = b := by simpa using e
        subst hc; subst hb'
        rw [he]; exact List.getElem_mem hlt
      · ok_inj hf; subst hf; cases e
    · simp at hb
  · rintro ⟨f, i⟩ r inv hb
    unfold certcheck_derive.has_val_loop.body at hb
    dsimp only at hb inv ⊢
    hsplit hb
    · hsplit hb
      · ok_inj hb; subst hb; exact inv
      pb hb as ⟨i2, b1⟩
      try simp only [uncurry_apply_pair] at hb
      pb hb as found1
      pb hb as i3
      simp at hb
    · ok_inj hb; subst hb; exact inv

/-! ## Known bits of an operand's words -/

section Masks

variable {d : certcheck_derive.Dom} {x : BitVec 64}

theorem boxed_of (hx : (absD d).gam x) (h : certcheck_derive.mask_is d 3#u64 2#u64 = ok true) :
    x &&& 3#64 = 2#64 := by
  have e := mask_is_ok hx h
  have e1 : (2#u64 : U64).bv &&& (3#u64 : U64).bv = 2#64 := by decide
  rw [e1] at e; exact e

theorem not_boxed_of (hx : (absD d).gam x) (h : certcheck_derive.mask_not d 3#u64 2#u64 = ok true) :
    x &&& 3#64 ≠ 2#64 := by
  have e := mask_not_ok hx h
  have e1 : (2#u64 : U64).bv &&& (3#u64 : U64).bv = 2#64 := by decide
  rw [e1] at e; exact e

theorem imm_of (hx : (absD d).gam x) (h : certcheck_derive.mask_is d 3#u64 3#u64 = ok true) :
    x &&& 3#64 = 3#64 := by
  have e := mask_is_ok hx h
  have e1 : (3#u64 : U64).bv &&& (3#u64 : U64).bv = 3#64 := by decide
  rw [e1] at e; exact e

theorem m60 : (abi.HDR_SUBTAG_MASK : U64).bv = 60#64 := by unfold abi.HDR_SUBTAG_MASK; rfl

theorem mod8_of (y : UInt64) (e : BitVec.ofNat 64 y.toNat &&& (Std.U64.bv 7#u64) =
    (Std.U64.bv 0#u64) &&& (Std.U64.bv 7#u64)) : y.toNat % 8 = 0 := by
  have e' : BitVec.ofNat 64 y.toNat &&& 7#64 = 0#64 := e.trans (by decide)
  have := congrArg BitVec.toNat e'
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt y.toNat_lt,
    show (7#64).toNat = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod] at this
  exact this

theorem not_mod8_of (y : UInt64) (e : BitVec.ofNat 64 y.toNat &&& (Std.U64.bv 7#u64) ≠
    (Std.U64.bv 0#u64) &&& (Std.U64.bv 7#u64)) : y.toNat % 8 ≠ 0 := by
  intro h0
  apply e
  apply BitVec.eq_of_toNat_eq
  have e1 : ((Std.U64.bv 0#u64) &&& (Std.U64.bv 7#u64)).toNat = 0 := by decide
  rw [e1, BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt y.toNat_lt,
    show (Std.U64.bv 7#u64).toNat = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  exact h0

theorem flag_of (y : UInt64) {i : U64} (hi : (1#u64 : U64) <<< 62#i32 = ok i)
    (e : BitVec.ofNat 64 y.toNat &&& i.bv = i.bv &&& i.bv) : (y.toNat >>> 62) % 2 = 1 := by
  rw [BeamcProofs.ushl_lit _ 62 _ (by decide) (by decide)] at hi
  have hb : i.bv = BitVec.ofNat 64 (2 ^ 62) := by rw [← Result.ok_injective hi]; rfl
  rw [hb] at e
  have b := bit e 62
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_ofNat] at b
  have t : (2 ^ 62 : Nat).testBit 62 = true := by decide
  rw [t] at b
  have b' : y.toNat.testBit 62 = true := by simpa using b
  rw [Nat.testBit_eq_decide_div_mod_eq] at b'
  rw [Nat.shiftRight_eq_div_pow]
  exact of_decide_eq_true b'

/-- A stable word equal to a constant. -/
theorem stable_val {y : UInt64} {k : U64} (e : BitVec.ofNat 64 y.toNat = k.bv) : y.toNat = k.val := by
  have := congrArg BitVec.toNat e
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt y.toNat_lt] at this
  exact this

theorem stable_ne {y : UInt64} {k : U64} (e : BitVec.ofNat 64 y.toNat ≠ k.bv) : y.toNat ≠ k.val := by
  intro h
  apply e
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt y.toNat_lt]
  exact h

end Masks

/-! ## The rows' frame -/

section Rows

variable {Side : Word.SideT} {f : BeamcCore.Opt.ssa.SsaFunction} {V : BeamcProofs.SsaSym.Env}
  {E : WEnv} {ρ : Nat → BitVec 64} {T : BeamcCore.Opt.ssa_sym.sym.Arena} {g : certcheck_derive.Gamma}

theorem bad_row {σ : Nat → Bool → Prop} {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st st' : certcheck_derive.St} {w w' : U64} (hI : Inv ρ σ st)
    (h : ok (ar, { st with bad := true }, w) = ok (ar', st', w')) : Inv ρ σ st' := by
  ok_inj h
  obtain ⟨-, rfl, -⟩ := h
  exact hI.bad true

theorem dom_if {p : Prop} [Decidable p] {ar : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st : certcheck_derive.St} {n : U32} {d : certcheck_derive.Dom} (ws : WordSem ρ ar)
    (hd : DomsOk ρ st)
    (h : (if p then certcheck_derive.dom_of ar st n else certcheck_derive.top) = ok d) :
    (absD d).gam (ρ n.val) := by
  replace h := ite_ok h
  rcases h with ⟨-, h⟩ | ⟨-, h⟩
  · exact dom_of_ws ws hd h
  · exact top_gam h _

/-- `meet` with a domain that holds the word. -/
theorem meet_inv {σ : Nat → Bool → Prop} {ar : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st st' : certcheck_derive.St} {n : U32} {d : certcheck_derive.Dom} (ws : WordSem ρ ar)
    (hI : Inv ρ σ st) (hn : (absD d).gam (ρ n.val)) (h : certcheck_derive.meet ar st n d = ok st') :
    Inv ρ σ st' := by
  obtain ⟨⟨hd, hx, hr⟩, hv, hb⟩ := hI
  obtain ⟨D, e1, e2, e3, e4⟩ := meet_ok hd hx (fun k hk => ws.imm _ _ hk) hn h
  refine ⟨⟨D, ?_, ?_⟩, ?_, ?_⟩
  · unfold ExOk at hx ⊢; rw [e1]; exact hx
  · unfold RelOk at hr ⊢; rw [e2]; exact hr
  · rw [e3]; exact hv
  · rw [e4]; exact hb

/-- **`conclude`** records a true value: it contradicts no decision of `Γ`. -/
theorem conclude_inv (c : RowCtx Side f V E ρ T g) {st st' : certcheck_derive.St} {n : U32} {b : Bool}
    {o x y : Nat} (hA : (absArena T)[n.val]? = some (.op o x y)) (hI : Inv ρ (ValTrue V T) st)
    (hv : ValTrue V T n.val b) (h : certcheck_derive.conclude g st n b = ok st') :
    Inv ρ (ValTrue V T) st' := by
  unfold certcheck_derive.conclude at h
  try dsimp only at h
  pb h as b1 with h1
  pb h as st1 with h2
  pb h as v with h3
  have hb1 : b1 = false := by
    cases b1
    · rfl
    · have m := has_val_mem h1
      rw [deref_vals] at m
      have d := c.vals _ m
      have e : decide (¬ b = true) = !b := by cases b <;> rfl
      exact (no_contra hA hv (by first | (rw [← e]; exact d) | exact d | simpa using d)).elim
  subst hb1
  have hs : st1 = st := by
    replace h2 := ite_ok h2
    rcases h2 with ⟨e, -⟩ | ⟨-, e⟩
    · cases e
    · exact (Result.ok_injective e).symm
  subst hs
  ok_inj h
  subst h
  refine ⟨hI.1, fun p hp => ?_, hI.2.2⟩
  have e := BeamcProofs.Ssa.push_ok _ _ _ h3
  have hp' : p ∈ v.val := hp
  rw [e] at hp'
  rcases List.mem_append.mp hp' with hp' | hp'
  · exact hI.2.1 p hp'
  · rw [List.mem_singleton] at hp'; subst hp'; exact hv

/-- A row's last step leaves the arena. -/
theorem finish_arena {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {st st' : certcheck_derive.St}
    {n : U32} {b r : Bool} {w w' : U64}
    (h : (if r = true then do
        let st1 ← certcheck_derive.conclude g st n b
        ok (ar, st1, w)
      else ok (ar, { st with bad := true }, w)) = ok (ar', st', w')) : ar = ar' := by
  replace h := ite_ok h
  rcases h with ⟨-, h⟩ | ⟨-, h⟩
  · pb h as st1
    ok_inj h; exact h.1
  · ok_inj h; exact h.1

/-- **A row's last step**: conclude when its test passed, else `bad`. -/
theorem finish_row (c : RowCtx Side f V E ρ T g) {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st st' : certcheck_derive.St} {n : U32} {b r : Bool} {w w' : U64} {o x y : Nat}
    (hA : (absArena T)[n.val]? = some (.op o x y)) (hI : Inv ρ (ValTrue V T) st)
    (h : (if r = true then do
        let st1 ← certcheck_derive.conclude g st n b
        ok (ar, st1, w)
      else ok (ar, { st with bad := true }, w)) = ok (ar', st', w'))
    (hv : r = true → ValTrue V T n.val b) : Inv ρ (ValTrue V T) st' := by
  replace h := ite_ok h
  rcases h with ⟨hr, h⟩ | ⟨-, h⟩
  · pb h as st1 with h1
    ok_inj h
    obtain ⟨-, rfl, -⟩ := h
    exact conclude_inv c hA hI (hv hr) h1
  · exact bad_row hI h

theorem word_grows {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {v w : U32} {k k' : U64}
    (h : certcheck_derive.word ar g v k = ok (w, ar', k')) : Wexpand.Grows ar ar' :=
  Word.grows_of_gtw (g := fun x => x.2.1) gtw_derive_word h

/-! ## The operand's header, size and flag words -/

section Loads

variable {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {hint w x : U32} {d : certcheck_derive.Dom} {k : U64}

theorem RowCtx.hdr_is (c : RowCtx Side f V E ρ T g) (gr : Wexpand.Grows ar T)
    (hp : certcheck_derive.pick ar g hint w (-2)#i64 = ok x) (hne : x ≠ ssa_sym.sym.NONE)
    (hd : (absD d).gam (ρ x.val)) (h : certcheck_derive.mask_is d abi.HDR_SUBTAG_MASK k = ok true) :
    ∀ y, E.view.stable (ρ w.val - 2#64).toNat = some y →
      BitVec.ofNat 64 y.toNat &&& 60#64 = k.bv &&& 60#64 := by
  intro y hy
  have e := mask_is_ok hd h
  rw [c.load_hdr gr (pick_ok hp hne) hy, m60] at e
  exact e

theorem RowCtx.hdr_not (c : RowCtx Side f V E ρ T g) (gr : Wexpand.Grows ar T)
    (hp : certcheck_derive.pick ar g hint w (-2)#i64 = ok x) (hne : x ≠ ssa_sym.sym.NONE)
    (hd : (absD d).gam (ρ x.val)) (h : certcheck_derive.mask_not d abi.HDR_SUBTAG_MASK k = ok true) :
    ∀ y, E.view.stable (ρ w.val - 2#64).toNat = some y →
      BitVec.ofNat 64 y.toNat &&& 60#64 ≠ k.bv &&& 60#64 := by
  intro y hy
  have e := mask_not_ok hd h
  rw [c.load_hdr gr (pick_ok hp hne) hy, m60] at e
  exact e

theorem subIs_of {h : HeapView} {z : BitVec 64} {n : Nat} (hn : n < 64)
    (hk : k.bv &&& 60#64 = BitVec.ofNat 64 n)
    (e : ∀ y, h.stable (z - 2#64).toNat = some y → BitVec.ofNat 64 y.toNat &&& 60#64 = k.bv &&& 60#64) :
    SubIs h z n := fun y hy => (Wexpand.sub_val_iff y n hn).mp ((e y hy).trans hk)

theorem subNe_of {h : HeapView} {z : BitVec 64} {n : Nat} (hn : n < 64)
    (hk : k.bv &&& 60#64 = BitVec.ofNat 64 n)
    (e : ∀ y, h.stable (z - 2#64).toNat = some y → BitVec.ofNat 64 y.toNat &&& 60#64 ≠ k.bv &&& 60#64) :
    ∀ y, h.stable (z - 2#64).toNat = some y → y.toNat &&& 60 ≠ n :=
  fun y hy e' => e y hy (((Wexpand.sub_val_iff y n hn).mpr e').trans hk.symm)

end Loads

/-! ## `row_type` -/

/-- The immediate tests of the table. -/
theorem type_loop0_ok {dw : certcheck_derive.Dom} {x : BitVec 64} (hx : (absD dw).gam x)
    {imms : Slice (U64 × U64)} {t a : Bool}
    (h : certcheck_derive.row_type_loop0 dw imms false true 0#usize = ok (t, a)) :
    (t = true → ∃ p ∈ imms.val, x &&& p.1.bv = p.2.bv &&& p.1.bv) ∧
      (a = true → ∀ p ∈ imms.val, x &&& p.1.bv ≠ p.2.bv &&& p.1.bv) := by
  unfold certcheck_derive.row_type_loop0 at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun (q : Bool × Bool × Usize) =>
      (q.1 = true → ∃ p ∈ imms.val, x &&& p.1.bv = p.2.bv &&& p.1.bv) ∧
      (q.2.1 = true → ∀ i (hi : i < imms.val.length), i < q.2.2.val →
        x &&& (imms.val[i]).1.bv ≠ (imms.val[i]).2.bv &&& (imms.val[i]).1.bv))
    (fun (r : Bool × Bool) =>
      (r.1 = true → ∃ p ∈ imms.val, x &&& p.1.bv = p.2.bv &&& p.1.bv) ∧
      (r.2 = true → ∀ p ∈ imms.val, x &&& p.1.bv ≠ p.2.bv &&& p.1.bv)) ?_ ?_ _ _
    ⟨fun e => (by cases e), fun _ i _ hi => absurd hi (by simp)⟩ h
  · rintro ⟨t1, a1, j1⟩ ⟨t2, a2, j2⟩ ⟨I1, I2⟩ hb
    unfold certcheck_derive.row_type_loop0.body at hb
    dsimp only at hb I1 I2 ⊢
    replace hb := ite_ok hb
    rcases hb with ⟨-, hb⟩ | ⟨-, hb⟩
    swap
    · simp at hb
    pb hb as ⟨m, v⟩ with hx1
    try simp only [uncurry_apply_pair] at hb
    pb hb as b with hm
    pb hb as t3 with ht
    pb hb as b1 with hn
    pb hb as a3 with ha
    pb hb as j3 with hj
    ok_inj hb; obtain ⟨rfl, rfl, rfl⟩ := hb
    obtain ⟨hlt, he⟩ := BeamcCore.Opt.InterfProofs.sidx_ok _ _ _ hx1
    constructor
    · intro e
      replace ht := ite_ok ht
      rcases ht with ⟨eb, -⟩ | ⟨-, ht⟩
      · subst eb
        exact ⟨(m, v), by rw [he]; exact List.getElem_mem hlt, mask_is_ok hx hm⟩
      · exact I1 ((Result.ok_injective ht).trans e)
    · intro e i hi hij
      replace ha := ite_ok ha
      rcases ha with ⟨eb, ha⟩ | ⟨-, ha⟩
      · subst eb
        rw [usize_next hj] at hij
        by_cases hlast : i = j1.val
        · subst hlast
          rw [← he]; exact mask_not_ok hx hn
        · exact I2 ((Result.ok_injective ha).trans e) i hi (by omega)
      · rw [← Result.ok_injective ha] at e; cases e
  · rintro ⟨t1, a1, j1⟩ ⟨t2, a2⟩ ⟨I1, I2⟩ hb
    unfold certcheck_derive.row_type_loop0.body at hb
    dsimp only at hb I1 I2 ⊢
    replace hb := ite_ok hb
    rcases hb with ⟨-, hb⟩ | ⟨hge, hb⟩
    · pb hb as ⟨m, v⟩
      try simp only [uncurry_apply_pair] at hb
      pb hb as b
      pb hb as t3
      pb hb as b1
      pb hb as a3
      pb hb as j3
      simp at hb
    · ok_inj hb; obtain ⟨rfl, rfl⟩ := hb
      refine ⟨I1, fun e p hp => ?_⟩
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
      have hj : ¬ j1.val < (Slice.len imms).val := fun q => hge ((UScalar.lt_equiv _ _).mpr q)
      have hl : (Slice.len imms).val = imms.val.length := by simp [Slice.len]
      exact I2 e i hi (by omega)

/-- The header subtags of the table: `P` / `Q` are what `mask_is` / `mask_not` of a subtag give. -/
theorem type_loop1_ok {ok1 : Bool} {dh : certcheck_derive.Dom} {subs : Slice U64} {t a : Bool}
    {P Q : U64 → Prop}
    (hP : ok1 = true → ∀ s, certcheck_derive.mask_is dh abi.HDR_SUBTAG_MASK s = ok true → P s)
    (hQ : ok1 = true → ∀ s, certcheck_derive.mask_not dh abi.HDR_SUBTAG_MASK s = ok true → Q s)
    (h : certcheck_derive.row_type_loop1 ok1 dh subs false ok1 0#usize = ok (t, a)) :
    (t = true → ∃ s ∈ subs.val, P s) ∧ (a = true → ∀ s ∈ subs.val, Q s) := by
  unfold certcheck_derive.row_type_loop1 at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun (q : Bool × Bool × Usize) => (q.1 = true → ∃ s ∈ subs.val, P s) ∧
      (q.2.1 = true → ∀ i (hi : i < subs.val.length), i < q.2.2.val → Q subs.val[i]))
    (fun (r : Bool × Bool) => (r.1 = true → ∃ s ∈ subs.val, P s) ∧
      (r.2 = true → ∀ s ∈ subs.val, Q s)) ?_ ?_ _ _
    ⟨fun e => (by cases e), fun _ i _ hi => absurd hi (by simp)⟩ h
  · rintro ⟨t1, a1, j1⟩ ⟨t2, a2, j2⟩ ⟨I1, I2⟩ hb
    unfold certcheck_derive.row_type_loop1.body at hb
    dsimp only at hb I1 I2 ⊢
    replace hb := ite_ok hb
    rcases hb with ⟨-, hb⟩ | ⟨-, hb⟩
    swap
    · simp at hb
    pb hb as t3 with ht
    pb hb as a3 with ha
    pb hb as j3 with hj
    ok_inj hb; obtain ⟨rfl, rfl, rfl⟩ := hb
    constructor
    · intro e
      replace ht := ite_ok ht
      rcases ht with ⟨e1, ht⟩ | ⟨-, ht⟩
      · pb ht as s with hs
        pb ht as b with hm
        obtain ⟨hlt, he⟩ := BeamcCore.Opt.InterfProofs.sidx_ok _ _ _ hs
        replace ht := ite_ok ht
        rcases ht with ⟨eb, -⟩ | ⟨-, ht⟩
        · subst eb
          exact ⟨s, by rw [he]; exact List.getElem_mem hlt, hP e1 s hm⟩
        · exact I1 ((Result.ok_injective ht).trans e)
      · exact I1 ((Result.ok_injective ht).trans e)
    · intro e i hi hij
      replace ha := ite_ok ha
      rcases ha with ⟨e1, ha⟩ | ⟨-, ha⟩
      · pb ha as s with hs
        pb ha as b with hm
        obtain ⟨hlt, he⟩ := BeamcCore.Opt.InterfProofs.sidx_ok _ _ _ hs
        replace ha := ite_ok ha
        rcases ha with ⟨eb, ha⟩ | ⟨-, ha⟩
        · subst eb
          rw [usize_next hj] at hij
          by_cases hlast : i = j1.val
          · subst hlast
            rw [← he]; exact hQ e1 s hm
          · exact I2 ((Result.ok_injective ha).trans e) i hi (by omega)
        · rw [← Result.ok_injective ha] at e; cases e
      · rw [← Result.ok_injective ha] at e; cases e
  · rintro ⟨t1, a1, j1⟩ ⟨t2, a2⟩ ⟨I1, I2⟩ hb
    unfold certcheck_derive.row_type_loop1.body at hb
    dsimp only at hb I1 I2 ⊢
    replace hb := ite_ok hb
    rcases hb with ⟨-, hb⟩ | ⟨hge, hb⟩
    · pb hb as t3
      pb hb as a3
      pb hb as j3
      simp at hb
    · ok_inj hb; obtain ⟨rfl, rfl⟩ := hb
      refine ⟨I1, fun e p hp => ?_⟩
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
      have hj : ¬ j1.val < (Slice.len subs).val := fun q => hge ((UScalar.lt_equiv _ _).mpr q)
      have hl : (Slice.len subs).val = subs.val.length := by simp [Slice.len]
      exact I2 e i hi (by omega)

/-- `is_binary` accepted. -/
theorem bin_yes8 {bx rc hp sb fc wh : Bool}
    (h : (if bx then
        if rc then ok true
        else
          if hp then
            if wh then ok true
            else if sb then if fc then ok wh else ok false else ok false
          else if sb then if fc then ok wh else ok false else ok false
      else ok false) = ok true) :
    bx = true ∧ (rc = true ∨ ((hp = true ∨ sb = true) ∧ wh = true)) := by
  cases bx <;> cases rc <;> cases hp <;> cases sb <;> cases fc <;> cases wh <;> simp at h ⊢

theorem bin_yes9 {bx rc hp sb fc : Bool}
    (h : (if bx then if rc then ok true else if hp then ok true else if sb then ok fc else ok false
      else ok false) = ok true) :
    bx = true ∧ (rc = true ∨ hp = true ∨ sb = true) := by
  cases bx <;> cases rc <;> cases hp <;> cases sb <;> cases fc <;> simp at h ⊢

theorem bin_nb {nb bx ot sb fs r : Bool}
    (h : (if nb then ok true
      else if bx then if ot then ok true else if sb then ok fs else ok false else ok false) = ok r)
    (hr : r = true) :
    nb = true ∨ (bx = true ∧ (ot = true ∨ (sb = true ∧ fs = true))) := by
  subst hr
  cases nb <;> cases bx <;> cases ot <;> cases sb <;> cases fs <;> simp at h ⊢

theorem bin_no8 {nb bx hp sb od : Bool}
    (h : (if nb then ok true
      else if bx then if hp then ok od else if sb then ok od else ok false else ok false) = ok true) :
    nb = true ∨ (bx = true ∧ (hp = true ∨ sb = true) ∧ od = true) := by
  cases nb <;> cases bx <;> cases hp <;> cases sb <;> cases od <;> simp at h ⊢

set_option maxHeartbeats 3000000 in
/-- **`AX_TYPE`**. -/
theorem row_type_ok (hwx : Word.WexpandSoundThm Side) (c : RowCtx Side f V E ρ T g) :
    RowOk ρ (ValTrue V T) g T certcheck_derive.row_type := by
  intro ar st s k0 ar' st' k' h gr hI
  have g0 : Wexpand.Grows ar ar' := Word.grows_of_gtw (g := fun x => x.1) gtw_row_type h
  unfold certcheck_derive.row_type at h
  pb h as n with hn
  cases n with
  | Op op v b =>
    dsimp only at h
    have hget := Word.prefix_get (g0.trans gr).1 ((node_in_ok hn).resolve_right (by simp))
    replace h := ite_ok h
    rcases h with ⟨hb, h⟩ | ⟨-, h⟩
    swap
    · exact bad_row hI h
    subst hb
    replace h := ite_ok h
    rcases h with ⟨-, h⟩ | ⟨hlo, h⟩
    · exact bad_row hI h
    pb h as i with hi
    replace h := ite_ok h
    rcases h with ⟨-, h⟩ | ⟨hhi, h⟩
    · exact bad_row hI h
    have iv : i.val = 200 := by rw [Word.add16_val hi, opType_val]; rfl
    have h1 : 100 ≤ op.val := by
      have : ¬ op.val < (ssa_sym.ssa.OP_TYPE_TEST : U16).val :=
        fun e => hlo ((UScalar.lt_equiv _ _).mpr e)
      rw [opType_val] at this; omega
    have h2 : op.val < 200 := by
      have : ¬ i.val ≤ op.val := fun e => hhi ((UScalar.le_equiv _ _).mpr e)
      omega
    have hA := Word.absArena_op hget (by omega)
    pb h as code with hcode
    have cv : code.val = op.val - 100 := by rw [Word.sub16_val hcode, opType_val]
    pb h as ⟨w, ar1, k1⟩ with hw
    try simp only [uncurry_apply_pair] at h
    replace h := ite_ok h
    rcases h with ⟨-, h⟩ | ⟨hw0, h⟩
    · exact bad_row hI h
    pb h as dw with hdw
    pb h as boxed with hbx
    pb h as nboxed with hnb
    pb h as hb with hhb
    pb h as dh with hdh
    generalize hH : (s.k != 0#u64) = holds at h
    replace h := dup_or h
    rcases h with ⟨hc89, h⟩ | ⟨-, -, h⟩
    · -- `is_binary` / `is_bitstring`
      pb h as fc with hfc
      pb h as sd with hsd
      pb h as df with hdf
      pb h as ds with hds
      pb h as refc with hrefc
      pb h as heap with hheap
      pb h as sub with hsub
      pb h as other with hother
      pb h as fclear with hfclear
      pb h as fset with hfset
      pb h as whole with hwhole
      pb h as odd with hodd
      pb h as nbits with hnbits
      pb h as r with hr
      obtain rfl := finish_arena h
      have S := c.sem gr
      have gw := dom_of_ws S.ws hI.1.1 hdw
      have gh := dom_if S.ws hI.1.1 hdh
      have gf := dom_if S.ws hI.1.1 hdf
      have gs := dom_if S.ws hI.1.1 hds
      have fbx : boxed = true → ρ w.val &&& 3#64 = 2#64 := by rintro rfl; exact boxed_of gw hbx
      have fnb : nboxed = true → ρ w.val &&& 3#64 ≠ 2#64 := by rintro rfl; exact not_boxed_of gw hnb
      have frefc : refc = true → SubIs E.view (ρ w.val) 32 := by
        rintro rfl
        replace hrefc := guard_ok hrefc
        obtain ⟨p, hm⟩ := hrefc
        pb hm as i1 with hi1
        rw [Wexpand.hdr_refc_val] at hi1; ok_inj hi1; subst hi1
        exact subIs_of (by decide) (by decide) (c.hdr_is gr hhb (ne_of_bne p) gh hm)
      have fheap : heap = true → SubIs E.view (ρ w.val) 36 := by
        rintro rfl
        replace hheap := guard_ok hheap
        obtain ⟨p, hm⟩ := hheap
        pb hm as i1 with hi1
        rw [Wexpand.hdr_heap_val] at hi1; ok_inj hi1; subst hi1
        exact subIs_of (by decide) (by decide) (c.hdr_is gr hhb (ne_of_bne p) gh hm)
      have fsub : sub = true → SubIs E.view (ρ w.val) 40 := by
        rintro rfl
        replace hsub := guard_ok hsub
        obtain ⟨p, hm⟩ := hsub
        pb hm as i1 with hi1
        rw [Wexpand.hdr_sub_val] at hi1; ok_inj hi1; subst hi1
        exact subIs_of (by decide) (by decide) (c.hdr_is gr hhb (ne_of_bne p) gh hm)
      have fother : other = true → SubOther E.view (ρ w.val) := by
        rintro rfl
        replace hother := guard_ok hother
        obtain ⟨p, hm⟩ := hother
        pb hm as i1 with hi1
        rw [Wexpand.hdr_refc_val] at hi1; ok_inj hi1; subst hi1
        pb hm as b1 with hb1
        replace hm := guard_ok hm
        obtain ⟨rfl, hm⟩ := hm
        pb hm as i2 with hi2
        rw [Wexpand.hdr_heap_val] at hi2; ok_inj hi2; subst hi2
        pb hm as b2 with hb2
        replace hm := guard_ok hm
        obtain ⟨rfl, hm⟩ := hm
        pb hm as i3 with hi3
        rw [Wexpand.hdr_sub_val] at hi3; ok_inj hi3; subst hi3
        intro y hy
        exact ⟨subNe_of (by decide) (by decide) (c.hdr_not gr hhb (ne_of_bne p) gh hb1) y hy,
          subNe_of (by decide) (by decide) (c.hdr_not gr hhb (ne_of_bne p) gh hb2) y hy,
          subNe_of (by decide) (by decide) (c.hdr_not gr hhb (ne_of_bne p) gh hm) y hy⟩
      have ffset : fset = true → FlagSet E.view (ρ w.val) := by
        rintro rfl
        replace hfset := guard_ok hfset
        obtain ⟨p, hm⟩ := hfset
        pb hm as i1 with hi1
        intro y hy
        have e := mask_is_ok gf hm
        rw [c.load_fld (k := 14) (by decide) gr (pick_ok hfc (ne_of_bne p)) hy] at e
        exact flag_of y hi1 e
      have fwhole : whole = true → ∀ y, E.view.stable ((ρ w.val).toNat + 6) = some y →
          y.toNat % 8 = 0 := by
        rintro rfl
        replace hwhole := guard_ok hwhole
        obtain ⟨p, hm⟩ := hwhole
        intro y hy
        have e := mask_is_ok gs hm
        rw [c.load_fld (k := 6) (by decide) gr (pick_ok hsd (ne_of_bne p)) hy] at e
        exact mod8_of y e
      have fodd : odd = true → ∀ y, E.view.stable ((ρ w.val).toNat + 6) = some y →
          y.toNat % 8 ≠ 0 := by
        rintro rfl
        replace hodd := guard_ok hodd
        obtain ⟨p, hm⟩ := hodd
        intro y hy
        have e := mask_not_ok gs hm
        rw [c.load_fld (k := 6) (by decide) gr (pick_ok hsd (ne_of_bne p)) hy] at e
        exact not_mod8_of y e
      have fnbits : nbits = true → NotBits E.view (ρ w.val) := by
        intro e
        rcases bin_nb hnbits e with e | ⟨e, e1 | ⟨e1, e2⟩⟩
        · exact .inl (fnb e)
        · exact .inr ⟨fbx e, .inl (fother e1)⟩
        · exact .inr ⟨fbx e, .inr ⟨fsub e1, ffset e2⟩⟩
      refine finish_row c hA hI h fun e => ?_
      subst e
      refine c.op1 hget h1 h2 fun va bb fa hva ht => ?_
      have R := c.opnd hwx hw hw0 gr fa hva
      rw [← cv] at ht
      by_cases h8 : code = 8#u16
      · subst h8
        refine binary_verdict R ht (fun e => ?_) (fun e => ?_)
        · subst e
          simp only [if_true, ↓reduceIte] at hr
          obtain ⟨e1, e2⟩ := bin_yes8 hr
          exact ⟨fbx e1, e2.imp frefc fun q => ⟨q.1.imp fheap fsub, fwhole q.2⟩⟩
        · subst e
          simp only [Bool.false_eq_true, if_true, if_false, ↓reduceIte] at hr
          rcases bin_no8 hr with e1 | ⟨e1, e2, e3⟩
          · exact .inl (fnbits e1)
          · exact .inr ⟨fbx e1, e2.imp fheap fsub, fodd e3⟩
      · have h9 : code = 9#u16 := hc89.resolve_left h8
        subst h9
        refine bitstring_verdict R ht (fun e => ?_) (fun e => ?_)
        · subst e
          simp only [if_true, ↓reduceIte, if_neg h8] at hr
          obtain ⟨e1, e2⟩ := bin_yes9 hr
          exact ⟨fbx e1, e2.imp frefc fun q => q.imp fheap fsub⟩
        · subst e
          simp only [Bool.false_eq_true, if_false, ↓reduceIte, if_neg h8] at hr
          exact fnbits (Result.ok_injective hr)
    · -- the table
      pb h as o with hs
      unfold certcheck_derive.shape at hs
      cases o with
      | none => exact bad_row hI h
      | some p =>
      obtain ⟨imms, subs⟩ := p
      first | simp only [uncurry_apply_pair] at h | dsimp only at h | skip
      pb h as ⟨anyT, allF⟩ with hl0
      try simp only [uncurry_apply_pair] at h
      pb h as ⟨subIn, subNone⟩ with hl1
      try simp only [uncurry_apply_pair] at h
      pb h as r with hr
      obtain rfl := finish_arena h
      have S := c.sem gr
      have gw := dom_of_ws S.ws hI.1.1 hdw
      have gh := dom_if S.ws hI.1.1 hdh
      obtain ⟨L1, L2⟩ := type_loop0_ok gw hl0
      obtain ⟨M1, M2⟩ := type_loop1_ok
        (P := fun s => ∀ y, E.view.stable (ρ w.val - 2#64).toNat = some y →
          BitVec.ofNat 64 y.toNat &&& 60#64 = s.bv &&& 60#64)
        (Q := fun s => ∀ y, E.view.stable (ρ w.val - 2#64).toNat = some y →
          BitVec.ofNat 64 y.toNat &&& 60#64 ≠ s.bv &&& 60#64)
        (fun p s hm => c.hdr_is gr hhb (ne_of_bne p) gh hm)
        (fun p s hm => c.hdr_not gr hhb (ne_of_bne p) gh hm) hl1
      refine finish_row c hA hI h fun e => ?_
      subst e
      refine c.op1 hget h1 h2 fun va bb fa hva ht => ?_
      have R := c.opnd hwx hw hw0 gr fa hva
      rw [← cv] at ht
      refine shape_verdict hs R ht (fun e => ?_) (fun e => ?_)
      · subst e
        replace hr := ite_ok hr
        rcases hr with ⟨-, hr⟩ | ⟨e, -⟩
        swap
        · exact absurd rfl e
        replace hr := ite_ok hr
        rcases hr with ⟨e, -⟩ | ⟨-, hr⟩
        · exact .inl (L1 e)
        replace hr := guard_ok hr
        obtain ⟨e, hr⟩ := hr
        subst e
        exact .inr ⟨boxed_of gw hbx, M1 (Result.ok_injective hr)⟩
      · subst e
        replace hr := ite_ok hr
        rcases hr with ⟨e, -⟩ | ⟨-, hr⟩
        · cases e
        replace hr := guard_ok hr
        obtain ⟨e, hr⟩ := hr
        refine ⟨L2 e, ?_⟩
        pb hr as b1 with hb1
        replace hr := ite_ok hr
        rcases hr with ⟨e1, -⟩ | ⟨-, hr⟩
        · subst e1; exact .inl (is_empty_ok hb1)
        replace hr := ite_ok hr
        rcases hr with ⟨e1, -⟩ | ⟨-, hr⟩
        · subst e1; exact .inr (.inl (not_boxed_of gw hnb))
        replace hr := guard_ok hr
        obtain ⟨-, hr⟩ := hr
        exact .inr (.inr (M2 (Result.ok_injective hr)))
  | _ => exact bad_row hI h

/-! ## `row_type_inv` -/

set_option maxHeartbeats 1000000 in
/-- The boxed-subtag seed (the extraction has it twice). -/
theorem type_inv_boxed (c : RowCtx Side f V E ρ T g) {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st st' : certcheck_derive.St} {w hint : U32} {imms : Slice (U64 × U64)} {subs : Slice U64}
    {k k' : U64} (hI : Inv ρ (ValTrue V T) st) (gr : Wexpand.Grows ar' T)
    (seed : ∀ s, imms.val = [] → subs.val = [s] → ρ w.val &&& 3#64 = 2#64 ∧
      ∀ y, E.view.stable (ρ w.val - 2#64).toNat = some y →
        BitVec.ofNat 64 y.toNat &&& 60#64 = s.bv &&& 60#64)
    (exS : subs.val.length = 1 → imms.val = [] → ∃ y, E.view.stable (ρ w.val - 2#64).toNat = some y)
    (h : (do
      let b3 ← core.slice.Slice.is_empty imms
      if b3 then
        let i3 := Slice.len subs
        if i3 = 1#usize then
          let d ← certcheck_derive.top
          let st1 ← certcheck_derive.meet ar st w { d with z := 1#u64, o := 2#u64 }
          let hb ← certcheck_derive.pick ar g hint w (-2)#i64
          if hb != ssa_sym.sym.NONE then
            let i4 ← Slice.index_usize subs 0#usize
            let i5 ← lift (i4 &&& abi.HDR_SUBTAG_MASK)
            let i6 ← lift (~~~ i4)
            let i7 ← lift (abi.HDR_SUBTAG_MASK &&& i6)
            let st2 ← certcheck_derive.meet ar st1 hb { d with z := i7, o := i5 }
            ok (ar, st2, k)
          else ok (ar, st1, k)
        else ok (ar, { st with bad := true }, k)
      else ok (ar, { st with bad := true }, k)) = ok (ar', st', k')) :
    Inv ρ (ValTrue V T) st' := by
  pb h as b3 with hb3
  replace h := ite_ok h
  rcases h with ⟨e, h⟩ | ⟨-, h⟩
  swap
  · exact bad_row hI h
  subst e
  have he := is_empty_ok hb3
  try dsimp only at h
  replace h := ite_ok h
  rcases h with ⟨h1, h⟩ | ⟨-, h⟩
  swap
  · exact bad_row hI h
  have hl : subs.val.length = 1 := by
    have := congrArg UScalar.val h1
    simpa [Slice.len] using this
  obtain ⟨s, hs⟩ := List.length_eq_one_iff.mp hl
  obtain ⟨hbx, hsub⟩ := seed s he hs
  pb h as d with hd
  pb h as st1 with hm1
  pb h as hb with hhb
  replace h := ite_ok h
  rcases h with ⟨hne, h⟩ | ⟨-, h⟩
  · pb h as i4 with hi4
    pb h as i5 with hi5
    simp only [lift] at hi5; ok_inj hi5; subst hi5
    pb h as i6 with hi6
    simp only [lift] at hi6; ok_inj hi6; subst hi6
    pb h as i7 with hi7
    simp only [lift] at hi7; ok_inj hi7; subst hi7
    pb h as st2 with hm2
    ok_inj h
    obtain ⟨rfl, rfl, -⟩ := h
    have S := c.sem gr
    have I1 := meet_inv S.ws hI (bits_gam hd (z := 1#u64) (o := 2#u64) (KB.boxed hbx)) hm1
    have e4 : i4 = s := by
      have := len_one h1 hi4
      rw [hs] at this
      simpa using this.symm
    subst e4
    obtain ⟨y, hy⟩ := exS hl he
    have e : ρ hb.val &&& 60#64 = i4.bv &&& 60#64 := by
      rw [c.load_hdr gr (pick_ok hhb (ne_of_bne hne)) hy]; exact hsub y hy
    refine meet_inv S.ws I1 (bits_gam hd ?_) hm2
    have kb := KB.of_mask e
    rw [← m60] at kb
    exact kb
  · ok_inj h
    obtain ⟨rfl, rfl, -⟩ := h
    exact meet_inv (c.sem gr).ws hI (bits_gam hd (z := 1#u64) (o := 2#u64) (KB.boxed hbx)) hm1

set_option maxHeartbeats 3000000 in
/-- **`AX_TYPE_INV`**. -/
theorem row_type_inv_ok (hwx : Word.WexpandSoundThm Side) (c : RowCtx Side f V E ρ T g) :
    RowOk ρ (ValTrue V T) g T certcheck_derive.row_type_inv := by
  intro ar st s k0 ar' st' k' h gr hI
  have g0 : Wexpand.Grows ar ar' := Word.grows_of_gtw (g := fun x => x.1) gtw_row_type_inv h
  unfold certcheck_derive.row_type_inv at h
  try dsimp only at h
  pb h as b with hb
  replace h := ite_ok h
  rcases h with ⟨e, h⟩ | ⟨-, h⟩
  swap
  · exact bad_row hI h
  subst e
  have hfact : ValIs V T s.a.val true := by
    have m := has_val_mem hb
    rw [deref_vals] at m
    exact c.vals _ m
  pb h as n with hn
  cases n with
  | Op op v b =>
    dsimp only at h
    have hget := Word.prefix_get (g0.trans gr).1 ((node_in_ok hn).resolve_right (by simp))
    replace h := ite_ok h
    rcases h with ⟨hb, h⟩ | ⟨-, h⟩
    swap
    · exact bad_row hI h
    subst hb
    replace h := ite_ok h
    rcases h with ⟨-, h⟩ | ⟨hlo, h⟩
    · exact bad_row hI h
    pb h as i with hi
    replace h := ite_ok h
    rcases h with ⟨-, h⟩ | ⟨hhi, h⟩
    · exact bad_row hI h
    have iv : i.val = 200 := by rw [Word.add16_val hi, opType_val]; rfl
    have h1 : 100 ≤ op.val := by
      have : ¬ op.val < (ssa_sym.ssa.OP_TYPE_TEST : U16).val :=
        fun e => hlo ((UScalar.lt_equiv _ _).mpr e)
      rw [opType_val] at this; omega
    have h2 : op.val < 200 := by
      have : ¬ i.val ≤ op.val := fun e => hhi ((UScalar.le_equiv _ _).mpr e)
      omega
    pb h as code with hcode
    have cv : code.val = op.val - 100 := by rw [Word.sub16_val hcode, opType_val]
    pb h as o with hs
    unfold certcheck_derive.shape at hs
    cases o with
    | none => exact bad_row hI h
    | some p =>
    obtain ⟨imms, subs⟩ := p
    first | simp only [uncurry_apply_pair] at h | dsimp only at h | skip
    pb h as ⟨w, ar1, k1⟩ with hw
    try simp only [uncurry_apply_pair] at h
    replace h := ite_ok h
    rcases h with ⟨-, h⟩ | ⟨hw0, h⟩
    · exact bad_row hI h
    try dsimp only at h
    -- the arena is `word`'s
    have ga : ar1 = ar' := by
      repeat' split at h
      all_goals
        repeat' (first | (pb h) | (split at h))
        all_goals (ok_inj h; exact h.1)
    subst ga
    obtain ⟨va, fa, hva, ht⟩ := c.op1_inv hget h1 h2 hfact
    have R := c.opnd hwx hw hw0 gr fa hva
    rw [← cv] at ht
    obtain ⟨J1, J2⟩ := shape_inv hs R ht
    have exS : subs.val.length = 1 → imms.val = [] →
        ∃ y, E.view.stable (ρ w.val - 2#64).toNat = some y := by
      intro hl he
      obtain ⟨s1, hs1⟩ := List.length_eq_one_iff.mp hl
      exact TypeShape.fullRepr_boxed_header R (J2 s1 he hs1).1
    replace h := ite_ok h
    rcases h with ⟨hl1, h⟩ | ⟨-, h⟩
    swap
    · exact type_inv_boxed c hI gr J2 exS h
    pb h as b2 with hb2
    replace h := ite_ok h
    rcases h with ⟨e, h⟩ | ⟨-, h⟩
    swap
    · exact type_inv_boxed c hI gr J2 exS h
    subst e
    pb h as d with hd
    pb h as ⟨i3, i4⟩ with h34
    try simp only [uncurry_apply_pair] at h
    pb h as i5 with hi5
    simp only [lift] at hi5; ok_inj hi5; subst hi5
    pb h as i6 with hi6
    simp only [lift] at hi6; ok_inj hi6; subst hi6
    pb h as i7 with hi7
    simp only [lift] at hi7; ok_inj hi7; subst hi7
    pb h as st1 with hm
    ok_inj h
    obtain ⟨-, rfl, -⟩ := h
    refine meet_inv (c.sem gr).ws hI (bits_gam hd ?_) hm
    exact KB.of_mask (J1 _ (len_one hl1 h34) (is_empty_ok hb2))
  | _ => exact bad_row hI h

/-! ## `row_hdr` -/

set_option maxHeartbeats 3000000 in
/-- **`AX_HDR`**. -/
theorem row_hdr_ok (hwx : Word.WexpandSoundThm Side) (c : RowCtx Side f V E ρ T g) :
    RowOk ρ (ValTrue V T) g T certcheck_derive.row_hdr := by
  intro ar st s k0 ar' st' k' h gr hI
  have g0 : Wexpand.Grows ar ar' := Word.grows_of_gtw (g := fun x => x.1) gtw_row_hdr h
  unfold certcheck_derive.row_hdr at h
  pb h as n with hn
  cases n with
  | Op op v p =>
    dsimp only at h
    have hget := Word.prefix_get (g0.trans gr).1 ((node_in_ok hn).resolve_right (by simp))
    pb h as ⟨w, ar1, k1⟩ with hw
    try simp only [uncurry_apply_pair] at h
    pb h as hb with hhb
    replace h := ite_ok h
    rcases h with ⟨-, h⟩ | ⟨hb0, h⟩
    · exact bad_row hI h
    obtain ⟨hw0, hpk⟩ : w ≠ ssa_sym.sym.NONE ∧
        certcheck_derive.pick ar1 g s.b w (-2)#i64 = ok hb := by
      replace hhb := ite_ok hhb
      rcases hhb with ⟨-, e⟩ | ⟨e, hhb⟩
      · exact absurd (Result.ok_injective e).symm hb0
      · exact ⟨e, hhb⟩
    pb h as dw with hdw
    pb h as dh with hdh
    generalize hH : (s.k != 0#u64) = holds at h
    replace h := ite_ok h
    rcases h with ⟨hop, h⟩ | ⟨-, h⟩
    · -- `is_tagged_tuple`
      have hopv : op.val = 11 := by rw [hop]; unfold ssa_sym.ssa.OP_IS_TAGGED_TUPLE; rfl
      have hA := Word.absArena_op hget (by omega)
      pb h as n1 with hn1
      cases n1 with
      | Int x =>
        dsimp only at h
        pb h as pk with hpkk
        simp only [lift] at hpkk; ok_inj hpkk; subst hpkk
        pb h as arity with harity
        pb h as atom with hatom
        simp only [lift] at hatom; ok_inj hatom
        replace h := ite_ok h
        rcases h with ⟨-, h⟩ | ⟨hne, h⟩
        · exact bad_row hI h
        replace h := ite_ok h
        rcases h with ⟨-, h⟩ | ⟨hal, h⟩
        · exact bad_row hI h
        replace h := ite_ok h
        rcases h with ⟨-, h⟩ | ⟨hatl, h⟩
        · exact bad_row hI h
        pb h as i with hi
        pb h as hdr with hhdr
        pb h as i1 with hi1
        simp only [lift] at hi1; ok_inj hi1; subst hi1
        pb h as at1 with hat
        pb h as fc with hfc
        pb h as df with hdf
        pb h as o with ho
        pb h as hIs with hhis
        pb h as hNot with hhnot
        pb h as fIs with hfis
        pb h as fNot with hfnot
        pb h as r with hr
        obtain rfl := finish_arena h
        have S := c.sem gr
        have gw := dom_of_ws S.ws hI.1.1 hdw
        have gh := dom_of_ws S.ws hI.1.1 hdh
        have gf := dom_if S.ws hI.1.1 hdf
        have av : arity.val = (BeamcProofs.SsaSym.unpackTag x.val).1 := by
          rw [Word.ushr32_val harity, Word.hcast_unpack]; rfl
        have tv : atom.val = (BeamcProofs.SsaSym.unpackTag x.val).2 := by
          rw [← hatom, Word.and32_val, Word.hcast_unpack]; rfl
        have a0 : arity.val ≠ 0 := fun e => hne (UScalar.eq_of_val_eq e)
        have alt : arity.val < 2 ^ 24 := by
          have z : (16777216#u64 : U64).val = 16777216 := rfl
          have : ¬ (16777216#u64 : U64).val ≤ arity.val :=
            fun e => hal ((UScalar.le_equiv _ _).mpr e)
          omega
        have tlt : atom.val < 2 ^ 24 := by
          have z : (16777216#u64 : U64).val = 16777216 := rfl
          have : ¬ (16777216#u64 : U64).val ≤ atom.val :=
            fun e => hatl ((UScalar.le_equiv _ _).mpr e)
          omega
        have hv : hdr.val = (BeamcProofs.SsaSym.unpackTag x.val).1 * 64 := by
          rw [Word.tuple_header_val hi hhdr (by omega), av]
        have atv : at1.val = (BeamcProofs.SsaSym.unpackTag x.val).2 * 64 + 11 := by
          have c32 : (UScalar.cast .U32 atom).val = atom.val := by
            rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp; omega)
          rw [Word.encode_atom_val hat, c32, tv]
        have fhis : hIs = true → ∀ y, E.view.stable (ρ w.val - 2#64).toNat = some y →
            y.toNat = (BeamcProofs.SsaSym.unpackTag x.val).1 * 64 := by
          intro e y hy
          have ek := known_ok gh (by rw [ho, Wexpand.eq_some_true_u64 hhis e])
          rw [c.load_hdr gr (pick_ok hpk hb0) hy] at ek
          rw [stable_val ek, hv]
        have fhnot : hNot = true → ∀ y, E.view.stable (ρ w.val - 2#64).toNat = some y →
            y.toNat ≠ (BeamcProofs.SsaSym.unpackTag x.val).1 * 64 := by
          rintro rfl y hy
          have ek := word_ne_ok hI.1.2.1 gh hhnot
          rw [c.load_hdr gr (pick_ok hpk hb0) hy] at ek
          rw [← hv]; exact stable_ne ek
        have ffis : fIs = true → ∀ y, E.view.stable (ρ w.val + Std.I64.bv 6#i64).toNat = some y →
            y.toNat = (BeamcProofs.SsaSym.unpackTag x.val).2 * 64 + 11 := by
          rintro rfl y hy
          replace hfis := guard_ok hfis
          obtain ⟨q, hm⟩ := hfis
          pb hm as o1 with ho1
          have ek := known_ok gf (by rw [ho1, Wexpand.eq_some_true_u64 hm rfl])
          rw [c.load gr (pick_ok hfc (ne_of_bne q)) hy] at ek
          rw [stable_val ek, atv]
        have ffnot : fNot = true → ∀ y, E.view.stable (ρ w.val + Std.I64.bv 6#i64).toNat = some y →
            y.toNat ≠ (BeamcProofs.SsaSym.unpackTag x.val).2 * 64 + 11 := by
          rintro rfl y hy
          replace hfnot := guard_ok hfnot
          obtain ⟨q, hm⟩ := hfnot
          have ek := word_ne_ok hI.1.2.1 gf hm
          rw [c.load gr (pick_ok hfc (ne_of_bne q)) hy] at ek
          rw [← atv]; exact stable_ne ek
        have hP := Word.prefix_get gr.1 ((node_in_ok hn1).resolve_right (by simp))
        obtain ⟨hpn, hpd⟩ := c.int_opnd hP
        refine finish_row c hA hI h fun e => ?_
        subst e
        refine c.op2 hget (by omega) (by rw [hopv]; rfl) hpn fun va vb v' fa _ hva hvb hev => ?_
        have R := c.opnd hwx hw hw0 gr fa hva
        rw [hpd] at hvb
        obtain rfl := Option.some.inj hvb
        rw [hopv] at hev
        refine tagged_verdict c.lt R (by rw [← av]; exact a0) (fun e => ?_) (fun e => ?_) hev
        · subst e
          replace hr := ite_ok hr
          rcases hr with ⟨-, hr⟩ | ⟨e, -⟩
          swap
          · exact absurd rfl e
          pb hr as b with hbx
          replace hr := guard_ok hr
          obtain ⟨e, hr⟩ := hr
          subst e
          replace hr := guard_ok hr
          obtain ⟨e, hr⟩ := hr
          exact ⟨boxed_of gw hbx, fhis e, ffis (Result.ok_injective hr)⟩
        · subst e
          replace hr := ite_ok hr
          rcases hr with ⟨e, -⟩ | ⟨-, hr⟩
          · cases e
          pb hr as b with hbx
          replace hr := ite_ok hr
          rcases hr with ⟨e, -⟩ | ⟨-, hr⟩
          · subst e; exact .inl (not_boxed_of gw hbx)
          replace hr := ite_ok hr
          rcases hr with ⟨e, -⟩ | ⟨-, hr⟩
          · exact .inr (.inl (fhnot e))
          replace hr := guard_ok hr
          obtain ⟨-, hr⟩ := hr
          exact .inr (.inr (ffnot (Result.ok_injective hr)))
      | _ => exact bad_row hI h
    replace h := ite_ok h
    rcases h with ⟨hop, h⟩ | ⟨-, h⟩
    swap
    · exact bad_row hI h
    -- `test_arity`
    have hopv : op.val = 10 := by rw [hop]; unfold ssa_sym.ssa.OP_TEST_ARITY; rfl
    have hA := Word.absArena_op hget (by omega)
    pb h as n1 with hn1
    cases n1 with
    | Int x =>
      dsimp only at h
      replace h := ite_ok h
      rcases h with ⟨h0, h⟩ | ⟨-, h⟩
      swap
      · exact bad_row hI h
      replace h := ite_ok h
      rcases h with ⟨hlt, h⟩ | ⟨-, h⟩
      swap
      · exact bad_row hI h
      pb h as n2 with hn2
      simp only [lift] at hn2; ok_inj hn2; subst hn2
      pb h as i with hi
      pb h as hdr with hhdr
      pb h as r with hr
      obtain rfl := finish_arena h
      have S := c.sem gr
      have gh := dom_of_ws S.ws hI.1.1 hdh
      have n0 : 0 ≤ x.val := by
        have z : (0#i64 : I64).val = 0 := rfl
        have : (0#i64 : I64).val ≤ x.val := (IScalar.le_equiv _ _).mp h0
        omega
      have nlt : x.val < 2 ^ 30 := by
        have z : (1073741824#i64 : I64).val = 1073741824 := by first | rfl | simp
        have : x.val < (1073741824#i64 : I64).val := (IScalar.lt_equiv _ _).mp hlt
        omega
      have hc := BeamcProofs.RouteB.Checker.AllocWord.i64_u64_val x n0
      have hv : hdr.val = x.val.toNat * 64 := by
        rw [Word.tuple_header_val hi hhdr (by rw [hc]; omega), hc]
      have hP := Word.prefix_get gr.1 ((node_in_ok hn1).resolve_right (by simp))
      obtain ⟨hpn, hpd⟩ := c.int_opnd hP
      refine finish_row c hA hI h fun e => ?_
      subst e
      refine c.op2 hget (by omega) (by rw [hopv]; rfl) hpn fun va vb v' fa _ hva hvb hev => ?_
      have R := c.opnd hwx hw hw0 gr fa hva
      rw [hpd] at hvb
      obtain rfl := Option.some.inj hvb
      rw [hopv] at hev
      refine test_arity_verdict c.lt R n0 (fun e => ?_) (fun e => ?_) hev
      · subst e
        replace hr := ite_ok hr
        rcases hr with ⟨-, hr⟩ | ⟨e, -⟩
        swap
        · exact absurd rfl e
        pb hr as o with ho
        intro y hy
        have ek := known_ok gh (by rw [ho, Wexpand.eq_some_true_u64 hr rfl])
        rw [c.load_hdr gr (pick_ok hpk hb0) hy] at ek
        rw [stable_val ek, hv]
      · subst e
        replace hr := ite_ok hr
        rcases hr with ⟨e, -⟩ | ⟨-, hr⟩
        · cases e
        intro y hy
        have ek := word_ne_ok hI.1.2.1 gh hr
        rw [c.load_hdr gr (pick_ok hpk hb0) hy] at ek
        rw [← hv]; exact stable_ne ek
    | _ => exact bad_row hI h
  | _ => exact bad_row hI h

/-! ## `row_cmp` -/

/-- `guard_ok` for a test that also returns `Γ`. -/
theorem guard_pair {p : Prop} [Decidable p] {g' : certcheck_derive.Gamma} {r : Bool}
    {X : Result (certcheck_derive.Gamma × Bool)} (h : (if p then X else ok (g, false)) = ok (g', r)) :
    (g' = g ∧ r = false) ∨ (p ∧ X = ok (g', r)) := by
  replace h := ite_ok h
  rcases h with ⟨hp, h⟩ | ⟨-, h⟩
  · exact .inr ⟨hp, h⟩
  · ok_inj h; exact .inl ⟨h.1.symm, h.2.symm⟩

/-- The comparison node a row's shape test passed (the test returns `Γ` unchanged). -/
theorem shape_spec {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {tb wa wb : U32} {ex r : Bool}
    {g' : certcheck_derive.Gamma}
    (h : (if tb = ssa_sym.sym.NONE then ok (g, false)
      else do
        let n1 ← certcheck_derive.node_in ar tb
        let o ← certcheck_word.term_cmp_of n1
        match o with
        | none => ok (g, false)
        | some t =>
          let (xe, a, b1, ye, _) := t
          let xe_want ← if ex then ok 1#u32 else ok 0#u32
          if xe = xe_want then
            if a = wa then
              if b1 = wb then do
                let b2 ← if g.floor <= ye then
                    if ye <= g.epoch then ok true else ok false
                  else ok false
                ok (g, b2)
              else ok (g, false)
            else ok (g, false)
          else ok (g, false)) = ok (g', r)) :
    g' = g ∧ (r = true →
    tb ≠ ssa_sym.sym.NONE ∧ ∃ (xe ye z k : U32), ar.nodes.val[tb.val]? = some (.Opaque k wa wb) ∧
      k.val = BeamcProofs.RouteB.E2.TermCmp.termCmpCode ye.val z.val xe.val ∧ xe.val < 2 ∧
      ye.val < BeamcProofs.RouteB.E2.TermCmp.termCmpEpochs ∧
      z.val < BeamcProofs.RouteB.E2.TermCmp.termCmpWrites ∧
      g.floor.val ≤ ye.val ∧ ye.val ≤ g.epoch.val ∧ decide (xe.val ≠ 0) = ex) := by
  replace h := ite_ok h
  rcases h with ⟨-, h⟩ | ⟨hne, h⟩
  · ok_inj h; exact ⟨h.1.symm, fun e => by rw [← h.2] at e; cases e⟩
  pb h as n1 with hn1
  pb h as o with ho
  cases o with
  | none => ok_inj h; exact ⟨h.1.symm, fun e => by rw [← h.2] at e; cases e⟩
  | some t =>
  obtain ⟨xe, a, b1, ye, z⟩ := t
  first | simp only [uncurry_apply_pair] at h | dsimp only at h | skip
  pb h as xw with hxw
  replace h := guard_pair h
  rcases h with ⟨q, q'⟩ | ⟨e1, h⟩
  · exact ⟨q, fun e => by rw [q'] at e; cases e⟩
  replace h := guard_pair h
  rcases h with ⟨q, q'⟩ | ⟨e2, h⟩
  · exact ⟨q, fun e => by rw [q'] at e; cases e⟩
  replace h := guard_pair h
  rcases h with ⟨q, q'⟩ | ⟨e3, h⟩
  · exact ⟨q, fun e => by rw [q'] at e; cases e⟩
  pb h as b2 with hb2
  ok_inj h
  obtain ⟨q, rfl⟩ := h
  refine ⟨q.symm, fun e => ?_⟩
  subst e
  replace hb2 := guard_ok hb2
  obtain ⟨e4, hb2⟩ := hb2
  replace hb2 := guard_ok hb2
  obtain ⟨e5, -⟩ := hb2
  subst e1 e2 e3
  obtain ⟨k, rfl, hk, hx, hy, hz⟩ := Word.term_cmp_of_spec ho
  refine ⟨hne, xe, ye, z, k, (node_in_ok hn1).resolve_right (by simp), hk, hx, hy, hz,
    (UScalar.le_equiv _ _).mp e4, (UScalar.le_equiv _ _).mp e5, ?_⟩
  replace hxw := ite_ok hxw
  rcases hxw with ⟨e, hxw⟩ | ⟨e, hxw⟩
  · rw [← Result.ok_injective hxw, e]; rfl
  · rw [← Result.ok_injective hxw]
    have : ex = false := by simpa using e
    rw [this]; rfl

theorem slt_zero {x : BitVec 64} : x.slt 0#64 = decide (x.toInt < 0) := by
  simp [BitVec.slt]

set_option maxHeartbeats 3000000 in
/-- **`AX_WEQ` / `AX_IMM_NE` / `AX_TERMCMP`**. -/
theorem row_cmp_ok (hwx : Word.WexpandSoundThm Side) (c : RowCtx Side f V E ρ T g) :
    RowOk ρ (ValTrue V T) g T certcheck_derive.row_cmp := by
  intro ar st s k0 ar' st' k' h gr hI
  have g0 : Wexpand.Grows ar ar' := Word.grows_of_gtw (g := fun x => x.1) gtw_row_cmp h
  unfold certcheck_derive.row_cmp at h
  pb h as n with hn
  cases n with
  | Op op x y =>
    dsimp only at h
    have hget := Word.prefix_get (g0.trans gr).1 ((node_in_ok hn).resolve_right (by simp))
    replace h := ite_ok h
    rcases h with ⟨-, h⟩ | ⟨hlo, h⟩
    · exact bad_row hI h
    pb h as i with hi
    replace h := ite_ok h
    rcases h with ⟨-, h⟩ | ⟨hhi, h⟩
    · exact bad_row hI h
    replace h := ite_ok h
    rcases h with ⟨-, h⟩ | ⟨hy0, h⟩
    · exact bad_row hI h
    have iv : i.val = 205 := by rw [Word.add16_val hi, Word.opCmp_val]; rfl
    have h1 : 200 ≤ op.val := by
      have : ¬ op.val < (ssa_sym.ssa.OP_CMP : U16).val := fun e => hlo ((UScalar.lt_equiv _ _).mpr e)
      rw [Word.opCmp_val] at this; omega
    have h2 : op.val ≤ 205 := by
      have : ¬ i.val < op.val := fun e => hhi ((UScalar.lt_equiv _ _).mpr e)
      omega
    have hA := Word.absArena_op hget (by omega)
    pb h as cc with hcc
    have cv : cc.val = op.val - 200 := by rw [Word.sub16_val hcc, Word.opCmp_val]
    pb h as holds with hholds
    pb h as ⟨wa, ar1, k1⟩ with hwa
    try simp only [uncurry_apply_pair] at h
    pb h as ⟨wb, ar2, k2⟩ with hwb
    try simp only [uncurry_apply_pair] at h
    replace h := ite_ok h
    rcases h with ⟨-, h⟩ | ⟨hwa0, h⟩
    · exact bad_row hI h
    replace h := ite_ok h
    rcases h with ⟨-, h⟩ | ⟨hwb0, h⟩
    · exact bad_row hI h
    pb h as kept with hkept
    replace h := ite_ok h
    rcases h with ⟨-, h⟩ | ⟨-, h⟩
    swap
    · exact bad_row hI h
    pb h as da with hda
    pb h as db with hdb
    pb h as ⟨k3, eqop⟩ with heqop
    try simp only [uncurry_apply_pair] at h
    pb h as equal with hequal
    pb h as exactc with hexact
    pb h as ⟨g1, r⟩ with hr
    try simp only [uncurry_apply_pair] at h
    obtain rfl := finish_arena h
    have eg : g1 = g := by
      have hq := hr
      clear hr h
      replace hq := ite_ok hq
      rcases hq with ⟨-, hq⟩ | ⟨-, hq⟩
      · pb hq as b1
        ok_inj hq; exact hq.1.symm
      replace hq := ite_ok hq
      rcases hq with ⟨-, hq⟩ | ⟨-, hq⟩
      · pb hq as b1
        ok_inj hq; exact hq.1.symm
      replace hq := ite_ok hq
      rcases hq with ⟨-, hq⟩ | ⟨-, hq⟩
      · pb hq as tb
        pb hq as ⟨g2, shape⟩ with hs
        try simp only [uncurry_apply_pair] at hq
        pb hq as dt
        pb hq as zis
        pb hq as zne
        pb hq as b1
        ok_inj hq
        exact hq.1.symm.trans (shape_spec hs).1
      · ok_inj hq; exact hq.1.symm
    rw [eg] at h hr
    clear eg
    have S := c.sem gr
    have ga := dom_of_ws S.ws hI.1.1 hda
    have gb := dom_of_ws S.ws hI.1.1 hdb
    have c0 : cc = 0#u16 ↔ op.val - 200 = 0 :=
      ⟨fun e => by rw [← cv, e]; rfl, fun e => UScalar.eq_of_val_eq (by rw [cv, e]; rfl)⟩
    have c2 : cc = 2#u16 ↔ op.val - 200 = 2 :=
      ⟨fun e => by rw [← cv, e]; rfl, fun e => UScalar.eq_of_val_eq (by rw [cv, e]; rfl)⟩
    have c4 : cc = 4#u16 ↔ op.val - 200 = 4 :=
      ⟨fun e => by rw [← cv, e]; rfl, fun e => UScalar.eq_of_val_eq (by rw [cv, e]; rfl)⟩
    have c5 : cc = 5#u16 ↔ op.val - 200 = 5 :=
      ⟨fun e => by rw [← cv, e]; rfl, fun e => UScalar.eq_of_val_eq (by rw [cv, e]; rfl)⟩
    have feq : eqop = decide (op.val - 200 = 0 ∨ op.val - 200 = 2) := by
      replace heqop := ite_ok heqop
      rcases heqop with ⟨e, q⟩ | ⟨e, q⟩
      · ok_inj q
        rw [← q.2]; exact (decide_eq_true (.inl (c0.mp e))).symm
      · pb q as b1 with hb1
        ok_inj q
        rw [← q.2]
        have hb := ite_bool hb1
        have n0 : ¬ op.val - 200 = 0 := fun e' => e (c0.mpr e')
        cases b1
        · exact (decide_eq_false (fun o => o.elim n0 fun e' => by
            have := hb.mpr (c2.mpr e'); cases this)).symm
        · exact (decide_eq_true (.inr (c2.mp (hb.mp rfl)))).symm
    have fequal := ite_bool hequal
    have fexact : exactc = decide (op.val - 200 ≤ 1) := by
      have hb := ite_bool hexact
      have e1 : cc ≤ 1#u16 ↔ op.val - 200 ≤ 1 := by
        rw [← cv]; exact UScalar.le_equiv _ _
      cases exactc
      · exact (decide_eq_false (fun o => by have := hb.mpr (e1.mpr o); cases this)).symm
      · exact (decide_eq_true (e1.mp (hb.mp rfl))).symm
    have fne : ¬ equal = true → eqop = !holds := by
      intro e
      have : ¬ eqop = holds := fun q => e (fequal.mpr q)
      cases eqop <;> cases holds <;> first | rfl | exact absurd rfl this
    refine finish_row c hA hI h fun e => ?_
    subst e
    refine c.op2 hget (by omega) (Word.opSig_cmp h1 (by omega)) hy0 fun va vb v' fa fb hva hvb hev => ?_
    have Ra := c.opnd hwx hwa hwa0 ((word_grows hwb).trans gr) fa hva
    have Rb := c.opnd hwx hwb hwb0 gr fb hvb
    obtain ⟨cop, res, hcop, hres, rfl⟩ := Word.evalOpX_cmp h1 (by omega) hev
    suffices D : Word.Decides V.names op va vb holds by rw [D cop res hcop hres]
    replace hr := ite_ok hr
    rcases hr with ⟨-, hr⟩ | ⟨-, hr⟩
    · -- `AX_WEQ`
      pb hr as b0 with hb0
      ok_inj hr
      obtain ⟨-, rfl⟩ := hr
      replace hr := hb0
      replace hr := guard_ok hr
      obtain ⟨e3, hr⟩ := hr
      replace hr := guard_ok hr
      obtain ⟨eq, hr⟩ := hr
      have e3' : op.val - 200 ≤ 3 := by rw [← cv]; exact (UScalar.le_equiv _ _).mp e3
      exact dec_weq e3' (by rw [← feq]; exact fequal.mp eq) (words_eq_ok S.ws hI.1 hr) Ra Rb
    replace hr := ite_ok hr
    rcases hr with ⟨-, hr⟩ | ⟨-, hr⟩
    · -- `AX_IMM_NE`
      pb hr as b0 with hb0
      ok_inj hr
      obtain ⟨-, rfl⟩ := hr
      replace hr := hb0
      replace hr := guard_ok hr
      obtain ⟨ex, hr⟩ := hr
      replace hr := ite_ok hr
      rcases hr with ⟨-, hr⟩ | ⟨ne, hr⟩
      · cases Result.ok_injective hr
      pb hr as b1 with hb1
      replace hr := guard_ok hr
      obtain ⟨e1, hr⟩ := hr
      subst e1
      pb hr as b2 with hb2
      rw [fexact] at ex
      refine dec_imm_ne (of_decide_eq_true ex) (by rw [← feq]; exact fne ne)
        (words_ne_ok S.ws hI.1 hb1) ?_ Ra Rb
      replace hr := ite_ok hr
      rcases hr with ⟨e2, -⟩ | ⟨-, hr⟩
      · subst e2; exact .inl (imm_of ga hb2)
      · exact .inr (imm_of gb hr)
    -- `AX_TERMCMP`
    replace hr := ite_ok hr
    rcases hr with ⟨-, hr⟩ | ⟨-, hr⟩
    swap
    · ok_inj hr; exact absurd hr.2 (by simp)
    pb hr as tb with htb
    pb hr as ⟨g2, shape⟩ with hshape
    try simp only [uncurry_apply_pair] at hr
    pb hr as dt with hdt
    pb hr as zis with hzis
    pb hr as zne with hzne
    pb hr as b0 with hb0
    ok_inj hr
    obtain ⟨-, rfl⟩ := hr
    replace hr := hb0
    replace hr := guard_ok hr
    obtain ⟨es, hr⟩ := hr
    subst es
    obtain ⟨htb0, xe, ye, z, k, hnode, hk, hx2, hy2, hz2, hfl, hep, hex⟩ := (shape_spec hshape).2 rfl
    have gt := dom_if S.ws hI.1.1 hdt
    have row := c.cmp tb.val k wa wb ye.val z.val xe.val
      ((find_term_cmp_ok htb htb0).of_prefix gr.1)
      (Wexpand.word_node hnode gr (Word.decodeLeaf_termCmp (hk ▸ Word.termCmpCode_ge)))
      hk hx2 hy2 hz2 hfl hep va vb Ra Rb
    rw [hex, fexact] at row
    have fzis : zis = true → (ρ tb.val == 0#64) = true := by
      rintro rfl
      replace hzis := guard_ok hzis
      obtain ⟨-, q⟩ := hzis
      pb q as o with ho
      pb q as b1 with hb1
      replace q := guard_ok q
      obtain ⟨e, -⟩ := q
      have ek := known_ok gt (by rw [ho, Wexpand.eq_some_true_u64 hb1 e])
      exact beq_iff_eq.mpr ek
    have fzne : zne = true → (ρ tb.val == 0#64) = false := by
      rintro rfl
      replace hzne := guard_ok hzne
      obtain ⟨-, q⟩ := hzne
      exact beq_eq_false_iff_ne.mpr (word_ne_ok hI.1.2.1 gt q)
    replace hr := dup_or hr
    rcases hr with ⟨h45, hr⟩ | ⟨n4, n5, hr⟩
    · pb hr as ltT with hltT
      pb hr as ltF with hltF
      pb hr as want with hwant
      have fT : ltT = true → (ρ tb.val).slt 0#64 = true := by
        intro e
        have q := (IScalar.lt_equiv _ _).mp ((ite_bool hltT).mp e)
        have z0 : (0#i64 : I64).val = 0 := rfl
        have q2 : (ρ tb.val).toInt ≤ dt.shi.val := gt.2.2.1
        rw [slt_zero]; exact decide_eq_true (by omega)
      have fF : ltF = true → (ρ tb.val).slt 0#64 = false := by
        intro e
        have q := (IScalar.le_equiv _ _).mp ((ite_bool hltF).mp e)
        have z0 : (0#i64 : I64).val = 0 := rfl
        have q2 : dt.slo.val ≤ (ρ tb.val).toInt := gt.2.1
        rw [slt_zero]; exact decide_eq_false (by omega)
      have fw : (ρ tb.val).slt 0#64 = want := by
        replace hr := ite_ok hr
        rcases hr with ⟨e, hr⟩ | ⟨e, hr⟩
        · rw [e]; exact fT (Result.ok_injective hr)
        · rw [fF (Result.ok_injective hr)]; symm; simpa using e
      have hc45 : op.val - 200 = 4 ∨ op.val - 200 = 5 := h45.imp c4.mp c5.mp
      refine dec_term_cmp (by omega) row (fun e => ?_) (fun e => ?_) (fun e => absurd e (by omega))
        (fun e => absurd e (by omega)) Ra Rb
      · rw [fw]
        replace hwant := ite_ok hwant
        rcases hwant with ⟨-, q⟩ | ⟨q, -⟩
        · exact (Result.ok_injective q).symm
        · exact absurd (c4.mpr e) q
      · rw [fw]
        replace hwant := ite_ok hwant
        rcases hwant with ⟨q, -⟩ | ⟨-, q⟩
        · exact absurd (c4.mp q) (by omega)
        · replace q := ite_ok q
          rcases q with ⟨e1, q⟩ | ⟨e1, q⟩
          · rw [e1, ← Result.ok_injective q]; rfl
          · have : holds = false := by simpa using e1
            rw [this, ← Result.ok_injective q]; rfl
    · have m4 : ¬ op.val - 200 = 4 := fun e => n4 (c4.mpr e)
      have m5 : ¬ op.val - 200 = 5 := fun e => n5 (c5.mpr e)
      replace hr := ite_ok hr
      rcases hr with ⟨e, hr⟩ | ⟨e, hr⟩
      · have hz := fzis (Result.ok_injective hr)
        have hq := fequal.mp e
        rw [feq] at hq
        refine dec_term_cmp (by omega) row (fun e => absurd e m4) (fun e => absurd e m5)
          (fun e => ?_) (fun e => ?_) Ra Rb
        · rw [hz, ← hq]; exact (decide_eq_true e).symm
        · rw [hz, ← hq, decide_eq_false (by omega)]; rfl
      · have hz := fzne (Result.ok_injective hr)
        have hq := fne e
        rw [feq] at hq
        have hh : holds = !decide (op.val - 200 = 0 ∨ op.val - 200 = 2) := by rw [hq]; simp
        refine dec_term_cmp (by omega) row (fun e => absurd e m4) (fun e => absurd e m5)
          (fun e => ?_) (fun e => ?_) Ra Rb
        · rw [hz, hh, decide_eq_true e]; rfl
        · rw [hz, hh, decide_eq_false (by omega)]; rfl
  | _ => exact bad_row hI h

end Rows

end BeamcProofs.RouteB.Derive
