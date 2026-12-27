/-
LIT-VALUE-FROM-VERIFY (1), the checker half: what an accepted `encode::verify::lits::check`
establishes (B3, #1980).

`check prog out` decodes the literal areas of `out`, binds every literal symbol `beamc_lit_n` to its
area-relative place (`bind_symbol`), asks every literal a `LeaSym` materialises to have one, binds
the record defaults (`records`), and then checks the object of every bound literal at its place,
children first-come (`object`, the work list). This file states the outcome over plain lists
(`Top/LitRepr.lean`'s `ObjOK`): `check_spec` gives the decoded areas and a final place map `plOf`
under which every bound literal's object has its node's layout, and every pointer literal a
`LeaSym` materialises is bound at its symbol's place. The work-list invariant: a place, once
bound, never changes (`bind` refuses `NOWHERE`, #1980), every bound literal is queued, and every
dequeued literal's object was checked.
-/
import BeamcCore.Verify.Funs
import BeamcProofs.Opt.EscapeLoop
import BeamcProofs.Ssa.VerifyCommon
import BeamcProofs.ScalarEval
import BeamcProofs.Spec.ValueAbi
import BeamcProofs.Top.LitRepr
import BeamcProofs.Opt.FullPassSound.Fold.Cloning

open Aeneas Aeneas.Std Result ControlFlow

set_option linter.unusedSimpArgs false

namespace BeamcProofs.EncodeVerify.Lits

open BeamcCore.Verify BeamcCore.Opt
open BeamcProofs.Spec
open BeamcProofs.Top.LitValue
open BeamcProofs.Ssa (bind_eq_ok vidx_ok sidx_ok push_ok add1_ok)

abbrev LPlace := encode.verify.lits.Place
abbrev LWord := encode.verify.lits.Word
abbrev LCheck := encode.verify.lits.Check

/-! ## Scalars -/

theorem uadd_val {ty} {x y z : UScalar ty} (h : x + y = ok z) : z.val = x.val + y.val := by
  have e := UScalar.add_equiv x y
  rw [h] at e; simp at e; exact e.2.1

theorem usub_val {ty} {x y z : UScalar ty} (h : x - y = ok z) : z.val = x.val - y.val := by
  have e := UScalar.sub_equiv x y
  rw [h] at e; simp at e; omega

theorem udiv8_val {x z : Std.U32} (h : x / 8#u32 = ok z) : z.val = x.val / 8 := by
  rw [BeamcProofs.u32_div8] at h
  cases Result.ok_injective h
  show (x.bv >>> 3).toNat = _
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; rfl

theorem urem8_val {x z : Std.U32} (h : x % 8#u32 = ok z) : z.val = x.val % 8 := by
  have e := UScalar.rem_spec x (y := 8#u32) (by decide)
  rw [h] at e
  simpa using e

theorem cast_u32_usize {n : Std.U32} {li : Std.Usize}
    (h : lift (UScalar.cast .Usize n) = ok li) : li.val = n.val := by
  have := Result.ok_injective h
  rw [← this]; exact BeamcProofs.Ssa.cast_usize n

theorem cast_usize_u64 {n : Std.Usize} {x : Std.U64}
    (h : lift (UScalar.cast .U64 n) = ok x) : x.val = n.val := by
  have := Result.ok_injective h
  rw [← this]; simp only [UScalar.cast_val_eq, UScalarTy.numBits]
  apply Nat.mod_eq_of_lt
  have := n.hBounds
  rcases System.Platform.numBits_eq with e | e <;> simp only [UScalarTy.numBits, e] at this ⊢ <;> omega

theorem cast_u32_u64 {n : Std.U32} {x : Std.U64}
    (h : lift (UScalar.cast .U64 n) = ok x) : x.val = n.val := by
  have := Result.ok_injective h
  rw [← this]; simp only [UScalar.cast_val_eq, UScalarTy.numBits]
  apply Nat.mod_eq_of_lt
  have := n.hBounds; simp only [UScalarTy.numBits] at this; omega

theorem vidx_mut {α} {v : alloc.vec.Vec α} {i : Std.Usize} {p : α × (α → alloc.vec.Vec α)}
    (h : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) v i = ok p) :
    i.val < v.val.length ∧ ∀ y, (p.2 y).val = v.val.set i.val y := by
  rw [alloc.vec.Vec.index_mut_slice_index] at h
  unfold alloc.vec.Vec.index_mut_usize at h
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨x, hx, h⟩ := h
  have hx' : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok x := by
    rw [alloc.vec.Vec.index_slice_index]; exact hx
  obtain ⟨hi, _⟩ := vidx_ok _ _ _ hx'
  refine ⟨hi, fun y => ?_⟩
  rw [← Result.ok_injective h]
  simp

/-! ## Places and words -/

theorem place_eq (a b : LPlace) :
    ∃ r, encode.verify.lits.Place.Insts.CoreCmpPartialEqPlace.eq a b = ok r ∧ (r = true ↔ a = b) := by
  unfold encode.verify.lits.Place.Insts.CoreCmpPartialEqPlace.eq
  rcases a with ⟨ra, oa⟩; rcases b with ⟨rb, ob⟩
  by_cases h : ra = rb
  · subst h; simp
  · simp [h]

theorem place_eq_ok {a b : LPlace} {r : Bool}
    (h : encode.verify.lits.Place.Insts.CoreCmpPartialEqPlace.eq a b = ok r) : (r = true ↔ a = b) := by
  obtain ⟨r', h', e⟩ := place_eq a b
  rw [h'] at h; cases Result.ok_injective h; exact e

theorem nowhere_off : encode.verify.lits.NOWHERE.offset.val = 2 ^ 32 - 1 ∧
    encode.verify.lits.NOWHERE.readonly = false := by
  unfold encode.verify.lits.NOWHERE; exact ⟨rfl, rfl⟩

/-- `word_at` is `wordAt`. -/
theorem word_at_eq {a : encode.verify.lits.Areas} {pl : LPlace} {k : Std.Usize}
    {r : Option LWord} (h : encode.verify.lits.word_at a pl k = ok r) :
    r = wordAt a.ro.val a.storage.val pl k.val := by
  unfold encode.verify.lits.word_at at h
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨i, hi, h⟩ := h
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨i1, hi1, h⟩ := h
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨w, hw, h⟩ := h
  have ei := udiv8_val hi
  have ei1 := cast_u32_usize hi1
  have ew := uadd_val hw
  unfold wordAt
  try dsimp only at h
  split at h
  · rename_i hr
    simp only [hr, ↓reduceIte]
    try dsimp only at h
    split at h
    · rename_i hlt
      replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨x, hx, h⟩ := h
      cases Result.ok_injective h
      obtain ⟨hb, rfl⟩ := vidx_ok _ _ _ hx
      have hb' : w.val < a.ro.val.length := hb
      rw [show pl.offset.val / 8 + k.val = w.val by omega, List.getElem?_eq_getElem hb']
      rfl
    · rename_i hlt
      cases Result.ok_injective h
      have : a.ro.val.length ≤ w.val := by simpa [alloc.vec.Vec.len] using hlt
      rw [show pl.offset.val / 8 + k.val = w.val by omega, List.getElem?_eq_none this]; rfl
  · rename_i hr
    simp only [hr, Bool.false_eq_true, ↓reduceIte]
    try dsimp only at h
    split at h
    · rename_i hlt
      replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨x, hx, h⟩ := h
      cases Result.ok_injective h
      obtain ⟨hb, rfl⟩ := vidx_ok _ _ _ hx
      rw [show pl.offset.val / 8 + k.val = w.val by omega, List.getElem?_eq_getElem hb]
    · rename_i hlt
      cases Result.ok_injective h
      have : a.storage.val.length ≤ w.val := by simpa [alloc.vec.Vec.len] using hlt
      rw [show pl.offset.val / 8 + k.val = w.val by omega, List.getElem?_eq_none this]

/-- The untagged base the checker reads an object at addresses the same words. -/
theorem wordAt_base (ro : List Std.U64) (st : List LWord) (pl : LPlace) (o : Std.U32)
    (ho : o.val = pl.offset.val - pl.offset.val % 8) (k : Nat) :
    wordAt ro st { pl with offset := o } k = wordAt ro st pl k := by
  unfold wordAt
  simp only [ho]
  rw [show (pl.offset.val - pl.offset.val % 8) / 8 = pl.offset.val / 8 by omega]

theorem word_eq_imm {w : Option LWord} {v : Std.U64} {r : Bool}
    (h : BeamcCore.LowerRt.core.option.Option.Insts.CoreCmpPartialEqOption.eq
      encode.verify.lits.Word.Insts.CoreCmpPartialEqWord w (some (.Imm v)) = ok r) :
    r = true → w = some (.Imm v) := by
  intro hr; subst hr
  rcases w with _ | ⟨u⟩ | ⟨q⟩ <;>
    simp_all [BeamcCore.LowerRt.core.option.Option.Insts.CoreCmpPartialEqOption.eq,
      encode.verify.lits.Word.Insts.CoreCmpPartialEqWord.eq, core.cmp.impls.PartialEqU64.eq,
      read_discriminant, lift] <;>
    first | decide | (revert h; decide) | (split at h <;> simp_all) | skip

/-- `imm` accepts exactly the immediate `v` at word `k`. -/
theorem imm_spec {c : LCheck} {pl : LPlace} {k : Std.Usize} {v : Std.U64} {r : Bool}
    (h : encode.verify.lits.imm c pl k v = ok r) :
    r = true → ImmAt c.areas.ro.val c.areas.storage.val pl k.val v.val := by
  unfold encode.verify.lits.imm at h
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨o, ho, h⟩ := h
  intro hr
  have := word_eq_imm h hr
  rw [word_at_eq ho] at this
  exact ⟨v, this, rfl⟩

/-! ## Immediates -/

theorem immediate_spec (node : ssa.LitNode) :
    ∃ o, encode.verify.lits.immediate node = ok o ∧ o.map (·.val) = immNat node := by
  cases node with
  | Small x =>
    simp only [encode.verify.lits.immediate, immNat]
    by_cases fx : fixMin ≤ x.val ∧ x.val ≤ fixMax
    · obtain ⟨t, et, ev⟩ := encodeSmall_eq_abi x fx
      refine ⟨some t, et, ?_⟩
      simp [fx, ev]
    · have hs := BeamcProofs.Abi.encode_small_spec x
      have : ¬ (BeamcProofs.Abi.smallMin ≤ x.val ∧ x.val ≤ BeamcProofs.Abi.smallMax) := by
        simpa [BeamcProofs.Abi.smallMin, BeamcProofs.Abi.smallMax, fixMin, fixMax] using fx
      simp only [this, ↓reduceIte] at hs
      exact ⟨none, hs, by simp [fx]⟩
  | Atom x =>
    obtain ⟨t, et, ev⟩ := encodeAtom_eq_abi x
    refine ⟨some t, ?_, by simp [immNat, ev]⟩
    simp only [encode.verify.lits.immediate, et, bind_ok]
  | Nil =>
    refine ⟨some beamc_core.abi.TERM_NIL, by simp only [encode.verify.lits.immediate], ?_⟩
    simp [immNat, beamc_core.abi.TERM_NIL, termNil]
  | _ => exact ⟨none, rfl, rfl⟩

theorem immediate_val {node : ssa.LitNode} {o : Option Std.U64}
    (h : encode.verify.lits.immediate node = ok o) : o.map (·.val) = immNat node := by
  obtain ⟨o', h', e⟩ := immediate_spec node
  rw [h'] at h; cases Result.ok_injective h; exact e

/-! ## The check state -/

open Classical in
/-- The place a check state gives literal `i`: `none` while unbound (`NOWHERE`). -/
noncomputable def plOf (c : LCheck) (i : Nat) : Option LPlace :=
  match c.place.val[i]? with
  | some q => if q = encode.verify.lits.NOWHERE then none else some q
  | none => none

theorem plOf_some {c : LCheck} {i : Nat} {q : LPlace} (h : plOf c i = some q) :
    c.place.val[i]? = some q ∧ q ≠ encode.verify.lits.NOWHERE := by
  unfold plOf at h
  split at h
  · rename_i q' hq
    split at h
    · cases h
    · cases h; exact ⟨hq, by assumption⟩
  · cases h

/-- `c'` extends `c`: same areas and arena size, bound places kept, queue extended. -/
def Mono (c c' : LCheck) : Prop :=
  c'.areas = c.areas ∧ c'.place.val.length = c.place.val.length ∧
  (∀ i q, plOf c i = some q → plOf c' i = some q) ∧ c.work.val <+: c'.work.val

theorem Mono.refl (c : LCheck) : Mono c c := ⟨rfl, rfl, fun _ _ h => h, List.prefix_refl _⟩

theorem Mono.trans {a b c : LCheck} (h1 : Mono a b) (h2 : Mono b c) : Mono a c :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, fun i q h => h2.2.2.1 i q (h1.2.2.1 i q h),
    h1.2.2.2.trans h2.2.2.2⟩

/-- Every bound literal is queued. -/
def Good (c : LCheck) : Prop :=
  (∀ i q, plOf c i = some q → ∃ w ∈ c.work.val, w.val = i) ∧
  (∀ w ∈ c.work.val, ∃ q, plOf c w.val = some q)

/-- `bind`: on success the child is bound at `p` (never `NOWHERE`), not an immediate. -/
theorem bind_spec {lits : Slice ssa.LitNode} {c c' : LCheck} {child : Std.U32} {p : LPlace}
    {b : Bool} (h : encode.verify.lits.bind lits c child p = ok (b, c')) :
    Mono c c' ∧ (Good c → Good c') ∧
      (b = true → plOf c' child.val = some p ∧ ∃ node, lits.val[child.val]? = some node ∧
        immNat node = none) := by
  unfold encode.verify.lits.bind at h
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨ci, hci, h⟩ := h
  have eci := cast_u32_usize hci
  try dsimp only at h
  split at h
  · cases Result.ok_injective h; exact ⟨Mono.refl c, id, by simp⟩
  rename_i hlt
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨b0, hb0, h⟩ := h
  have e0 := place_eq_ok hb0
  try dsimp only at h
  split at h
  · cases Result.ok_injective h; exact ⟨Mono.refl c, id, by simp⟩
  rename_i hnw
  have pnw : p ≠ encode.verify.lits.NOWHERE := fun e => hnw (e0.mpr e)
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨ln, hln, h⟩ := h
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨o, ho, h⟩ := h
  obtain ⟨hb, rfl⟩ := sidx_ok _ _ _ hln
  have hn : lits.val[child.val]? = some lits.val[ci.val] := by
    rw [← eci]; exact List.getElem?_eq_getElem hb
  try dsimp only at h
  split at h
  · cases Result.ok_injective h; exact ⟨Mono.refl c, id, by simp⟩
  rename_i hsome
  have himm : immNat lits.val[ci.val] = none := by
    rw [← immediate_val ho]; simp [core.option.Option.is_some] at hsome; simp [hsome]
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨p1, hp1, h⟩ := h
  obtain ⟨hpl, rfl⟩ := vidx_ok _ _ _ hp1
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨b2, hb2, h⟩ := h
  have e2 := place_eq_ok hb2
  try dsimp only at h
  split at h
  · rename_i hb2t
    have was : c.place.val[ci.val] = encode.verify.lits.NOWHERE := e2.mp hb2t
    replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨pr, hpr, h⟩ := h
    replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨v, hv, h⟩ := h
    cases Result.ok_injective h
    obtain ⟨-, hset⟩ := vidx_mut hpr
    have hw := push_ok _ _ _ hv
    have plc : ∀ i, plOf { c with place := pr.2 p, work := v } i =
        if i = ci.val then some p else plOf c i := by
      intro i
      unfold plOf
      simp only [hset]
      by_cases e : i = ci.val
      · subst e; simp [List.getElem?_set_self hpl, pnw]
      · simp only [e, ↓reduceIte]
        rw [List.getElem?_set_ne (Ne.symm e)]
    have unb : plOf c ci.val = none := by
      unfold plOf; rw [List.getElem?_eq_getElem hpl, was]; simp
    refine ⟨⟨rfl, by simp [hset], fun i q hq => ?_, by rw [hw]; exact List.prefix_append _ _⟩,
      fun g => ⟨fun i q hq => ?_, fun w hw' => ?_⟩, fun _ => ⟨by rw [plc, ← eci]; simp, _, hn, himm⟩⟩
    · rw [plc]
      have : i ≠ ci.val := by rintro rfl; rw [unb] at hq; cases hq
      simp [this, hq]
    · rw [plc] at hq
      rw [hw]
      by_cases e : i = ci.val
      · exact ⟨child, by simp, by rw [e, eci]⟩
      · simp only [e, ↓reduceIte] at hq
        obtain ⟨w, hw', hv'⟩ := g.1 i q hq
        exact ⟨w, List.mem_append_left _ hw', hv'⟩
    · rw [hw] at hw'
      rw [plc]
      rcases List.mem_append.mp hw' with hw' | hw'
      · obtain ⟨q, hq⟩ := g.2 w hw'
        have : w.val ≠ ci.val := by intro e; rw [e, unb] at hq; cases hq
        exact ⟨q, by simp [this, hq]⟩
      · simp at hw'; subst hw'; exact ⟨p, by simp [eci]⟩
  · rename_i hb2f
    replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨b3, hb3, h⟩ := h
    cases Result.ok_injective h
    have e3 := place_eq_ok hb3
    refine ⟨Mono.refl c, id, fun hb3t => ⟨?_, _, hn, himm⟩⟩
    have eq : c.place.val[ci.val] = p := e3.mp hb3t
    unfold plOf
    rw [← eci, List.getElem?_eq_getElem hpl, eq]
    simp [pnw]


/-! ## Slots -/

theorem SlotOK.mono {lits : List ssa.LitNode} {ro : List Std.U64} {st : List LWord}
    {pl pl' : Nat → Option LPlace} (m : ∀ i q, pl i = some q → pl' i = some q)
    {a : LPlace} {k c : Nat} (h : SlotOK lits ro st pl a k c) : SlotOK lits ro st pl' a k c := by
  obtain ⟨node, hn, hm⟩ := h
  refine ⟨node, hn, ?_⟩
  cases hi : immNat node with
  | some v => rw [hi] at hm; exact hm
  | none =>
    rw [hi] at hm
    obtain ⟨q, hw, hq⟩ := hm
    exact ⟨q, hw, m _ _ hq⟩

theorem ObjOK.mono {lits : List ssa.LitNode} {ro : List Std.U64} {st : List LWord}
    {pl pl' : Nat → Option LPlace} (m : ∀ i q, pl i = some q → pl' i = some q)
    {a : LPlace} {node : ssa.LitNode} (h : ObjOK lits ro st pl a node) :
    ObjOK lits ro st pl' a node := by
  cases node with
  | Cons hd tl => exact ⟨h.1, SlotOK.mono m h.2.1, SlotOK.mono m h.2.2⟩
  | Tuple es => exact ⟨h.1, h.2.1, fun k c hk => SlotOK.mono m (h.2.2 k c hk)⟩
  | FloatBits b => exact h
  | BigInt n mag => exact h
  | Binary bs sz => exact h
  | Map ks vs => exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun k c hk => SlotOK.mono m (h.2.2.2.2.1 k c hk),
      fun k c hk => SlotOK.mono m (h.2.2.2.2.2 k c hk)⟩
  | ExternalFun _ _ _ => exact h
  | NativeRecord _ _ _ _ _ => trivial
  | Small _ => exact h
  | Atom _ => exact h
  | Nil => exact h

/-- `slot`: on success, slot `k` holds the child's immediate or a reference to its bound place. -/
theorem slot_spec {lits : Slice ssa.LitNode} {c c' : LCheck} {pl : LPlace} {k : Std.Usize}
    {child : Std.U32} {b : Bool} (h : encode.verify.lits.slot lits c pl k child = ok (b, c')) :
    Mono c c' ∧ (Good c → Good c') ∧
      (b = true → SlotOK lits.val c.areas.ro.val c.areas.storage.val (plOf c') pl k.val child.val) := by
  unfold encode.verify.lits.slot at h
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨ci, hci, h⟩ := h
  have eci := cast_u32_usize hci
  try dsimp only at h
  split at h
  · cases Result.ok_injective h; exact ⟨Mono.refl c, id, by simp⟩
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨got, hgot, h⟩ := h
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨ln, hln, h⟩ := h
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨o, ho, h⟩ := h
  obtain ⟨hb, rfl⟩ := sidx_ok _ _ _ hln
  have hn : lits.val[child.val]? = some lits.val[ci.val] := by
    rw [← eci]; exact List.getElem?_eq_getElem hb
  have ev := immediate_val ho
  have eg := word_at_eq hgot
  cases o with
  | none =>
    simp only at h
    cases got with
    | none => cases Result.ok_injective h; exact ⟨Mono.refl c, id, by simp⟩
    | some w =>
      cases w with
      | Imm _ => cases Result.ok_injective h; exact ⟨Mono.refl c, id, by simp⟩
      | Ref q =>
        obtain ⟨m, g, hb'⟩ := bind_spec h
        refine ⟨m, g, fun hbt => ?_⟩
        obtain ⟨hq, -⟩ := hb' hbt
        refine ⟨_, hn, ?_⟩
        rw [← ev]
        exact ⟨q, eg.symm, hq⟩
  | some v =>
    simp only at h
    replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨r, hr, h⟩ := h
    cases Result.ok_injective h
    refine ⟨Mono.refl c, id, fun hbt => ⟨_, hn, ?_⟩⟩
    rw [← ev]
    simp only [Option.map_some]
    exact ⟨v, by rw [← eg]; exact word_eq_imm hr hbt, rfl⟩

/-! ## Byte words -/

theorem umul_val {ty} {x y z : UScalar ty} (h : x * y = ok z) : z.val = x.val * y.val := by
  have e := UScalar.mul_equiv x y
  rw [show x.mul y = x * y from rfl, h] at e; simp at e; exact e.2.1

theorem u8_cast_u64 {x : Std.U8} {y : Std.U64} (h : lift (UScalar.cast .U64 x) = ok y) :
    y.val = x.val := by
  have := Result.ok_injective h
  rw [← this]; simp only [UScalar.cast_val_eq, UScalarTy.numBits]
  apply Nat.mod_eq_of_lt
  have := x.hBounds; simp only [UScalarTy.numBits] at this; omega

/-- `le_word bytes l` is word `l` of the bytes, little-endian, zero-padded. -/
theorem le_word_spec {bytes : Slice Std.U8} {l : Std.Usize} {w : Std.U64}
    (h : encode.verify.lits.le_word bytes l = ok w) : w.val = leWordOf bytes.val l.val := by
  unfold encode.verify.lits.le_word encode.verify.lits.le_word_loop at h
  let chunk := ((bytes.val.drop (8 * l.val)).map (·.val))
  refine BeamcProofs.Opt.Escape.loop_success
    (I := fun x : Std.U64 × Std.Usize => x.2.val ≤ 8 ∧ x.1.val = leNat (chunk.take x.2.val))
    (Q := fun y : Std.U64 => y.val = leWordOf bytes.val l.val) _ ?_ ?_ (0#u64, 0#usize) w
    ⟨by simp, by simp [leNat]⟩ h
  · rintro ⟨w0, b⟩ ⟨w1, b1⟩ ⟨hb8, hw⟩ hs
    try dsimp only at *
    unfold encode.verify.lits.le_word_loop.body at hs
    try simp only [] at hs
    split at hs
    swap; · cases Result.ok_injective hs
    rename_i hlt
    have hb8' : b.val < 8 := by simpa using hlt
    replace hs := (bind_eq_ok _ _ _).mp hs; obtain ⟨i, hi, hs⟩ := hs
    replace hs := (bind_eq_ok _ _ _).mp hs; obtain ⟨bi, hbi, hs⟩ := hs
    replace hs := (bind_eq_ok _ _ _).mp hs; obtain ⟨w2, hw2, hs⟩ := hs
    replace hs := (bind_eq_ok _ _ _).mp hs; obtain ⟨b2, hb2, hs⟩ := hs
    cases Result.ok_injective hs
    have ei : i.val = l.val * 8 := by have := umul_val hi; simpa using this
    have ebi := uadd_val hbi
    have eb2 := add1_ok _ _ hb2
    refine ⟨by omega, ?_⟩
    rw [eb2]
    have hlt8 : leNat (chunk.take b.val) < 256 ^ b.val := by
      have := leNat_lt (chunk.take b.val) (by
        intro x hx
        have hx' : x ∈ (bytes.val.drop (8 * l.val)).map (·.val) := by
          have := List.mem_of_mem_take hx; simpa [chunk, List.map_drop] using this
        obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx'
        exact y.hBounds)
      simpa [List.length_take] using lt_of_lt_of_le this
        (Nat.pow_le_pow_right (by norm_num) (by simp))
    split at hw2
    · rename_i hin
      replace hw2 := (bind_eq_ok _ _ _).mp hw2; obtain ⟨x, hx, hw2⟩ := hw2
      replace hw2 := (bind_eq_ok _ _ _).mp hw2; obtain ⟨x3, hx3, hw2⟩ := hw2
      replace hw2 := (bind_eq_ok _ _ _).mp hw2; obtain ⟨sh, hsh, hw2⟩ := hw2
      replace hw2 := (bind_eq_ok _ _ _).mp hw2; obtain ⟨x5, hx5, hw2⟩ := hw2
      cases Result.ok_injective hw2
      obtain ⟨hxl, rfl⟩ := sidx_ok _ _ _ hx
      have e3 := u8_cast_u64 hx3
      have esh : sh.val = 8 * b.val := by have := umul_val hsh; simpa using this
      rw [BeamcProofs.ushl_u_ok _ _ (by simp [UScalarTy.numBits]; omega)] at hx5
      cases Result.ok_injective hx5
      have hin' : bi.val < bytes.val.length := by simpa using hin
      have hc : chunk[b.val]? = some (bytes.val[bi.val]).val := by
        simp only [chunk, List.getElem?_map, List.getElem?_drop]
        rw [show 8 * l.val + b.val = bi.val by omega, List.getElem?_eq_getElem hin']; rfl
      rw [List.take_add_one, hc, Option.toList_some, leNat_append, ← hw]
      simp only [UScalar.val_or, leNat, List.length_take]
      have hbl : b.val ≤ chunk.length := by
        have := (List.getElem?_eq_some_iff.mp hc).1; omega
      rw [Nat.min_eq_left hbl]
      show w0.val ||| (x3.bv <<< sh.val).toNat = _
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
      simp only [UScalarTy.numBits]
      have xb : x3.bv.toNat < 256 := by
        have : x3.bv.toNat = x3.val := rfl
        rw [this, e3]; exact (bytes.val[bi.val]).hBounds
      have : x3.bv.toNat * 2 ^ sh.val % 2 ^ 64 = 2 ^ (8 * b.val) * x3.bv.toNat := by
        rw [esh, Nat.mod_eq_of_lt]
        · ring
        · calc x3.bv.toNat * 2 ^ (8 * b.val) < 256 * 2 ^ (8 * b.val) := by
                apply Nat.mul_lt_mul_of_pos_right xb (Nat.two_pow_pos _)
            _ ≤ 2 ^ 64 := by
                rw [show (256 : Nat) = 2 ^ 8 by norm_num, ← Nat.pow_add]
                exact Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [this, Nat.or_comm, ← Nat.two_pow_add_eq_or_of_lt (by
        rw [hw, Nat.pow_mul]; simpa using hlt8)]
      have : x3.bv.toNat = (bytes.val[bi.val]).val := e3
      rw [this, Nat.pow_mul]; norm_num; ring
    · rename_i hin
      cases Result.ok_injective hw2
      rw [hw]
      have hin' : bytes.val.length ≤ bi.val := by simpa using hin
      congr 1
      rw [List.take_add_one, List.getElem?_eq_none (by simp [chunk]; omega)]
      simp
  · rintro ⟨w0, b⟩ y ⟨hb8, hw⟩ hs
    try dsimp only at *
    unfold encode.verify.lits.le_word_loop.body at hs
    try simp only [] at hs
    split at hs
    · rename_i hlt
      replace hs := (bind_eq_ok _ _ _).mp hs; obtain ⟨_, -, hs⟩ := hs
      replace hs := (bind_eq_ok _ _ _).mp hs; obtain ⟨_, -, hs⟩ := hs
      replace hs := (bind_eq_ok _ _ _).mp hs; obtain ⟨_, -, hs⟩ := hs
      replace hs := (bind_eq_ok _ _ _).mp hs; obtain ⟨_, -, hs⟩ := hs
      cases Result.ok_injective hs
    · rename_i hlt
      cases Result.ok_injective hs
      have : b.val = 8 := by have : ¬ b.val < 8 := by simpa using hlt
                             omega
      try simp only at hw
      rw [hw, this, leWordOf, List.map_take]

/-- `bytes_words`: on success, words `k ..` of the object are the byte words. -/
theorem bytes_words_spec {c : LCheck} {pl : LPlace} {k : Std.Usize} {bytes : Slice Std.U8}
    {r : Bool} (h : encode.verify.lits.bytes_words c pl k bytes = ok r) :
    r = true → BytesAt c.areas.ro.val c.areas.storage.val pl k.val bytes.val := by
  unfold encode.verify.lits.bytes_words at h
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨i1, hi1, h⟩ := h
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨nw, hnw, h⟩ := h
  have e1 := uadd_val hi1
  have enw : nw.val = (bytes.val.length + 7) / 8 := by
    have e := UScalar.div_spec i1 (y := 8#usize) (by decide)
    obtain ⟨z, hz, ez⟩ := e
    rw [hnw] at hz; cases Result.ok_injective hz
    rw [ez, e1]; simp [Slice.len]
  unfold encode.verify.lits.bytes_words_loop at h
  refine BeamcProofs.Opt.Escape.loop_success
    (I := fun x : Std.Usize × Bool => x.2 = true →
      ∀ l < x.1.val, ImmAt c.areas.ro.val c.areas.storage.val pl (k.val + l) (leWordOf bytes.val l))
    (Q := fun y : Bool => y = true → BytesAt c.areas.ro.val c.areas.storage.val pl k.val bytes.val)
    _ ?_ ?_ (0#usize, true) r (fun _ l hl => by simp at hl) h
  · rintro ⟨l, o⟩ ⟨l1, o1⟩ hI hs
    try dsimp only at *
    unfold encode.verify.lits.bytes_words_loop.body at hs
    try simp only [] at hs
    split at hs
    swap; · cases Result.ok_injective hs
    split at hs
    swap; · cases Result.ok_injective hs
    rename_i hlt ho
    replace hs := (bind_eq_ok _ _ _).mp hs; obtain ⟨i, hi, hs⟩ := hs
    replace hs := (bind_eq_ok _ _ _).mp hs; obtain ⟨wd, hwd, hs⟩ := hs
    replace hs := (bind_eq_ok _ _ _).mp hs; obtain ⟨o2, ho2, hs⟩ := hs
    replace hs := (bind_eq_ok _ _ _).mp hs; obtain ⟨l2, hl2, hs⟩ := hs
    cases Result.ok_injective hs
    intro ht l' hl'
    rw [add1_ok _ _ hl2] at hl'
    by_cases e : l' = l.val
    · subst e
      have := imm_spec ho2 ht
      rw [uadd_val hi, le_word_spec hwd] at this
      exact this
    · exact hI ho l' (by omega)
  · rintro ⟨l, o⟩ y hI hs
    try dsimp only at *
    unfold encode.verify.lits.bytes_words_loop.body at hs
    try simp only [] at hs
    split at hs
    · split at hs
      · replace hs := (bind_eq_ok _ _ _).mp hs; obtain ⟨_, -, hs⟩ := hs
        replace hs := (bind_eq_ok _ _ _).mp hs; obtain ⟨_, -, hs⟩ := hs
        replace hs := (bind_eq_ok _ _ _).mp hs; obtain ⟨_, -, hs⟩ := hs
        replace hs := (bind_eq_ok _ _ _).mp hs; obtain ⟨_, -, hs⟩ := hs
        cases Result.ok_injective hs
      · cases Result.ok_injective hs; intro ht; simp_all
    · rename_i hlt
      cases Result.ok_injective hs
      intro ht l' hl'
      have : nw.val ≤ l.val := by simpa using hlt
      exact hI ht l' (by omega)


/-! ## Headers and immediates of the ABI -/

theorem make_header_val (k : Nat) (hk : k < 16) (arity : Std.U64) :
    ∃ h, beamc_core.abi.make_header ⟨BitVec.ofNat 64 (k * 4)⟩ arity = ok h ∧
      h.val = (makeHeader (k * 4) arity.val).toNat := by
  have e : beamc_core.abi.make_header ⟨BitVec.ofNat 64 (k * 4)⟩ arity =
      ok ⟨((arity.bv <<< 6) ||| ((BitVec.ofNat 64 (k * 4)) &&& 60#64)) ||| 0#64⟩ := by
    unfold beamc_core.abi.make_header
    simp (disch := decide) only [beamc_core.abi.HDR_ARITY_SHIFT, beamc_core.abi.HDR_SUBTAG_MASK,
      beamc_core.abi.TAG_PRIMARY_HEADER, BeamcProofs.ushl_u_ok, lift, bind_ok]
    rfl
  refine ⟨_, e, ?_⟩
  show (((arity.bv <<< 6) ||| ((BitVec.ofNat 64 (k * 4)) &&& 60#64)) ||| 0#64).toNat = _
  have hs : ((BitVec.ofNat 64 (k * 4)) &&& 60#64).toNat = k * 4 := by
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    interval_cases k <;> rfl
  rw [BitVec.toNat_or, BitVec.toNat_or, hs, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.or_zero]
  have ha : arity.bv.toNat = arity.val := rfl
  rw [ha, show arity.val * 2 ^ 6 % 2 ^ 64 = 2 ^ 6 * (arity.val % 2 ^ 58) by omega,
    ← Nat.two_pow_add_eq_or_of_lt (by omega : k * 4 < 2 ^ 6)]
  unfold makeHeader
  rw [UInt64.toNat_ofNat']
  omega

theorem clone_literal (literal : ssa.LitNode) :
    ssa.LitNode.Insts.CoreCloneClone.clone literal = ok literal := by
  have bytes := BeamcProofs.Opt.FullPassSound.Fold.clone_vector core.clone.CloneU8 (fun _ => rfl)
  have indices := BeamcProofs.Opt.FullPassSound.Fold.clone_vector core.clone.CloneU32 (fun _ => rfl)
  cases literal <;>
    simp only [ssa.LitNode.Insts.CoreCloneClone.clone, bytes, indices, lift, bind_ok]

theorem tag_boxed : beamc_core.abi.TAG_PRIMARY_BOXED.val = 2 := by
  unfold beamc_core.abi.TAG_PRIMARY_BOXED; rfl
theorem tag_list : beamc_core.abi.TAG_PRIMARY_LIST.val = 1 := by
  unfold beamc_core.abi.TAG_PRIMARY_LIST; rfl

theorem tag_eq {tag t : Std.U64} (h : tag = t) : tag.val = t.val := by rw [h]

/-! ## The layout over the untagged base -/

theorem ImmAt_base {ro : List Std.U64} {st : List LWord} {pl : LPlace} {o : Std.U32}
    (ho : o.val = pl.offset.val - pl.offset.val % 8) {k v : Nat} :
    ImmAt ro st { pl with offset := o } k v ↔ ImmAt ro st pl k v := by
  unfold ImmAt; rw [wordAt_base ro st pl o ho]

theorem SlotOK_base {lits : List ssa.LitNode} {ro : List Std.U64} {st : List LWord}
    {plm : Nat → Option LPlace} {pl : LPlace} {o : Std.U32}
    (ho : o.val = pl.offset.val - pl.offset.val % 8) {k c : Nat} :
    SlotOK lits ro st plm { pl with offset := o } k c ↔ SlotOK lits ro st plm pl k c := by
  unfold SlotOK; simp only [ImmAt_base ho, wordAt_base ro st pl o ho]

theorem BytesAt_base {ro : List Std.U64} {st : List LWord} {pl : LPlace} {o : Std.U32}
    (ho : o.val = pl.offset.val - pl.offset.val % 8) {k : Nat} {bytes : List Std.U8} :
    BytesAt ro st { pl with offset := o } k bytes ↔ BytesAt ro st pl k bytes := by
  unfold BytesAt; simp only [ImmAt_base ho]

/-! ## The slot loops of `object` -/

/-- A slot loop that only keeps the state's invariants (map keys / values, record values). -/
def KeepsState (c : LCheck) (c' : LCheck) : Prop := Mono c c' ∧ (Good c → Good c')

theorem KeepsState.trans {a b c : LCheck} (h1 : KeepsState a b) (h2 : KeepsState b c) :
    KeepsState a c := ⟨h1.1.trans h2.1, fun g => h2.2 (h1.2 g)⟩

theorem object_loop0_spec {lits : Slice ssa.LitNode} {c : LCheck} {r : Bool} {o : Std.U32}
    {es : alloc.vec.Vec Std.U32} {ok0 : Bool} {res : Bool × LCheck}
    (h : encode.verify.lits.object_loop0 lits c r o es ok0 0#usize = ok res) :
    KeepsState c res.2 ∧ (res.1 = true → ok0 = true ∧ ∀ k (e : Std.U32), es.val[k]? = some e →
      SlotOK lits.val c.areas.ro.val c.areas.storage.val (plOf res.2)
        { readonly := r, offset := o } (1 + k) e.val) := by
  unfold encode.verify.lits.object_loop0 at h
  refine BeamcProofs.Opt.Escape.loop_success
    (I := fun x : LCheck × Bool × Std.Usize => KeepsState c x.1 ∧ (x.2.1 = true → ok0 = true ∧
      ∀ k < x.2.2.val, ∀ (e : Std.U32), es.val[k]? = some e →
        SlotOK lits.val c.areas.ro.val c.areas.storage.val (plOf x.1)
          { readonly := r, offset := o } (1 + k) e.val))
    (Q := fun y : Bool × LCheck => KeepsState c y.2 ∧ (y.1 = true → ok0 = true ∧
      ∀ k (e : Std.U32), es.val[k]? = some e →
        SlotOK lits.val c.areas.ro.val c.areas.storage.val (plOf y.2)
          { readonly := r, offset := o } (1 + k) e.val)) _ ?_ ?_ (c, ok0, 0#usize) res
    ⟨⟨Mono.refl c, id⟩, fun h0 => ⟨h0, fun k hk => by simp at hk⟩⟩ h
  · rintro ⟨c1, o1, k⟩ ⟨c2, o2, k2⟩ ⟨ks, hI⟩ hb
    try dsimp only at *
    unfold encode.verify.lits.object_loop0.body at hb
    try simp only [] at hb
    split at hb; swap; · cases Result.ok_injective hb
    split at hb; swap; · cases Result.ok_injective hb
    rename_i hlt ho1
    replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨i2, hi2, hb⟩ := hb
    replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨i3, hi3, hb⟩ := hb
    replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨⟨ok2, c3⟩, hs, hb⟩ := hb
    replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨k1, hk1, hb⟩ := hb
    cases Result.ok_injective hb
    obtain ⟨m, g, hsl⟩ := slot_spec hs
    obtain ⟨hk, rfl⟩ := vidx_ok _ _ _ hi3
    refine ⟨ks.trans ⟨m, g⟩, fun h2 => ?_⟩
    obtain ⟨h0, hp⟩ := hI ho1
    refine ⟨h0, fun k' hk' e he => ?_⟩
    rw [add1_ok _ _ hk1] at hk'
    by_cases ek : k' = k.val
    · subst ek
      rw [List.getElem?_eq_getElem hk] at he; cases he
      have := hsl h2
      rw [uadd_val hi2, ks.1.1] at this
      simpa using this
    · exact SlotOK.mono m.2.2.1 (hp k' (by omega) e he)
  · rintro ⟨c1, o1, k⟩ y ⟨ks, hI⟩ hb
    try dsimp only at *
    unfold encode.verify.lits.object_loop0.body at hb
    try simp only [] at hb
    split at hb
    · split at hb
      · replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨_, -, hb⟩ := hb
        replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨_, -, hb⟩ := hb
        replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨_, -, hb⟩ := hb
        replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨_, -, hb⟩ := hb
        cases Result.ok_injective hb
      · cases Result.ok_injective hb; exact ⟨ks, fun h => by simp_all⟩
    · rename_i hlt
      cases Result.ok_injective hb
      refine ⟨ks, fun h1 => ⟨(hI h1).1, fun k' e he => (hI h1).2 k' ?_ e he⟩⟩
      have := (List.getElem?_eq_some_iff.mp he).1
      have : es.val.length ≤ k.val := by simpa using hlt
      omega

/-- The generic keep-state loops: each step is one `slot` (or nothing). -/
theorem keeps_slot_step {lits : Slice ssa.LitNode} {c c1 : LCheck} {pl : LPlace} {k : Std.Usize}
    {e : Std.U32} {ok2 : Bool} (h : encode.verify.lits.slot lits c pl k e = ok (ok2, c1)) :
    KeepsState c c1 := ⟨(slot_spec h).1, (slot_spec h).2.1⟩

theorem object_loop1_keeps {lits : Slice ssa.LitNode} {c : LCheck} {r : Bool} {o : Std.U32}
    {keys : alloc.vec.Vec Std.U32} {ok0 : Bool} {k0 : Std.Usize} {res : LCheck × Bool}
    (h : encode.verify.lits.object_loop1 lits c r o keys ok0 k0 = ok res) : KeepsState c res.1 := by
  unfold encode.verify.lits.object_loop1 at h
  refine BeamcProofs.Opt.Escape.loop_success (I := fun x : LCheck × Bool × Std.Usize => KeepsState c x.1)
    (Q := fun y : LCheck × Bool => KeepsState c y.1) _ ?_ ?_ (c, ok0, k0) res ⟨Mono.refl c, id⟩ h
  · rintro ⟨c1, o1, k⟩ ⟨c2, o2, k2⟩ ks hb
    try dsimp only at *
    unfold encode.verify.lits.object_loop1.body at hb
    try simp only [] at hb
    split at hb; swap; · cases Result.ok_injective hb
    split at hb; swap; · cases Result.ok_injective hb
    replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨_, -, hb⟩ := hb
    replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨_, -, hb⟩ := hb
    replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨⟨ok2, c3⟩, hs, hb⟩ := hb
    replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨_, -, hb⟩ := hb
    cases Result.ok_injective hb
    exact ks.trans (keeps_slot_step hs)
  · rintro ⟨c1, o1, k⟩ y ks hb
    try dsimp only at *
    unfold encode.verify.lits.object_loop1.body at hb
    try simp only [] at hb
    split at hb
    · split at hb
      · replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨_, -, hb⟩ := hb
        replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨_, -, hb⟩ := hb
        replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨_, -, hb⟩ := hb
        replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨_, -, hb⟩ := hb
        cases Result.ok_injective hb
      · cases Result.ok_injective hb; exact ks
    · cases Result.ok_injective hb; exact ks

theorem object_loop2_keeps {lits : Slice ssa.LitNode} {c : LCheck} {r : Bool} {o : Std.U32}
    {keys values : alloc.vec.Vec Std.U32} {ok0 : Bool} {k0 : Std.Usize} {res : Bool × LCheck}
    (h : encode.verify.lits.object_loop2 lits c r o keys values ok0 k0 = ok res) :
    KeepsState c res.2 := by
  unfold encode.verify.lits.object_loop2 at h
  refine BeamcProofs.Opt.Escape.loop_success (I := fun x : LCheck × Bool × Std.Usize => KeepsState c x.1)
    (Q := fun y : Bool × LCheck => KeepsState c y.2) _ ?_ ?_ (c, ok0, k0) res ⟨Mono.refl c, id⟩ h
  · rintro ⟨c1, o1, k⟩ ⟨c2, o2, k2⟩ ks hb
    try dsimp only at *
    unfold encode.verify.lits.object_loop2.body at hb
    try simp only [] at hb
    split at hb; swap; · cases Result.ok_injective hb
    split at hb; swap; · cases Result.ok_injective hb
    replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨_, -, hb⟩ := hb
    replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨_, -, hb⟩ := hb
    replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨_, -, hb⟩ := hb
    replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨⟨ok2, c3⟩, hs, hb⟩ := hb
    replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨_, -, hb⟩ := hb
    cases Result.ok_injective hb
    exact ks.trans (keeps_slot_step hs)
  · rintro ⟨c1, o1, k⟩ y ks hb
    try dsimp only at *
    unfold encode.verify.lits.object_loop2.body at hb
    try simp only [] at hb
    split at hb
    · split at hb
      · replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨_, -, hb⟩ := hb
        replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨_, -, hb⟩ := hb
        replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨_, -, hb⟩ := hb
        replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨_, -, hb⟩ := hb
        replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨_, -, hb⟩ := hb
        cases Result.ok_injective hb
      · cases Result.ok_injective hb; exact ks
    · cases Result.ok_injective hb; exact ks

/-- `object`'s map-key loop: on success every key slot `2 + k` holds key `k`. -/
theorem object_loop1_spec {lits : Slice ssa.LitNode} {c : LCheck} {r : Bool} {o : Std.U32}
    {keys : alloc.vec.Vec Std.U32} {ok0 : Bool} {res : LCheck × Bool}
    (h : encode.verify.lits.object_loop1 lits c r o keys ok0 0#usize = ok res) :
    KeepsState c res.1 ∧ (res.2 = true → ok0 = true ∧ ∀ k (e : Std.U32), keys.val[k]? = some e →
      SlotOK lits.val c.areas.ro.val c.areas.storage.val (plOf res.1)
        { readonly := r, offset := o } (1 + (1 + k)) e.val) := by
  unfold encode.verify.lits.object_loop1 at h
  refine BeamcProofs.Opt.Escape.loop_success
    (I := fun x : LCheck × Bool × Std.Usize => KeepsState c x.1 ∧ (x.2.1 = true → ok0 = true ∧
      ∀ k < x.2.2.val, ∀ (e : Std.U32), keys.val[k]? = some e →
        SlotOK lits.val c.areas.ro.val c.areas.storage.val (plOf x.1)
          { readonly := r, offset := o } (1 + (1 + k)) e.val))
    (Q := fun y : LCheck × Bool => KeepsState c y.1 ∧ (y.2 = true → ok0 = true ∧
      ∀ k (e : Std.U32), keys.val[k]? = some e →
        SlotOK lits.val c.areas.ro.val c.areas.storage.val (plOf y.1)
          { readonly := r, offset := o } (1 + (1 + k)) e.val)) _ ?_ ?_ (c, ok0, 0#usize) res
    ⟨⟨Mono.refl c, id⟩, fun h0 => ⟨h0, fun k hk => by simp at hk⟩⟩ h
  · rintro ⟨c1, o1, k⟩ ⟨c2, o2, k2⟩ ⟨ks, hI⟩ hb
    try dsimp only at *
    unfold encode.verify.lits.object_loop1.body at hb
    try simp only [] at hb
    split at hb; swap; · cases Result.ok_injective hb
    split at hb; swap; · cases Result.ok_injective hb
    rename_i hlt ho1
    replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨i2, hi2, hb⟩ := hb
    replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨i3, hi3, hb⟩ := hb
    replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨⟨ok2, c3⟩, hs, hb⟩ := hb
    replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨k1, hk1, hb⟩ := hb
    cases Result.ok_injective hb
    obtain ⟨m, g, hsl⟩ := slot_spec hs
    obtain ⟨hk, rfl⟩ := vidx_ok _ _ _ hi3
    refine ⟨ks.trans ⟨m, g⟩, fun h2 => ?_⟩
    obtain ⟨h0, hp⟩ := hI ho1
    refine ⟨h0, fun k' hk' e he => ?_⟩
    rw [add1_ok _ _ hk1] at hk'
    by_cases ek : k' = k.val
    · subst ek
      rw [List.getElem?_eq_getElem hk] at he; cases he
      have := hsl h2
      have e : i2.val = 1 + (1 + k.val) := by
        rw [uadd_val hi2]; first | omega | (simp <;> omega) | (norm_num <;> omega)
      rw [e, ks.1.1] at this
      exact this
    · exact SlotOK.mono m.2.2.1 (hp k' (by omega) e he)
  · rintro ⟨c1, o1, k⟩ y ⟨ks, hI⟩ hb
    try dsimp only at *
    unfold encode.verify.lits.object_loop1.body at hb
    try simp only [] at hb
    split at hb
    · split at hb
      · replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨_, -, hb⟩ := hb
        replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨_, -, hb⟩ := hb
        replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨_, -, hb⟩ := hb
        replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨_, -, hb⟩ := hb
        cases Result.ok_injective hb
      · cases Result.ok_injective hb; exact ⟨ks, fun h => by simp_all⟩
    · rename_i hlt
      cases Result.ok_injective hb
      refine ⟨ks, fun h1 => ⟨(hI h1).1, fun k' e he => (hI h1).2 k' ?_ e he⟩⟩
      have := (List.getElem?_eq_some_iff.mp he).1
      have : keys.val.length ≤ k.val := by simpa using hlt
      omega

/-- `object`'s map-value loop: on success every value slot `2 + n + k` holds value `k`. -/
theorem object_loop2_spec {lits : Slice ssa.LitNode} {c : LCheck} {r : Bool} {o : Std.U32}
    {keys values : alloc.vec.Vec Std.U32} {ok0 : Bool} {res : Bool × LCheck}
    (h : encode.verify.lits.object_loop2 lits c r o keys values ok0 0#usize = ok res) :
    KeepsState c res.2 ∧ (res.1 = true → ok0 = true ∧ ∀ k (e : Std.U32), values.val[k]? = some e →
      SlotOK lits.val c.areas.ro.val c.areas.storage.val (plOf res.2)
        { readonly := r, offset := o } (1 + (1 + keys.val.length + k)) e.val) := by
  unfold encode.verify.lits.object_loop2 at h
  refine BeamcProofs.Opt.Escape.loop_success
    (I := fun x : LCheck × Bool × Std.Usize => KeepsState c x.1 ∧ (x.2.1 = true → ok0 = true ∧
      ∀ k < x.2.2.val, ∀ (e : Std.U32), values.val[k]? = some e →
        SlotOK lits.val c.areas.ro.val c.areas.storage.val (plOf x.1)
          { readonly := r, offset := o } (1 + (1 + keys.val.length + k)) e.val))
    (Q := fun y : Bool × LCheck => KeepsState c y.2 ∧ (y.1 = true → ok0 = true ∧
      ∀ k (e : Std.U32), values.val[k]? = some e →
        SlotOK lits.val c.areas.ro.val c.areas.storage.val (plOf y.2)
          { readonly := r, offset := o } (1 + (1 + keys.val.length + k)) e.val)) _ ?_ ?_
    (c, ok0, 0#usize) res
    ⟨⟨Mono.refl c, id⟩, fun h0 => ⟨h0, fun k hk => by simp at hk⟩⟩ h
  · rintro ⟨c1, o1, k⟩ ⟨c2, o2, k2⟩ ⟨ks, hI⟩ hb
    try dsimp only at *
    unfold encode.verify.lits.object_loop2.body at hb
    try simp only [] at hb
    split at hb; swap; · cases Result.ok_injective hb
    split at hb; swap; · cases Result.ok_injective hb
    rename_i hlt ho1
    replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨i3, hi3, hb⟩ := hb
    replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨i4, hi4, hb⟩ := hb
    replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨i5, hi5, hb⟩ := hb
    replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨⟨ok2, c3⟩, hs, hb⟩ := hb
    replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨k1, hk1, hb⟩ := hb
    cases Result.ok_injective hb
    obtain ⟨m, g, hsl⟩ := slot_spec hs
    obtain ⟨hk, rfl⟩ := vidx_ok _ _ _ hi5
    refine ⟨ks.trans ⟨m, g⟩, fun h2 => ?_⟩
    obtain ⟨h0, hp⟩ := hI ho1
    refine ⟨h0, fun k' hk' e he => ?_⟩
    rw [add1_ok _ _ hk1] at hk'
    by_cases ek : k' = k.val
    · subst ek
      rw [List.getElem?_eq_getElem hk] at he; cases he
      have := hsl h2
      have e : i4.val = 1 + (1 + keys.val.length + k.val) := by
        rw [uadd_val hi4, uadd_val hi3]
        first | (simp [alloc.vec.Vec.len] <;> omega) | omega | (norm_num [alloc.vec.Vec.len] <;> omega)
      rw [e, ks.1.1] at this
      exact this
    · exact SlotOK.mono m.2.2.1 (hp k' (by omega) e he)
  · rintro ⟨c1, o1, k⟩ y ⟨ks, hI⟩ hb
    try dsimp only at *
    unfold encode.verify.lits.object_loop2.body at hb
    try simp only [] at hb
    split at hb
    · split at hb
      · replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨_, -, hb⟩ := hb
        replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨_, -, hb⟩ := hb
        replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨_, -, hb⟩ := hb
        replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨_, -, hb⟩ := hb
        replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨_, -, hb⟩ := hb
        cases Result.ok_injective hb
      · cases Result.ok_injective hb; exact ⟨ks, fun h => by simp_all⟩
    · rename_i hlt
      cases Result.ok_injective hb
      refine ⟨ks, fun h1 => ⟨(hI h1).1, fun k' e he => (hI h1).2 k' ?_ e he⟩⟩
      have := (List.getElem?_eq_some_iff.mp he).1
      have : values.val.length ≤ k.val := by simpa using hlt
      omega

/-- The map's meta word: `encode_small(n << MAP_KIND_SHIFT)` is `encodeSmall (4 n)` for `n < 2 ^ 56`. -/
theorem map_meta_val {n : Std.Usize} {i5 i6 : Std.I64} {kind : Option Std.U64}
    (hn : n.val < 2 ^ 56)
    (h5 : lift (UScalar.hcast .I64 n) = ok i5)
    (h6 : i5 <<< BeamcCore.Mach.abi_names.term_layout.MAP_KIND_SHIFT = ok i6)
    (hk : beamc_core.abi.encode_small i6 = ok kind) :
    ∃ t, kind = some t ∧ t.val = (encodeSmall ((4 * n.val : Nat) : Int)).toNat := by
  have e5 : i5.val = n.val := by
    cases Result.ok_injective h5
    rw [UScalar.hcast_val_eq]
    have : IScalarTy.I64.numBits = 64 := rfl
    rw [this]; simp only [Int.bmod]
    split <;> omega
  have e6 : i6.val = 4 * n.val := by
    have hsh : BeamcCore.Mach.abi_names.term_layout.MAP_KIND_SHIFT = 2#u8 := by
      unfold BeamcCore.Mach.abi_names.term_layout.MAP_KIND_SHIFT; rfl
    rw [hsh] at h6
    have h6' : i6 = ⟨i5.bv <<< 2⟩ := by
      have e : (i5 <<< (2#u8 : Std.U8) : Result Std.I64) = ok ⟨i5.bv <<< (2 : Nat)⟩ := by
        show IScalar.shiftLeft_UScalar i5 2#u8 = _
        unfold IScalar.shiftLeft_UScalar IScalar.shiftLeft
        simp only [show (2#u8 : Std.U8).val = 2 from rfl, show (2 : Nat) < IScalarTy.I64.numBits from by decide,
          ↓reduceIte]
        rfl
      rw [e] at h6; exact (Result.ok_injective h6).symm
    subst h6'
    have hb : i5.bv.toNat = n.val := by
      have hv : i5.val = i5.bv.toInt := rfl
      have hc := BitVec.toInt_eq_toNat_cond i5.bv
      split at hc <;> omega
    have hshNat : (i5.bv <<< 2).toNat = n.val * 4 := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, hb]
      exact Nat.mod_eq_of_lt (by omega)
    have hv : (⟨i5.bv <<< 2⟩ : Std.I64).val = (i5.bv <<< 2).toInt := rfl
    have hc := BitVec.toInt_eq_toNat_cond (i5.bv <<< 2)
    split at hc <;> omega
  have fix : IsFixnum i6.val := by
    unfold IsFixnum fixMin fixMax; rw [e6]; omega
  obtain ⟨t, ht, htv⟩ := BeamcProofs.Spec.encodeSmall_eq_abi i6 fix
  rw [ht] at hk
  refine ⟨t, (Result.ok_injective hk).symm, ?_⟩
  rw [← htv, e6]; norm_cast

theorem object_loop4_keeps {lits : Slice ssa.LitNode} {c : LCheck} {r : Bool} {o : Std.U32}
    {fa values : alloc.vec.Vec Std.U32} {ok0 : Bool} {fat : Std.Usize} {k0 : Std.Usize}
    {res : Bool × LCheck}
    (h : encode.verify.lits.object_loop4 lits c r o fa values ok0 fat k0 = ok res) :
    KeepsState c res.2 := by
  unfold encode.verify.lits.object_loop4 at h
  refine BeamcProofs.Opt.Escape.loop_success (I := fun x : LCheck × Bool × Std.Usize => KeepsState c x.1)
    (Q := fun y : Bool × LCheck => KeepsState c y.2) _ ?_ ?_ (c, ok0, k0) res ⟨Mono.refl c, id⟩ h
  · rintro ⟨c1, o1, k⟩ ⟨c2, o2, k2⟩ ks hb
    try dsimp only at *
    unfold encode.verify.lits.object_loop4.body at hb
    try simp only [] at hb
    split at hb; swap; · cases Result.ok_injective hb
    split at hb; swap; · cases Result.ok_injective hb
    replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨_, -, hb⟩ := hb
    replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨_, -, hb⟩ := hb
    replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨_, -, hb⟩ := hb
    replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨⟨ok2, c3⟩, hs, hb⟩ := hb
    replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨_, -, hb⟩ := hb
    cases Result.ok_injective hb
    exact ks.trans (keeps_slot_step hs)
  · rintro ⟨c1, o1, k⟩ y ks hb
    try dsimp only at *
    unfold encode.verify.lits.object_loop4.body at hb
    try simp only [] at hb
    split at hb
    · split at hb
      · replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨_, -, hb⟩ := hb
        replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨_, -, hb⟩ := hb
        replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨_, -, hb⟩ := hb
        replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨_, -, hb⟩ := hb
        replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨_, -, hb⟩ := hb
        cases Result.ok_injective hb
      · cases Result.ok_injective hb; exact ks
    · cases Result.ok_injective hb; exact ks



/-! ## `big_not_small` -/

theorem leNat_ge_of : ∀ (xs : List Nat) (j : Nat) (x : Nat), xs[j]? = some x → x ≠ 0 →
    256 ^ j ≤ leNat xs
  | [], _, _, h, _ => by simp at h
  | y :: ys, 0, x, h, hx => by simp at h; subst h; simp [leNat]; omega
  | y :: ys, j + 1, x, h, hx => by
    simp at h
    have := leNat_ge_of ys j x h hx
    simp only [leNat, Nat.pow_succ]; nlinarith

theorem shl59 : (1#u64 <<< (59#i32 : Std.I32)) = ok ⟨BitVec.ofNat 64 (2 ^ 59)⟩ := by
  rw [BeamcProofs.ushl_lit _ 59 _ (by decide) (by decide)]; rfl

/-- `big_not_small`: on success the magnitude is outside the fixnum range for its sign. -/
theorem big_not_small_spec {neg : Bool} {bytes : Slice Std.U8} {r : Bool}
    (h : encode.verify.lits.big_not_small neg bytes = ok r) :
    r = true → BigNotSmall neg (leNat (bytes.val.map (·.val))) := by
  unfold encode.verify.lits.big_not_small at h
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨high, hh, h⟩ := h
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨low, hlow, h⟩ := h
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨least, hleast, h⟩ := h
  cases Result.ok_injective h
  have hi : high = true → ∃ j, 8 ≤ j ∧ ∃ x : Std.U8, bytes.val[j]? = some x ∧ x.val ≠ 0 := by
    unfold encode.verify.lits.big_not_small_loop at hh
    refine BeamcProofs.Opt.Escape.loop_success
      (I := fun x : Bool × Std.Usize => 8 ≤ x.2.val ∧
        (x.1 = true → ∃ j, 8 ≤ j ∧ ∃ x : Std.U8, bytes.val[j]? = some x ∧ x.val ≠ 0))
      (Q := fun y : Bool => y = true → ∃ j, 8 ≤ j ∧ ∃ x : Std.U8, bytes.val[j]? = some x ∧ x.val ≠ 0)
      _ ?_ ?_ (false, 8#usize) high ⟨by decide, by simp⟩ hh
    · rintro ⟨o, k⟩ ⟨o2, k2⟩ ⟨h8, hI⟩ hb
      try dsimp only at *
      unfold encode.verify.lits.big_not_small_loop.body at hb
      try simp only [] at hb
      split at hb; swap; · cases Result.ok_injective hb
      replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨x, hx, hb⟩ := hb
      replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨k1, hk1, hb⟩ := hb
      cases Result.ok_injective hb
      refine ⟨by rw [add1_ok _ _ hk1]; omega, fun ht => ?_⟩
      simp only [Bool.or_eq_true] at ht
      rcases ht with ht | ht
      · exact hI ht
      · obtain ⟨hxl, rfl⟩ := sidx_ok _ _ _ hx
        refine ⟨k.val, h8, _, List.getElem?_eq_getElem hxl, ?_⟩
        intro e; apply (by simpa using ht : bytes.val[k.val] ≠ 0#u8)
        exact UScalar.eq_of_val_eq (by rw [e]; rfl)
    · rintro ⟨o, k⟩ y ⟨h8, hI⟩ hb
      try dsimp only at *
      unfold encode.verify.lits.big_not_small_loop.body at hb
      try simp only [] at hb
      split at hb
      · replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨_, -, hb⟩ := hb
        replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨_, -, hb⟩ := hb
        cases Result.ok_injective hb
      · cases Result.ok_injective hb; exact hI
  have el := le_word_spec hlow
  have ell : least.val = if neg then 2 ^ 59 + 1 else 2 ^ 59 := by
    cases neg
    · simp only [Bool.false_eq_true, ↓reduceIte] at hleast ⊢
      rw [shl59] at hleast; cases Result.ok_injective hleast; rfl
    · simp only [↓reduceIte] at hleast ⊢
      replace hleast := (bind_eq_ok _ _ _).mp hleast; obtain ⟨i, hi', hleast⟩ := hleast
      rw [shl59] at hi'; cases Result.ok_injective hi'
      rw [uadd_val hleast]; rfl
  have split8 : leNat (bytes.val.map (·.val)) =
      leNat ((bytes.val.map (·.val)).take 8) +
        256 ^ ((bytes.val.map (·.val)).take 8).length * leNat ((bytes.val.map (·.val)).drop 8) := by
    rw [← leNat_append, List.take_append_drop]
  have lowle : low.val ≤ leNat (bytes.val.map (·.val)) := by
    rw [el, leWordOf_eq, split8]; simp
  intro hr
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hr
  unfold BigNotSmall
  rcases hr with hr | hr
  · obtain ⟨j, hj8, x, hx, hx0⟩ := hi hr
    have := leNat_ge_of (bytes.val.map (·.val)) j x.val (by simp [hx]) hx0
    have : 256 ^ 8 ≤ 256 ^ j := Nat.pow_le_pow_right (by norm_num) hj8
    split <;> norm_num at * <;> omega
  · have : least.val ≤ low.val := hr
    rw [ell] at this
    split <;> simp_all <;> omega

/-! ## `object` -/

theorem hdr_vals :
    beamc_core.abi.HDR_TUPLE = ok ⟨BitVec.ofNat 64 (0 * 4)⟩ ∧
    beamc_core.abi.HDR_BIGNUM_POS = ok ⟨BitVec.ofNat 64 (2 * 4)⟩ ∧
    beamc_core.abi.HDR_BIGNUM_NEG = ok ⟨BitVec.ofNat 64 (3 * 4)⟩ ∧
    beamc_core.abi.HDR_FLOAT = ok ⟨BitVec.ofNat 64 (6 * 4)⟩ ∧
    beamc_core.abi.HDR_HEAP_BIN = ok ⟨BitVec.ofNat 64 (9 * 4)⟩ := by
  obtain ⟨t, bp, bn, -, f, hb, -⟩ := value_headers_match_abi
  exact ⟨t, bp, bn, f, hb⟩

set_option maxHeartbeats 2000000 in
/-- `object`: on success, the object of literal `n` at its bound place has its node's layout. -/
theorem object_spec {lits : Slice ssa.LitNode} {c c' : LCheck} {n : Std.U32} {b : Bool}
    (h : encode.verify.lits.object lits c n = ok (b, c')) :
    KeepsState c c' ∧ (b = true → ∀ q, plOf c n.val = some q → ∀ node,
      lits.val[n.val]? = some node →
        ObjOK lits.val c.areas.ro.val c.areas.storage.val (plOf c') q node) := by
  unfold encode.verify.lits.object at h
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨i, hi, h⟩ := h
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨ap, hap, h⟩ := h
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨i1, hi1, h⟩ := h
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨tag, htag, h⟩ := h
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨i2, hi2, h⟩ := h
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨ln, hln, h⟩ := h
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨lit, hlit, h⟩ := h
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨i3, hi3, h⟩ := h
  rw [clone_literal] at hlit; cases Result.ok_injective hlit
  have ei := cast_u32_usize hi
  have ei2 := cast_u32_usize hi2
  obtain ⟨hpl, hape⟩ := vidx_ok _ _ _ hap
  obtain ⟨hb, hlne⟩ := sidx_ok _ _ _ hln
  have e1 := urem8_val hi1
  have etag : tag.val = ap.offset.val % 8 := by rw [cast_u32_u64 htag, e1]
  have e3 : i3.val = ap.offset.val - ap.offset.val % 8 := by
    rw [usub_val hi3, e1]
  -- what the conclusion is about
  have hq : ∀ q, plOf c n.val = some q → q = ap := by
    intro q hq; have := (plOf_some hq).1; rw [← ei, List.getElem?_eq_getElem hpl, ← hape] at this
    exact (Option.some.inj this).symm
  have hnode : ∀ node, lits.val[n.val]? = some node → node = ln := by
    intro node hn; rw [← ei2, List.getElem?_eq_getElem hb, ← hlne] at hn; exact (Option.some.inj hn).symm
  clear hap hln hape hlne hpl hb
  have imm' : ∀ {k : Std.Usize} {v : Std.U64} {r : Bool},
      encode.verify.lits.imm c { ap with offset := i3 } k v = ok r → r = true →
        ImmAt c.areas.ro.val c.areas.storage.val ap k.val v.val :=
    fun h hr => (ImmAt_base e3).mp (imm_spec h hr)
  have bytes' : ∀ {k : Std.Usize} {s : Slice Std.U8} {r : Bool},
      encode.verify.lits.bytes_words c { ap with offset := i3 } k s = ok r → r = true →
        BytesAt c.areas.ro.val c.areas.storage.val ap k.val s.val :=
    fun h hr => (BytesAt_base e3).mp (bytes_words_spec h hr)
  have nob : KeepsState c c ∧ (false = true → ∀ q, plOf c n.val = some q → ∀ node,
      lits.val[n.val]? = some node → ObjOK lits.val c.areas.ro.val c.areas.storage.val (plOf c) q node) :=
    ⟨⟨Mono.refl c, id⟩, by simp⟩
  cases ln with
  | Small x => cases Result.ok_injective h; exact nob
  | Atom x => cases Result.ok_injective h; exact nob
  | Nil => cases Result.ok_injective h; exact nob
  | FloatBits fb =>
    simp only at h
    split at h; swap; · cases Result.ok_injective h; exact nob
    rename_i ht
    replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨i4, hi4, h⟩ := h
    replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨i5, hi5, h⟩ := h
    replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨b1, hb1, h⟩ := h
    rw [hdr_vals.2.2.2.1] at hi4; cases Result.ok_injective hi4
    obtain ⟨hv, ehv, vhv⟩ := make_header_val 6 (by omega) 1#u64
    rw [ehv] at hi5; cases Result.ok_injective hi5
    split at h; swap; · cases Result.ok_injective h; exact nob
    rename_i hb1t
    replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨ok1, hok1, h⟩ := h
    cases Result.ok_injective h
    refine ⟨⟨Mono.refl c, id⟩, fun hbt q hq' node hn => ?_⟩
    rw [hq q hq', hnode node hn]
    have t2 := tag_eq ht; rw [tag_boxed, etag] at t2
    refine ⟨t2, ?_, imm' hok1 hbt⟩
    have := imm' hb1 hb1t
    rwa [vhv] at this
  | BigInt neg mag =>
    simp only at h
    replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨st, hst, h⟩ := h
    split at h; swap; · cases Result.ok_injective h; exact nob
    rename_i ht
    replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨bb, hbb, h⟩ := h
    split at h; swap; · cases Result.ok_injective h; exact nob
    rename_i hbbt
    replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨i5, hi5, h⟩ := h
    replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨i6, hi6, h⟩ := h
    replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨i7, hi7, h⟩ := h
    replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨i8, hi8, h⟩ := h
    replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨b1, hb1, h⟩ := h
    split at h; swap; · cases Result.ok_injective h; exact nob
    rename_i hb1t
    replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨ok1, hok1, h⟩ := h
    cases Result.ok_injective h
    refine ⟨⟨Mono.refl c, id⟩, fun hbt q hq' node hn => ?_⟩
    rw [hq q hq', hnode node hn]
    have t2 := tag_eq ht; rw [tag_boxed, etag] at t2
    have e7 : i7.val = (mag.val.length + 7) / 8 := by
      rw [cast_usize_u64 hi7]
      obtain ⟨z, hz, ez⟩ := UScalar.div_spec i5 (y := 8#usize) (by decide)
      rw [hi6] at hz; cases Result.ok_injective hz
      rw [ez, uadd_val hi5]; simp [alloc.vec.Vec.len]
    refine ⟨t2, ?_, ?_, ?_⟩
    · have := big_not_small_spec hbb hbbt
      simpa using this
    · have hv : st = ⟨BitVec.ofNat 64 ((if neg then 3 else 2) * 4)⟩ := by
        cases neg
        · simp only [Bool.false_eq_true, ↓reduceIte] at hst
          rw [hdr_vals.2.1] at hst; exact (Result.ok_injective hst).symm
        · simp only [↓reduceIte] at hst
          rw [hdr_vals.2.2.1] at hst; exact (Result.ok_injective hst).symm
      subst hv
      obtain ⟨hv, ehv, vhv⟩ := make_header_val (if neg then 3 else 2) (by split <;> omega) i7
      rw [ehv] at hi8; cases Result.ok_injective hi8
      have := imm' hb1 hb1t
      rw [vhv, e7] at this
      cases neg <;> simpa [hdrBignumNeg, hdrBignumPos] using this
    · have := bytes' hok1 hbt
      simpa using this
  | Binary bytes bs =>
    simp only at h
    split at h; swap; · cases Result.ok_injective h; exact nob
    rename_i ht
    replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨i5, hi5, h⟩ := h
    replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨i6, hi6, h⟩ := h
    replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨i7, hi7, h⟩ := h
    replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨i8, hi8, h⟩ := h
    replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨i9, hi9, h⟩ := h
    replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨i10, hi10, h⟩ := h
    replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨b0, hb0, h⟩ := h
    split at h; swap; · cases Result.ok_injective h; exact nob
    rename_i hb0t
    replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨b1, hb1, h⟩ := h
    split at h; swap; · cases Result.ok_injective h; exact nob
    rename_i hb1t
    replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨ok1, hok1, h⟩ := h
    cases Result.ok_injective h
    refine ⟨⟨Mono.refl c, id⟩, fun hbt q hq' node hn => ?_⟩
    rw [hq q hq', hnode node hn]
    have t2 := tag_eq ht; rw [tag_boxed, etag] at t2
    rw [hdr_vals.2.2.2.2] at hi9; cases Result.ok_injective hi9
    obtain ⟨hv, ehv, vhv⟩ := make_header_val 9 (by omega) i8
    rw [ehv] at hi10; cases Result.ok_injective hi10
    have e7 : i7.val = (bytes.val.length + 7) / 8 := by
      rw [cast_usize_u64 hi7]
      obtain ⟨z, hz, ez⟩ := UScalar.div_spec i5 (y := 8#usize) (by decide)
      rw [hi6] at hz; cases Result.ok_injective hz
      rw [ez, uadd_val hi5]; simp [alloc.vec.Vec.len]
    have e8 : i8.val = 1 + (bytes.val.length + 7) / 8 := by rw [uadd_val hi8, e7]; rfl
    refine ⟨t2, ?_, imm' hb1 hb1t, ?_⟩
    · have := imm' hb0 hb0t; rwa [vhv, e8] at this
    · have := bytes' hok1 hbt; simpa using this
  | Tuple es =>
    simp only at h
    replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨ok1, hok1, h⟩ := h
    obtain ⟨ks, hloop⟩ := object_loop0_spec h
    refine ⟨ks, fun hbt q hq' node hn => ?_⟩
    rw [hq q hq', hnode node hn]
    obtain ⟨h0, hslots⟩ := hloop hbt
    subst h0
    split at hok1
    swap; · cases Result.ok_injective hok1
    rename_i ht
    have t2 := tag_eq ht; rw [tag_boxed, etag] at t2
    replace hok1 := (bind_eq_ok _ _ _).mp hok1; obtain ⟨i5, hi5, hok1⟩ := hok1
    replace hok1 := (bind_eq_ok _ _ _).mp hok1; obtain ⟨i6, hi6, hok1⟩ := hok1
    replace hok1 := (bind_eq_ok _ _ _).mp hok1; obtain ⟨i7, hi7, hok1⟩ := hok1
    rw [hdr_vals.1] at hi6; cases Result.ok_injective hi6
    obtain ⟨hv, ehv, vhv⟩ := make_header_val 0 (by omega) i5
    rw [ehv] at hi7; cases Result.ok_injective hi7
    refine ⟨t2, ?_, fun k e he => ?_⟩
    · have := imm' hok1 rfl
      rw [vhv, cast_usize_u64 hi5] at this
      simpa [hdrTuple] using this
    · have := hslots k e he
      exact (SlotOK_base e3).mp this
  | Cons hd tl =>
    simp only at h
    split at h; swap; · cases Result.ok_injective h; exact nob
    rename_i ht
    replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨⟨b1, c1⟩, hs1, h⟩ := h
    obtain ⟨m1, g1, sl1⟩ := slot_spec hs1
    cases b1 with
    | true =>
      have hb1t : true = true := rfl
      try simp only [↓reduceIte] at h
      obtain ⟨m2, g2, sl2⟩ := slot_spec h
      refine ⟨⟨m1.trans m2, fun g => g2 (g1 g)⟩, fun hbt q hq' node hn => ?_⟩
      rw [hq q hq', hnode node hn]
      have t1 := tag_eq ht; rw [tag_list, etag] at t1
      refine ⟨t1, ?_, ?_⟩
      · exact (SlotOK_base e3).mp (SlotOK.mono m2.2.2.1 (sl1 hb1t))
      · have := sl2 hbt; rw [m1.1] at this; exact (SlotOK_base e3).mp this
    | false =>
      try simp only [Bool.false_eq_true, ↓reduceIte] at h
      cases Result.ok_injective h
      exact ⟨⟨m1, g1⟩, by simp⟩
  | Map keys values =>
    simp only at h
    replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨i5, hi5, h⟩ := h
    replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨i6, hi6, h⟩ := h
    replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨kind, hkind, h⟩ := h
    replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨ok1, hok1, h⟩ := h
    replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨ok2, hok2, h⟩ := h
    replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨⟨c1, ok3⟩, h1, h⟩ := h
    have l1 := object_loop1_spec h1
    have l2 := object_loop2_spec h
    refine ⟨l1.1.trans l2.1, fun hbt q hq' node hn => ?_⟩
    rw [hq q hq', hnode node hn]
    obtain ⟨ok3t, vslots⟩ := l2.2 hbt
    obtain ⟨ok2t, kslots⟩ := l1.2 ok3t
    simp only at ok2t kslots vslots
    subst ok2t
    -- the meta word passed, so did the header
    cases kind with
    | none => cases Result.ok_injective hok2
    | some t =>
    simp only at hok2
    split at hok2; swap; · cases Result.ok_injective hok2
    rename_i ok1t
    subst ok1t
    split at hok1; swap; · cases Result.ok_injective hok1
    rename_i ht
    split at hok1; swap; · cases Result.ok_injective hok1
    rename_i hlen
    replace hok1 := (bind_eq_ok _ _ _).mp hok1; obtain ⟨i10, hi10, hok1⟩ := hok1
    replace hok1 := (bind_eq_ok _ _ _).mp hok1; obtain ⟨i11, hi11, hok1⟩ := hok1
    replace hok1 := (bind_eq_ok _ _ _).mp hok1; obtain ⟨i12, hi12, hok1⟩ := hok1
    replace hok1 := (bind_eq_ok _ _ _).mp hok1; obtain ⟨i13, hi13, hok1⟩ := hok1
    replace hok1 := (bind_eq_ok _ _ _).mp hok1; obtain ⟨i14, hi14, hok1⟩ := hok1
    have hm : beamc_core.abi.HDR_MAP = ok ⟨BitVec.ofNat 64 (11 * 4)⟩ :=
      BeamcProofs.Spec.value_headers_match_abi.2.2.2.2.2.2
    rw [hm] at hi13; cases Result.ok_injective hi13
    obtain ⟨hv, ehv, vhv⟩ := make_header_val 11 (by omega) i12
    rw [ehv] at hi14; cases Result.ok_injective hi14
    have e12 : i12.val = 1 + 2 * keys.val.length := by
      rw [uadd_val hi12, umul_val hi11, cast_usize_u64 hi10]; rfl
    have t2 := tag_eq ht; rw [tag_boxed, etag] at t2
    have hlen' : keys.val.length = values.val.length := by
      simpa [alloc.vec.Vec.len] using congrArg (·.val) hlen
    have ea : c1.areas = c.areas := l1.1.1.1
    refine ⟨t2, hlen', ?_, fun lt => ?_, fun k e he => ?_, fun k e he => ?_⟩
    · have := imm' hok1 rfl
      rw [vhv, e12] at this
      simpa [hdrMap] using this
    · obtain ⟨t', ht', htv⟩ := map_meta_val (n := alloc.vec.Vec.len keys) (by simpa [alloc.vec.Vec.len] using lt)
        hi5 hi6 hkind
      cases ht'
      have := imm' hok2 rfl
      rw [htv] at this
      simpa [alloc.vec.Vec.len] using this
    · exact (SlotOK_base e3).mp (SlotOK.mono l2.1.1.2.2.1 (kslots k e he))
    · have := vslots k e he
      rw [ea] at this
      exact (SlotOK_base e3).mp this
  | ExternalFun m f a =>
    simp only at h
    replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨i4, hi4, h⟩ := h
    replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨ea, hea, h⟩ := h
    split at h
    swap; · cases Result.ok_injective h; exact nob
    rename_i ht
    replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨i5, hi5, h⟩ := h
    replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨i6, hi6, h⟩ := h
    replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨b0, hb0, h⟩ := h
    split at h
    swap; · cases Result.ok_injective h; exact nob
    rename_i hb0t
    replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨i7, hi7, h⟩ := h
    replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨b1, hb1, h⟩ := h
    split at h
    swap; · cases Result.ok_injective h; exact nob
    rename_i hb1t
    replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨i8, hi8, h⟩ := h
    replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨b2, hb2, h⟩ := h
    split at h
    swap; · cases Result.ok_injective h; exact nob
    rename_i hb2t
    cases ea with
    | none =>
      cases Result.ok_injective h; exact nob
    | some v =>
      replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨ok1, hok1, h⟩ := h
      cases Result.ok_injective h
      refine ⟨⟨Mono.refl c, id⟩, fun hbt q hq' node hn => ?_⟩
      rw [hq q hq', hnode node hn]
      have t2 := tag_eq ht; rw [tag_boxed, etag] at t2
      have hexp : beamc_core.abi.HDR_EXPORT = ok ⟨BitVec.ofNat 64 (7 * 4)⟩ :=
        BeamcProofs.Spec.export_header_matches_abi
      rw [hexp] at hi5; cases Result.ok_injective hi5
      obtain ⟨hv, ehv, vhv⟩ := make_header_val 7 (by omega) 3#u64
      rw [ehv] at hi6; cases Result.ok_injective hi6
      obtain ⟨tm, etm, vtm⟩ := encodeAtom_eq_abi m
      rw [etm] at hi7; cases Result.ok_injective hi7
      obtain ⟨tf, etf, vtf⟩ := encodeAtom_eq_abi f
      rw [etf] at hi8; cases Result.ok_injective hi8
      have ei4 : i4.val = (a.val : Int) := by
        cases Result.ok_injective hi4
        rw [UScalar.hcast_val_eq]
        have : IScalarTy.I64.numBits = 64 := rfl
        have ha : a.val < 2 ^ 32 := a.hmax
        rw [this]; simp only [Int.bmod]
        split <;> omega
      have fx : fixMin ≤ i4.val ∧ i4.val ≤ fixMax := by
        unfold fixMin fixMax; have ha : a.val < 2 ^ 32 := a.hmax; omega
      obtain ⟨ts, ets, vts⟩ := encodeSmall_eq_abi i4 fx
      rw [ets] at hea
      have ev : v = ts := (Option.some.inj (Result.ok_injective hea)).symm
      subst ev
      refine ⟨t2, ?_, ?_, ?_, ?_⟩
      · have := imm' hb0 hb0t; rw [vhv] at this; simpa [hdrExport] using this
      · have := imm' hb1 hb1t; rw [← vtm] at this; exact this
      · have := imm' hb2 hb2t; rw [← vtf] at this; exact this
      · have := imm' hok1 hbt; rw [← vts, ei4] at this; exact this
  | NativeRecord m nm ex fa vs =>
    simp only at h
    replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨_, -, h⟩ := h
    replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨_, -, h⟩ := h
    replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨_, -, h⟩ := h
    replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨_, -, h⟩ := h
    replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨_, -, h⟩ := h
    refine ⟨object_loop4_keeps h, fun _ q hq' node hn => ?_⟩
    rw [hnode node hn]; trivial


/-! ## `records` keeps the state's invariants -/

/-- Peel every bind and branch of a result equation until `ok (b, c')`; each `bind` step keeps
the state. -/
theorem record_default_keeps {lits : Slice ssa.LitNode} {c c' : LCheck} {t : Slice Std.U8}
    {f : Std.Usize} {d : Option Std.U32} {b : Bool}
    (h : encode.verify.lits.record_default lits c t f d = ok (b, c')) : KeepsState c c' := by
  unfold encode.verify.lits.record_default at h
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨_, -, h⟩ := h
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨_, -, h⟩ := h
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨_, -, h⟩ := h
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨_, -, h⟩ := h
  cases d with
  | none =>
    simp only at h
    replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨_, -, h⟩ := h
    split at h
    · replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨_, -, h⟩ := h
      cases Result.ok_injective h; exact ⟨Mono.refl c, id⟩
    · cases Result.ok_injective h; exact ⟨Mono.refl c, id⟩
  | some node =>
    simp only at h
    replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨_, -, h⟩ := h
    split at h
    · cases Result.ok_injective h; exact ⟨Mono.refl c, id⟩
    replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨_, -, h⟩ := h
    replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨o, -, h⟩ := h
    cases o with
    | some _ =>
      simp only at h
      replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨_, -, h⟩ := h
      split at h
      · replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨_, -, h⟩ := h
        cases Result.ok_injective h; exact ⟨Mono.refl c, id⟩
      · cases Result.ok_injective h; exact ⟨Mono.refl c, id⟩
    | none =>
      simp only at h
      split at h
      · cases Result.ok_injective h; exact ⟨Mono.refl c, id⟩
      split at h
      · cases Result.ok_injective h; exact ⟨Mono.refl c, id⟩
      replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨known, -, h⟩ := h
      split at h
      swap; · cases Result.ok_injective h; exact ⟨Mono.refl c, id⟩
      replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨_, -, h⟩ := h
      split at h
      swap; · cases Result.ok_injective h; exact ⟨Mono.refl c, id⟩
      replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨_, -, h⟩ := h
      exact ⟨(bind_spec h).1, (bind_spec h).2.1⟩

theorem record_fields_keeps {lits : Slice ssa.LitNode} {c : LCheck} {t : Slice Std.U8}
    {base : Std.Usize} {d : ssa.SsaRecordDef} {ok0 : Bool} {k0 : Std.Usize} {res : Bool × LCheck}
    (h : encode.verify.lits.record_fields_loop lits c t base d ok0 k0 = ok res) :
    KeepsState c res.2 := by
  unfold encode.verify.lits.record_fields_loop at h
  refine BeamcProofs.Opt.Escape.loop_success (I := fun x : LCheck × Bool × Std.Usize => KeepsState c x.1)
    (Q := fun y : Bool × LCheck => KeepsState c y.2) _ ?_ ?_ (c, ok0, k0) res ⟨Mono.refl c, id⟩ h
  · rintro ⟨c1, o1, k⟩ ⟨c2, o2, k2⟩ ks hb
    try dsimp only at *
    unfold encode.verify.lits.record_fields_loop.body at hb
    try simp only [] at hb
    split at hb; swap; · cases Result.ok_injective hb
    split at hb; swap; · cases Result.ok_injective hb
    replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨_, -, hb⟩ := hb
    replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨_, -, hb⟩ := hb
    replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨_, -, hb⟩ := hb
    replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨_, -, hb⟩ := hb
    replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨_, -, hb⟩ := hb
    replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨⟨c3, ok3⟩, h3, hb⟩ := hb
    replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨_, -, hb⟩ := hb
    cases Result.ok_injective hb
    split at h3
    · replace h3 := (bind_eq_ok _ _ _).mp h3; obtain ⟨_, -, h3⟩ := h3
      replace h3 := (bind_eq_ok _ _ _).mp h3; obtain ⟨⟨ok4, c4⟩, h4, h3⟩ := h3
      cases Result.ok_injective h3
      exact ks.trans (record_default_keeps h4)
    · cases Result.ok_injective h3; exact ks
  · rintro ⟨c1, o1, k⟩ y ks hb
    try dsimp only at *
    unfold encode.verify.lits.record_fields_loop.body at hb
    try simp only [] at hb
    split at hb
    · split at hb
      · replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨_, -, hb⟩ := hb
        replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨_, -, hb⟩ := hb
        replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨_, -, hb⟩ := hb
        replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨_, -, hb⟩ := hb
        replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨_, -, hb⟩ := hb
        replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨_, -, hb⟩ := hb
        replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨_, -, hb⟩ := hb
        cases Result.ok_injective hb
      · cases Result.ok_injective hb; exact ks
    · cases Result.ok_injective hb; exact ks

theorem record_rows_keeps {lits : Slice ssa.LitNode} {c : LCheck} {t : Slice Std.U8}
    {v : alloc.vec.Vec ssa.SsaRecordDef} {n : Std.Usize} {ok0 : Bool} {f0 k0 : Std.Usize}
    {res : Bool × LCheck}
    (h : encode.verify.lits.record_rows_loop lits c t v n ok0 f0 k0 = ok res) :
    KeepsState c res.2 := by
  unfold encode.verify.lits.record_rows_loop at h
  refine BeamcProofs.Opt.Escape.loop_success
    (I := fun x : LCheck × Bool × Std.Usize × Std.Usize => KeepsState c x.1)
    (Q := fun y : Bool × LCheck => KeepsState c y.2) _ ?_ ?_ (c, ok0, f0, k0) res ⟨Mono.refl c, id⟩ h
  · rintro ⟨c1, o1, f, k⟩ ⟨c2, o2, f2, k2⟩ ks hb
    try dsimp only at *
    unfold encode.verify.lits.record_rows_loop.body at hb
    try simp only [] at hb
    split at hb; swap; · cases Result.ok_injective hb
    split at hb; swap; · cases Result.ok_injective hb
    replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨_, -, hb⟩ := hb
    replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨_, -, hb⟩ := hb
    replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨_, -, hb⟩ := hb
    replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨_, -, hb⟩ := hb
    replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨⟨c3, ok3⟩, h3, hb⟩ := hb
    replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨_, -, hb⟩ := hb
    replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨_, -, hb⟩ := hb
    cases Result.ok_injective hb
    split at h3
    · replace h3 := (bind_eq_ok _ _ _).mp h3; obtain ⟨_, -, h3⟩ := h3
      replace h3 := (bind_eq_ok _ _ _).mp h3; obtain ⟨_, -, h3⟩ := h3
      replace h3 := (bind_eq_ok _ _ _).mp h3; obtain ⟨_, -, h3⟩ := h3
      replace h3 := (bind_eq_ok _ _ _).mp h3; obtain ⟨_, -, h3⟩ := h3
      replace h3 := (bind_eq_ok _ _ _).mp h3; obtain ⟨⟨ok4, c4⟩, h4, h3⟩ := h3
      cases Result.ok_injective h3
      exact ks.trans (record_fields_keeps h4)
    · cases Result.ok_injective h3; exact ks
  · rintro ⟨c1, o1, f, k⟩ y ks hb
    try dsimp only at *
    unfold encode.verify.lits.record_rows_loop.body at hb
    try simp only [] at hb
    split at hb
    · split at hb
      · replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨_, -, hb⟩ := hb
        replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨_, -, hb⟩ := hb
        replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨_, -, hb⟩ := hb
        replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨_, -, hb⟩ := hb
        replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨_, -, hb⟩ := hb
        replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨_, -, hb⟩ := hb
        replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨_, -, hb⟩ := hb
        cases Result.ok_injective hb
      · cases Result.ok_injective hb; exact ks
    · cases Result.ok_injective hb; exact ks

theorem records_keeps {lits : Slice ssa.LitNode} {prog : BeamcCore.Mach.mach.PhysMachProgram}
    {out : encode.CompiledProgram} {c c' : LCheck} {b : Bool}
    (h : encode.verify.lits.records lits prog out c = ok (b, c')) : KeepsState c c' := by
  unfold encode.verify.lits.records at h
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨o, -, h⟩ := h
  cases o with
  | none => cases Result.ok_injective h; exact ⟨Mono.refl c, id⟩
  | some r =>
    try simp only at h
    replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨_, -, h⟩ := h
    replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨_, -, h⟩ := h
    try dsimp only at h
    split at h
    · replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨_, -, h⟩ := h
      replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨_, -, h⟩ := h
      replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨_, -, h⟩ := h
      replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨_, -, h⟩ := h
      split at h
      swap; · cases Result.ok_injective h; exact ⟨Mono.refl c, id⟩
      replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨_, -, h⟩ := h
      replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨_, -, h⟩ := h
      replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨_, -, h⟩ := h
      split at h
      swap; · cases Result.ok_injective h; exact ⟨Mono.refl c, id⟩
      replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨_, -, h⟩ := h
      replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨_, -, h⟩ := h
      split at h
      swap; · cases Result.ok_injective h; exact ⟨Mono.refl c, id⟩
      unfold encode.verify.lits.record_rows at h; exact record_rows_keeps h
    · replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨_, -, h⟩ := h
      replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨_, -, h⟩ := h
      replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨_, -, h⟩ := h
      replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨_, -, h⟩ := h
      split at h
      swap; · cases Result.ok_injective h; exact ⟨Mono.refl c, id⟩
      replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨_, -, h⟩ := h
      replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨_, -, h⟩ := h
      replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨_, -, h⟩ := h
      split at h
      swap; · cases Result.ok_injective h; exact ⟨Mono.refl c, id⟩
      replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨_, -, h⟩ := h
      replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨_, -, h⟩ := h
      split at h
      swap; · cases Result.ok_injective h; exact ⟨Mono.refl c, id⟩
      unfold encode.verify.lits.record_rows at h; exact record_rows_keeps h


/-! ## The work list -/

/-- Every queued literal before `head` has its object checked, at the state's places. -/
def Checked (lits : List ssa.LitNode) (c : LCheck) (head : Nat) : Prop :=
  ∀ k < head, ∀ (w : Std.U32), c.work.val[k]? = some w → ∀ q, plOf c w.val = some q → ∀ node,
    lits[w.val]? = some node → ObjOK lits c.areas.ro.val c.areas.storage.val (plOf c) q node

theorem Checked.step {lits : List ssa.LitNode} {c c3 : LCheck} {hd : Nat} (g : Good c)
    (m : Mono c c3) (hI : Checked lits c hd) {node : Std.U32} (hn : c.work.val[hd]? = some node)
    (hobj : ∀ q, plOf c node.val = some q → ∀ nd, lits[node.val]? = some nd →
      ObjOK lits c.areas.ro.val c.areas.storage.val (plOf c3) q nd) :
    Checked lits c3 (hd + 1) := by
  intro k hk w hw q hq nd hnd
  have hkl : k < c.work.val.length := by
    have := (List.getElem?_eq_some_iff.mp hn).1; omega
  obtain ⟨t, ht⟩ := m.2.2.2
  have hw' : c.work.val[k]? = some w := by
    rw [← ht, List.getElem?_append_left hkl] at hw; exact hw
  obtain ⟨q1, hq1⟩ := g.2 w (List.mem_of_getElem? hw')
  have e : q1 = q := by rw [m.2.2.1 _ _ hq1] at hq; exact Option.some.inj hq
  subst e
  rw [m.1]
  by_cases e : k = hd
  · subst e
    rw [hn] at hw'; cases hw'
    exact hobj q1 hq1 nd hnd
  · exact ObjOK.mono m.2.2.1 (hI k (by omega) w hw' q1 hq1 nd hnd)

/-- The work loop: when it accepts, a final state extends the start, every bound literal is
queued, and every queued literal's object is checked. -/
theorem work_loop_spec {lits : alloc.vec.Vec ssa.LitNode} {c : LCheck} {ok0 : Bool} {r : Bool}
    (h : encode.verify.lits.check_loop3 lits c ok0 0#usize = ok r) (g : Good c) :
    r = true → ok0 = true ∧ ∃ cF, Mono c cF ∧ Good cF ∧ Checked lits.val cF cF.work.val.length := by
  unfold encode.verify.lits.check_loop3 at h
  refine BeamcProofs.Opt.Escape.loop_success
    (I := fun x : LCheck × Bool × Std.Usize => Mono c x.1 ∧ Good x.1 ∧
      (x.2.1 = true → ok0 = true ∧ Checked lits.val x.1 x.2.2.val))
    (Q := fun y : Bool => y = true → ok0 = true ∧
      ∃ cF, Mono c cF ∧ Good cF ∧ Checked lits.val cF cF.work.val.length)
    _ ?_ ?_ (c, ok0, 0#usize) r ⟨Mono.refl c, g, fun h0 => ⟨h0, fun k hk => by simp at hk⟩⟩ h
  · rintro ⟨c1, o1, hd⟩ ⟨c2, o2, hd2⟩ ⟨m, g1, hI⟩ hb
    try dsimp only at *
    unfold encode.verify.lits.check_loop3.body at hb
    try simp only [] at hb
    split at hb; swap; · cases Result.ok_injective hb
    split at hb; swap; · cases Result.ok_injective hb
    rename_i hlt ho1
    replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨node, hnode, hb⟩ := hb
    replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨⟨ok2, c3⟩, hob, hb⟩ := hb
    replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨hd1, hhd1, hb⟩ := hb
    cases Result.ok_injective hb
    obtain ⟨⟨m3, g3⟩, hobj⟩ := object_spec hob
    obtain ⟨hk, rfl⟩ := vidx_ok _ _ _ hnode
    refine ⟨m.trans m3, g3 g1, fun h2 => ⟨(hI ho1).1, ?_⟩⟩
    rw [add1_ok _ _ hhd1]
    exact Checked.step g1 m3 (hI ho1).2 (List.getElem?_eq_getElem hk) (by simpa using hobj h2)
  · rintro ⟨c1, o1, hd⟩ y ⟨m, g1, hI⟩ hb
    try dsimp only at *
    unfold encode.verify.lits.check_loop3.body at hb
    try simp only [] at hb
    split at hb
    · split at hb
      · replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨_, -, hb⟩ := hb
        replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨_, -, hb⟩ := hb
        replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨_, -, hb⟩ := hb
        cases Result.ok_injective hb
      · cases Result.ok_injective hb; intro h; simp_all
    · rename_i hlt
      cases Result.ok_injective hb
      intro ht
      refine ⟨(hI ht).1, c1, m, g1, fun k hk => (hI ht).2 k ?_⟩
      have : c1.work.val.length ≤ hd.val := by simpa [alloc.vec.Vec.len] using hlt
      omega


/-! ## Literal symbols (`bind_symbol`) -/

/-- The literal number a symbol's name gives (`EncodeVerify.ObjLits.litIndexOf`, the same body). -/
def litIdx (s : encode.DefinedSymbol) : Result (Option Std.U32) := do
  let s1 ← alloc.string.String.Insts.CoreOpsDerefDerefStr.deref s.name
  encode.verify.lits.literal_index s1

theorem sec_eq {a b : encode.SymSection} {r : Bool}
    (h : encode.SymSection.Insts.CoreCmpPartialEqSymSection.eq a b = ok r) : (r = true ↔ a = b) := by
  unfold encode.SymSection.Insts.CoreCmpPartialEqSymSection.eq at h
  cases Result.ok_injective h
  cases a <;> cases b <;> simp [encode.SymSection.read_discriminant] <;> decide

/-- Symbol `s` binds its literal at `q` (`lits.rs` `bind_symbol`): a `.rodata` symbol at or after
the pure area, relative to it, or a `.bss` symbol as is. -/
def BoundAt (s : encode.DefinedSymbol) (pure : Std.U32) (q : LPlace) : Prop :=
  (s.section = .Rodata ∧ pure.val ≤ s.offset.val ∧ q.readonly = true ∧
    q.offset.val = s.offset.val - pure.val) ∨
  (s.section = .Bss ∧ q.readonly = false ∧ q.offset.val = s.offset.val)

/-- Every literal marked seen has a symbol binding it, local and of size 0. -/
def SeenOK (out : encode.CompiledProgram) (pure : Std.U32) (c : LCheck) (seen : List Bool) : Prop :=
  ∀ j, seen[j]? = some true → ∃ s ∈ out.symbols.val, ∃ l : Std.U32, l.val = j ∧
    litIdx s = ok (some l) ∧ ∃ q, plOf c j = some q ∧ BoundAt s pure q

theorem SeenOK.mono {out pure c c' seen} (h : SeenOK out pure c seen) (m : Mono c c') :
    SeenOK out pure c' seen := by
  intro j hj
  obtain ⟨s, hs, l, hl, hi, q, hq, hb⟩ := h j hj
  exact ⟨s, hs, l, hl, hi, q, m.2.2.1 _ _ hq, hb⟩

/-- The literal symbols before `m` are bound at their places. -/
def AllBound (out : encode.CompiledProgram) (pure : Std.U32) (c : LCheck) (m : Nat) : Prop :=
  ∀ j < m, ∀ s, out.symbols.val[j]? = some s → ∀ l : Std.U32, litIdx s = ok (some l) →
    ∃ q, plOf c l.val = some q ∧ BoundAt s pure q

theorem AllBound.mono {out pure c c' m} (h : AllBound out pure c m) (mo : Mono c c') :
    AllBound out pure c' m := by
  intro j hj s hs l hl
  obtain ⟨q, hq, hb⟩ := h j hj s hs l hl
  exact ⟨q, mo.2.2.1 _ _ hq, hb⟩

theorem bind_symbol_spec {lits : Slice ssa.LitNode} {out : encode.CompiledProgram} {c c' : LCheck}
    {seen seen' : Slice Bool} {i : Std.Usize} {pure : Std.U32} {b : Bool}
    (h : encode.verify.lits.bind_symbol lits out c seen i pure = ok (b, c', seen')) :
    KeepsState c c' ∧ seen'.val.length = seen.val.length ∧
      (b = true → SeenOK out pure c seen.val → SeenOK out pure c' seen'.val) ∧
      (b = true → ∀ s, out.symbols.val[i.val]? = some s → ∀ l : Std.U32, litIdx s = ok (some l) →
        ∃ q, plOf c' l.val = some q ∧ BoundAt s pure q) := by
  unfold encode.verify.lits.bind_symbol at h
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨s, hs, h⟩ := h
  obtain ⟨hsi, rfl⟩ := vidx_ok _ _ _ hs
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨fine, hfine, h⟩ := h
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨s1, hs1, h⟩ := h
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨o, ho, h⟩ := h
  have hidx : litIdx out.symbols.val[i.val] = ok o := by
    unfold litIdx; rw [hs1, bind_ok, ho]
  have keep : KeepsState c c := ⟨Mono.refl c, id⟩
  cases o with
  | none =>
    cases Result.ok_injective h
    refine ⟨keep, rfl, fun _ h => h, fun _ s hs l hl => ?_⟩
    rw [List.getElem?_eq_getElem hsi] at hs; cases hs
    rw [hidx] at hl; cases Result.ok_injective hl
  | some lit =>
  simp only at h
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨li, hli, h⟩ := h
  have eli := cast_u32_usize hli
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨ro, hro, h⟩ := h
  have ero := sec_eq hro
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨bok, hbok, h⟩ := h
  split at h; swap; · cases Result.ok_injective h; exact ⟨keep, rfl, by simp, by simp⟩
  rename_i hbokt
  split at h; swap; · cases Result.ok_injective h; exact ⟨keep, rfl, by simp, by simp⟩
  split at h; swap; · cases Result.ok_injective h; exact ⟨keep, rfl, by simp, by simp⟩
  rename_i hfn hlt
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨sb, hsb, h⟩ := h
  split at h
  · cases Result.ok_injective h; exact ⟨keep, rfl, by simp, by simp⟩
  rename_i hsbf
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨seen1, hseen1, h⟩ := h
  have hset0 := hseen1
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨rel, hrel, h⟩ := h
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨⟨b1, c1⟩, hb1, h⟩ := h
  cases Result.ok_injective h
  obtain ⟨m, g, hbd⟩ := bind_spec hb1
  have hset : seen'.val = seen.val.set li.val true := by
    unfold Slice.update at hset0
    split at hset0
    · simp at hset0
    · cases Result.ok_injective hset0; simp
  have hb' : BoundAt out.symbols.val[i.val] pure { readonly := ro, offset := rel } := by
    cases ro with
    | true =>
      have er := ero.mp rfl
      simp only [↓reduceIte] at hbok hrel
      split at hbok
      · rename_i hge
        left
        exact ⟨er, hge, rfl, usub_val hrel⟩
      · have := (sec_eq hbok).mp hbokt; rw [er] at this; cases this
    | false =>
      have er : out.symbols.val[i.val].section ≠ .Rodata := fun e => by simpa using ero.mpr e
      simp only [Bool.false_eq_true, ↓reduceIte] at hbok hrel
      right
      cases Result.ok_injective hrel
      exact ⟨(sec_eq hbok).mp hbokt, rfl, rfl⟩
  refine ⟨⟨m, g⟩, by rw [hset]; simp, fun hbt so => ?_, fun hbt s' hs' l hl => ?_⟩
  rotate_left
  · obtain ⟨hq, -⟩ := hbd hbt
    rw [List.getElem?_eq_getElem hsi] at hs'; cases hs'
    rw [hidx] at hl
    have el : l = lit := (Option.some.inj (Result.ok_injective hl)).symm
    subst el
    exact ⟨_, hq, hb'⟩
  obtain ⟨hq, -⟩ := hbd hbt
  intro j hj
  rw [hset] at hj
  by_cases e : j = li.val
  · subst e
    refine ⟨_, List.getElem_mem hsi, lit, eli.symm, hidx, _, ?_, hb'⟩
    rw [eli]; exact hq
  · rw [List.getElem?_set_ne (Ne.symm e)] at hj
    obtain ⟨s, hs, l, hl, hi, q, hq', hb⟩ := so j hj
    exact ⟨s, hs, l, hl, hi, q, m.2.2.1 _ _ hq', hb⟩

theorem symbols_loop_spec {out : encode.CompiledProgram} {lits : alloc.vec.Vec ssa.LitNode}
    {pure : Std.U32} {ok0 : Bool} {c : LCheck} {seen : alloc.vec.Vec Bool} {r : LCheck × alloc.vec.Vec Bool × Bool}
    (h : encode.verify.lits.check_loop0 out.target out.atom_table out.text out.relocs out.funcs
      out.rodata out.relro out.literal_bss_size out.relro_relocs out.symbols out.stack_maps out.pcln
      out.reflection_atoms out.reds_sites out.step_addrs out.safepoint_rets lits c seen pure ok0
      0#usize = ok r)
    (s0 : SeenOK out pure c seen.val) :
    KeepsState c r.1 ∧ r.2.1.val.length = seen.val.length ∧
      (r.2.2 = true → ok0 = true ∧ SeenOK out pure r.1 r.2.1.val ∧
        AllBound out pure r.1 out.symbols.val.length) := by
  unfold encode.verify.lits.check_loop0 at h
  refine BeamcProofs.Opt.Escape.loop_success
    (I := fun x : LCheck × alloc.vec.Vec Bool × Bool × Std.Usize => KeepsState c x.1 ∧
      x.2.1.val.length = seen.val.length ∧
      (x.2.2.1 = true → ok0 = true ∧ SeenOK out pure x.1 x.2.1.val ∧ AllBound out pure x.1 x.2.2.2.val))
    (Q := fun y : LCheck × alloc.vec.Vec Bool × Bool => KeepsState c y.1 ∧
      y.2.1.val.length = seen.val.length ∧
      (y.2.2 = true → ok0 = true ∧ SeenOK out pure y.1 y.2.1.val ∧
        AllBound out pure y.1 out.symbols.val.length))
    _ ?_ ?_ (c, seen, ok0, 0#usize) r
    ⟨⟨Mono.refl c, id⟩, rfl, fun h0 => ⟨h0, s0, fun j hj => by simp at hj⟩⟩ h
  · rintro ⟨c1, sn, o1, k⟩ ⟨c2, sn2, o2, k2⟩ ⟨ks, hl, hI⟩ hb
    try dsimp only at *
    unfold encode.verify.lits.check_loop0.body at hb
    try simp only [] at hb
    split at hb; swap; · cases Result.ok_injective hb
    split at hb; swap; · cases Result.ok_injective hb
    rename_i hlt ho1
    replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨⟨s1, back⟩, hd, hb⟩ := hb
    replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨⟨b1, c3, s3⟩, hbs, hb⟩ := hb
    replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨k1, hk1, hb⟩ := hb
    cases Result.ok_injective hb
    simp only [lift, alloc.vec.Vec.deref_mut] at hd
    cases Result.ok_injective hd
    obtain ⟨ks3, hl3, hs3, hb3⟩ := bind_symbol_spec hbs
    refine ⟨ks.trans ks3, by rw [← hl]; exact hl3, fun hbt => ⟨(hI ho1).1, hs3 hbt (hI ho1).2.1, ?_⟩⟩
    intro j hj s' hs' l hl'
    rw [add1_ok _ _ hk1] at hj
    by_cases e : j = k.val
    · subst e; exact hb3 hbt s' hs' l hl'
    · exact ((hI ho1).2.2.mono ks3.1) j (by omega) s' hs' l hl'
  · rintro ⟨c1, sn, o1, k⟩ y ⟨ks, hl, hI⟩ hb
    try dsimp only at *
    unfold encode.verify.lits.check_loop0.body at hb
    try simp only [] at hb
    split at hb
    · split at hb
      · replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨_, -, hb⟩ := hb
        replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨_, -, hb⟩ := hb
        replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨_, -, hb⟩ := hb
        cases Result.ok_injective hb
      · cases Result.ok_injective hb; exact ⟨ks, hl, fun h => by simp_all⟩
    · rename_i hlt
      cases Result.ok_injective hb
      refine ⟨ks, hl, fun ht => ⟨(hI ht).1, (hI ht).2.1, fun j hj => (hI ht).2.2 j ?_⟩⟩
      have : out.symbols.val.length ≤ k.val := by simpa [alloc.vec.Vec.len] using hlt
      omega


/-! ## Literals the code materialises -/

/-- `op` materialises no literal outside the arena, and a pointer literal only with its symbol. -/
def LeaOK (lits : List ssa.LitNode) (seen : List Bool) (op : beamc_core.mach.MachOp) : Prop :=
  ∀ r (l : Std.U32), op = .LeaSym r (.Literal l) → l.val < lits.length ∧
    (seen[l.val]? = some true ∨ ∃ node, lits[l.val]? = some node ∧ immNat node ≠ none)

theorem lea_inner_spec {lits : alloc.vec.Vec ssa.LitNode} {n : Std.Usize}
    (hn : n.val = lits.val.length) {seen : alloc.vec.Vec Bool} {ok0 : Bool}
    {ops : alloc.vec.Vec beamc_core.mach.MachOp} {r : Bool}
    (h : encode.verify.lits.check_loop1_loop0 lits n seen ok0 ops 0#usize = ok r) :
    r = true → ∀ op ∈ ops.val, LeaOK lits.val seen.val op := by
  unfold encode.verify.lits.check_loop1_loop0 at h
  refine BeamcProofs.Opt.Escape.loop_success
    (I := fun x : Bool × Std.Usize => x.1 = true → ∀ k < x.2.val, ∀ op, ops.val[k]? = some op →
      LeaOK lits.val seen.val op)
    (Q := fun y : Bool => y = true → ∀ op ∈ ops.val, LeaOK lits.val seen.val op)
    _ ?_ ?_ (ok0, 0#usize) r (fun _ k hk => by simp at hk) h
  · rintro ⟨o, k⟩ ⟨o2, k2⟩ hI hb
    try dsimp only at *
    unfold encode.verify.lits.check_loop1_loop0.body at hb
    try simp only [] at hb
    split at hb; swap; · cases Result.ok_injective hb
    split at hb; swap; · cases Result.ok_injective hb
    rename_i hlt ho
    replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨mo, hmo, hb⟩ := hb
    replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨ok2, hok2, hb⟩ := hb
    replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨k1, hk1, hb⟩ := hb
    cases Result.ok_injective hb
    obtain ⟨hk, rfl⟩ := vidx_ok _ _ _ hmo
    intro h2 k' hk' op hop
    rw [add1_ok _ _ hk1] at hk'
    by_cases e : k' = k.val
    · subst e
      rw [List.getElem?_eq_getElem hk] at hop; cases hop
      intro r' l hl
      rw [hl] at hok2
      simp only at hok2
      replace hok2 := (bind_eq_ok _ _ _).mp hok2; obtain ⟨li, hli, hok2⟩ := hok2
      have eli := cast_u32_usize hli
      split at hok2
      swap; · cases Result.ok_injective hok2; cases h2
      rename_i hlt2
      refine ⟨by rw [← eli, ← hn]; simpa using hlt2, ?_⟩
      replace hok2 := (bind_eq_ok _ _ _).mp hok2; obtain ⟨bs, hbs, hok2⟩ := hok2
      obtain ⟨hsl, rfl⟩ := vidx_ok _ _ _ hbs
      split at hok2
      · left; rw [← eli, List.getElem?_eq_getElem hsl]; simp_all
      · right
        replace hok2 := (bind_eq_ok _ _ _).mp hok2; obtain ⟨ln, hln, hok2⟩ := hok2
        replace hok2 := (bind_eq_ok _ _ _).mp hok2; obtain ⟨o', ho', hok2⟩ := hok2
        cases Result.ok_injective hok2
        obtain ⟨hll, rfl⟩ := vidx_ok _ _ _ hln
        refine ⟨_, by rw [← eli]; exact List.getElem?_eq_getElem hll, ?_⟩
        rw [← immediate_val ho']
        simp [core.option.Option.is_some] at h2
        obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp h2
        simp [hx]
    · exact hI ho k' (by omega) op hop
  · rintro ⟨o, k⟩ y hI hb
    try dsimp only at *
    unfold encode.verify.lits.check_loop1_loop0.body at hb
    try simp only [] at hb
    split at hb
    · split at hb
      · replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨_, -, hb⟩ := hb
        replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨_, -, hb⟩ := hb
        replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨_, -, hb⟩ := hb
        cases Result.ok_injective hb
      · cases Result.ok_injective hb; intro h; simp_all
    · rename_i hlt
      cases Result.ok_injective hb
      intro ht op hop
      obtain ⟨k', hk'⟩ := List.mem_iff_getElem?.mp hop
      have := (List.getElem?_eq_some_iff.mp hk').1
      have : ops.val.length ≤ k.val := by simpa [alloc.vec.Vec.len] using hlt
      exact hI ht k' (by omega) op hk'

theorem lea_spec {fs : alloc.vec.Vec BeamcCore.Mach.mach.PhysMachFunction} {lits : alloc.vec.Vec ssa.LitNode}
    {n : Std.Usize} (hn : n.val = lits.val.length) {seen : alloc.vec.Vec Bool} {ok0 : Bool}
    {r : Bool} (h : encode.verify.lits.check_loop1 fs lits n seen ok0 0#usize = ok r) :
    r = true → ok0 = true ∧ ∀ f ∈ fs.val, ∀ op ∈ f.ops.val, LeaOK lits.val seen.val op := by
  unfold encode.verify.lits.check_loop1 at h
  refine BeamcProofs.Opt.Escape.loop_success
    (I := fun x : Bool × Std.Usize => x.1 = true → ok0 = true ∧ ∀ k < x.2.val, ∀ f, fs.val[k]? = some f →
      ∀ op ∈ f.ops.val, LeaOK lits.val seen.val op)
    (Q := fun y : Bool => y = true → ok0 = true ∧ ∀ f ∈ fs.val, ∀ op ∈ f.ops.val, LeaOK lits.val seen.val op)
    _ ?_ ?_ (ok0, 0#usize) r (fun h0 => ⟨h0, fun k hk => by simp at hk⟩) h
  · rintro ⟨o, k⟩ ⟨o2, k2⟩ hI hb
    try dsimp only at *
    unfold encode.verify.lits.check_loop1.body at hb
    try simp only [] at hb
    split at hb; swap; · cases Result.ok_injective hb
    split at hb; swap; · cases Result.ok_injective hb
    rename_i hlt ho
    replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨pmf, hpmf, hb⟩ := hb
    replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨ok2, hok2, hb⟩ := hb
    replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨k1, hk1, hb⟩ := hb
    cases Result.ok_injective hb
    obtain ⟨hk, rfl⟩ := vidx_ok _ _ _ hpmf
    intro h2
    refine ⟨(hI ho).1, fun k' hk' f hf => ?_⟩
    rw [add1_ok _ _ hk1] at hk'
    by_cases e : k' = k.val
    · subst e
      rw [List.getElem?_eq_getElem hk] at hf; cases hf
      exact lea_inner_spec hn hok2 h2
    · exact (hI ho).2 k' (by omega) f hf
  · rintro ⟨o, k⟩ y hI hb
    try dsimp only at *
    unfold encode.verify.lits.check_loop1.body at hb
    try simp only [] at hb
    split at hb
    · split at hb
      · replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨_, -, hb⟩ := hb
        replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨_, -, hb⟩ := hb
        replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨_, -, hb⟩ := hb
        cases Result.ok_injective hb
      · cases Result.ok_injective hb; intro h; simp_all
    · rename_i hlt
      cases Result.ok_injective hb
      intro ht
      refine ⟨(hI ht).1, fun f hf => ?_⟩
      obtain ⟨k', hk'⟩ := List.mem_iff_getElem?.mp hf
      have := (List.getElem?_eq_some_iff.mp hk').1
      have : fs.val.length ≤ k.val := by simpa [alloc.vec.Vec.len] using hlt
      exact (hI ht).2 k' (by omega) f hk'


/-! ## Literal names are `beamc_lit_` names (bytes to characters) -/

private theorem bytes_toList_loop_eq (bs : ByteArray) : ∀ (k i : Nat) (r : List UInt8), bs.size - i = k →
    ByteArray.toList.loop bs i r = r.reverse ++ bs.data.toList.drop i := by
  have e : bs.size = bs.data.toList.length := by rw [Array.length_toList]; rfl
  intro k
  induction k with
  | zero =>
    intro i r hk
    rw [ByteArray.toList.loop.eq_def, ite_cond_eq_false _ _ (by simp only [eq_iff_iff, iff_false]; omega)]
    rw [List.drop_eq_nil_of_le (by omega), List.append_nil]
  | succ k ih =>
    intro i r hk
    rw [ByteArray.toList.loop.eq_def, ite_cond_eq_true _ _ (by simp only [eq_iff_iff, iff_true]; omega),
      ih (i + 1) _ (by omega)]
    have hi : i < bs.data.toList.length := by omega
    rw [List.drop_eq_getElem_cons hi, List.reverse_cons, List.append_assoc, List.singleton_append]
    congr 2
    have hi' : i < bs.data.size := by simpa using hi
    simp only [ByteArray.get!]
    first | exact getElem!_pos bs.data i hi' | simp [getElem!_def, hi'] | simp [Array.getElem!_eq_getD, Array.getD, hi'] | grind

private theorem bytes_toList_eq_data (bs : ByteArray) : bs.toList = bs.data.toList := by
  rw [ByteArray.toList.eq_1, bytes_toList_loop_eq bs _ 0 [] rfl]; simp

/-- A list of chars whose UTF-8 encoding starts with the bytes of ASCII chars `p` starts with `p`. -/
private theorem first_byte_ge (c : Char) (h : ¬ c.toNat ≤ 127) :
    ∃ b rest, String.utf8EncodeChar c = b :: rest ∧ 128 ≤ b.toNat := by
  rw [String.utf8EncodeChar.eq_1]
  have h' : ¬ c.val.toNat ≤ 127 := by simpa using h
  rw [if_neg h']
  split
  · exact ⟨_, _, rfl, by simp [UInt8.toNat_ofNat]; omega⟩
  · split
    · exact ⟨_, _, rfl, by simp [UInt8.toNat_ofNat]; omega⟩
    · exact ⟨_, _, rfl, by simp [UInt8.toNat_ofNat]; omega⟩

private theorem ascii_char (c : Char) (h : c.toNat ≤ 127) :
    String.utf8EncodeChar c = [UInt8.ofNat c.toNat] := by
  rw [String.utf8EncodeChar.eq_1, if_pos (by simpa using h)]; simp

private theorem enc_cons (c : Char) (l : List Char) :
    (c :: l).utf8Encode.data.toList = String.utf8EncodeChar c ++ l.utf8Encode.data.toList := by
  rw [List.utf8Encode_cons, List.utf8Encode_singleton, ByteArray.toList_data_append,
    List.toList_data_toByteArray]

private theorem enc_nil : ([] : List Char).utf8Encode.data.toList = [] := by
  rw [List.utf8Encode_nil]; rfl

/-- If the UTF-8 encoding of `l` starts with that of `p`, all of whose bytes are ASCII, `p` is a
prefix of `l`. -/
private theorem ascii_prefix_chars : ∀ (p l : List Char) (rest : List UInt8),
    (∀ b ∈ p.utf8Encode.data.toList, b.toNat < 128) →
    l.utf8Encode.data.toList = p.utf8Encode.data.toList ++ rest → p <+: l
  | [], _, _, _, _ => List.nil_prefix
  | c :: p, l, rest, hp, h => by
    rw [enc_cons] at hp h
    by_cases hc : c.toNat ≤ 127
    swap
    · exfalso
      obtain ⟨b, r, e, hb⟩ := first_byte_ge c hc
      rw [e] at hp; have := hp b (by simp); omega
    rw [ascii_char c hc] at hp h
    cases l with
    | nil => rw [enc_nil] at h; simp at h
    | cons d l =>
      rw [enc_cons] at h
      by_cases hd : d.toNat ≤ 127
      swap
      · exfalso
        obtain ⟨b, r, e, hb⟩ := first_byte_ge d hd
        rw [e] at h
        simp only [List.cons_append, List.singleton_append, List.cons.injEq] at h
        have := congrArg UInt8.toNat h.1
        simp [UInt8.toNat_ofNat] at this; omega
      rw [ascii_char d hd] at h
      simp only [List.cons_append, List.singleton_append, List.cons.injEq] at h
      obtain ⟨h1, h2⟩ := h
      have : d = c := by
        have := congrArg UInt8.toNat h1
        simp [UInt8.toNat_ofNat] at this
        apply Char.ext; apply UInt32.toNat_inj.mp; simp only [Char.toNat_val]; omega
      subst this
      exact List.cons_prefix_cons.mpr ⟨rfl, ascii_prefix_chars p l rest
        (fun b hb => hp b (by simp [hb])) h2⟩

private theorem ascii_prefix (s p : String) (rest : List UInt8)
    (hp : ∀ b ∈ p.toUTF8.toList, b.toNat < 128)
    (h : s.toUTF8.toList = p.toUTF8.toList ++ rest) : p.isPrefixOf s = true := by
  rw [String.isPrefixOf, String.startsWith_string_iff]
  have e : ∀ t : String, t.toUTF8.toList = t.toList.utf8Encode.data.toList := by
    intro t
    rw [bytes_toList_eq_data, String.toUTF8_eq_toByteArray, ← String.toByteArray_ofList,
      String.ofList_toList]
  rw [e, e] at h; rw [e] at hp
  exact ascii_prefix_chars p.toList s.toList rest hp h

/-- The ten bytes `has_prefix` compares with. -/
def litPrefix : List Std.U8 := [98#u8, 101#u8, 97#u8, 109#u8, 99#u8, 95#u8, 108#u8, 105#u8, 116#u8, 95#u8]

private theorem sidx_ok' {α} {v : Slice α} {i : Std.Usize} {x : α}
    (h : Slice.index_usize v i = ok x) : v.val[i.val]? = some x := by
  obtain ⟨hi, e⟩ := sidx_ok v i x h; rw [e]; exact List.getElem?_eq_getElem hi

private theorem has_prefix_spec {b : Slice Std.U8} (h : encode.verify.lits.has_prefix b = ok true) :
    ∀ j < 10, b.val[j]? = litPrefix[j]? := by
  unfold encode.verify.lits.has_prefix at h
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨pp, hp, h⟩ := h
  have hpv : pp.val = litPrefix := by
    have := Result.ok_injective (by simpa [lift] using hp); rw [← this]; rfl
  unfold encode.verify.lits.has_prefix_loop at h
  refine BeamcProofs.Opt.Escape.loop_success
    (I := fun x : Bool × Std.Usize => x.1 = true → ∀ j < x.2.val, b.val[j]? = litPrefix[j]?)
    (Q := fun y : Bool => y = true → ∀ j < 10, b.val[j]? = litPrefix[j]?)
    _ ?_ ?_ _ true (fun _ j hj => by simp at hj) h rfl
  · rintro ⟨o, k⟩ ⟨o2, k2⟩ hI hb
    try dsimp only at *
    unfold encode.verify.lits.has_prefix_loop.body at hb
    try simp only [] at hb
    split at hb; swap; · cases Result.ok_injective hb
    split at hb; swap; · cases Result.ok_injective hb
    rename_i hlt ho
    replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨i1, hi1, hb⟩ := hb
    replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨i2, hi2, hb⟩ := hb
    replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨k1, hk1, hb⟩ := hb
    cases Result.ok_injective hb
    intro h2 j hj
    rw [add1_ok _ _ hk1] at hj
    by_cases e : j = k.val
    · subst e
      have e1 := sidx_ok' hi1; have e2 := sidx_ok' hi2
      rw [hpv] at e2
      have : i1 = i2 := by simpa using h2
      rw [e1, e2, this]
    · exact hI ho j (by omega)
  · rintro ⟨o, k⟩ y hI hb
    try dsimp only at *
    unfold encode.verify.lits.has_prefix_loop.body at hb
    try simp only [] at hb
    split at hb
    · split at hb
      · replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨_, -, hb⟩ := hb
        replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨_, -, hb⟩ := hb
        replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨_, -, hb⟩ := hb
        cases Result.ok_injective hb
      · cases Result.ok_injective hb; intro h; simp_all
    · rename_i hlt
      cases Result.ok_injective hb
      intro ht j hj
      have : pp.val.length ≤ k.val := by simpa using hlt
      rw [hpv] at this
      exact hI ht j (by simp [litPrefix] at this; omega)

private theorem index_loop_false {b : Slice Std.U8} {k : Std.Usize} {v : Std.U64} {r : Bool × Std.U64}
    (h : encode.verify.lits.literal_index_loop b false k v = ok r) : r.1 = false := by
  unfold encode.verify.lits.literal_index_loop at h
  refine BeamcProofs.Opt.Escape.loop_success (I := fun x : Bool × Std.Usize × Std.U64 => x.1 = false)
    (Q := fun y : Bool × Std.U64 => y.1 = false) _ ?_ ?_ (false, k, v) r rfl h
  · rintro ⟨o, k0, v0⟩ x' hI hb
    try dsimp only at *
    unfold encode.verify.lits.literal_index_loop.body at hb
    try simp only [] at hb
    subst hI
    split at hb <;> cases Result.ok_injective hb
  · rintro ⟨o, k0, v0⟩ y hI hb
    try dsimp only at *
    unfold encode.verify.lits.literal_index_loop.body at hb
    try simp only [] at hb
    subst hI
    split at hb <;> cases Result.ok_injective hb <;> rfl

private theorem u8_of_inj {a b : UInt8}
    (h : (⟨BitVec.ofNat 8 a.toNat⟩ : Std.U8) = ⟨BitVec.ofNat 8 b.toNat⟩) : a = b := by
  have := congrArg (fun x : Std.U8 => x.bv.toNat) h
  try dsimp only at this
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
  have ha := a.toNat_lt; have hb := b.toNat_lt
  apply UInt8.toNat_inj.mp
  rw [Nat.mod_eq_of_lt (by simpa using ha), Nat.mod_eq_of_lt (by simpa using hb)] at this
  exact this

private theorem omap_inj {α β} {f : α → β} (hf : ∀ a b, f a = f b → a = b) :
    ∀ {x y : Option α}, x.map f = y.map f → x = y
  | none, none, _ => rfl
  | some a, some b, h => by
    have h' : some (f a) = some (f b) := h
    rw [hf a b (Option.some.inj h')]
  | none, some b, h => by
    have h' : (none : Option β) = some (f b) := h
    cases h'
  | some a, none, h => by
    have h' : some (f a) = (none : Option β) := h
    cases h'

/-- A name `literal_index` accepts starts with `beamc_lit_`, as a Lean string. -/
theorem literal_index_prefix {nm : String} {n : Std.U32}
    (h : (do let s ← alloc.string.String.Insts.CoreOpsDerefDerefStr.deref nm
             encode.verify.lits.literal_index s) = ok (some n)) :
    "beamc_lit_".isPrefixOf nm = true := by
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨s, hs, h⟩ := h
  have hsv : s.val = beamc_core.utf8Bytes nm := by
    unfold alloc.string.String.Insts.CoreOpsDerefDerefStr.deref at hs
    split at hs
    · cases Result.ok_injective hs
      first | rfl | exact Slice.from_val _ _ | simp [Slice.from_val] | simp [Slice.from, Slice.val]
    · simp at hs
  unfold encode.verify.lits.literal_index at h
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨b, hb, h⟩ := h
  have hbv : b = s := (Result.ok_injective hb).symm
  subst hbv
  try dsimp only at h
  split at h; · cases Result.ok_injective h
  try dsimp only at h
  split at h; · cases Result.ok_injective h
  try dsimp only at h
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨ok1, hok1, h⟩ := h
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨i2, -, h⟩ := h
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨lz, -, h⟩ := h
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨⟨ok2, v⟩, hl, h⟩ := h
  have hok2 : ok2 = true := by
    try dsimp only at h
    cases ok2
    · simp at h
    · rfl
  have hok : ok1 = true := by
    cases ok1
    · have hf := index_loop_false (by simpa using hl)
      dsimp only at hf; rw [hok2] at hf; cases hf
    · rfl
  subst hok
  have P := has_prefix_spec hok1
  rw [hsv] at P
  -- the string's UTF-8 bytes start with those of `beamc_lit_`
  have hlit : beamc_core.utf8Bytes "beamc_lit_" = litPrefix := by first | rfl | decide +kernel
  have hPl : "beamc_lit_".toUTF8.toList.length = 10 := by
    have := congrArg List.length hlit
    simpa [beamc_core.utf8Bytes, litPrefix] using this
  have hasc : ∀ b ∈ "beamc_lit_".toUTF8.toList, b.toNat < 128 := by
    intro b hb
    have hm : (⟨BitVec.ofNat 8 b.toNat⟩ : Std.U8) ∈ litPrefix := by
      rw [← hlit]; unfold beamc_core.utf8Bytes; exact List.mem_map_of_mem hb
    have hall : ∀ x ∈ litPrefix, x.bv.toNat < 128 := by first | decide | decide +kernel | simp [litPrefix]
    have h1 : (BitVec.ofNat 8 b.toNat).toNat < 128 := hall _ hm
    rw [BitVec.toNat_ofNat] at h1
    have := b.toNat_lt
    rw [Nat.mod_eq_of_lt (by simpa using this)] at h1
    exact h1
  have key : ∀ j < 10, nm.toUTF8.toList[j]? = "beamc_lit_".toUTF8.toList[j]? := by
    intro j hj
    have := P j hj
    rw [← hlit] at this
    unfold beamc_core.utf8Bytes at this
    rw [List.getElem?_map, List.getElem?_map] at this
    exact omap_inj (fun a b h => u8_of_inj h) this
  have eL : nm.toUTF8.toList = "beamc_lit_".toUTF8.toList ++ nm.toUTF8.toList.drop 10 := by
    apply List.ext_getElem?
    intro j
    by_cases hj : j < 10
    · rw [List.getElem?_append_left (by omega)]; exact key j hj
    · rw [List.getElem?_append_right (by omega), List.getElem?_drop, hPl]
      congr 1; omega
  exact ascii_prefix nm "beamc_lit_" (nm.toUTF8.toList.drop 10) hasc eL

/-! ## The literal names -/

/-- The name the encoder gives literal `l` (`encode.sym_ref_name`, the name its relocations carry)
reads back as `l` (`literal_index`). -/
def NamesLit (prog : BeamcCore.Mach.mach.PhysMachProgram) (l : Std.U32) : Prop :=
  ∃ nm, encode.sym_ref_name prog (.Literal l) = ok nm ∧
    (do let s ← alloc.string.String.Insts.CoreOpsDerefDerefStr.deref nm
        encode.verify.lits.literal_index s) = ok (some l)

theorem names_literal_spec {prog : BeamcCore.Mach.mach.PhysMachProgram} {l : Std.U32}
    (h : encode.verify.lits.names_literal prog l = ok true) : NamesLit prog l := by
  unfold encode.verify.lits.names_literal at h
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨nm, hnm, h⟩ := h
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨s, hs, h⟩ := h
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨o, ho, h⟩ := h
  refine ⟨nm, hnm, ?_⟩
  cases o with
  | none => cases Result.ok_injective h
  | some m =>
    have hm : m = l := by simpa using (Result.ok_injective h)
    subst hm
    rw [hs, bind_ok, ho]

/-- The names loop of `check`: every literal index below the arena's length names its literal. -/
theorem names_loop_spec {prog : BeamcCore.Mach.mach.PhysMachProgram} {n : Std.Usize}
    (hn : n.val = prog.literals.val.length) {ok0 : Bool} {r : Bool}
    (h : encode.verify.lits.check_loop2 prog.atom_table prog.functions prog.exports prog.literals
      prog.on_load prog.records n ok0 0#usize = ok r) :
    r = true → ok0 = true ∧ ∀ l : Std.U32, l.val < prog.literals.val.length → NamesLit prog l := by
  unfold encode.verify.lits.check_loop2 at h
  refine BeamcProofs.Opt.Escape.loop_success
    (I := fun x : Bool × Std.Usize => x.1 = true → ok0 = true ∧
      ∀ l : Std.U32, l.val < x.2.val → NamesLit prog l)
    (Q := fun y : Bool => y = true → ok0 = true ∧
      ∀ l : Std.U32, l.val < prog.literals.val.length → NamesLit prog l)
    _ ?_ ?_ (ok0, 0#usize) r (fun h0 => ⟨h0, fun l hl => by simp at hl⟩) h
  · rintro ⟨o, k⟩ ⟨o2, k2⟩ hI hb
    try dsimp only at *
    unfold encode.verify.lits.check_loop2.body at hb
    try simp only [] at hb
    split at hb; swap; · cases Result.ok_injective hb
    split at hb; swap; · cases Result.ok_injective hb
    rename_i hlt ho
    replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨i, hi, hb⟩ := hb
    replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨ok2, hok2, hb⟩ := hb
    replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨k1, hk1, hb⟩ := hb
    cases Result.ok_injective hb
    intro h2
    refine ⟨(hI ho).1, fun l hl => ?_⟩
    rw [add1_ok _ _ hk1] at hl
    by_cases e : l.val = k.val
    · have ei : UScalar.cast .U32 k = i := by
        first | exact Result.ok_injective hi | (simp only [lift] at hi; exact Result.ok_injective hi)
      have hkl : k.val < 2 ^ 32 := by have := l.hBounds; simp at this; omega
      have iv : i.val = k.val := by
        rw [← ei]; exact UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by simpa using hkl)
      have : i = l := by
        first | exact UScalar.eq_of_val_eq (by omega) | (apply UScalar.val_injective; omega) | (apply UScalar.ext; omega) | scalar_tac
      subst this
      exact names_literal_spec (h2 ▸ hok2)
    · exact (hI ho).2 l (by omega)
  · rintro ⟨o, k⟩ y hI hb
    try dsimp only at *
    unfold encode.verify.lits.check_loop2.body at hb
    try simp only [] at hb
    split at hb
    · split at hb
      · replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨_, -, hb⟩ := hb
        replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨_, -, hb⟩ := hb
        replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨_, -, hb⟩ := hb
        cases Result.ok_injective hb
      · cases Result.ok_injective hb; intro h; simp_all
    · rename_i hlt
      cases Result.ok_injective hb
      intro ht
      refine ⟨(hI ht).1, fun l hl => (hI ht).2 l ?_⟩
      have : n.val ≤ k.val := by simpa using hlt
      omega


/-! ## `check` -/

theorem resize_val {α} (cl : core.clone.Clone α) {v w : alloc.vec.Vec α} {n : Std.Usize} {x : α}
    (hc : cl.clone x = ok x)
    (h : alloc.vec.Vec.resize cl v n x = ok w) : w.val = v.val.resize n.val x := by
  have s := alloc.vec.Vec.resize_spec cl v n x hc
  rw [h] at s
  have := (WP.spec_ok w).mp s
  simpa using this

/-- **What an accepted literal check gives** (LIT-VALUE-FROM-VERIFY (1), the checker half): the
decoded areas, a place map under which every bound literal's object has its node's layout, and,
for every pointer literal a `LeaSym` materialises, a literal symbol of `out` binding it at its
place (relative to `beamc_pure_literals`, whose offset is `pure_offset out`). -/
theorem check_spec {prog : BeamcCore.Mach.mach.PhysMachProgram} {out : encode.CompiledProgram}
    (h : encode.verify.lits.check prog out = ok (.Ok ())) :
    ∃ areas, encode.verify.lits.decode out = ok (.Ok areas) ∧
    ∃ (pl : Nat → Option LPlace) (pure : Std.U32),
      encode.verify.objlits.pure_offset out = ok (.Ok pure) ∧
      (∀ j q node, pl j = some q → prog.literals.val[j]? = some node →
        ObjOK prog.literals.val areas.ro.val areas.storage.val pl q node) ∧
      (∀ s ∈ out.symbols.val, ∀ l : Std.U32, litIdx s = ok (some l) →
          ∃ q, pl l.val = some q ∧ BoundAt s pure q) ∧
      (∀ l : Std.U32, l.val < prog.literals.val.length → NamesLit prog l) ∧
      (∀ f ∈ prog.functions.val, ∀ op ∈ f.ops.val, ∀ r (l : Std.U32),
          op = .LeaSym r (.Literal l) → l.val < prog.literals.val.length) ∧
      encode.verify.lits.export_header_before out pure = ok true ∧
      (∃ refs, encode.verify.objlits.image_refs out = ok refs ∧
        encode.verify.objlits.refs_defined out (alloc.vec.Vec.deref refs)
          (alloc.vec.Vec.len prog.literals) = ok (.Ok ())) ∧
      encode.verify.objlits.area_symbols out = ok (.Ok ()) := by
  unfold encode.verify.lits.check at h
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨r0, hr0, h⟩ := h
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨cf, hcf, h⟩ := h
  cases r0 with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
    cases Result.ok_injective hcf
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
  | Ok areas =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
  cases Result.ok_injective hcf
  simp only at h
  refine ⟨areas, hr0, ?_⟩
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨v, hv, h⟩ := h
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨seen, hseen, h⟩ := h
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨o, ho, h⟩ := h
  cases o with
  | none =>
    replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨_, -, h⟩ := h
    cases Result.ok_injective h
  | some pi =>
  simp only at h
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨ds, hds, h⟩ := h
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨okH, hH, h⟩ := h
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨⟨c, seen1, ok1⟩, h0, h⟩ := h
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨ok2, h1, h⟩ := h
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨okN, hN, h⟩ := h
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨⟨c1, ok3⟩, hrec, h⟩ := h
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨ok4, h2, h⟩ := h
  split at h
  swap
  · replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨_, -, h⟩ := h
    cases Result.ok_injective h
  rename_i h4
  have tail : (∃ refs, encode.verify.objlits.image_refs out = ok refs ∧
        encode.verify.objlits.refs_defined out (alloc.vec.Vec.deref refs)
          (alloc.vec.Vec.len prog.literals) = ok (.Ok ())) ∧
      encode.verify.objlits.area_symbols out = ok (.Ok ()) := by
    replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨refs, hrefs, h⟩ := h
    replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨r1, hr1, h⟩ := h
    replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨cf1, hcf1, h⟩ := h
    cases r1 with
    | Err e =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf1
      cases Result.ok_injective hcf1
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
    | Ok u =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf1
    cases Result.ok_injective hcf1
    simp only at h
    replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨r2, hr2, h⟩ := h
    replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨cf2, hcf2, h⟩ := h
    cases r2 with
    | Err e =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf2
      cases Result.ok_injective hcf2
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
    | Ok u2 =>
    cases u; cases u2
    exact ⟨⟨refs, hrefs, hr1⟩, hr2⟩
  -- the start state: nothing bound, nothing seen
  have vval : v.val = List.replicate prog.literals.val.length encode.verify.lits.NOWHERE := by
    rw [resize_val _ (by rfl) hv]; simp [List.resize, alloc.vec.Vec.len]
  have sval : seen.val = List.replicate prog.literals.val.length false := by
    rw [resize_val _ (by rfl) hseen]; simp [List.resize, alloc.vec.Vec.len]
  let c0 : LCheck := { areas := areas, place := v, work := alloc.vec.Vec.new Std.U32 }
  have pl0 : ∀ i, plOf c0 i = none := by
    intro i
    by_cases hi : i < prog.literals.val.length <;> simp [plOf, c0, vval, List.getElem?_replicate, hi]
  have g0 : Good c0 := ⟨fun i q hq => (by rw [pl0] at hq; cases hq), fun w hw => (by simp [c0] at hw)⟩
  have s0 : SeenOK out ds.offset c0 seen.val := by
    intro j hj; rw [sval, List.getElem?_replicate] at hj; split at hj <;> simp at hj
  obtain ⟨ks, -, hs⟩ := symbols_loop_spec h0 s0
  have hrecF : KeepsState c c1 ∧ (ok3 = true → okN = true) := by
    cases okN with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hrec
      cases Result.ok_injective hrec
      exact ⟨⟨Mono.refl c, id⟩, id⟩
    | true =>
      simp only [↓reduceIte] at hrec
      replace hrec := (bind_eq_ok _ _ _).mp hrec; obtain ⟨⟨ok5, c2⟩, hr5, hrec⟩ := hrec
      try dsimp only at hrec
      cases Result.ok_injective hrec
      exact ⟨records_keeps hr5, fun _ => rfl⟩
  obtain ⟨hok3, cF, mF, gF, chk⟩ := work_loop_spec h2 (hrecF.1.2 (ks.2 g0)) h4
  have hokN : okN = true := hrecF.2 hok3
  obtain ⟨hok2, names⟩ := names_loop_spec (by simp [alloc.vec.Vec.len]) hN hokN
  have m1 : Mono c c1 := hrecF.1.1
  obtain ⟨hok1, hlea⟩ := lea_spec (by simp [alloc.vec.Vec.len]) h1 hok2
  have mAll : Mono c0 cF := (ks.1.trans m1).trans mF
  have hareas : cF.areas = areas := mAll.1
  have hpure : encode.verify.objlits.pure_offset out = ok (.Ok ds.offset) := by
    unfold encode.verify.objlits.pure_offset encode.verify.objlits.PURE
    rw [ho]; simp only [bind_ok]; rw [hds, bind_ok]
  have hH' : okH = true := ((hs hok1).1)
  subst hH'
  refine ⟨plOf cF, ds.offset, hpure, fun j q node hq hn => ?_, fun s hsm l hl => ?_, names,
    fun f hf op hop r l hl => (hlea f hf op hop r l hl).1, hH, tail⟩
  · -- every bound literal is queued, and every queued one was checked
    obtain ⟨w, hw, hwj⟩ := gF.1 j q hq
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hw
    have := chk k (List.getElem?_eq_some_iff.mp hk).1 w hk q (by rw [hwj]; exact hq) node
      (by rw [hwj]; exact hn)
    rw [hareas] at this
    exact this
  · obtain ⟨-, -, allb⟩ := hs hok1
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hsm
    obtain ⟨q, hq, hb⟩ := allb j (List.getElem?_eq_some_iff.mp hj).1 s hj l hl
    exact ⟨q, (m1.trans mF).2.2.1 _ _ hq, hb⟩

end BeamcProofs.EncodeVerify.Lits
